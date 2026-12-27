#!/bin/sh
# Runs the exact checks with and without -O (no program relies on assert). A few seconds, standard library only.
set -eu
cd "$(dirname "$0")"
PY="${PY:-python3}"
mkdir -p logs
for o in "" "-O"; do
  "$PY" -I $o check_exact.py > "logs/check_exact$o.log" 2>&1 || { cat "logs/check_exact$o.log"; echo "FAILED $o"; exit 1; }
  tail -n 1 "logs/check_exact$o.log"
done
echo "ALL PASSED"
