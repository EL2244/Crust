#!/usr/bin/env bash
# Makes the pages, tables and data that programs write, each after those that it reads.
#
# Use: pages.sh [figures]
# It needs Python 3.11, cargo and Node 22.12, and npm ci in map/ if a table of security/ has a new formula.
# With the word figures it also draws the figures, after npm ci in figures/src.
# If reworded text takes words from a card of the map, cards.mjs stops, and its option --accept lets the change pass.
# Two counts need compiled Lean and are renewed apart: see --count of lean/run/index/index.py and --cover of tools/lines.py.
# It prints a line for each step with the end of its output, and exits 0 only if no step failed.
set -u -o pipefail
case "$*" in "" | figures) ;; *) echo "use: pages.sh [figures]"; exit 2 ;; esac
note=$(cd "$(dirname "$0")/../.." && pwd)
export PYTHONDONTWRITEBYTECODE=1
failed=0
step() {
  local folder=$1 out
  shift
  if out=$(cd "$note/$folder" && "$@" 2>&1); then
    echo "done    $folder: $*"
  else
    echo "FAILED  $folder: $*"
    failed=1
  fi
  [ -z "$out" ] || echo "$out" | tail -n 40 | sed 's/^/        /'
}

step benchmarks python3 rows.py render
step commonware/sim python3 tables.py page
step commonware/sim python3 tables.py figure
step code/calc python3 run.py --write margins/tables.py
step code/calc/margins python3 _pages.py
step code python3 tools/lines.py
step lean python3 run/index/index.py
step map node costs.mjs
step map node cards.mjs
step map python3 build.py
step figures/src/data node atlas.mjs
step code/calc python3 run.py --write variants/frazil_rows_scaled.py variants/names_tables_costs.py
step figures/src/data python3 work.py
step code/calc python3 run.py --write common/factors.py
for script in rime-frontier planes-small calc; do
  step figures/src/data python3 $script.py
done
step figures/src/data python3 front.py
step figures/src/data node preparers.mjs
step figures/src python3 index.py
if [ "${1:-}" = figures ]; then
  step figures/src node build.mjs
fi
exit $failed
