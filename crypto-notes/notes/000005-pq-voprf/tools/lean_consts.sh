#!/bin/bash
# Regenerates the Lean files that copy constants from params/suites.json and vectors/. With "check", fails if any was stale.
set -e
cd "$(dirname "$0")/.."
sum() { find lean/Sylvanite -name '*.lean' | sort | xargs cat | sha256sum; }
old=$(sum)
for g in suites jl_cells nizk_numbers nizk_client nizk_key_suites pkcert renyi instances privacy keysuites sizes gauss \
  lift_certs live_lift live_key live_merge live_rates suite_nums witness_nums table kat fips202 claim_calls bounds; do python3 tools/gen/$g.py >/dev/null 2>&1 || { echo "$g failed"; exit 1; }; done
[ "${1:-}" != check ] || [ "$old" = "$(sum)" ]
