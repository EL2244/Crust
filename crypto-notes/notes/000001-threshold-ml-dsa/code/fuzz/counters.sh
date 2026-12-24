#!/usr/bin/env bash
# Cargo calls this script in place of rustc for the workspace's crates. It adds coverage counters, except to build
# scripts, to harness and to crates whose numeric loops would dominate the running time.
shopt -s extglob
case " $* " in
  *" --crate-name "@(build_script_build|aggregate_hash|clmul|ct|gauss|harness|mldsa)" "*) exec "$@" ;;
esac
exec "$@" -Cpasses=sancov-module -Cllvm-args=-sanitizer-coverage-level=3 \
  -Cllvm-args=-sanitizer-coverage-inline-8bit-counters -Cllvm-args=-sanitizer-coverage-pc-table
