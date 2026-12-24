#!/usr/bin/env bash
# Runs benchmarks on Linux and stores their rows in ../benchmarks/rows.
#
#   bench.sh                      the first benchmark of every crate, without cells that run only on request
#   bench.sh rime nilas          the named crates
#   bench.sh moulin-majority 17-of-25    the named cells alone
#   bench.sh chain-sim group=real a word with an equals sign goes to the benchmark, which selects by it
#   bench.sh glaze-engine bench=signing   a second benchmark of the crate
#   bench.sh frazil features=whitened streams=whitened   a benchmark built with a feature of its crate
#   bench.sh quick                the smallest cell of each crate; the rows are printed and not stored
#
# Rows record their command. New rows replace the stored rows of the same command, and those with the same design,
# setting and cost. Rows also record the features that the usual build lacks. A row is stored only if designs.toml
# names these for its setting, and is printed otherwise.
# On x86-64 a crate is built for the level x86-64-v3 with ADX and with conditional moves kept, unless its manifest
# names another processor under [package.metadata.bench] or BENCH_FLAGS names other flags. It first passes its
# tests/vectors.rs and unit tests whose names hold vector under these flags, less those ignored or cut by features.
# METER_THREADS bounds the threads on which simulated parties run, and ROWS names a file for the rows.
# To pin the run to some cores, start it under taskset.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tool=$here/../benchmarks/rows.py
rows=${ROWS:-$here/../benchmarks/rows}
[[ $rows == /* ]] || rows=$PWD/$rows
if [ -n "${ROWS:-}" ] && [ -d "$rows" ]; then
    echo "ROWS names a folder, and must name a file" >&2
    exit 2
fi

crates=() arguments=() features=() call=() named= quick= cells= target=rows
for word in "$@"; do
    case $word in
        quick | *-of-* | *=*) call+=("$word") ;;
    esac
    case $word in
        quick) quick=1; arguments+=("$word") ;;
        bench=*) cells=1; target=${word#bench=} ;;
        features=*) cells=1; named=${word#features=}; features=(--features "$named") ;;
        *-of-* | *=*) cells=1; arguments+=("$word") ;;
        *) crates+=("$word") ;;
    esac
done

[[ ! $(uname -m) =~ aarch64|arm64 ]] || sh "$here/../../000002-fast-p521-p384/code/parts/join.sh"
# Each line holds a workspace, a crate with a benchmark, where its vector tests stand, and its flags.
list=$(python3 "$tool" crates "$here" "$here/../commonware")
ran=0 status=0
while read -r workspace crate vectors flags; do
    if [ ${#crates[@]} -gt 0 ] && [[ " ${crates[*]} " != *" $crate "* ]]; then continue; fi
    echo "== $crate" >&2
    cd "$workspace"
    export RUSTFLAGS=${BENCH_FLAGS-$flags}
    # Rows are refused if the files change between here and the end of the run.
    BENCH_SOURCE=$(python3 "$tool" source "$crate" "$named" </dev/null)
    export BENCH_SOURCE
    if [[ $vectors == file* ]]; then
        cargo test --locked --release --quiet -p "$crate" ${features[@]+"${features[@]}"} --test vectors >&2 </dev/null
    else
        echo "$crate has no tests/vectors.rs" >&2
    fi
    # Vectors of private functions are unit tests whose names hold the word.
    if [[ $vectors == *units ]]; then
        cargo test --locked --release --quiet -p "$crate" ${features[@]+"${features[@]}"} --lib -- vector >&2 </dev/null
    fi
    out=$(mktemp)
    cargo bench --locked --quiet -p "$crate" ${features[@]+"${features[@]}"} --bench "$target" -- ${arguments[@]+"${arguments[@]}"} >"$out" </dev/null
    if [ -n "$cells" ] && [ ${#crates[@]} -eq 0 ] && [ ! -s "$out" ]; then
        echo "$crate has none of these cells" >&2
    elif [ -n "$quick" ]; then
        python3 "$tool" complete "$crate" "$named" "${call[@]}" <"$out" || status=1
    else
        python3 "$tool" complete "$crate" "$named" ${call[@]+"${call[@]}"} <"$out" | python3 "$tool" store "$rows" call || status=1
    fi
    rm -f "$out"
    ran=$((ran + 1))
done <<<"$list"

if [ "$ran" -eq 0 ] || { [ ${#crates[@]} -gt 0 ] && [ "$ran" -ne ${#crates[@]} ]; }; then
    echo "a named crate has no benchmark, or none was found" >&2
    exit 1
fi
if [ -z "$quick" ] && [ -z "${ROWS:-}" ]; then python3 "$tool" render; fi
exit $status
