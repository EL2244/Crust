#!/bin/sh
# Builds tfaest, measures it end to end and prints the tables. See docs/measurements.md.
#
#   scripts/reproduce.sh [quick]      the figures on a LAN, in a few minutes
#   scripts/reproduce.sh full         every reported row; allow 20 minutes, 21 cores and 12 GB of memory
#   scripts/reproduce.sh SECTION...   some of the sections below
#
# RESULTS names the directory for the raw records and tables. TIMED is a command to run each
# measurement under, such as taskset with one hardware thread of each core.
# tools/report.py DIR... turns such directories of full runs into docs/results.md and the paper's tables.
set -eu
cd "$(dirname "$0")/.."
RESULTS=${RESULTS:-target/results/$(date +%Y%m%d-%H%M%S)}

QUICK="single-signer channels headline rounds sets groups unmodified-v3 semi-honest lifecycle"
SLOW="rounds-wan sets-wan groups-wan large-group-wan unmodified-v3-wan lifecycle-wan batches service service-wan"

bench() { ${TIMED:-} python3 tools/bench.py --output "$RESULTS/$section.jsonl" "$@" >/dev/null; }

# Later options override these. The first session of a launch is cold and is reported apart.
lan() { bench --network lan --launches 3 --sessions 6 "$@"; }
wan() { bench --network wan --launches 1 --sessions 4 "$@"; }

# Modes that can lose the key exist only in a separate build.
semi_honest() {
    cargo build --profile comparisons -p tf-cli --features comparisons
    lan --binary target/comparisons/tfaest --security semi-honest "$@"
}

# The service and the key lifecycle have their own records and tables.
service() {
    # Built on its own, so that the features that tests need stay out of tfaest.
    cargo build --profile measure -p tf-cli --example lying_party
    ${TIMED:-} python3 tools/service.py --output "$RESULTS/$section.records" "$@" >/dev/null
    python3 tools/service.py --show "$RESULTS/$section.records" >"$RESULTS/$section.md"
}
lifecycle() { ${TIMED:-} python3 tools/lifecycle.py --output "$RESULTS/$section.records" "$@" >"$RESULTS/$section.md"; }

SMALL_GROUPS=rep3/2-of-2+1,shamir/2-of-4,shamir/3-of-5,shamir/3-of-7,shamir/5-of-9

measure() {
    case $section in
    single-signer)
        cargo build --profile measure -p faest --example speed
        for process in 1 2 3; do
            printf '## Process %s of 3\n\n' $process
            ${TIMED:-} target/measure/examples/speed
            [ $process = 3 ] || echo
        done >"$RESULTS/$section.md"
        ;;
    channels)
        cargo build --profile measure -p tf-tcp --example calibrate
        ${TIMED:-} target/measure/examples/calibrate >"$RESULTS/$section.md"
        ;;

    # 2-of-3 unless a committee is named.
    headline)
        lan --network loopback,lan --launches 5 --sessions 11
        lan --protocol two-round+sketch --launches 5 --sessions 11
        ;;
    rounds) lan --network loopback,lan --round-price 0,4096,200000,high,1048576 ;;
    rounds-wan) wan --round-price default,0,4096,200000,high,1048576 ;;
    sets)
        lan --params 128f,EM-128s,128s --sessions 3
        lan --params EM-128s --protocol two-round+sketch --sessions 3
        ;;
    sets-wan) wan --params 128f,EM-128s,128s ;;
    groups)
        lan --committee $SMALL_GROUPS --sessions 4
        lan --committee shamir/11-of-21 --round-price default,0 --sessions 3
        ;;
    groups-wan) wan --committee $SMALL_GROUPS ;;
    large-group-wan) wan --committee shamir/11-of-21 ;;
    unmodified-v3) lan --protocol v3 --round-price default,high ;;
    unmodified-v3-wan) wan --protocol v3 --round-price default,high ;;
    semi-honest) semi_honest --network loopback,lan --round-price default,0 ;;
    batches)
        lan --batch 16 --launches 1
        wan --batch 16
        ;;
    lifecycle) lifecycle --network lan --runs 15 ;;
    lifecycle-wan) lifecycle --network wan --runs 3 ;;
    service)
        service --protocol two-round-allot,two-round-overlap
        service --protocol two-round-allot --cores-per-party 4 --refills 8 --scenarios none
        ;;
    service-wan)
        service --protocol two-round-allot,two-round-overlap --network wan --batch 16 --refills 4 \
            --scenarios refilling,one-down --signatures-after-failure 10
        service --protocol two-round-allot --network wan --round-price high --batch 16 --refills 8 --scenarios none
        ;;
    *)
        echo "unknown section $section" >&2
        exit 2
        ;;
    esac
}

case ${1:-quick} in
quick) set -- $QUICK ;;
full) set -- $QUICK $SLOW ;;
esac

cargo build --profile measure -p tf-cli
mkdir -p "$RESULTS"
for section in "$@"; do
    measure
    shift
    if [ -f "$RESULTS/$section.jsonl" ]; then set -- "$@" "$RESULTS/$section.jsonl"; else cat "$RESULTS/$section.md"; fi
done
if [ $# -gt 0 ]; then
    python3 tools/tables.py --breakdown "$@" >"$RESULTS/tables.md"
    python3 tools/tables.py "$@"
fi
echo "The raw records and the costs of each stage are in $RESULTS."
