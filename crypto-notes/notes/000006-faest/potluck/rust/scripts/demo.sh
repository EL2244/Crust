#!/bin/sh
# Three parties on this machine generate a 2-of-3 key and a pool of presignatures. Two of them sign.
# The parties listen on three ports, starting at PORT.
set -eu
cd "$(dirname "$0")/.."
cargo build --profile measure -p tf-cli
PATH=$PWD/target/measure:$PATH
port=${PORT:-17400}
directory=$(mktemp -d)
trap 'rm -r "$directory"' EXIT
cd "$directory"

# Runs one command at each of the listed parties at the same time.
together() {
    parties=$1 jobs=
    shift
    echo "parties $parties: tfaest $*"
    for party in $(echo "$parties" | tr , ' '); do
        (cd "party-$party" && exec tfaest "$@" --home . >/dev/null) &
        jobs="$jobs $!"
    done
    for job in $jobs; do wait "$job"; done
}

# Each party needs a configuration and a channel key for each peer. Under the rule "allot", a
# presignature's name decides which pair may use it.
for party in 0 1 2; do
    mkdir "party-$party"
    cat >"party-$party/config" <<END
party = $party
members = alice@example.org, bob@example.org, carol@example.org
addresses = 127.0.0.1:$port, 127.0.0.1:$((port + 1)), 127.0.0.1:$((port + 2))
reuse-rule = allot
END
    for peer in $(seq 0 $((party - 1))); do
        tfaest channel-key --output "party-$party/channel-$peer.key"
        cp "party-$party/channel-$peer.key" "party-$peer/channel-$party.key"
    done
done

together 0,1,2 keygen --threshold 2
together 0,1,2 presign --count 4

echo "hello" >message
tfaest list --home party-0 >pool
read -r presignature quorum <pool
together "$quorum" sign --presignature "$presignature" --message ../message --signature signature

set -- verify --public-key party-0/public.key --message message --signature "party-${quorum%,*}/signature"
echo "anyone: tfaest $*"
tfaest "$@"
