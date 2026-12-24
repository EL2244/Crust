#!/bin/sh
# Three processes generate a 2-of-3 key and a presignature over TCP, and the two to whom it is
# allotted sign a message.
set -eu
cd "$(dirname "$0")/.."
cargo build -q --locked --release -p mqom-cli
tmqom=$(realpath "${CARGO_TARGET_DIR:-target}/release/tmqom")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"

port=${PORT:-17400}
for party in 0 1 2; do
    mkdir $party
    printf 'party = %s\nmembers = a,b,c\nreuse-rule = allot\naddresses = %s\n' $party \
        "127.0.0.1:$port,127.0.0.1:$((port + 1)),127.0.0.1:$((port + 2))" >$party/config
done
for pair in "0 1" "0 2" "1 2"; do
    set -- $pair
    head -c 32 /dev/urandom >$1/channel-$2.key
    cp $1/channel-$2.key $2/channel-$1.key
done

# Runs a command at each of the parties in the first argument, and fails if any of them does.
together() {
    parties=$1 command=$2 processes=
    shift 2
    for party in $parties; do
        (cd "$party" && "$tmqom" $command --home . "$@" >output) &
        processes="$processes $!"
    done
    for process in $processes; do wait $process; done
}

together "0 1 2" keygen --threshold 2
together "0 1 2" presign
echo "a message" >message
read -r name signers <0/output
together "$(echo "$signers" | tr , ' ')" sign --presignature "$name" --message ../message --signature signature
"$tmqom" verify --public-key 0/public.key --message message --signature "${signers%,*}/signature"
