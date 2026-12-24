#!/bin/sh
# Three parties generate an unmodified FAEST v3 key and sign in the MPC, for each parameter set.
# The FAEST team's reference code verifies the signature.
#
#   scripts/reference.sh path/to/faest-ref      with a meson build in path/to/faest-ref/build
set -eu
library=$(realpath "$1")/build/libfaest.so
cd "$(dirname "$0")/.."
cargo build --profile measure -p tf-cli
PATH=$PWD/target/measure:$PATH
port=${PORT:-17410}
directory=$(mktemp -d)
trap 'rm -r "$directory"' EXIT

together() {
    jobs=
    for party in 0 1 2; do
        (cd "party-$party" && exec tfaest "$@" --home . >/dev/null) &
        jobs="$jobs $!"
    done
    for job in $jobs; do wait "$job"; done
}

for set in EM-128f 128f EM-128s 128s; do
    mkdir "$directory/$set"
    cd "$directory/$set"
    for party in 0 1 2; do
        mkdir "party-$party"
        printf 'party = %s\nmembers = a, b, c\naddresses = 127.0.0.1:%s, 127.0.0.1:%s, 127.0.0.1:%s\nreuse-rule = allot\n' \
            "$party" "$port" $((port + 1)) $((port + 2)) >"party-$party/config"
        for peer in $(seq 0 $((party - 1))); do
            tfaest channel-key --output "party-$party/channel-$peer.key"
            cp "party-$party/channel-$peer.key" "party-$peer/channel-$party.key"
        done
    done
    echo hello >message
    together keygen --params "$set" --variant v3 --threshold 2
    together sign-v3 --message ../message --signature signature
    python3 - "$library" "$set" <<'END'
import ctypes, sys
verify = getattr(ctypes.CDLL(sys.argv[1]), "faest_%s_verify" % sys.argv[2].lower().replace("-", "_"))
key, signature = (open("party-0/" + name, "rb").read() for name in ("public.key", "signature"))
accepts = lambda m: verify(key, m, ctypes.c_size_t(len(m)), signature, ctypes.c_size_t(len(signature))) == 0
assert accepts(b"hello\n") and not accepts(b"other\n")
print(sys.argv[2], "accepted by the reference code")
END
done
