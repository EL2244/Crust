#!/bin/sh
# run.sh [PART..]: rewrites the outputs that hold no times. It fails if a build, a program or a test fails.
cd "$(dirname "$0")" || exit 1; export RUSTFLAGS="-C target-cpu=native"; S=../../../shared/cell-prototype
A="sizes tests wallet_attacks wallet_words free_words sync_search ledger_tests forks mine"
for p; do case " $A " in *" $p "*) ;; *) echo "usage: run.sh [PART..], with parts among: $A" >&2; exit 2;; esac; done
F=$(mktemp) || exit 1; trap 'rm -f "$F"' EXIT; cg() { cargo "$@" 2>/dev/null || { echo "failed: cargo $*" >&2; echo 1 > "$F"; }; }
r() { b=$1; shift; cg run -q --release --bin "$b" -- "$@"; }
names() { cg test -q --release "$@" -- --format pretty | grep -E '^test .* \.\.\. ' | sort; }
lines() { e=$1; shift; cg test -q --release "$@" -- --nocapture --test-threads 1 | grep -E "$e" | sed 's/^\.*//; s/; finished.*//'; }
for p in ${@:-$A}; do case $p in
    sizes) r tower_times 0 sizes; r shape_bench sizes; r wallet_sizes; r wallet_flows standin full; r sync_counts; for c in F S; do r ml_times $c sizes; r ml_times $c large; done; r keys;;
    tests) (cd "$S" && names -p step); names -p facts -p circuits;;
    wallet_attacks) lines 'refused by|^\.*attacks|^checks|^test result' -p circuits --test wallet_attacks | sed -E 's/refused by \[.*\], accepted/refused, accepted/';;
    wallet_words) lines '\.(free|refused|idle|another_export)|^test result' -p circuits --test wallet_words;;
    free_words) r free_words;;
    sync_search) r sync_search 20000;;
    ledger_tests) lines 'refused|honest|relay.check|^test result: .* [1-9][0-9]* passed' -p ledger; (cd "$S" && lines '^keys' -p sigrows --lib two_builds);;
    forks) r forks 200 400;;
    mine) echo "real proofs, epochs of 32 blocks"; r mine real short big; echo "stand-in, specified intervals"; r mine standin specified big;;
esac > "$p.out"; done
[ ! -s "$F" ]
