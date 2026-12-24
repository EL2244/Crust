#!/bin/bash
# ct.sh build|same|test: the tests of code/ct for the set ct of mutants.toml, with and without debug assertions,
# and on aarch64 also with the target features that guard.rs reads.
set -eo pipefail
each() {
    cargo test -q --locked -p sylvanite-ct --tests "$@"
    cargo test -q --locked -p sylvanite-ct --tests --config profile.test.debug-assertions=false "$@"
    [[ $(uname -m) != aarch64 ]] || RUSTFLAGS=-Ctarget-feature=+dit,+sb cargo test -q --locked -p sylvanite-ct --tests --target-dir target/dit "$@"
}
case $1 in
build) each --no-run ;;
same) each --no-run --message-format json | grep -o '"executable":"[^"]*' | cut -c15- | sort |
    xargs objdump -s -j .text -j .rodata -j .data -j .data.rel.ro | sha256sum ;;
test) each ;;
esac
