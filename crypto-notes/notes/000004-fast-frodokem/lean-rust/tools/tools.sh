#!/bin/bash
# tools.sh DIR: builds Charon and Aeneas from their public sources into DIR/bin, for CHARON and AENEAS of translate.sh. Needs curl, rustup and Nix.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); d=$(mkdir -p "$1"/bin && cd "$1" && pwd); n=nightly-2026-08-18
fetch() { rm -rf "${d:?}/${1:?}"; mkdir "$d"/"$1"; curl -fsSL https://github.com/AeneasVerif/"$1"/archive/"$2".tar.gz | tar xz -C "$d"/"$1" --strip-components=1
  [ "$(cd "$d"/"$1"; find . -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum)" = "$3  -" ] || { echo "not $1 at $2"; exit 1; }; }
fetch charon b104e24fea7d721b71e6c39fd70f26ff20bc0980 4c6ff5e29f9600579e1521a051eae543174f749f715333b385047b3ba26d4f6e
fetch aeneas 86158eb2e18944c5225959712efb96bce188f40d 61418b552966d6aeb694daa595b709242407c26bdbd2b5d5281b218a69fe02d4
rustup toolchain install $n --profile minimal -c rustc-dev -c llvm-tools -c rust-src
(cd "$d"/charon/charon; CARGO_NET_GIT_FETCH_WITH_CLI=true cargo +$n build -q --release --locked --bin charon --bin charon-driver)
s=$(rustc +$n --print sysroot)
printf '#!/bin/sh\nCHARON_TOOLCHAIN_IS_IN_PATH=1 LD_LIBRARY_PATH="%s/lib" PATH="%s/bin:$PATH" exec "%s" "$@"\n' "$s" "$s" "$d"/charon/charon/target/release/charon > "$d"/bin/charon; chmod +x "$d"/bin/charon
nix-build "$here"/aeneas.nix --argstr charon "$d"/charon --argstr aeneas "$d"/aeneas -o "$d"/nix; ln -sf "$d"/nix/bin/aeneas "$d"/bin/
nix-build "$here"/aeneas.nix --argstr charon "$d"/charon --argstr aeneas "$d"/aeneas --arg edited false -o "$d"/nix-unpatched; ln -sf "$d"/nix-unpatched/bin/aeneas "$d"/bin/aeneas-unpatched
