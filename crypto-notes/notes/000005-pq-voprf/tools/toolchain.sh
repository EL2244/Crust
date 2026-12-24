#!/bin/bash
# toolchain.sh: puts the tools of tools/pins.toml into $SYLV_TC (default ~/.cache/sylvanite): two releases of Lean, Charon and Aeneas built from source, Mathlib, and the standards of note 000014.
# Needs git, curl, zstd, a C compiler, rustup, Python 3.11 and Nix (see Dockerfile). A tool is fetched again when its pin changes.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); T=${SYLV_TC:-$HOME/.cache/sylvanite}; mkdir -p $T/bin $T/src $T/built
exec 9> $T/lock; flock 9
pin() { python3 -c 'import sys,tomllib,functools;print(functools.reduce(dict.get,sys.argv[2].split("."),tomllib.load(open(sys.argv[1],"rb"))))' $root/tools/pins.toml $1; }
checkout() { local d=$T/src/$1 c; c=$(pin $1.commit)
  [ -d $d ] || git clone -q $(pin $1.git) $d
  git -C $d cat-file -e $c^{commit} 2> /dev/null || git -C $d fetch -q $(pin $1.git) $c
  git -C $d checkout -qf --detach $c; [ "$(git -C $d rev-parse HEAD)" = $c ]; git -C $d clean -qfdx -e target; }
built() { [ -x $T/bin/$1 ] && [ "$(cat $T/built/$1 2>/dev/null)" = "$(pin $2)" ]; }
rust() { [ "$("${@:2}" -vV | sed -n 's/^commit-hash: //p')" = $(pin $1) ] || { echo "toolchain: rustc is not $(pin $1)" >&2; exit 1; }; }

(cd "$root"; { rustup toolchain install || rustup show; } >/dev/null 2>&1; rust rust.commit rustc)
release() { curl -fsSL -o $T/$1.tar.zst $(pin $1.$(uname -m).url)
  echo "$(pin $1.$(uname -m).sha256)  $T/$1.tar.zst" | sha256sum -c --quiet
  rm -rf "$T"/"$1"; mkdir -p $T/$1; tar --zstd -xf $T/$1.tar.zst -C $T/$1 --strip-components=1; rm "$T"/"$1".tar.zst; pin $1 > $T/built/$1; }
built lean lean || { release lean; ln -sf $T/lean/bin/{lake,lean,leanc,leanchecker,leantar} $T/bin/; }
built checkers checkers || { release checkers; ln -sf $T/checkers/bin/con-leche $T/bin/checkers; }
if ! built charon charon; then
  checkout charon; n=$(pin charon.rust)
  rustup toolchain install $n --profile minimal -c rustc-dev -c llvm-tools >/dev/null; rust charon.rust_commit rustc +$n
  (cd "$T"/src/charon/charon; CARGO_NET_GIT_FETCH_WITH_CLI=true RUSTUP_TOOLCHAIN=$n cargo build -q --release --locked --target-dir target --bin charon --bin charon-driver)
  s=$(rustc +$n --print sysroot); ln -sf $s/bin/rustc $T/bin/charon-rustc
  rm -f "$T"/bin/charon; printf '#!/bin/sh\nCHARON_TOOLCHAIN_IS_IN_PATH=1 LD_LIBRARY_PATH=%s/lib PATH=%s/bin:$PATH exec %s "$@"\n' $s $s $T/src/charon/charon/target/release/charon > $T/bin/charon
  chmod +x $T/bin/charon; pin charon > $T/built/charon; rm -rf "$T"/built/aeneas "$T"/translate-cache
fi
lib=$T/aeneas-lean-$(pin sources.aeneas | cut -c1-12)
if ! built aeneas aeneas || [ ! -d $lib ]; then
  checkout charon; checkout aeneas; grep -qx $(pin charon.commit) $T/src/aeneas/charon-pin
  built aeneas aeneas || { nix-build $root/tools/aeneas.nix --argstr charon $T/src/charon --argstr aeneas $T/src/aeneas -o $T/nix-aeneas >/dev/null
    ln -sf $T/nix-aeneas/bin/aeneas $T/bin/; pin aeneas > $T/built/aeneas; rm -rf "$T"/translate-cache; }
  grep -q ^commit=$(pin aeneas.commit) $root/../../tools/aeneas/get.sh; [ -d $lib ] || bash $root/../../tools/aeneas/get.sh $lib
fi
# The files of note 000014 that the proofs import are built apart from the tree, as the other libraries are, but confined as its modules are.
$root/tools/sources.py standards
std=$T/standards-$(pin sources.standards | cut -c1-12); new=$(mktemp -d)
for f in $(< $root/tools/standards.list); do install -Dm644 $root/$f $new/${f#*/lean/}; done
diff -rq -x .lake $new $std > /dev/null 2>&1 || { rm -rf "$std"; cp -r $new $std; }; rm -r "$new"
# Mathlib at the commits of the manifest, with its public build cache unless SYLV_BUILD_MATHLIB is set.
mkdir -p $T/packages
[ -n "${SYLV_BUILD_MATHLIB:-}" ] || $root/tools/lk exe cache get >/dev/null
$root/tools/sources.py
$root/tools/lk build Aeneas >/dev/null
LK_GUARD=1 $root/tools/lk build Standards Forms >/dev/null
