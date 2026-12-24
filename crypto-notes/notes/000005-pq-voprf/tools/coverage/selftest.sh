#!/bin/bash
# selftest.sh: checks that run.py refuses planted faults, each for the right reason.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd); w=$(mktemp -d); cd "$root"
git ls-files -co --exclude-standard Cargo.toml Cargo.lock rust-toolchain.toml code tools | tar cf - --ignore-failed-read -T - | tar xf - -C $w
ln -s $root/lean $w/lean; ln -sf $root/tools/lk $w/tools/lk; cd "$w"; git init -q .
# One build is enough here. The other builds' functions are then refused too, so each fault must add its own message.
sed -i '0,/^build /!{/^build /d}' tools/coverage/base.list; mkdir lean-out; export COVERAGE_SELFTEST=$w/lean-out LK_OFFLINE=1
sed -i '/^proved H /!{/^proved /d}' tools/coverage/*.list; sed -i '/^import /d' $(ls tools/coverage/*.list | grep -v base)  # one theorem is enough too
sed -i '/forbid(unsafe_code)/d' code/sylvanite/src/lib.rs  # rustc would refuse some faults first
tools/coverage/run.py --check > good 2>&1 || true
# plant FILE SED MESSAGE
plant() { cp $1 keep; sed -i "$2" $1
  if tools/coverage/run.py --check > log 2>&1 || [ $(grep -c "$3" log) -le $(grep -c "$3" good) ]; then echo "coverage selftest: not refused with '$3': $2"; tail -5 log; exit 1; fi
  echo "$2" >> ${PLANTS:-/dev/null}; cp keep $1; rm keep; }
s=code/sylvanite/src/stored.rs l=tools/coverage/base.list c=sylvanite_core t=Sylvanite.Impl
plant $s '$a pub fn extra() {}' 'stored::extra .*no class'
plant $s '$a macro_rules! m { ($n:ident) => { pub fn $n() {} } }\nm!(extra);' 'stored::extra .*no class'
plant $s '$a #[cfg(target_os = "redox")]\npub fn extra() {}' 'stored.rs:extra .*no class'
plant $s 's/^pub fn strip_check.*{/&\n    sylvanite_core::merkle::build(0, \&mut []);/' 'strip_check calls sylvanite_core::merkle::build, which is not an entry'
plant $s 's/^pub fn strip_check.*{/&\n    let _f = sylvanite_core::merkle::build;/' 'strip_check calls sylvanite_core::merkle::build, which is not an entry'
plant code/sylvanite/Cargo.toml 's/^\[dependencies\]/&\neither = "1"/' 'crate either'; cp $root/Cargo.lock .
mk='macro_rules! mk { ($k:tt $n:ident) => { pub $k $n() { let _ = check(b""); } } }'
plant $s '$a const _: () = { #[unsafe(no_mangle)] extern "C" fn extra() {} };' '_::extra .*no class'
plant $s '$a pub mod check { pub fn extra() {} }' 'check::extra .*no class'
plant code/sylvanite/src/api.rs '$a impl PartialEq<u8> for crate::Output { fn eq(\&self, _: \&u8) -> bool { true } }' 'Output/PartialEq::eq~2 .*no class'
plant $s "\$a $mk\nmk!(fn Extra);" 'Extra .*no class'
plant $s "\$a $mk\n#[cfg(target_feature = \"sse4a\")]\nmk!(fn extra);" 'unbuilt code/sylvanite/src/stored.rs'
plant $s 's/^pub fn strip_check.*{/&\n    # [cfg (windows) ] return None;/' 'unbuilt code/sylvanite/src/stored.rs'
plant $s '$a core::arch::global_asm!("");' 'stored.rs global_asm'
echo 'pub fn extra() {}' > code/sylvanite/tests/extra.in; plant $s '$a #[path = "../tests/extra.in"] mod x;' 'is not one of its sources'
cp -r code/ct tools/extra; sed -i 's/sylvanite-ct/extra/' tools/extra/Cargo.toml
plant code/sylvanite/Cargo.toml 's|^\[dependencies\]|&\nextra = { path = "../../tools/extra" }|' 'crate extra'; cp $root/Cargo.lock .
plant $l '$a shim dispatch sylvanite::*' 'whole names'
plant $l "\$a proved X : Sylvanite.SuiteId.verified : $c.merkle.build" 'does not name'
plant $l "\$a proved X : $t.Api.spends : $c.api.PublicKey.finalize" 'does not name'
plant $l "\$a proved X : $t.Env.Refines.noPanic : $c.keygen.generate" 'does not name'
plant $l "\$a shim accessor $c::merkle::build" 'is translated'
touch code/sylvanite/examples/extra.rs; plant $l '$a #' 'extra.rs: no class'; rm code/sylvanite/examples/extra.rs
touch code/wasm/js/src/extra.ts; plant $l '$a #' 'extra.ts: no class'; rm code/wasm/js/src/extra.ts
sed -i "/^proved /d" tools/coverage/*.list; plant $l '$a #' 'merkle::build .*no listed theorem reaches it'
rm -rf "$w"; echo "coverage: selftest OK"
