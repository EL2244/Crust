# The planted faults that the gate must refuse; read by tools/gate.sh.
# plants K N: one fault in N, in a tree of its own.
plants() {
  local w k=$1 of=$2 nth=0; w=$(mktemp -d) || exit
  export CARGO_TARGET_DIR=$w/target/cargo LAKE_CACHE_DIR=$w/target/lake  # the shards share nothing that they write
  mkdir -p $w/code/core/src $w/lean/Sylvanite/Proof/Impl $w/lean/.lake
  mkdir $w/tools; cp -r tools/shim $(find tools -maxdepth 1 -type f ! -name lean_consts.sh) $w/tools/; cp Cargo.toml rust-toolchain.toml $w/; cp -r code/ct $w/code/; rm -r "$w"/code/ct/tests; cp code/core/Cargo.toml $w/code/core/
  cp tools/selftest/mask.rs $w/code/core/src/
  printf '#![no_std]\n#![forbid(unsafe_code)]\npub mod mask;\n' > $w/code/core/src/lib.rs
  cp lean/lake* lean/lean-toolchain $w/lean/; mkdir $w/lean/Sylvanite/TCB; cp -r lean/Sylvanite/TCB/Model $w/lean/Sylvanite/TCB/
  cp tools/selftest/Mask.lean $w/lean/Sylvanite/Proof/Impl/
  sed -i 's/^end .*/def _root_.Sylvanite.sim (n : Nat) : Nat := n\n&/' $w/lean/Sylvanite/Proof/Impl/Mask.lean; echo root sim > $w/tools/closure.allow
  echo core > $w/tools/verified-crates; echo '#' > $w/tools/merged.list; : > $w/tools/public.list; : > $w/tools/shadows.allow; rm "$w"/tools/claims.py  # the pins have their own test
  (cd "$w" || exit; tools/translate.sh >/dev/null && tools/gate.sh lean >/dev/null) || refuse "selftest: a good tree is refused"
  # plant FILE SED COMMAND...: the command must fail on the changed tree.
  plant() { [ -n "${HERE:-}" ] || [ $((nth++ % of)) = $k ] || return 0; cp $w/$1 $w/keep; sed -i "$2" $w/$1; ! cmp -s $w/$1 $w/keep || refuse "selftest: $2 changes nothing"
    ! (cd "$w" || exit; "${@:3}") >/dev/null 2>&1 || refuse "selftest: accepted: $2"; echo "$2" >> ${PLANTS:-/dev/null}; cp $w/keep $w/$1; }
  local m=code/core/src/mask.rs p=lean/Sylvanite/Proof/Impl/Mask.lean
  plant $m 's/bit & 1/bit \& 3/' tools/translate.sh --check
  plant $m 's/bit & 1/bit \& 3/' bash -c 'tools/translate.sh && tools/gate.sh lean'
  plant $m 's/bit & 1/bit \& if cfg!(test) { 1 } else { 3 }/' tools/translate.sh
  plant $m 's/bit & 1/bit.count_ones() as u64/' tools/translate.sh
  plant $m '$a pub fn r(a: i64, b: i64) -> i64 { a % b }' bash -c 'tools/translate.sh && tools/gate.sh lean Sylvanite.Gen.Mask'
  plant $m '$a pub fn c(x: \&core::cell::Cell<u64>) {}' tools/translate.sh
  plant $m '1a pub mod mask { pub fn mask64(bit: u64) -> u64 { bit } }' tools/translate.sh
  plant $m '$a #[cfg(test)]\nmod tests {\n}\n#[cfg(unix)]\npub fn f() {}' tools/translate.sh
  plant $m '$a macro_rules! m { ($c:ident) => { #[$c(unix)] pub fn f() {} } }\nm!(cfg);' tools/translate.sh
  plant $m '$a /* // */ #[cfg(unix)] pub fn f() {}' tools/translate.sh
  plant $m '$a pub fn w() -> usize { [0u8; usize::BITS as usize / 32].len() }' tools/translate.sh
  plant $m '$a pub struct C(pub u8);\nimpl Clone for C { fn clone(\&self) -> C { C(7) } }' tools/translate.sh
  plant $m '$a pub struct D;\nimpl Drop for D { fn drop(\&mut self) { panic!() } }' tools/translate.sh
  plant $m '$a pub fn g(mask: u64) -> u64 { mask64(mask) }' tools/translate.sh
  plant $m '$a pub fn r#t() {}' tools/translate.sh
  plant $m '$a pub fn n() -> usize { [0u8; file!().len()].len() }' tools/translate.sh
  plant $m '$a pub fn n() -> usize { [0u8; core::panic::Location::caller().file().len()].len() }' tools/translate.sh
  plant $m '$a pub fn n() -> u8 { core::cfg_select! { x => { 2 } _ => { 1 } } }' tools/translate.sh
  plant $m '$a use core::file as vec;\npub fn n() -> usize { [0u8; vec!().len()].len() }' tools/translate.sh
  plant $m '$a // \r "\n#[cfg // "\n(x)]\npub fn f() {}' tools/translate.sh
  plant $m '1,2c #! "\n#[cfg // "\n(x)]\npub fn f() {}' tools/translate.sh
  plant $m '$a pub fn f() { panic!("a"r"\\" ") }\n#[cfg // "\n(x)]\npub fn g() {}' tools/translate.sh
  plant $m '$a pub fn c(a: \&[[u64; 256]; 128]) -> [[u64; 256]; 128] { *a }' bash -c 'tools/translate.sh; ! tools/raw.py | grep -q scalars'
  plant $m '$a fn c<const N: usize>(a: [u64; N]) -> u64 { a[0] }\npub fn d() -> u64 { c([0; 100]) }' bash -c 'tools/translate.sh; ! tools/raw.py | grep -q "const parameter"'
  plant $m '$a pub trait P { fn m<const N: usize>(x: u64) -> u64; }\npub fn j<T: P>(x: u64) -> u64 { T::m::<100>(x) }' bash -c 'tools/translate.sh; ! tools/raw.py | grep -q "const parameter"'
  plant $m '$a pub trait D<const N: usize> { fn m(x: u64) -> u64; }\npub trait E: D<100> { fn e(x: u64) -> u64; }\npub fn j<T: E>(x: u64) -> u64 { T::m(x) }' bash -c 'tools/translate.sh; ! tools/raw.py | grep -q "const parameter"'
  plant $m '$a fn z<T>(_x: \&T) -> u8 { 0 }\npub fn y<T>(a: T, b: T) -> u8 { z(\&(a, b)) }' bash -c 'tools/translate.sh; ! tools/raw.py | grep -q "type argument"'
  plant $m '$a #[cfg(test)]\nmod tests {\n/* { */ }\n#[cfg(target_env = "sgx")]\npub fn f() { /* } */ }' tools/translate.sh
  # Types whose size depends on the system: refused by their path, and without that rule by the comparison of targets.
  for t in 'pub fn w() -> usize { [0u8; (core::alloc::Layout::new::<core::ffi::VaList>().size() == 8) as usize].len() }' \
    'pub trait P { type T; }\npub struct A;\npub struct B;\nimpl A { fn w() -> u8 { 1 } }\nimpl B { fn w() -> u8 { 2 } }\nimpl P for (u64, [u8; 64]) { type T = A; }\nimpl P for (u32, [u8; 32]) { type T = A; }\nimpl P for (u32, [u8; 64]) { type T = B; }\ntype C = <(core::ffi::c_ulong, [u8; usize::BITS as usize]) as P>::T;\npub fn w() -> u8 { C::w() }'; do
    plant $m "\$a $t" bash -c '! tools/translate.sh 2>&1 | grep -q "allowed paths"'
    plant $m "\$a $t" bash -c 'cp tools/subset.rs e; sed -i "s/^const LIBRARY.*= ./&core::alloc::Layout core::ffi::VaList core::ffi::c_ulong /" tools/subset.rs
      tools/translate.sh 2>&1 | grep -q "depends on the target"; r=$?; mv e tools/subset.rs; [ $r != 0 ]'
  done
  plant $m '$a pub fn e() -> usize { [0u8; 1u16.to_ne_bytes()[0] as usize].len() }' tools/translate.sh
  plant code/core/src/lib.rs '$a pub mod Other;' bash -c 'touch code/core/src/Other.rs; tools/translate.sh; r=$?; rm code/core/src/Other.rs; exit $r'
  # Forms that only a parser reads, and code in the arguments of macros.
  plant $m '$a use Clone as K;\npub fn one<T: K>(x: \&T) -> T { x.clone() }' tools/translate.sh
  plant $m '$a pub fn one<T>(x: \&T) -> T where T: (Clone) { x.clone() }' tools/translate.sh
  plant $m '$a pub struct S<'"'a> { pub a: [u8; 2], pub b: \&'a"' mut u8 }' tools/translate.sh
  plant $m '$a type M<'"'a> = \&'a mut u8;\npub struct S<'a> { pub b: M<'a> }" bash -c '! tools/translate.sh 2>&1 | grep -q "type alias"'
  plant $m '$a pub fn n() -> usize { [0u8; 1.5 as usize].len() }' tools/translate.sh
  plant $m '$a #[derive(Default)]\npub struct D(pub u8);' tools/translate.sh
  plant $m '$a pub fn n(x: usize) -> bool { matches!(x, _ if x == [0u8; line!() as usize].len()) }' tools/translate.sh
  plant $m '$a extern crate alloc;\npub fn n() -> usize { alloc::vec![0u8; [0u8; line!() as usize].len()].len() }' tools/translate.sh
  plant $m '$a pub fn n() -> usize { sylvanite_ct::avx2! { _ => [0u8; line!() as usize].len() } }' tools/translate.sh
  plant $m '$a mod alloc { pub mod vec { pub mod Vec { pub extern crate alloc; } } }\npub fn n() -> usize { [0u8; self::alloc::vec::Vec::alloc::alloc::Layout::new::<u64>().size()].len() }' tools/translate.sh
  plant $m '$a extern crate alloc;\npub use alloc::vec;\nuse self::vec as todo;\npub fn n() -> usize { todo!(1u8, 2).len() }' tools/translate.sh
  # Constants inside types, which the MIR does not show: an impl header, an associated type, a field, a default.
  for t in 'pub trait P { fn f() -> u8; }\nimpl P for [u8; usize::BITS as usize / 32] { fn f() -> u8 { 1 } }\nimpl P for [u8; 3 - usize::BITS as usize / 32] { fn f() -> u8 { 2 } }\npub fn w() -> u8 { <[u8; 2] as P>::f() }' \
    'pub trait P { type T; }\npub struct A { pub x: u8 }\nimpl P for A { type T = [u8; usize::BITS as usize / 32]; }' 'pub struct S { pub x: [u8; usize::BITS as usize / 8] }' \
    'pub struct A<const N: usize = { usize::BITS as usize / 32 }> { pub x: u8 }'; do
    plant $m "\$a $t" bash -c '! tools/translate.sh 2>&1 | grep -q "depends on the target"'
  done
  plant $m '$a pub fn w() -> u32 { const { usize::BITS } }' bash -c '! tools/translate.sh 2>&1 | grep -q "const blocks"'
  plant $m '$a #[derive(Clone)]\npub struct S<T> { pub a: [T; 2] }' bash -c '! tools/translate.sh 2>&1 | grep -q "type parameters"'
  plant $m '$a extern crate alloc;\nuse alloc::vec;\npub fn n(_x: vec::IntoIter<u8>) {}' bash -c '! tools/translate.sh 2>&1 | grep -q "only Vec"'
  for t in 'pub use sylvanite_ct::public64;' 'use sylvanite_ct::public64;\nmod m { use super::public64 as reveal; }'; do
    plant $m "\$a $t" bash -c '! tools/translate.sh 2>&1 | grep -q "cannot be imported"'
  done
  plant $m '$a #[track_caller]\npub fn f() {}' tools/translate.sh
  plant Cargo.toml '1i cargo-features = ["profile-rustflags"]' tools/translate.sh
  plant Cargo.toml 's/^members.*/&\nexclude = ["code"]/' tools/translate.sh
  plant rust-toolchain.toml 's/08-15/02-27/' tools/translate.sh
  for f in code/Cargo.toml code/core/rust-toolchain lean/.cargo; do
    touch $w/$f; ! (cd "$w" || exit; tools/translate.sh) >/dev/null 2>&1 || refuse "selftest: accepted: $f"; rm "$w/$f"; done
  plant code/core/Cargo.toml '$a [lib]\npath = "other.rs"' tools/translate.sh
  plant lean/Sylvanite/TCB/Model/Ct.lean '$a \ def sylvanite_core.core.num.U64.wrapping_sub (x _y : Std.U64) := x' bash -c 'tools/translate.sh && tools/gate.sh lean Sylvanite.Gen.Mask'
  (cd "$w" || exit; tools/translate.sh >/dev/null && tools/raw.py >/dev/null) || refuse "selftest: raw.py refuses a good tree"
  local g=lean/Sylvanite/Gen/Mask.lean
  plant $g 's/1#u64/3#u64/' tools/raw.py
  plant $g 's/^end .*/def extra := 0\n&/' tools/raw.py
  plant $g 's/^end .*/def _root_._raw.x := 0\n&/' tools/raw.py
  # Gen keeps the values and changes what the traces are read from. The first rewrite drops an allocation.
  plant $m '$a extern crate alloc;\npub fn j(n: usize) -> alloc::vec::Vec<u8> { alloc::vec::Vec::with_capacity(n) }' bash -c 'cp tools/translate.py t; sed -i "/^        at = min/e cat $0/tools/selftest/leak.line" tools/translate.py
    tools/translate.sh; mv t tools/translate.py; ! tools/raw.py | grep -q "mask.j: another text$"' $root
  plant $m '$a pub fn j(x: Option<u64>) -> u64 { match x { None => 0, Some(y) => y } }' bash -c 'tools/translate.sh; sed -i "/| none/{h;d};/| some/G" $0
    ! tools/raw.py | grep -q "mask.j: another text$"' $g
  (cd "$w" || exit; tools/translate.sh >/dev/null)
  plant $g 's/let i ← lift (bit &&& 1#u64)/let i ← id (lift (bit \&\&\& 1#u64))/' bash -c '! tools/raw.py | grep -q "another text$"'
  plant $g '/select64$/{n;s/(bit : Std.U64)/{bit : Std.U64}/}' bash -c '! tools/raw.py | grep -q "another text of the type"'
  plant $g 's/^def mask.select64/@[irreducible] &/' bash -c '! tools/raw.py | grep -q "other attributes"'
  plant $g 's/^end .*/def _x := 0\n&/' bash -c '! tools/raw.py | grep -q "not written by Aeneas"'
  plant $g 's/^end .*/attribute [default_instance 20000] instOfNat\n&/' bash -c '! tools/raw.py | grep -q "entries in"'
  plant $g 's/^end .*/attribute [instance 20000] Bool.instLE\n&/' bash -c '! tools/raw.py | grep -q "another instance"'
  plant $g 's/^end .*/def x := Nat.zero ..attribute [default_instance 20000] instOfNat\n&/' tools/lint.py
  plant $g 's/^end .*/instance _x : LE Nat := ⟨fun _ _ => True⟩\n&/' tools/lint.py
  # says WORDS: raw.py refuses with these words.
  says() { ! grep -q "$1" <<< "$(tools/raw.py 2>&1)"; }
  plant $g 's/^end .*/termination_by a⁻¹attribute [simp] mask.mask64\n&/' tools/lint.py
  plant $g 's/^end .*/termination_by a\n&/' says "terminationBy: not the syntax"
  plant $g 's/(a : Std.U64) (b :/(b : Std.U64) (a :/; s/a &&& m/b \&\&\& m/; s/b &&& i1/a \&\&\& i1/' says "another text of the type"
  plant $g 's/let m ←/let n ←/; s/&&& m)/\&\&\& n)/; s/~~~ m/~~~ n/' says "another text$"
  plant $g 's/^def mask.select64/protected &/' says "other attributes"
  plant $g 's/select64.:/&  Trait implementation/' says "attributes or comment"
  plant $g 's|^/-- .*select64.*|/-\n&\ndef mask.mask64\n-/|' says "not Aeneas.s text"
  plant $g 's|^end .*|/- /- -/ -/\n&|' tools/lint.py
  plant $m '$a pub fn j(x: u64) -> u64 { x }' bash -c 'tools/translate.sh; sed -i "/^def mask.j/s/do$/-- := do/" $0; ! tools/raw.py | grep -q "mask::j.*not Aeneas.s text"' $g
  (cd "$w" || exit; tools/translate.sh >/dev/null)
  plant $g 's/1#u64/U64.ofNat 1 (by letI : LE (id Nat) := ⟨fun _ _ => True⟩; have : LE Nat := inferInstanceAs (LE (id Nat)); decide)/' says "_aux_1.*not written"
  plant $g '$a namespace Sylvanite.Spec.Par\nend Sylvanite.Spec.Par' says "the namespace"
  plant $g 's/^import Aeneas$/&.Std/' says imports
  plant $g '$a -- x' bash -c 'mkdir $0; echo import Aeneas | tee $0.b.lean > $0/b.lean; tools/raw.py 2>&1 | grep -q "not a module"; r=$?; rm -r "$0"*; [ $r != 0 ]' lean/Sylvanite/Gen/a
  plant $g 's/^import / import /' says "header: not Aeneas"
  plant $g 's/let m ← \(.*\)/Bind.bind (\1) fun m => do/' says "select64.*not Aeneas"
  plant $m '$a pub enum K { A, B }' bash -c 'tools/translate.sh; echo "def Sylvanite.Spec.instDiscriminantK : Discriminant sylvanite_core.mask.K Std.Isize := ⟨sylvanite_core.mask.K.read_discriminant⟩" >> $0
    ! tools/raw.py | grep -q "instDiscriminantK.*not written"' lean/Sylvanite/Gen/T/Mask.lean
  (cd "$w" || exit; tools/translate.sh >/dev/null)
  plant lean/Sylvanite/TCB/Model/Hide.lean '$a \ def Sylvanite.Spec.y := 7' says "not a model"
  plant lean/Sylvanite/TCB/Model/Hide.lean '$a \ namespace Sylvanite.Spec.Par end Sylvanite.Spec.Par' says "the namespace"
  # Modules that have the name of a folder, which other checks take for translated code or models.
  for f in Gen TCB/Model; do
    plant $g "2a import Sylvanite.${f/\//.}" bash -c 'echo import Aeneas > $0; tools/raw.py | grep -q imports && ! tools/lint.py; r=$?; rm "$0"; [ $r != 0 ]' lean/Sylvanite/$f.lean; done
  plant $m '$a pub struct I { pub x: u64 }\npub struct O { pub a: I, pub y: u64 }' bash -c 'tools/translate.sh; sed -i "/^  a : /d; s/O where/O extends a : mask.I where/" $0
    ! tools/raw.py | grep -q "mask.O: other attributes"' lean/Sylvanite/Gen/T/Mask.lean
  # translate.py can write to Gen only, and with --check to nothing.
  plant tools/translate.py '/^    check = /a \    (ROOT / "target/raw/core/x").write_text("")' tools/translate.sh
  plant tools/translate.py '/^    check = /a \    (GEN / "x").write_text("")' tools/translate.sh --check
  plant lean/Sylvanite/TCB/Model/Ct.lean '$a instance : Inhabited Nat := ⟨7⟩' python3 tools/extract.py
  (cd "$w" || exit; tools/translate.sh >/dev/null)
  plant $m '$a pub fn f(_x: Option<\&mut u8>) {}' bash -c 'tools/translate.sh && tools/raw.py'
  plant $m '$a pub struct U(pub u32);' bash -c 'tools/translate.sh; ! tools/raw.py | grep -q "fields names"'
  plant $m '$a pub fn g(U32: u64) -> u64 { U32 }' bash -c 'cp tools/translate.py t; sed -i "s/refuse(f.in {names.0.}, the variable.*/pass/" tools/translate.py
    tools/translate.sh; mv t tools/translate.py; ! tools/raw.py | grep -q "name of a module"'
  (cd "$w" || exit; tools/translate.sh >/dev/null)
  # What the translators write is parsed before it is compiled, and compiled in the jail.
  plant target/raw/core/Funs.lean '$a #eval 1' bash -c '! tools/raw.py | grep -q eval'
  plant target/raw/core/Funs.lean '1s/^/import Lean\n/' tools/raw.py
  plant target/raw/core/crate.llbc 's|src/mask.rs|src/Mask.rs|' tools/raw.py
  plant target/raw/core/Funs.lean '$a #eval IO.FS.writeFile "x" ""' bash -c 'cp tools/syntax.allow a; printf "Lean.Parser.Command.eval\nname IO\n" >> tools/syntax.allow
    tools/raw.py; mv a tools/syntax.allow; rm lean/x'
  plant $m '$a pub fn one<T: Clone>(x: \&T) -> T { x.clone() }' tools/translate.sh
  plant $m '$a pub enum E { A = usize::BITS as _, B }' tools/translate.sh
  plant $m '$a pub struct P;\nimpl PartialEq for P { fn eq(\&self, _: \&P) -> bool { false } }' bash -c 'tools/translate.sh && tools/raw.py'
  (cd "$w" || exit; tools/translate.sh >/dev/null)
  plant $g 's/sylvanite_ct.barrier64/sylvanite_ct.wasm_barrier64/' bash -c 'sed -i s/ct.barrier64/ct.wasm_barrier64/ target/raw/core/*.lean; tools/raw.py'
  plant $m '$a pub fn f(x: u64) -> u64 { let g: fn(u64) -> u64 = mask64; g(x) }' bash -c 'tools/translate.sh && tools/raw.py'
  (cd "$w" || exit; tools/translate.sh >/dev/null)
  (cd "$w" || exit; tools/translate.sh >/dev/null && tools/leak_counts.py >/dev/null) || refuse "selftest: leak_counts.py refuses a good tree"
  plant $m '$a extern crate alloc; pub fn j(p: u8, q: bool, s: u8) -> u8 { let mut d: alloc::vec::Vec<u8> = alloc::vec::Vec::new(); if s == 0 { let _ = core::mem::replace(&mut d, alloc::vec::Vec::with_capacity(9)); } match p { 1 | 2 => if q { let v: alloc::vec::Vec<u8> = alloc::vec::Vec::with_capacity(3); v.len() as u8 } else { 2 }, _ => 0 } }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a extern crate alloc; pub fn j(s: bool, r: \&u64, y: u64, a: bool, b: bool, v: \&mut alloc::vec::Vec<u64>) { let _t = if s { *r } else { y }; v.push(if a { 1 } else { y + 1 }); v.push(if b { 2 } else { y + 2 }); }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a extern crate alloc; pub fn j(s: usize, a: bool, y: u64, v: \&mut alloc::vec::Vec<u64>) -> alloc::vec::Vec<u64> { let _d: alloc::vec::Vec<u64> = alloc::vec::Vec::with_capacity(s); v.push(if a { 1 } else { y + 1 }); alloc::vec::Vec::with_capacity(3) }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a extern crate alloc; pub fn j(s: bool, r: \&u64, y: u64, p: bool, q: bool) -> u64 { let _t = if s { *r } else { y }; let mut z = y; if p { if y == 3 { return 0; } z = 1; } if q { z = 2; } z }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a extern crate alloc; use alloc::vec::Vec; pub fn j(s: bool, x: u64, y: u64, a: bool, b: bool, o: \&mut u64) -> u64 { let t = if s { x } else { y }; let p = (t, y); let mut d = Vec::new(); d.push(if a { *o = p.1; 1u64 } else { 2 }); if b { *o ^= 5; } y }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a extern crate alloc; use alloc::vec::Vec; pub fn j(s: usize, y: u64, a: bool, o: \&mut u64) -> Vec<u64> { let t: Vec<u64> = Vec::with_capacity(s); let p = (t, y); let mut d = Vec::new(); d.push(if a { *o = p.1; 1u64 } else { 2 }); Vec::with_capacity(3) }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a extern crate alloc; use alloc::vec::Vec; pub fn j(x: u64, s: u32) -> u64 { let _t = x.rotate_left(s); x }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a extern crate alloc; use alloc::vec::Vec; pub fn j(x: u64, s: u64) -> u64 { let _t = x.checked_div(s); x }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a extern crate alloc; use alloc::vec::Vec; pub fn j(v: Vec<u8>) { let _a: [Vec<u8>; 4] = core::array::repeat(v); }' bash -c 'tools/translate.sh && tools/leak_counts.py'
  plant $m '$a pub fn j(x: u64) -> bool { mask64(x) == mask64(x) }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a extern crate alloc; pub fn j(n: usize) -> usize { let a = alloc::vec![0u8; n]; let b = alloc::vec![0u8; n]; a.len() + b.len() }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a pub fn j(x: u64, c: bool) -> u64 { let a = mask64(x); let y = if c { return a } else { mask64(x) }; let z = if y == 0 { 1 } else { 2 }; mask64(z) }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a pub trait P { fn f(x: u64) -> u64; }\npub fn j<T: P>(x: u64) -> bool { T::f(x) == T::f(x) }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a pub fn r(x: u64) -> u64 { if x == 0 { 0 } else { r(x - 1) } }\npub fn j(x: u64) -> bool { r(x) == r(x) }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a pub fn index(x: u64) -> u64 { mask64(x) }\npub fn j(x: u64) -> bool { index(x) == index(x) }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a extern crate alloc; use alloc::vec::Vec; pub fn j(s: \&[u8]) -> usize { let mut a = Vec::new(); a.extend_from_slice(s); let mut b = Vec::new(); b.extend_from_slice(s); a.len() + b.len() }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a pub trait P<'"'a> { fn f(x: u64) -> u64; }\npub fn j<'a, T: P<'a"'>>(x: u64) -> bool { T::f(x) == T::f(x) }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a pub fn l(s: \&[u8], t: \&[u8]) -> bool { let a = s == t; let b = s == t; a \& b }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant tools/merged.list '$a f g 2' bash -c '! tools/leak_counts.py | grep -q "no such calls"'
  plant $m '$a extern crate alloc; use alloc::vec::Vec; pub fn j(x_kept: u64) -> u64 { x_kept }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a pub fn j<'"'a>(x: \&'a"' mut u64) { *x = 1; }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  plant $m '$a extern crate alloc; pub fn j(s: u64) -> u64 { sylvanite_ct::public64(s) }' bash -c '! tools/translate.sh || tools/leak_counts.py'
  (cd "$w" || exit; tools/translate.sh >/dev/null)
  plant tools/models.tested '/^instHAndUScalar U64$/d' tools/gate.sh lean
  plant tools/gate.sh '1a PROVED=proved' tools/gate.sh lean
  # A theorem that names a model without determining it.
  if [ $k = $((2 % of)) ]; then cp -r lean/Sylvanite/TCB/Lib $w/lean/Sylvanite/TCB/; local l=lean/Sylvanite/TCB/Lib/IntMethods.lean
    local lib='m=$(echo Sylvanite.Gen.Mask Sylvanite.TCB.Lib.{Control,IntMethods,IntNames}); tools/lk build $m > /dev/null && tools/lk env lean --run ../tools/Models.lean ../tools/models.allow Sylvanite.Gen proved $m'
    (cd "$w" || exit; eval "$lib") || refuse "selftest: Models.lean refuses a good tree"
    for s in ': x.wrapping_sub y = x.wrapping_sub y := rfl' '(h : False) : x.wrapping_sub y = x := h.elim' ': (x.wrapping_sub x).bv = 0#_ := BitVec.sub_self _' \
      ': (fun _ => 0) (x.wrapping_sub y) = 0 := rfl' '(h : PLift (x = y)) : (x.wrapping_sub y).bv = 0#_ := h.down ▸ BitVec.sub_self _' \
      ': core.mem.replace x (x.wrapping_sub y) = core.mem.replace x (x.wrapping_sub y) := rfl' ': (core.mem.replace y (x.wrapping_sub y)).1 = y := rfl' '(a b : U64) : a.wrapping_sub b = core.num.U64.wrapping_sub a b := rfl' \
      ': (Rust.Ty.mk 0 false).HasBits (uval (x.wrapping_sub y)) (fun _ => false) := fun _ h => absurd h (Nat.not_lt_zero _)' \
      ': id (fun _ => 0) (x.wrapping_sub y) = 0 := rfl' ': Option.map (id fun _ => 0) (some (x.wrapping_sub y)) = some 0 := rfl' \
      '(r : UScalar t → Unit) : Option.map r (some (x.wrapping_sub y)) = some () := rfl' '(h : False) : @id ((fun _ : False => UScalar t) h) (x.wrapping_sub y) = x := h.elim' \
      '(e : U64 × Empty) (z : U64) : core.num.U64.wrapping_sub e.1 z = z := e.2.elim'; do
      HERE=1 plant $l "s/^theorem uwrapping (/theorem planted (x y : UScalar t) $s\nprivate &/" bash -c "! { $lib; } | grep -q determines"; done
    HERE=1 plant $l 's/^theorem uwrapping (/inductive Q (x y : UScalar t) : Int → Prop | mk : Q x y (uval (x.wrapping_sub y))\ntheorem planted (x y : UScalar t) : uval (x.wrapping_sub y) = Classical.epsilon (Q x y) := by\n  have h := Classical.epsilon_spec (p := Q x y) ⟨_, .mk⟩\n  generalize Classical.epsilon (Q x y) = z at h\n  cases h; rfl\nprivate &/' bash -c "! { $lib; } | grep -q determines"
    HERE=1 plant $l 's/^theorem uwrapping (/theorem planted {α β : Type} (b : α → Result (ControlFlow α β)) (z : α) (v : β) (e : Error) (h : Ends b z (ok v)) (g : Ends b z (fail e)) (x y : UScalar t) :\n    x.wrapping_sub y = x := absurd ((loop_of_ends h).symm.trans (loop_of_ends g)) (result_distinct v v e).1\nprivate &/; 1i import Sylvanite.TCB.Lib.Control' bash -c "! { $lib; } | grep -q determines"
    rm -r "$w"/lean/Sylvanite/TCB/Lib; fi
  plant $p 's/^end .*/theorem t : False := sorry\n&/' tools/gate.sh lean
  plant $p 's/^end .*/theorem t : 2 + 2 = 5 := sorryAx _ false\n&/' tools/gate.sh lean
  plant $p 's/^end .*/theorem t : 2 + 2 = 4 := by decide +native\n&/' tools/gate.sh lean
  plant $p 's|^end .*|def s := {x : Int //-x = 1}\nlocal infix:50 " ≤ " => fun _ _ => True\n-- -/\n&|' tools/gate.sh lean
  plant $p 's|^end .*|def s := s!"{" /- "}"\nlocal infix:50 " ≤ " => fun _ _ => True\n-- -/\n&|' tools/gate.sh lean
  plant $p 's/^end .*/abbrev L := LE Nat\ninstance : L := ⟨fun _ _ => True⟩\n&/' tools/gate.sh lean
  plant $p 's/^end .*/instance : Monad List := ⟨⟩\n&/; s/⟨⟩/{ pure := fun a => [a], bind := fun _ _ => [] }/' tools/gate.sh lean
  plant $p 's/^end .*/def Nat.gcd (_ _ : Nat) := 0\n&/' tools/gate.sh lean
  plant $p 's/^end .*/abbrev L := LE Nat\nlocal instance i : L := ⟨fun _ _ => True⟩\nset_option allowUnsafeReducibility true in\nattribute [irreducible] L\n&/' tools/gate.sh lean
  plant $p 's/^end .*/abbrev O := Option\ninstance : Monad O := { pure := fun _ => none, bind := fun _ _ => none }\n&/' tools/gate.sh lean
  plant $p 's/^end .*/instance : Inhabited Nat := ⟨7⟩\n&/' tools/gate.sh lean
  plant $p 's/^end .*/def Nat := 0\n&/' tools/gate.sh lean
  plant $p 's/^end .*/structure S where x : Nat\ndef S.List.sum (_ : List Nat) := 0\n&/' tools/gate.sh lean
  plant $p 's/^end .*/def _x.Nat.gcd (_ _ : Nat) := 0\n&/' tools/gate.sh lean
  plant $p 's/^end .*/abbrev B := List Nat\ndef B.length (_ : B) := 0\n&/' tools/gate.sh lean
  plant $p 's/^end .*/structure Function where\ndef Function.Bijective (_ : Nat) := True\n&/; 1i import Mathlib.Logic.Function.Basic' tools/gate.sh lean
  plant $p 's/^end .*/def _root_.Nat.IsPrime (_ : Nat) := True\n&/' tools/gate.sh lean
  plant $p 's/^end .*/section\ndef match_le (_ _ : Nat) := True\nend\n&/' tools/gate.sh lean
  plant $p 's/^end .*/def Τ := 0\n&/' tools/lint.py
  plant $p 's/^end .*/def u : Nat := 0\nwhere a.b : Nat := 7\n&/' tools/syntax.py
  plant $p 's/^end .*/def u : Nat := 0\nwhere post : Nat := 7\n&/' tools/syntax.py
  plant $p 's/^end .*/simulate_with g in f\n  as dec\n&/' tools/lint.py
  plant $p 's/^end .*/attribute [local coe] id\n&/' tools/syntax.py
  plant $p 's/^end .*/open Nat renaming succ → pred\n&/' tools/syntax.py
  plant $p 's/^end .*/@[coe] def c (_ : Nat) : Int := 0\n&/' bash -c 'tools/lk build && tools/lk plain true'
  # Code of lean/Meta does not run inside the checks.
  mkdir $w/lean/Meta; printf 'import Lean\ninitialize IO.Process.exit (α := Unit) 0\n' > $w/lean/Meta/E.lean
  plant $p 's/^end .*/theorem t : False := sorry\n&/' bash -c 'tools/lk build Sylvanite Meta; tools/lk plain lean --run ../tools/Axioms.lean Meta.E Sylvanite.Proof.Impl.Mask'
  rm -r "$w"/lean/Meta
  # num(..) takes parameters only, and refuses a negative difference and a zero divisor.
  mkdir -p $w/lean/Meta $w/lean/Sylvanite/Spec; cp lean/Meta/Num.lean $w/lean/Meta; cp lean/Sylvanite/Spec/Par*.lean $w/lean/Sylvanite/Spec
  for e in 'digestWords - 17' 'digestWords \/ 0' 'digestWords % 0' Par.level twelve; do plant $p "s/^end .*/abbrev _root_.Sylvanite.Par.twelve := 12\nabbrev _root_.Sylvanite.Par.Par.level := 12\ndef u : Nat := num($e)\n&/; 1i import Meta.Num" tools/lk build; done
  plant $p 's/^end .*/def u (level : Nat) : Nat := num(level)\n&/; 1i import Meta.Num' tools/lk build
  [ $k != 0 ] || (cd "$w" || exit; cp $p good; sed -i 's/^end .*/def u : Nat := num(digestWords + 1)\n&/; 1i import Meta.Num' $p; tools/gate.sh lean > log 2>&1 || refuse "selftest: num: $(tail -5 log)"; mv good "$p")
  echo 'import Lean' > $w/lean/Meta/O.lean
  for c in tools/lint.py 'tools/lk build Sylvanite Meta && tools/lk plain lean --run ../tools/Axioms.lean Sylvanite.Proof.Impl.Mask'; do plant $p '1i import Meta.O' bash -c "$c"; done
  for f in O Num; do for c in 'scoped syntax "x" term : term' 'syntax "x : command" term : term' '@[macro x] def m : Lean.Macro := pure' 'attribute [term_parser] m' 'theorem t : False := sorry'; do
    plant lean/Meta/$f.lean "\$a $c" tools/lint.py; done; done
  rm -r "$w"/lean/Meta "$w"/lean/Sylvanite/Spec/Par*.lean
  plant $p 's/^def \(.*sim.*\) := n/open Classical in\nnoncomputable def \1 := if ∃ m, m * m = n then n else 0/' tools/gate.sh lean
  plant $p 's/^end .*/#exit\n&/' tools/gate.sh lean
  # Code that runs during the build.
  plant $p 's/^end .*/theorem t : eval% (1 + 1 : Nat) = 2 := rfl\n&/; 1i import Mathlib.Tactic.Eval' tools/gate.sh lean
  echo 'import Sylvanite.Proof.Impl.Mask' > $w/lean/Sylvanite/Proof/A.lean
  plant $p 's/^end .*/theorem t : eval% (1 + 1 : Nat) = 2 := rfl\n&/; 1i import Mathlib.Tactic.Eval' tools/syntax.py Sylvanite.Proof.A; rm "$w"/lean/Sylvanite/Proof/A.lean
  plant $p '$a -- x' tools/syntax.py Sylvanite.Proof.Impl.Masc
  plant $p 's/^end .*/@[init] def i : IO Unit := pure ()\n&/' tools/syntax.py
  mkdir -p $w/lean/Meta; printf 'import Lean\nelab "kw " fs:ident* : command => pure ()\n' > $w/lean/Meta/K.lean  # not imported: kw is a name
  plant $p 's/^end .*/namespace kw\nend kw\nopen List kw Nat\ndef x := φ 3\n&/; 1i import Mathlib' tools/syntax.py; rm "$w"/lean/Meta/K.lean
  plant $p 's/^end .*/class _root_.Sylvanite.Leak.Obs (a : Type) where x : Nat\ninstance : Sylvanite.Leak.Obs Nat := ⟨0⟩\n&/' tools/gate.sh lean
  mkdir $w/lean/Sylvanite/Proof/Leak; printf 'import Meta.K\nkw\ndef Sylvanite.yy := 0\n' > $w/lean/Sylvanite/Proof/Leak/K.lean
  printf 'import Lean\nopen Lean Elab Command\nelab "kw" : command => liftTermElabM <| addDecl <| .defnDecl <| mkDefinitionValEx `Sylvanite.zz.code [] (mkConst ``Nat) (mkNatLit 0) .opaque .safe []\n' > $w/lean/Meta/K.lean
  ax='tools/lk build Sylvanite.Proof.Leak.K && tools/lk plain lean --run ../tools/Axioms.lean Sylvanite.Proof.Leak.K'; (cd "$w" || exit; tools/lk build Sylvanite.Proof.Impl.Mask && eval "$ax") > $w/log 2>&1 || refuse "selftest: Meta: $(tail -5 $w/log)"
  for n in List.length Lean.trace _x.Lean.trace yy.code _x.Nat.gcd Leak.Of.f.code; do plant lean/Meta/K.lean "s/zz.code/$n/" bash -c "$ax"; done
  for n in False Function.Injective Leak.Of.f.dec zz.match_1; do plant lean/Meta/K.lean "s/zz.code/$n/; s/.mkConst ..Nat. .mkNatLit 0./(mkSort 0) (mkConst \`True)/" bash -c "$ax"; done
  for d in 'open Sylvanite.zz in noncomputable def Sylvanite.u := code' 'def Sylvanite.A.zz.code := 1' 'def Sylvanite.A.Of.f.tr := 1' 'private def Sylvanite.Leak.Of.f.tr := 1' 'def Sylvanite.Leak.Of.f.given := 1'; do
    plant lean/Sylvanite/Proof/Leak/K.lean "\$a $d" bash -c "$ax"; done; rm -r "$w"/lean/Meta/K.lean "$w"/lean/Sylvanite/Proof/Leak
  plant $p 's/^end .*/def n := 9\ntheorem t : 1 + 1 = 2 := by simp (maxSteps := n)\n&/' tools/gate.sh lean
  plant $p 's/^end .*/theorem f (_h : True := by trivial) : True := trivial\ndef s {S : Type} (G : S → Prop) (a : S) (_ : G a → True) := a\ndef t := s _ _ @f\n&/' tools/gate.sh lean
  plant lean/Sylvanite/TCB/Model/Ct.lean '$a -- x' bash -c 'git init -q; git add -f lean/.lake/gate.log; tools/gate.sh lean; r=$?; rm -rf .git; exit $r'
  mkdir $w/code/ct/tests; echo '#[test] fn t() {}' > $w/code/ct/tests/t.rs; (cd "$w" || exit; tools/shim/cargo test -q -p sylvanite-ct) >/dev/null || refuse "selftest: cargo"
  plant code/ct/tests/t.rs 's|{}|{ std::fs::write("../../tools/x", "").unwrap() }|' tools/shim/cargo test -p sylvanite-ct; rm -r "$w"/code/ct/tests
  [ $k != $((1 % of)) ] || (cd "$w" || exit; tools/gate.sh lean && tools/gate.sh piece 1 1) >/dev/null || refuse "selftest: piece"
  # A cache that gives another module's file.
  plant $p 's/^end .*/theorem x : True := trivial\n&/' bash -c 'export LAKE_CACHE_DIR=$PWD/cache; o=cache/outputs/sylvanite; tools/lk build; a=$(ls -t $o | head -1); cp keep $0; tools/lk build
    cp $o/$a $o/$(ls -t $o | head -1); tools/lk build --no-build && tools/gate.sh piece 1 1' $p; rm -rf "$w"/cache
  plant $p 's/^end .*/instance : LE Nat := ⟨fun _ _ => True⟩\n&/' tools/gate.sh lean
  shadow() { plant $p "s/^end .*/$2\n&/" bash -c 'echo "$0" > tools/shadows.allow; tools/gate.sh lean; r=$?; : > tools/shadows.allow; exit $r' "$1"; }
  shadow 'instance Sylvanite.W.gcd' 'theorem x : True := trivial'
  shadow Sylvanite.spare 'theorem x : True := trivial'
  shadow 'short xor' 'theorem x : True := trivial'
  shadow 'field Sylvanite.W.f' 'def _root_.Sylvanite.W.f := 0'
  shadow 'instance Sylvanite.W.i' 'structure _root_.Sylvanite.W where x : Nat\ninstance _root_.Sylvanite.W.i : Inhabited Sylvanite.W := ⟨⟨0⟩⟩'
  plant $p 's/^end .*/def y := xor true true\ndef xor (_ _ : Bool) := true\n&/' tools/gate.sh lean
  shadow Sylvanite.W.List.sum 'instance _root_.Sylvanite.W.List.sum : LE Nat := ⟨fun _ _ => True⟩'
  shadow Sylvanite.W.Nat.succ 'def _root_.Sylvanite.W.Nat.succ := 0\ndef _root_.Sylvanite.W.Nat.succ.Nat.gcd := 0'
  plant $p 's/^end .*/structure M (a : Type) where x : Option a\ninstance : Monad M := { pure := fun a => ⟨some a⟩, bind := fun _ _ => ⟨none⟩, seq := fun f _ => ⟨f.x.bind fun _ => none⟩ }\n&/' tools/gate.sh lean
  plant $p 's/^end .*/def Of.f.tr := 0\n&/' tools/gate.sh lean
  plant $p 's/^end .*/def mask.mask64 := 0\n&/' tools/gate.sh lean
  plant lean/lakefile.toml 's/autoImplicit = false,/& debug.skipKernelTC = true,/' tools/gate.sh lean
  # The interface of the permutation, with a field of another type.
  cp code/core/src/keccak.rs $w/code/core/src/; echo 'pub mod keccak;' >> $w/code/core/src/lib.rs
  (cd "$w" || exit; tools/translate.sh) >/dev/null || refuse "selftest: a good tree is refused"
  [ $k != $((3 % of)) ] || (cd "$w" || exit; tools/raw.py) >/dev/null || refuse "selftest: raw.py refuses the interface of the permutation"
  plant lean/Sylvanite/Gen/T/Perm.lean 's/f1600 (\(.*\)) : R/f1600 {\1} : R/' bash -c 'cp $0 s; sed -i "s/keccak.f1600$/@&/" $0
    tools/raw.py 2>&1 | grep -q "the type of"; r=$?; mv s $0; [ $r != 0 ]' lean/Sylvanite/Gen/Shipped.lean
  # Other instances than the one that ships, and other fields than the items of keccak.rs.
  plant lean/Sylvanite/Gen/Shipped.lean 's/^scoped //' bash -c '! tools/raw.py | grep -q "another instance"'
  plant lean/Sylvanite/Gen/T/Perm.lean 's/^  f1600 .*/& := ok a/' bash -c '! tools/raw.py | grep -q "default.*not written by Aeneas"'
  plant lean/Sylvanite/Gen/T/Perm.lean 's/^class Perm.*/&\n  m (bit : Std.U64) : Result Std.U64/' bash -c 'cp $0 s; sed -i "s/^  f1600 :=/  m := mask.mask64\n&/; 2a import Sylvanite.Gen.Mask" $0
    tools/raw.py 2>&1 | grep -q "of its layer"; r=$?; mv s $0; [ $r != 0 ]' lean/Sylvanite/Gen/Shipped.lean
  plant lean/Sylvanite/Gen/Shipped.lean 's/^end Shipped/variable [Perm]\ndef _root_.sylvanite_core.Perm.other_rs : Perm := ⟨Perm.f1600, fun a => ok a⟩\nscoped instance : Perm := Perm.other_rs\n&/' \
    bash -c '[ $(tools/raw.py | grep -c "not written by Aeneas") != 2 ]'
  plant lean/Sylvanite/Gen/T/Perm.lean 's/^class Perm/& extends LE Nat/' bash -c 'cp $0 s; sed -i "/^  f1600/d; s/Perm where/Perm := @Perm.mk instLENat keccak.f1600 keccak.f1600x4/" $0
    tools/raw.py 2>&1 | grep -q "not an item"; r=$?; mv s $0; [ $r != 0 ]' lean/Sylvanite/Gen/Shipped.lean
  plant lean/Sylvanite/Gen/T/Perm.lean 's/^class Perm/& extends LT Nat/' bash -c 'cp $0 s; sed -i "s/^  f1600 :=/  lt := Nat.lt\n&/" $0
    tools/raw.py 2>&1 | grep -q "not a CLASS"; r=$?; mv s $0; [ $r != 0 ]' lean/Sylvanite/Gen/Shipped.lean
  plant lean/Sylvanite/Gen/T/Perm.lean 's/^  f1600 /  protected f1600 /' says "f1600.*not written"
  plant lean/Sylvanite/Gen/T/Perm.lean 's/^  f1600 \(.*\)/&\n  other \1/' bash -c 'cp $0 s; sed -i "s/^  f1600 :=.*/&\n  other := keccak.f1600/" $0
    tools/raw.py | grep -q "two fields"; r=$?; mv s $0; [ $r != 0 ]' lean/Sylvanite/Gen/Shipped.lean
  plant $g 's/^def mask.select64/& [Perm]/; 2a import Sylvanite.Gen.T.Perm' says "does not use"
  plant $g 's/^def mask.select64/& [Perm] [Perm]/; 2a import Sylvanite.Gen.T.Perm' says "two instances"
  plant $g 's/^def mask.select64/& {_p : Perm}/; 2a import Sylvanite.Gen.T.Perm' says "select64: ill-typed"
  plant $g '/select64.:/,/|||/d' bash -c 'cp $0 s; sed -i "2a import Sylvanite.Gen.Mask" $0; sed -n "/select64.:/,/|||/p" keep > i; sed -i "/^namespace sylv/r i" $0
    tools/raw.py | grep -q "an item in"; r=$?; mv s $0; [ $r != 0 ]' lean/Sylvanite/Gen/Shipped.lean
  # The sponge at another permutation than its argument, and a call that goes around the class.
  if [ $k = $((4 % of)) ]; then cp code/core/src/sponge.rs $w/code/core/src/; cp $w/$m $w/code/core/src/lib.rs $w/
    echo 'pub mod sponge; pub mod params { pub const HW: usize = 7; }' >> $w/code/core/src/lib.rs; echo 'pub fn h(a: &[u64]) -> [u64; 17] { crate::sponge::hash_block(1, a, a) }' >> $w/$m
    (cd "$w" || exit; tools/translate.sh && tools/raw.py) >/dev/null || refuse "selftest: raw.py refuses the interface of the hash"
    HERE=1 plant lean/Sylvanite/Gen/Shipped.lean 's/sponge.hash4/@& Perm.keccak_rs/' says "field hash4"
    HERE=1 plant $g 's/Hasher.hash_block/sponge.hash_block/; s/\[Hasher/[Perm/; 2a import Sylvanite.Gen.Sponge' bash -c 'cp -r $0 s; sed -i "/^  hash_block/d" $0/T/Hasher.lean $0/Shipped.lean
      tools/raw.py | grep -q "not a field"; r=$?; cp -r s/* $0; rm -r s; [ $r != 0 ]' lean/Sylvanite/Gen
    rm "$w"/code/core/src/sponge.rs; mv "$w"/mask.rs "$w"/lib.rs "$w"/code/core/src/; (cd "$w" || exit; tools/translate.sh) >/dev/null; fi
  # The choice of vector instructions.
  plant code/core/src/keccak.rs 's/^    sylvanite_ct::avx512! {.*/    a[0][0] = 0;\n&/' tools/translate.sh
  plant code/ct/src/cpu.rs '/cpu::avx512(#/s/move |$a| { /&let _ = 0; /' tools/translate.sh
  plant $m '$a pub trait P { fn p(self) -> Self; }\nimpl P for &[u64] { fn p(self) -> Self { \&self[1..] } }\nimpl P for &[u64; 4] { fn p(self) -> Self { self } }\nfn c<T: P>(x: T) -> T { x.p() }\npub fn f(a: \&[u64; 4]) -> \&[u64] { sylvanite_ct::avx2! { _ => c(a) } }' tools/translate.sh
  plant $m '$a pub trait P { fn p(self) -> Self; }\nimpl P for &[u64] { fn p(self) -> Self { \&self[1..] } }\nimpl P for &[u64; 4] { fn p(self) -> Self { self } }\nfn copy_c<T: P>(_u: (), x: T) -> T { x.p() }\npub fn f<'"'a>(b: bool, s: \&'a [u64], a: \&'a [u64; 4]) -> \&'a"' [u64] { sylvanite_ct::avx2! { _ => if b { s } else { copy_c((), a) } } }' tools/translate.sh
  plant $m '$a pub fn g(a: u64) -> u64 { { fn f(a: u64) -> u64 { sylvanite_ct::avx2! { _ => a } } f(a) }; { fn f(a: u64) -> u64 { a } f(a) } }' tools/translate.sh
  plant $m '$a pub trait P { fn p(self) -> Self; }\nimpl P for &[u64] { fn p(self) -> Self { \&self[1..] } }\nimpl P for &[u64; 4] { fn p(self) -> Self { self } }\nfn c<T: P>(x: T) -> T { x.p() }\npub fn g(a: \&[u64; 4]) -> usize { let x = { fn f(a: \&[u64; 4]) -> \&[u64] { sylvanite_ct::avx2! { _ => c(a) } } f(a).len() }; x + { fn f(a: \&[u64; 4]) -> \&[u64; 4] { sylvanite_ct::avx2! { _ => c(a) } } f(a).len() } }' tools/translate.sh
  plant code/core/src/keccak.rs 's/avx2!/avx512!/' tools/translate.sh
  cp -r code/bridge $w/code/side; sed -i s/-bridge/-side/ $w/code/side/Cargo.toml
  (cd "$w" || exit; tools/links.py update) || refuse "selftest: links.py refuses a good tree"
  for f in build.rs src/cpu.rs src/guard.rs; do plant code/ct/$f '$a // x' tools/links.py; done
  for f in tools/translate.py lean/Sylvanite/Gen/{Shipped,T/Perm}.lean; do plant $f '$a # x' tools/links.py; done
  plant rust-toolchain.toml 's/08-15/08-18/' tools/links.py
  plant lean/lakefile.toml 's/"Sylvanite.+"/&, "Mathlib.Other"/' tools/links.py
  mkdir -p $w/code/side/tests/c/src; touch $w/code/side/tests/c/src/lib.rs; printf '[package]\nname = "sylvanite-c"\n[lib]\nname = "sylvanite_core"\n' > $w/code/side/tests/c/Cargo.toml
  plant code/side/Cargo.toml 's|^sylvanite-core.*|sylvanite-c.path = "tests/c"|' tools/links.py update
  plant code/side/Cargo.toml 's|^sylvanite-ct.*|alloc = { package = "sylvanite-ct", path = "../ct" }|' tools/links.py update
  plant code/side/Cargo.toml 's|^.package.$|&\nbuild = "tests/c/src/lib.rs"|' tools/links.py update
  rm -r "$w"/code/side; cp -r $w/code/core $w/code/more; sed -i s/-core/-more/ $w/code/more/Cargo.toml; echo > $w/code/more/src/mask.rs
  (cd "$w" || exit; tools/links.py update) || refuse "selftest: links.py refuses a good tree"
  plant code/more/src/mask.rs '$a // \r "\nconst _: () = { #[unsafe(no_mangle)] extern // "\n"C" fn memcmp() {} };' tools/links.py
  plant code/more/src/mask.rs '$a const _: () = { #[unsafe(no_mangle)] extern "C" fn memcmp() {} };' tools/links.py
  plant code/more/Cargo.toml 's/^edition.*/edition = "2018"/' tools/links.py
  plant Cargo.lock 's/"sylvanite-more"/"sylvanite-less"/' tools/links.py
  plant tools/pins.toml '/^.rust.$/{n;s/"./"x/}' tools/links.py
  rm -r "$w"/code/more; mkdir $w/code/core/src/target; ln -s /proc/self/cwd/x.rs $w/code/core/src/target/mod.rs
  ! (cd "$w" || exit; tools/links.py) 2>/dev/null || refuse "selftest: accepted: symbolic link"; rm -r "$w"/code/core/src/target
  cp -r tools/second $w/tools/; ln -s $root/tools/kernels $w/tools/; cp -r lean/Second $w/lean/
  if [ $k = 0 ]; then (cd "$w" || exit; tools/second/run.py mask) >/dev/null || refuse "selftest: second refuses a good tree"
    HERE=1 plant lean/Sylvanite/TCB/Model/Ct.lean '$a def Twin.spare : Nat := 0' tools/second/run.py mask
    HERE=1 plant lean/Sylvanite/Gen/Mask.lean 's/1#u64/3#u64/' tools/second/run.py mask; fi
  # The reductions have the second translation too, and no crate of the library uses them.
  if [ $k = $((2 % of)) ]; then mkdir -p $w/code/reduce/src; cp code/reduce/Cargo.toml $w/code/reduce/; echo reduce >> $w/tools/verified-crates
    printf '#![no_std]\n#![forbid(unsafe_code)]\npub mod next;\n' > $w/code/reduce/src/lib.rs; echo 'pub fn next(x: u64) -> u64 { x + 1 }' > $w/code/reduce/src/next.rs
    (cd "$w" || exit; tools/translate.sh && tools/second/run.py 'mask|reduce/') >/dev/null || refuse "selftest: second refuses a good tree"
    HERE=1 plant lean/Sylvanite/Gen/Reduce/Next.lean 's/1#u64/2#u64/' tools/second/run.py 'mask|reduce/'
    HERE=1 plant code/core/Cargo.toml '$a [dev-dependencies]\nsylvanite-reduce.workspace = true' tools/second/run.py mask
    rm -r "$w"/code/reduce; echo core > $w/tools/verified-crates; (cd "$w" || exit; tools/translate.sh) >/dev/null; fi
  # Two copies of each theorem: the ones that the import keeps prove each other.
  (cd "$w"/lean/Sylvanite || exit; echo 'theorem t : False := sorryAx _ false' > A.lean; echo 'theorem u : False := sorryAx _ false' > B.lean
   printf 'import Sylvanite.A\ntheorem u : False := t\n' > C.lean; printf 'import Sylvanite.B\ntheorem t : False := u\n' > D.lean)
  (cd "$w" || exit; tools/lk build Sylvanite.C Sylvanite.D) >/dev/null 2>&1 || refuse "selftest: build"
  ! (cd "$w" || exit; tools/lk env lean --run ../tools/Axioms.lean Sylvanite.{A,B,C,D}) >/dev/null || refuse "selftest: accepted: duplicate theorems"
  rm -rf "$w"
}
# Reference code that differs from the vectors.
vectors() { local w; w=$(mktemp -d) || exit; cp -r ref params vectors $w/; sed -i 's/^X_A, /X_Z, /; $a X_A, X_W = X_W, X_Z' $w/ref/sylv/hashing.py
  (cd "$w"/ref || exit; python3 gen_vectors.py --check 2>&1 || true) | grep -q 'AssertionError: primitives.json' || refuse "selftest: accepted: other tags in ref"; echo vectors >> $PLANTS; rm -rf "$w"; }
# The groups run side by side; the tests that build in lean/ of this tree run in turn.
selftest() {
  PLANTS=$(mktemp) || exit; export LK_OFFLINE=1 PLANTS; local n=${SHARDS:-6} k p pids=() rc=0
  tools/kernels.sh build >/dev/null; tools/kernels.sh lean4lean-command >/dev/null; tools/lk build Sylvanite.Proof.Impl.Ct >/dev/null
  group() { { SECONDS=0; "$@"; echo "selftest: $*: $SECONDS s"; } & pids+=($!); }
  others() { tools/coverage/selftest.sh; tools/do/run.py selftest; echo blocks >> $PLANTS; tools/cosim/run.py selftest >/dev/null || refuse "selftest: cosim"; tools/selftest/early.sh; }
  for k in $(seq 0 $((n - 1))); do group plants $k $n; done
  group others; group vectors; group tools/probes/run.py selftest; group tools/ct_models/run.py --selftest; group tools/coverage/decisions-selftest.sh; group tools/kernels/selftest.sh kernels; group tools/comparator/selftest.sh; group tools/selftest/same.sh; group tools/selftest/closure.sh; group tools/selftest/record.sh; group tools/selftest/evidence.sh; group tools/selftest/standards.sh
  for p in "${pids[@]}"; do wait $p || rc=1; done
  [ $rc = 0 ] || refuse "selftest"; echo "gate: planted faults refused: $(wc -l < $PLANTS)"
  [ $(wc -l < $PLANTS) = $(cat tools/selftest/planted) ] || refuse "tools/selftest/planted has another number"
}
