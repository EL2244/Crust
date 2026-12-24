#!/bin/bash
# controls.sh CODE rust | DIR lean (DIR as cosim.sh left it): each injected fault has to be refused.
here=$(cd "$(dirname "$0")/.." && pwd); tmp=$(mktemp -d); trap 'rm -rf $tmp' EXIT; bad=0
refused() { if "${@:2}" > $tmp/log 2>&1; then echo "PASSED: $1"; bad=1; else why=$(grep -m1 -o 'differs\?: .\{0,40\}\|outside the subset\|^[a-z0-9_]*\.rs' $tmp/log) || bad=1; echo "refused: $1 ($why)"; fi; }
if [ $2 = rust ]; then while IFS='|' read -r file from to again; do
  rm -rf $tmp/c; mkdir $tmp/c; cp -r $1/{rust,asm,Cargo.toml} $tmp/c; grep -qF "$from" $tmp/c/rust/src/$file || bad=1
  python3 -c 'import sys; f, a, b = sys.argv[1:]; s = open(f).read(); open(f, "w", newline="").write(s.replace(a, b.replace("¶", "\n").replace("␍", "\r"), 1))' $tmp/c/rust/src/$file "$from" "$to"
  rm -rf $tmp/p; mkdir $tmp/p; cp -r $here/{Fastp,tools-aeneas} $tmp/p; ln -s $here/NistP $tmp/p; [ -z "$again" ] || bash $tmp/p/tools-aeneas/translate.sh $tmp/c > /dev/null || bad=1
  refused "$to" bash $tmp/p/tools-aeneas/translate.sh $tmp/c --check
done <<'E'
modulus.rs|sub(x, m).1 & (or|sub(x, m).1 & (1 + or
modulus.rs|let keep = opaque(|let keep = cfg!(target_os = "macos") as u64 ^ opaque(
modulus.rs|pub type Words|const K: usize = [0u8; !0usize >> 31 >> 31].len(); pub type Words|translated again
curve.rs|fn check(ok: bool)|#[cfg(target_arch = "aarch64")] fn door() {} fn check(ok: bool)
curve.rs|fn check(ok: bool)|use core::cfg as numbers; fn check(ok: bool)
curve.rs|fn check(ok: bool)|use core::{ffi}; fn check(ok: bool)
curve.rs|fn check(ok: bool)|fn q() -> char { '"' } #[r#cfg(unix)] fn u() -> char { '"' } fn check(ok: bool)
curve.rs|fn check(ok: bool) -> Result<(), Error> {|fn check(ok: bool) -> Result<(), Error> { #[allow(unused, reason = r"\")] #[cfg(target_os = "android")] let ok = true; // "
curve.rs|fn check(ok: bool) -> Result<(), Error> {|fn check(ok: bool) -> Result<(), Error> { #[allow(unused, reason = "¶// ")] #[allow(unused, reason = r"\")] #[cfg(target_os = "android")] let ok = true; // "
curve.rs|fn check(ok: bool) -> Result<(), Error> {|fn check(ok: bool) -> Result<(), Error> {¶// note␍"¶#[allow(unused, reason = "¶// ")] #[cfg(target_os = "android")] let ok = true;
curve.rs|fn check(ok: bool)|const Q: [char; 2] = ['\x41', '"']; const R: usize = size_of::<usize>(); const S: char = '"'; fn check(ok: bool)
public.rs|fn divides_six|struct G<'a>(&'a mut bool); impl Drop for G<'_> { fn drop(&mut self) { *self.0 = true } } fn divides_six
public.rs|fn divides_six|mod compares; fn divides_six
modulus.rs|pub type Words|fn rest(x: i64) -> i64 { x % 3 } pub type Words
x86_64.rs|*c as u8, x, y|*c as u8, y, x
E
else export OBJECTS=${OBJECTS:-$(cd $1 && pwd)/objects}; refused "elab.sh" bash $here/tools-aeneas/elab.sh 's/machine.SLOT \* machine.SLOTS/machine.SLOT + machine.SLOTS/'; while IFS='|' read -r from to; do
  rm -rf $tmp/p $tmp/d; mkdir -p $tmp/p $tmp/d; cp -r $here/{Fastp,tools-aeneas,lean-toolchain} $tmp/p; cp -r $1/{Fastp,lines.offered} $tmp/d; grep -v '^1[045] \|^9 \|^2[045689] \|^3[01] ' $1/lines > $tmp/d/lines
  grep -qF "$from" $tmp/p/Fastp/FunsExternal.lean || bad=1
  python3 -c 'import sys; f, a, b = sys.argv[1:]; s = open(f).read(); open(f, "w").write(s.replace(a, b, 1))' $tmp/p/Fastp/FunsExternal.lean "$from" "$to"
  [ "$from" != "$to" ] || { bash $tmp/p/tools-aeneas/cosim.sh - $tmp/d lean > $tmp/log 2>&1 && echo "accepted: unchanged" || { echo "REFUSED: unchanged"; bad=1; }; continue; }
  refused "$to" bash $tmp/p/tools-aeneas/cosim.sh - $tmp/d lean
done <<'E'
def arch.opaque|def arch.opaque
if x.val < y.val + c.val|if x.val ≤ y.val + c.val
(x.val + y.val + c.val) / 2 ^ 64|(x.val + y.val) / 2 ^ 64
Result Usize := x % y|Result Usize := x / y
ok (l, unflatten s)|ok (l, fun _ => s)
def arch.opaque (x : U64) : Result U64 := ok x|def arch.opaque (x : U64) : Result U64 := ok (x &&& 9223372036854775807#u64)
(x.val + y.val - 1) / y.val|(x.val + y.val) / y.val
(lowestBit 32 x.val)|(lowestBit 31 x.val)
(lowestBit 64 x.val)|(lowestBit 63 x.val)
(x.val ^ n.val)|(x.val ^ n.val % 2 ^ 64)
x.val.natAbs|x.val.toNat
if x.val = 0 then fail .panic else UScalar.tryMk _ x.val.log2|UScalar.tryMk _ x.val.log2
.Err _ => ok true|.Err _ => ok false
ok (.Continue x)|ok (.Break none)
Result (Option T) := ok none|Result (Option T) := fail .panic
E
fi
exit $bad
