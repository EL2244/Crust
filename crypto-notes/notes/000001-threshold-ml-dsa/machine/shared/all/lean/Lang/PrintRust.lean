import Lang.RToStmt
/-! Prints a checked program as Rust (no_std, no unsafe code, no dependency). Bodies and helpers are printed from their trees. -/
namespace Threshold.Lang.Rust

def ty (w : W) : String := (Ty.of w).text
def localBytes (h : Head) : Nat := (h.locals.map fun l => l.size.getD 0 * l.w.bits / 8).sum
/-- Bytes of local arrays, and 16 for each variable, on the deepest chain of calls. -/
def depth : Stmt → Nat
  | .seq a b | .ite _ a b => max (depth a) (depth b)
  | .for _ _ _ b => depth b
  | .call g b .. => localBytes g + 16 * g.vars.length + depth b
  | _ => 0
/-- The stack that is overwritten after an entry. -/
def burnt (p : Proc) : Nat := 16 * p.head.vars.length + depth p.body + 8192
def straight : Stmt → Bool
  | .seq a b | .ite _ a b => straight a && straight b
  | .for .. => false
  | .call g b .. => g.locals.isEmpty && straight b
  | _ => true

def params (p : Proc) (pre : List String) (muts : List Nat) : List String :=
  pre ++ ((p.head.vars.take p.head.nargs).zipIdx.map fun (v, x) => s!"{if muts.contains x then "mut " else ""}{name v.name}: {ty v.w}") ++
  p.head.params.map fun a =>
    s!"{name a.name}: &{if a.out then "mut " else ""}[{ty a.w}{match a.size with | some n => s!"; {n}" | none => ""}]"

def procedure (p : Proc) : List String :=
  let h := p.head
  let muts := (again (List.range h.nargs) p.body).1
  let ret := p.res != .lit 0
  (if localBytes h ≥ 1024 then ["#[inline(never)]"] else if h.locals.isEmpty && straight p.body then ["#[inline]"] else []) ++
  [s!"fn {name h.name}({commas (params p (if usesIo p.body then ["io: &mut dyn Io"] else []) muts)}){if ret then s!" -> {ty (p.res.width h)}" else ""} \{"] ++
  h.locals.map (fun l => s!"    let mut {name l.name} = [0{ty l.w}; {l.size.getD 0}];") ++
  (bodyOf p false).lines "    " ++
  ((result h p.res).toList.map ("    " ++ ·.2.text)) ++ ["}", ""]

def widths : List W := [.u64, .u32, .u16, .u8]
def words (w : W) (p : Proc) : Nat := ((p.head.locals.filter (·.w == w)).map (·.size.getD 0)).sum

/-- The local arrays of an entry are cut from the workspace, which is zeroed before and after. At the end the written arguments and the
stack are zeroed too, so that only commits and replies remain, and what is left in pub is no valid store. -/
def entry (p : Proc) : List String :=
  let h := p.head
  let ps := commas (params p ["io: &mut dyn Io", "work: &mut Work"] [])
  ["#[inline(never)]", s!"fn {h.name}_body_({ps}) \{"] ++
  (widths.filter fun w => h.locals.any (·.w == w)).map (fun w => s!"    let mut w{w.bits}_ = &mut work.w{w.bits}[..];") ++
  h.locals.map (fun l => s!"    let {name l.name}: &mut [{ty l.w}; {l.size.getD 0}] = take(&mut w{l.w.bits}_);") ++
  (bodyOf p true).lines "    " ++
  ["}", "", s!"pub fn {name h.name}({ps}) \{", "    work.wipe();",
   s!"    {h.name}_body_({commas ("io" :: "work" :: h.params.map (name ·.name))});", "    work.wipe();"] ++
  (h.params.filter (·.out)).map (fun a => s!"    wipe({name a.name});") ++
  [s!"    if let Some(b) = {name (h.arr 0).name}.first_mut() \{ *b = 255; }", s!"    burn::<{burnt p}>();", "}", ""]

def workspace (P : Program) : List String :=
  let size (w : W) := (P.entries.map (words w)).foldl max 0
  let each (f : W → String) := " ".intercalate (widths.map f)
  ["/// The stack that a call needs in release builds, without the methods of Io.",
   s!"pub const STACK_BYTES: usize = {(P.entries.map burnt).foldl max 0 + 1024};",
   "/// The local arrays of the entries. Owned by the caller.",
   s!"pub struct Work \{ {each fun w => s!"w{w.bits}: [{ty w}; {size w}],"} }",
   "impl Work {",
   s!"    pub const fn new() -> Work \{ Work \{ {each fun w => s!"w{w.bits}: [0; {size w}],"} } }",
   s!"    fn wipe(&mut self) \{ {each fun w => s!"self.w{w.bits}.fill(0);"} black_box(self); }", "}", ""]

def rows (n : Nat) : Nat → List String → List (List String)
  | 0, _ => []
  | k + 1, l => if l.isEmpty then [] else l.take n :: rows n k (l.drop n)
def table (T : Table) : List String :=
  [s!"static {tableName T}: [{ty T.w}; {T.data.size}] = ["] ++
  (rows (if T.w == .u64 then 4 else 12) T.data.size (T.data.toList.map num)).map (fun r => s!"    {commas r},") ++ ["];", ""]

/-- The helpers of one width, as the body of a macro: u16 stands for $t and u32 for $wide. -/
def generic : String := String.join <|
  [(compare .lt .u16).text "$lt", (compare .le .u16).text "$le", (compare .eq .u16).text "$eq", (compare .ne .u16).text "$ne",
   (select .u16).text "$sel" "\n        " "\n    ", (mulhi .u16).text "$mulhi", (fit .u16).text "$fit"].map fun l =>
    s!"    {(l.replace "u16" "$t").replace "u32" "$wide"}\n"
def uses : String := String.join <| [W.u8, .u16, .u32, .u64].map fun w => s!"    {commas (ty w :: (wide w).text ::
  [compare .lt w, compare .le w, compare .eq w, compare .ne w, select w, mulhi w, fit w].map (·.name))};\n"
def prelude : String := "//! Printed from the programs in Lean. Do not edit.
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_mut, unused_variables, unused_assignments, unreachable_code, dead_code, non_snake_case, clippy::all)]
#![allow(unconditional_panic, arithmetic_overflow)]
use core::hint::black_box; // a value barrier by best effort; timing is tested on each binary
#[cfg(not(any(target_arch = \"x86_64\", target_arch = \"aarch64\", feature = \"any-target\")))]
compile_error!(\"On other targets compilers were seen to branch on secrets. The feature any-target builds all the same.\");
#[cfg(feature = \"procs\")]
pub mod procs;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dom { Shake256, Shake128, Cshake256 }

/// The calls out of the program. They read only their arguments, change nothing in them (tests alone do) and call no entry.
pub trait Io {
    /// Writes the store atomically. True: it is durable. False: the entry ends at once.
    fn commit(&mut self, pub_: &mut [u8], sec: &[u8]) -> bool;
    /// A message for the network and one for private channels.
    fn reply(&mut self, out: &[u8], outsec: &[u8]);
    /// Values that turn public. The caller leaves them as they are.
    fn reveal(&mut self, _bytes: &mut [u8]) {}
    fn reveal32(&mut self, _words: &mut [u32]) {}
    /// Only for programs without their own Keccak.
    fn xof(&mut self, _d: Dom, _out: &mut [u8], _parts: &[&[u8]]) { unreachable!() }
}

#[inline] fn part<T, const N: usize>(a: &[T], off: u64) -> &[T; N] { a[off as usize..].first_chunk().unwrap() }
#[inline] fn part_mut<T, const N: usize>(a: &mut [T], off: u64) -> &mut [T; N] { a[off as usize..].first_chunk_mut().unwrap() }
#[inline] fn cut<T>(a: &[T], off: u64, len: u64) -> &[T] { &a[off as usize..][..len as usize] }
#[inline] fn cut_mut<T>(a: &mut [T], off: u64, len: u64) -> &mut [T] { &mut a[off as usize..][..len as usize] }
fn reveal(io: &mut dyn Io, dst: &mut [u8], src: &[u8]) { dst.copy_from_slice(src); io.reveal(dst); }
fn reveal32(io: &mut dyn Io, dst: &mut [u32], src: &[u32]) { dst.copy_from_slice(src); io.reveal32(dst); }
fn reveal64(io: &mut dyn Io, x: u64) -> u64 { let mut b = x.to_le_bytes(); io.reveal(&mut b); u64::from_le_bytes(b) }
fn patch(dst: &mut [u8], src: &[u8]) { dst.copy_from_slice(src); }
/// Cuts N entries from the front of rest.
#[inline] fn take<'a, T, const N: usize>(rest: &mut &'a mut [T]) -> &'a mut [T; N] {
    let (a, b) = core::mem::take(rest).split_first_chunk_mut().unwrap();
    *rest = b;
    a
}
fn wipe(a: &mut [u8]) { a.fill(0); black_box(a); }
/// Overwrites the stack that an entry has used.
#[inline(never)] fn burn<const N: usize>() { black_box(&mut [0u8; N]); }

/// 1 if a < b, else 0; 1 if a != b, else 0 (no branch).
" ++ below.text ++ "\n" ++ differ.text ++ "
macro_rules! words { ($($t:ty, $wide:ty, $lt:ident, $le:ident, $eq:ident, $ne:ident, $sel:ident, $mulhi:ident, $fit:ident;)*) => { $(
" ++ generic ++ ")* } }
words! {
" ++ uses ++ "}
"

/-- The text of src/lib.rs. -/
def source (P : Program) : Chk String := do
  let names := P.tables.map tableName
  let others := (P.procs ++ P.entries).flatMap fun p =>
    p.head.name :: p.head.vars.map (·.name) ++ (p.head.params ++ p.head.locals).map (·.name)
  if names.eraseDups.length != names.length || names.any others.contains then throw "names of tables clash in upper case"
  pure <| "\n".intercalate (prelude :: workspace P ++ P.tables.flatMap table ++ P.procs.flatMap procedure ++ P.entries.flatMap entry)

def cargo : String := "[package]\nname = \"prog\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[features]\nprocs = []\nany-target = []\n\n# The level at which timing was tested. A crate that depends on this one overrides it and must set it too.\n[profile.release]\nopt-level = 2\n"

/-- src/procs.rs, for test drivers: every procedure and entry behind one signature. -/
def dispatch (P : Program) : String :=
  let one (p : Proc) (top : Bool) : String :=
    let h := p.head
    let ps := h.params.zipIdx
    let ref (a : Arr) (j : Nat) := s!"{if a.size.isSome then "(" else ""}&{if a.out then "mut " else ""}a{j}[..]{if a.size.isSome then ").try_into().unwrap()" else ""}"
    let as := (if top then ["io", "work"] else if usesIo p.body then ["io"] else []) ++
      (List.range h.nargs).map (fun i => s!"v[{i}] as {ty (h.var i).w}") ++ ps.map fun (a, j) => ref a j
    let c := s!"super::{name h.name}({commas as})"
    s!"fn call_{h.name}(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out \{\n    let v = scalars(&args[..{h.nargs}]);\n" ++
    String.join (ps.map fun (a, j) => s!"    let mut a{j} = from{a.w.bits}(args[{h.nargs + j}]);\n") ++
    (if top || p.res == .lit 0 then s!"    {c};\n    let r = 0u64;\n" else s!"    let r = u64::from({c});\n") ++
    s!"    (r, std::vec![{commas ((ps.filter (·.1.out)).map fun (a, j) => s!"to{a.w.bits}(&a{j})")}])\n}\n"
  let row (p : Proc) (top : Bool) := s!"    ({top}, \"{p.head.name}\", {p.head.nargs + p.head.params.length}, call_{p.head.name}),\n"
  "//! For test drivers: arguments in hex (scalars, then arrays of little-endian words); gives the result and the written arrays.
extern crate std;
use super::{Io, Work};
use std::vec::Vec;
type Out = (u64, Vec<Vec<u8>>);
fn scalars(s: &[&str]) -> Vec<u64> { s.iter().map(|s| u64::from_str_radix(s, 16).unwrap()).collect() }
fn bytes(s: &str) -> Vec<u8> { (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect() }
macro_rules! words { ($($t:ty, $from:ident, $to:ident;)*) => { $(
    fn $from(s: &str) -> Vec<$t> { bytes(s).chunks_exact(<$t>::BITS as usize / 8).map(|c| <$t>::from_le_bytes(c.try_into().unwrap())).collect() }
    fn $to(a: &[$t]) -> Vec<u8> { a.iter().flat_map(|x| x.to_le_bytes()).collect() } )* } }
words! { u8, from8, to8; u16, from16, to16; u32, from32, to32; u64, from64, to64; }
pub fn call(entry: bool, name: &str, io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Option<Out> {
    ALL.iter().find(|p| p.0 == entry && p.1 == name && p.2 == args.len()).map(|p| p.3(io, work, args))
}
" ++ String.join (P.procs.map (one · false) ++ P.entries.map (one · true)) ++
  "static ALL: &[(bool, &str, usize, fn(&mut dyn Io, &mut Work, &[&str]) -> Out)] = &[\n" ++
  String.join (P.procs.map (row · false) ++ P.entries.map (row · true)) ++ "];\n"

end Threshold.Lang.Rust
