import NistP.Cores.Glue.Check
/-! # The assumptions of a word function, checked along a certificate of `Glue.check` -/
namespace NistP.Arith.Glue
open Isa Isa.Sym NistP.Arith.Net NistP.Word

def fmaForm (np nc : Bool) (x : Int) (ka kb kc k : Nat) (y z : Form) : Form :=
  ((Form.const 0).addMul (sgn np * x * 2 ^ (ka + kb - (k + 1074))) y).addMul (sgn nc * 2 ^ (kc - k)) z

/-- Only zeros and normal numbers occur in `±(v * b) ± c`. -/
def plainFma (s : St) (np nc : Bool) (v : W) (b c : Atom) : Bool :=
  match asDouble s (.c v), asDouble s b, asDouble s c with
  | some (ka, x), some (kb, y), some (kc, z) =>
    let k := min (ka + kb - 1074) kc
    let f := fmaForm np nc x.a.c ka kb kc k y z
    decide (52 ≤ ka ∧ 52 ≤ kb ∧ 52 ≤ k ∧ k ≤ 1900 ∧ -2 ^ 193 < f.r.lo ∧ f.r.hi < 2 ^ 193)
  | _, _, _ => false

def assertOk (fn : Trie Stmt) (s : St) (a : Atom) : Bool :=
  (let f := formOf s.form a; decide (0 < f.r.lo ∧ f.r.hi < 2 ^ 64)) ||
  match a with
  | .n k =>
    match fn.get k with
    | some (.op (.fmaOk np nc) (.c v) b c) => plainFma s np nc v b c
    | some (.op (.fmaOk np nc) a (.c v) c) => plainFma s np nc v a c
    | _ => false
  | _ => false

def walkOk (fn : Trie Stmt) : Nat → St → Bool
  | 0, _ => true
  | n + 1, s =>
    (match s.body with
     | .assert a :: _ => assertOk fn s a
     | .app .. :: _ => false
     | _ => true) && walkOk fn n (walk 1 s)

def runOk (m : Nat) (gs : List Stage) (fn : Trie Stmt) : List Cmd → St → Bool
  | [], s => s.body.isEmpty
  | c :: r, s =>
    (match c with | .walk n => walkOk fn n s | _ => true) &&
    match step m gs fn s c with
    | some s' => runOk m gs fn r s'
    | none => false

def checkPre (m : Nat) (gs : List Stage) (i : Side) (fn : Fn) (cert : List Cmd) : Bool :=
  wfBody fn.nIn fn.body && lastNode fn.nIn fn.body ≤ vbase && sideBelow fn.nIn i &&
  match init gs fn i with
  | some s => runOk m gs (stmtTrie fn.body fn.nIn .nil) cert s
  | none => false

end NistP.Arith.Glue
