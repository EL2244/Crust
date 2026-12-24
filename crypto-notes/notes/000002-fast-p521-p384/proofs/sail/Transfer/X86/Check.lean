import SailX86.Step
import Isa.LinkFast
/-! # The check of an object against a text, with the features that its instructions need -/
namespace SailX86
open Isa Isa.Core Isa.X86
open Isa.Link hiding iter step_rip

/-! ## Statements (trusted) -/

/-- The mask of a masked load decides which bytes Sail logs. -/
abbrev masked : Observer := [.accessMask]

/-! ## Proofs -/

/-- Bit i of the number of a feature is set if instruction i needs it. -/
abbrev Masks := List (Need × Nat)
def Masks.has (M : Masks) (i : Nat) (f : Need) : Bool := M.any fun z => z.1 == f && z.2.testBit i
def _root_.Isa.X86.asks (M : Masks) : List Instr → List Nat → Nat → List Byte → Bool
  | x :: xs, a :: b :: ps, i, ws => (match Link.decode false ws with | some y => (needs ws y.1).all (M.has i) && (!(sem (x.seenBy masked)).any idle || is y.1.mn x.mn && (names x (fun _ => true) || is y.1 (strip x))) | none => x.mn matches .s .ud) && asks M xs (b :: ps) (i + 1) (ws.drop (b - a))
  | _, _, _, _ => true
def _root_.Isa.X86.wants (p : Program) (O : Object) (M : Masks) (m : Nat) (c : Choice) (j : Nat) : Bool :=
  asks M ((p.code.drop (m * j)).take m) (O.labels.drop (m * j)) (m * j) ((O.from c j).drop (if j = 0 then O.labels.getD 0 0 else 0))
rewire asks._f
rewire asks
def every : List Need := [.adx, .bmi, .avx512, .ifma, .vbmi2, .vbmi, .vnni, .aesni, .vaes, .popcnt, .gfni, .fma]
/-- The masks of some pieces, each given by the number of its first instruction, its bytes from there on and its labels (a search) -/
def found (l : List (Nat × List Byte × List Nat)) : List Nat := Id.run do
  let mut r := every.map fun _ => 0
  for (i, bs, ps) in l do
    let mut ws := bs
    for (x, k) in (ps.zip ps.tail).zipIdx do
      let s := ((X86.decode ws).map fun y => needs ws y.1).getD []
      if s ≠ [] then r := (r.zip every).map fun z => if s.contains z.2 then z.1 ||| 1 <<< (i + k) else z.1
      ws := ws.drop (x.2 - x.1)
  return r
open Lean Meta Elab Term in
elab "masks% " t:term : term => do
  let e ← elabTerm (← `(found $t)) none; synthesizeSyntheticMVarsNoPostponing
  let l ← unsafe evalExpr (List Nat) (toTypeExpr (List Nat)) (← instantiateMVars e)
  mkAppM ``List.zip #[mkConst ``every, ← mkListLit (mkConst ``Nat) (l.map mkRawNatLit)]

def Piece (p : Program) (O : Object) (M : Masks) (m n : Nat) (c : Choice) (j : Nat) : Prop := (piece p O masked m n c j).isSome = true ∧ wants p O M m c j = true
/-- The pieces a to b - 1 pass. -/
def Part (p : Program) (O : Object) (M : Masks) (m n a b : Nat) (c : Choice) : Prop := ∀ j, a ≤ j → j < b → Piece p O M m n c j
noncomputable def partK (C : Cut) (O : Object) (M : Masks) (n : Nat) (c : Choice) (j : Nat) : Bool :=
  (Cut.piece.k C O masked n c j).isSome && asks.k M (C.code j) (C.places j) (C.t * C.r * j) (Cut.bytes.k C O c j)
theorem Piece.of {C : Cut} (f : C.Fits p O) (h : partK C O M n c j = true) : Piece p O M (C.t * C.r) n c j := by
  rw [partK, Cut.piece.k_eq, asks.k_eq, Cut.bytes.k_eq, f.piece, f.code, f.places, f.bytes, Bool.and_eq_true] at h; exact h
theorem Part.nil : Part p O M m n a a c := fun _ x y => absurd x (Nat.not_le.2 y)
theorem Part.more {C : Cut} (h : Part p O M m n a b c) (f : C.Fits p O ∧ C.t * C.r = m) (k : partK C O M n c b = true) : Part p O M m n a (b + 1) c := fun j x y =>
  if e : j = b then e ▸ f.2 ▸ .of f.1 k else h j x (by omega)
theorem shut {C : Cut} (f : C.Fits p O ∧ C.t * C.r = m) (k : Cut.pieceOk.k C O masked n c j = true) : pieceOk p O masked m n c j = true := by rwa [Cut.pieceOk.k_eq, f.1.pieceOk, f.2] at k
theorem asks_mono (s : ∀ i f, M.has i f = true → M'.has i f = true) : ∀ {xs ps i ws}, asks M xs ps i ws = true → asks M' xs ps i ws = true
  | [], _, _, _, _ | _ :: _, [], _, _, _ | _ :: _, [_], _, _, _ => rfl
  | _ :: _, _ :: _ :: _, _, _, h => by
    simp only [asks, Bool.and_eq_true] at h ⊢
    refine ⟨?_, asks_mono s h.2⟩
    have := h.1; split at this
    · rw [Bool.and_eq_true] at this ⊢; exact ⟨List.all_eq_true.2 fun f m => s _ _ (List.all_eq_true.1 this.1 f m), this.2⟩
    · exact this
theorem Part.join (h : Part p O M m n a b c) (k : Part p O M' m n b d c) : Part p O (M ++ M') m n a d c := fun j x y =>
  if e : j < b then ⟨(h j x e).1, asks_mono (fun _ _ q => by simp only [Masks.has, List.any_append, Bool.or_eq_true] at q ⊢; exact .inl q) (h j x e).2⟩
  else ⟨(k j (by omega) y).1, asks_mono (fun _ _ q => by simp only [Masks.has, List.any_append, Bool.or_eq_true] at q ⊢; exact .inr q) (k j (by omega) y).2⟩

def Short (p : Program) (O : Object) (c : Choice) : Prop := (O.link c).bytes.length ≤ 2 ^ 20 ∧ O.labels.getD (p.code.length - 1) 0 ≤ (O.link c).bytes.length
def shortOk (p : Program) (O : Object) (c : Choice) : Bool := let n := (O.link c).bytes.foldl (fun n _ => n + 1) 0; Nat.ble n (2 ^ 20) && Nat.ble (O.labels.getD (p.code.length - 1) 0) n
theorem Short.of (h : shortOk p O c = true) : Short p O c := by simpa only [shortOk, Short, List.foldl_add_const, Nat.one_mul, Nat.zero_add, Bool.and_eq_true, Nat.ble_eq] using h
structure Checked (p : Program) (O : Object) (M : Masks) (m n : Nat) : Prop where
  x86 : O.a64 = false
  len : p.code.length ≤ m * n
  ends : O.labels.length = p.code.length + 1
  pass : ∀ c, Part p O M m n 0 n c
  short : ∀ c, Short p O c

end SailX86
