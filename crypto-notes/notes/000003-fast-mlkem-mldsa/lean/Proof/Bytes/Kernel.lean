import Proof.Kem.Final
import Isa.LinkHoles
/-! # The check of the link in the form that the kernel evaluates fastest, sharing the copies of library functions with the other proofs -/
namespace Isa.Link
open Lean Meta Elab Isa.Core
set_option maxRecDepth 100000

kernelize decode
kernelize noSym
kernelize exprs
kernelize mapE
kernelize normAll
kernelize sameAll
kernelize names
kernelize off
kernelize fill

/-- A copy of f that calls the copies of what it names, where they exist, and is unchanged otherwise. -/
elab "rewire " f:ident : command => Command.liftTermElabM do
  let d ← getConstInfoDefn (← realizeGlobalConstNoOverload f)
  let env ← getEnv
  let cs := d.value.getUsedConstants.filter fun c => env.contains (c ++ `k_eq) && (`Isa).isPrefixOf c && !(`Isa.Kernelize).isPrefixOf c
  for x in ← Kernelize.copy d d.value (cs.map (mkConst ·)) do addDecl x
  modifyEnv (addNoncomputable · (d.name ++ `k))

rewire pads._f
rewire pads

/-- `List.drop` in stages, so that no kernel takes a long way in one loop. -/
noncomputable def far {α : Type} (l : List α) (n : Nat) : List α := (Nat.rec l (fun _ r => r.drop 1024) (n / 1024) : List α).drop (n % 1024)

theorem far_eq {α : Type} (l : List α) (n : Nat) : far l n = l.drop n := by
  have h (k : Nat) : (Nat.rec l (fun _ r => r.drop 1024) k : List α) = l.drop (1024 * k) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [ih, List.drop_drop, Nat.mul_succ]
  rw [far, h, List.drop_drop, Nat.div_add_mod]

noncomputable def aimFar (I : Image) (b : Nat) (sure : Bool) (t t' : E) : Bool :=
  match t, t' with
  | .op .add .next (.src (.c c)) _, .op .add .next (.src (.c c')) _ =>
    (c == c' && sure) || c.toNat != b && (c == c' || c'.toNat < c.toNat && (!I.a64 || c'.toNat % 4 == 0) && pads I.a64 (c.toNat - c'.toNat) 0 (far I.bytes c'.toNat))
  | _, _ => aim I b sure t t'

rewire aimFar
noncomputable def aim.k := aimFar.k
theorem aim.k_eq : aim.k = aim := by
  rw [aim.k, aimFar.k_eq]; funext I b sure t t'; unfold aimFar; split <;> first | (simp only [far_eq, aim]; done) | rfl

rewire one
rewire row
rewire rows._f
rewire rows
rewire part
rewire Owed.ok
rewire partOk
rewire Object.from
rewire piece
rewire pieceOk

end Isa.Link
