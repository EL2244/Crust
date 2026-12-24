import Sylvanite.Spec.Math.Uc.QFTrans
import Sylvanite.Proof.Math.Uc.QForeignDefs
import Sylvanite.Proof.Math.Nizk.RomSound
import Sylvanite.Proof.Math.Sample.Small
import Sylvanite.Proof.Math.Quantum.Search
/-! A context of the foreign hop as a game of controlled renaming, when `Z` is a fixed function. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure

section Ext
variable {Q : Type} {R : Q → Type} (M : Reg Q) {X : Type} [Fintype X] [DecidableEq X] (x₀ : X)

variable {M} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- The vector with the ancilla in its start state. -/
noncomputable def pad (ψ : Vec (Bas R M)) : Vec (Bas R (M.ext x₀)) :=
  fun b => if b.1.2 = x₀ then ψ (b.1.1, b.2) else 0

variable {x₀}

theorem pad_start : pad x₀ (start R M) = start R (M.ext x₀) := by
  funext b; by_cases h : b.1.2 = x₀ <;> by_cases h' : b.2 = fun _ => none <;> simp [pad, start, h, h']

theorem nsq_pad (ψ : Vec (Bas R M)) : nsq (pad x₀ ψ) = nsq ψ := by
  classical
  simp only [nsq, Fintype.sum_prod_type, pad]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single x₀] <;> simp +contextual

theorem swap_pad (x : M.D) (ψ : Vec (Bas R M)) :
    swap (M := M.ext x₀) x (pad x₀ ψ) = pad x₀ (swap x ψ) := by
  funext b; by_cases h : b.1.2 = x₀ <;> simp [pad, swap, h]

theorem take_pad (x : M.D) (r) (ψ : Vec (Bas R M)) :
    take (M := M.ext x₀) x r (pad x₀ ψ) = pad x₀ (take x r ψ) := by
  funext b; by_cases h : b.1.2 = x₀ <;> simp [pad, take, h]

theorem proj_pad (p : Db R M → Prop) (ψ : Vec (Bas R M)) :
    proj (fun b : Bas R (M.ext x₀) => p b.2) (pad x₀ ψ) = pad x₀ (proj (fun b => p b.2) ψ) := by
  funext b; by_cases h : b.1.2 = x₀ <;> by_cases h' : p b.2 <;> simp [pad, proj, h, h']

theorem swapAt_pad {L} {q : Query R M} {q' : Query R (M.ext x₀)} (h : ∀ b, q'.at' b = q.at' b.1)
    (ψ : Vec (Bas R M)) : swapAt L q' (pad x₀ ψ) = pad x₀ (swapAt L q ψ) := by
  funext b
  have : target L q' b.1 = target L q b.1.1 :=
    Option.ext fun x => by rw [target_eq_some, target_eq_some, h]
  cases e : target L q b.1.1 with
  | none => rw [swapAt_of_none (this.trans e)]; simp only [pad]; rw [swapAt_of_none (b := (b.1.1, b.2)) e]
  | some x =>
    rw [swapAt_of_some (this.trans e), swap_pad]; simp only [pad]
    rw [swapAt_of_some (b := (b.1.1, b.2)) e]

theorem onW_pad (I : Instr M.W) (j) (ψ : Vec (Bas R M)) :
    onW (M := M.ext x₀) ((I.ext x₀).K j) (pad x₀ ψ) = pad x₀ (onW (I.K j) ψ) := by
  classical
  funext b
  simp only [onW, pad, Instr.ext, Instr.onLeft, onLeft, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_prod_type, Matrix.of_apply, Equiv.refl_apply]
  by_cases h : b.1.2 = x₀
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single x₀] <;> simp +contextual [h]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases e : x = x₀ <;> simp [e, h]
end Ext

namespace Foreign
variable {K T Z : Type} {RK : K → Type} {RZ : Z → Type} {A N Ref Key Ld CK : Type}
  (F : Foreign RK T RZ N Ref Key Ld CK) [DecidableEq Ref] [DecidableEq K] [DecidableEq T]
  [DecidableEq Z] [DecidableEq N] [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [Fintype A]
  [DecidableEq A] [Nonempty A] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)] [Fintype T] [Fintype N]
  {M : Reg (Q3 K T Z)} {α ρ : Type}

variable (RK A N Ref Key M) in
/-- The calls of the renaming game, and pinning. -/
abbrev PQ := RenQ (Option Key) RK (base A M) A Ref (Finset.univ : Finset (T ⊕ N)) ⊕ List Ref
abbrev PR : PQ RK A N Ref Key M → Type := SumR (RenR Key) fun _ => Unit
variable (RK A N Ref Key M) in
abbrev PProg := Comp (PQ RK A N Ref Key M) PR

def ren (x : RenQ (Option Key) RK (base A M) A Ref (Finset.univ : Finset (T ⊕ N))) :
    PProg RK A N Ref Key M (RenR Key x) := ask (Q := PQ RK A N Ref Key M) (R := PR) (.inl x)

def readKZ (H₀ : ∀ z, RZ z) {β} (c : Comp (K ⊕ Z) (SumR RK RZ) β) : PProg RK A N Ref Key M β :=
  c.subst fun
    | .inl c => ren (.inner c)
    | .inr z => pure (H₀ z)

open Classical in
/-- Each call of a context; `none` ends the game. The state is that of world 1. -/
noncomputable def trStep (H₀ : ∀ z, RZ z) : ∀ x : Op (R3 RK A RZ) M ⊕ CQ K T Z Ref Ld N,
    Ren.Fixed Ref Key →
    PProg RK A N Ref Key M (Option (SumR OpR (CR RK A RZ CK) x × Ren.Fixed Ref Key))
  | .inl (.act I), s => (fun j => some (j, s)) <$> ren (.act (Instr.ext (M := M.left) I none))
  | .inl (.query q), s => (fun j => some (j, s)) <$> ren (.query (mixQ H₀ q))
  | .inr (.inl (.inl (.inl c))), s => (fun r => some (r, s)) <$> ren (.inner c)
  | .inr (.inl (.inl (.inr (.inl t)))), s => do
    ren (.query (mixT t))
    (fun j => some (cleared j, s)) <$> ren (.act (clear A M))
  | .inr (.inl (.inl (.inr (.inr z)))), s => pure (some (H₀ z, s))
  | .inr (.inl (.inr (.pin l))), s => (fun _ => some ((), l.map (·, none) ++ s)) <$>
      ask (Q := PQ RK A N Ref Key M) (R := PR) (.inr l)
  | .inr (.inl (.inr (.load l))), s => do
    let some (ck, e) ← readKZ H₀ (F.load l) | pure (some (none, s))
    if (s.lookup (F.ref ck)).isSome then pure (some (some ck, s)) else
    let k ← ren (.meas e)
    if k = some (F.keyOf ck) then
      (fun _ => some (some ck, s ++ [(F.ref ck, k)])) <$> ren (.fix (F.ref ck))
    else pure none
  | .inr (.inr n), s => match (s.lookup (F.colN n)).join with
    | none => pure (some (none, s))
    | some k => match evalD H₀ none (F.point k n) with
      | none => pure (some (none, s))
      | some t => (fun a => some (some a, s)) <$> ren (.outer (.inl t))

noncomputable def tr (H₀ : ∀ z, RZ z) (c : F.Ctx A M α) (s : Ren.Fixed Ref Key := []) :
    PProg RK A N Ref Key M (Option α) := Option.map Prod.fst <$> c.simE (F.trStep H₀) s

theorem closed (X : Ren RK (T ⊕ N) Ref Key) : X.Closed Finset.univ := fun _ _ _ => Finset.mem_univ _

/-- `Ren.step` with pinning. -/
noncomputable def stepP (X : Ren RK (T ⊕ N) Ref Key) (b : Bool) : ∀ x : PQ RK A N Ref Key M,
    Log K RK × Ren.Fixed Ref Key →
    Ren.P RK (base A M) A (Finset.univ : Finset (T ⊕ N)) (Option (PR x × (Log K RK × Ren.Fixed Ref Key)))
  | .inl x, s => X.step (closed X) b x s
  | .inr l, s => pure (some ((), s.1, l.map (·, none) ++ s.2))

variable {F} in
/-- The value of a context in game A (`b = false`) or B, when `Z` is `H₀`. -/
noncomputable def Laws.val {d} (h : F.Laws d) (b : Bool) (c : F.Ctx A M α) (g : α → ℝ≥0∞)
    (H₀ : ∀ z, RZ z) : ℝ≥0∞ :=
  Ex ((Final.qrom (fun _ => A) ((base A M).withDb RK Finset.univ)).run
    ((F.tr H₀ c).simE (stepP (h.ren H₀) b) ([], []))) fun o => o.elim 0 fun a => a.1.elim 0 g

/-- The coherent programs ask inside `dom`. -/
structure Inside (dom : Finset Z) : Prop where
  name : ∀ k t, (F.name k t).Cost (fun z => if z ∈ dom then 0 else 1) 0
  find : ∀ p r, (F.find p r).Cost (fun z => if z ∈ dom then 0 else 1) 0

end Foreign
end Sylvanite.Quantum
