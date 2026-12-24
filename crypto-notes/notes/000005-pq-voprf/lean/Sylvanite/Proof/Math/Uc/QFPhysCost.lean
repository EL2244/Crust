import Sylvanite.Spec.Uc.QFPhys
import Sylvanite.Proof.Math.Uc.QFTrans
import Sylvanite.Proof.Math.Quantum.PhysAlg
import Sylvanite.Proof.Math.Quantum.AlgCost
/-! Query costs of the physical transformer of the foreign hop: its renamed queries, reads, queries and classical calls. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum.Foreign
open Sylvanite.Comp hiding pure
variable {K T Z : Type} {RK : K → Type} {RZ : Z → Type} {A N Ref Key Ld CK : Type}
  (F : Foreign RK T RZ N Ref Key Ld CK) [DecidableEq Ref] [DecidableEq K] [DecidableEq T]
  [DecidableEq Z] [DecidableEq N] [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [Fintype A]
  [DecidableEq A] [Nonempty A] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)] [Fintype T] [Fintype N]
  {M : Reg (Q3 K T Z)} {dom : Finset Z} {n : ℕ} (a : ℕ) (w : Q2 T N Z → ℕ)

theorem perform_free {Q Y γ : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} [Fintype γ]
    {P : γ → Lin M.W} {h} {w : Y → ℕ} : (perform (R₂ := R) (RY := RY) P h).Cost (weight a w) 0 :=
  .query _ _ 0 fun _ => .pure _ _

/-- `2 n + 1` superposition queries and no classical one. -/
theorem renamed_cost (m : Mix RK RZ A N M dom) (s) :
    (F.renamed (n := n) m s).Cost (weight a w) ((2 * n + 1) * a) := by
  have sl : ∀ l, (F.slots (n := n) m s l).Cost (weight a w) (l.length * a) := fun l => by
    induction l with
    | nil => exact .pure _ _
    | cons j l ih => exact ((Cost.ask _).bind fun _ => ih).mono (by simp [weight, add_mul, add_comm])
  exact ((perform_free a).bind fun _ => (sl _).bind fun _ => (Cost.ask _).bind fun _ =>
    (sl _).bind fun _ => perform_free a).mono (by simp [weight]; ring_nf; rfl)

theorem readC_cost (x L) : (readC (RK := RK) (RZ := RZ) (A := A) (M := M) (dom := dom) (n := n) x L).Cost
    (weight a w) (Sum.elim (fun _ => 0) (fun z => w (.inr z)) x) := by
  rcases x with c | z
  · refine Cost.map ?_ _
    simp only [AP.compile]
    split
    · exact .pure _ _
    · rw [CProg.run_map]
      refine Cost.map ?_ _
      split_ifs
      · rw [CProg.run_cop]; exact perform_free a
      · exact .sample _ _ _ fun _ => .pure _ _
  · exact (Cost.ask _).map _

variable (d : ℕ)

theorem phys_query_cost (q s) :
    ((F.phys A M dom d).query q s).Cost (weight a w) ((4 * d + 1) * a) :=
  ((F.renamed_cost a w _ s).map _).mono (by ring_nf; rfl)

/-- The cost of each classical call, when a load reads `Z` at weight at most `cl`. -/
def callCost (cl : ℕ) : Q3 K T Z ⊕ FQ Ref Ld → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr (.inl _)) => (4 * d + 1) * a
  | .inl (.inr (.inr z)) => w (.inr z)
  | .inr (.pin _) => 0
  | .inr (.load _) => cl

theorem phys_call_cost {cl} (hl : ∀ l, (F.load l).Cost (Sum.elim (fun _ => 0) fun z => w (.inr z)) cl)
    (x s) : ((F.phys A M dom d).call x s).Cost (weight a w) (callCost a w d cl x) := by
  rcases x with (c | t | z) | l | l
  · exact (readC_cost a w (.inl c) _).map _
  · exact ((F.renamed_cost a w _ s).bind (m := 0) fun _ => (perform_free a).map _).mono
      (by simp [callCost]; ring_nf; rfl)
  · exact (readC_cost a w (.inr z) _).map _
  · exact .pure _ _
  · refine (Cost.sim (readC_cost a w) (hl l) _).bind (m := 0) ?_
    rintro ⟨_ | ⟨ck, e⟩, L⟩
    · exact .pure _ _
    · dsimp only; split_ifs
      exacts [.pure _ _, ((perform_free a).map _).map _]

end Sylvanite.Quantum.Foreign
