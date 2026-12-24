import TowerBytes.OneAttacker
import TowerBytes.QuantumFunctionSteps
/-! What the predicates Rare, IH, Acc and QJ say, in counts over the primitive: programs may make their whole budget of calls, an event that one call forces is not rare, IH can hold and can fail, and QJ speaks of a uniformly random function. -/
set_option autoImplicit false
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs
section
variable {Qy Ent β : Type} {I : Ideal Qy Ent} {R : Finset Ent → Prop} {Q : ℕ} {b : ℝ}
/-- the share of primitives on which the log of a program with Q calls ends in R -/
theorem Ideal.Rare.count (h : I.Rare R ∅ Q b) (A : OP Qy Ent β) (a : ∀ ω, (A.calls (I.ans ω)).length ≤ Q) : (#{ω | R (I.log ω A ∅)} : ℝ) / Fintype.card I.Ω ≤ b :=
  (I.Pr_mono fun ω => I.ever_end ω A ∅).trans (I.PrC_empty _ ▸ h _ A a)
theorem Ideal.Pr_count (E : I.Ω → Prop) : I.Pr E = (#{ω | E ω} : ℝ) / Fintype.card I.Ω := rfl
theorem Ideal.Rare.game (h : I.Rare (¬ R ·) ∅ Q b) (A : OP Qy Ent β) (a : ∀ ω, (A.calls (I.ans ω)).length ≤ Q) {E : I.Ω → Prop} (e : ∀ ω, E ω → ¬ R (I.log ω A ∅)) : I.Pr E ≤ b :=
  (I.Pr_mono e).trans (h.count A a)
def askAll : List Qy → OP Qy Ent Unit
  | [] => .ret ()
  | q :: l => .ask q fun _ => askAll l
theorem askAll_log (ω) : ∀ (l : List Qy) D, (((askAll l : OP Qy Ent Unit).calls (I.ans ω)).length = l.length) ∧ I.log ω (askAll l) D = D ∪ (l.map (I.ans ω)).toFinset
  | [], _ => by simp [askAll, OP.calls, Ideal.log]
  | q :: l, D => by simp [askAll, OP.calls, Ideal.log, (askAll_log ω l D).1, (askAll_log ω l _).2]
/-- any list of Q queries is within the budget, and the log is the set of their answers -/
theorem Ideal.Rare.list {l : List Qy} (h : I.Rare R ∅ l.length b) : (#{ω | R (l.map (I.ans ω)).toFinset} : ℝ) / Fintype.card I.Ω ≤ b := by
  simpa only [(askAll_log _ l _).2, empty_union] using h.count (askAll l) fun ω => (askAll_log ω l ∅).1.le
/-- one call makes the log nonempty; with no call it stays empty -/
theorem rare_one [Nonempty I.Ω] (q : Qy) (l : b < 1) : ¬ I.Rare (·.Nonempty) ∅ 1 b := fun h => by
  have := h.list (l := [q]); simp at this; linarith
theorem rare_zero : I.Rare (·.Nonempty) ∅ 0 0 := fun _ A a => by
  have : ∀ ω, ¬ I.Ever (·.Nonempty) ω A ∅ := fun ω => by cases A; exacts [not_nonempty_empty, nomatch a ω]
  simp [Ideal.PrC, this]
open ByteImages.FTwoLanes in
/-- IH holds for the log of a program in the ideal world -/
theorem ih_ideal (A : OP Qy Ent β) (a : ∀ ω, (A.calls (I.ans ω)).length ≤ Q) : IH I R (fun ω => I.log ω A ∅) Q :=
  ⟨β, A, a, I.PrC_empty _ ▸ I.Pr_mono fun ω => I.ever_end ω A ∅⟩
open ByteImages.FTwoLanes in
/-- IH fails for a program whose log always shows a rare event -/
theorem ih_fails {Ω : Type} [Fintype Ω] [Nonempty Ω] {D : Ω → Finset Ent} (r : I.Rare R ∅ Q b) (l : b < 1) (d : ∀ o, R (D o)) : ¬ IH I R D Q := fun h => by
  have := h.le r; simp [pr, d] at this; linarith
end
/-- a transcript with a challenge is accepted only on a log that holds that challenge -/
theorem Fmt.acc_coin {In Out X Msg S α : Type} {σ : Sig In Out} {F : Fmt σ X Msg S} {B x n k pre suf} {a : α} (h : F.Acc B x (.coin n k) pre suf a) :
    ∃ z y t, suf = .coin y :: t ∧ F.Chain B x pre z ∧ B (z, y) := by cases h; exact ⟨_, _, _, rfl, ‹_›, ‹_›⟩
section
open HashProofs.CompressedOracleModel
open Rows (In)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqIn Rows.instDecidableEqOut
variable {Out H O : Type} [Fintype Out] [Nonempty Out] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype O]
/-- The probability of all outcomes against a uniformly random function is the weight of the records in the compressed run. So a bound b on the records that are not good says that an outcome comes with a good record, except with probability b. -/
theorem real_le (φ : In → H) (q : List (Step In Out H)) (M : O → (In → H) →ₗ[ℝ] (In → H)) (Good : O → (In → Option Out) → Prop) {b : ℝ} (h : ∑ o, ∑ D with ¬ Good o D, ∑ x, ‖M o (runC φ q D) x‖ ^ 2 ≤ b) :
    ∑ o, ∑ x, (∑ h : In → Out, ‖M o (runT (fun z => some (h z)) φ q) x‖ ^ 2) / Fintype.card (In → Out) ≤ ∑ o, ∑ D with Good o D, ∑ x, ‖M o (runC φ q D) x‖ ^ 2 + b := by
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl h)
  rw [← sum_add_distrib]; refine sum_congr rfl fun o _ => ?_
  rw [sum_filter_add_sum_filter_not, sum_comm]; exact sum_congr rfl fun x _ => by convert (view_eq φ q (M o) x).symm
theorem QJ.real {X : Type} {T : ℕ} {Ok Good : X → (In → Option Out) → Prop} {b : ℝ} (h : QJ T Ok Good b) (φ : In → H) (q : List (Step In Out H)) (M : O → (In → H) →ₗ[ℝ] (In → H)) (L : O → Finset (In × Out)) (k : ℕ) (x : O → X)
    (h0 : ∑ x, ‖φ x‖ ^ 2 ≤ 1) (l : q.length = T) (hA : ∀ s ∈ q, ∀ φ, ∑ x, ‖s.A φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) (hU : ∀ s ∈ q, ∀ x c h, ‖s.U x c h‖ ≤ ‖h‖) (hM : ∀ φ, ∑ o, ∑ x, ‖M o φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) (hk : ∀ o, #(L o) ≤ k)
    (rd : ∀ o D, ∀ e ∈ L o, D e.1 ≠ some e.2 → M o (runT D φ q) = 0) (ok : ∀ o D, (∀ e ∈ L o, D e.1 = some e.2) → Ok (x o) D) :
    ∑ o, ∑ x, (∑ h : In → Out, ‖M o (runT (fun z => some (h z)) φ q) x‖ ^ 2) / Fintype.card (In → Out) ≤ ∑ o, ∑ D with Good (x o) D, ∑ x, ‖M o (runC φ q D) x‖ ^ 2 + (b + 2 * k / Fintype.card Out) :=
  real_le φ q M _ (h H O φ q M L k x h0 l hA hU hM hk rd ok)
end
#print axioms Ideal.Rare.list
#print axioms rare_one
#print axioms ih_fails
#print axioms real_le
end TowerProofs
