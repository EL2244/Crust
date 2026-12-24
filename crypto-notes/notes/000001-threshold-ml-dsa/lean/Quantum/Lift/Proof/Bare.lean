import Quantum.Lift.Statement.Bare
import Quantum.Lift.Proof.Serve
import Common.Tools.Prog
/-! # A bare `μ`, against quantum forgers: proof -/
set_option exponentiation.threshold 1000
noncomputable section
namespace Quantum.Lifting
open Classical Function Common Common.KeyOnly
def bendCode (pre : Bytes) : Code Public (fun _ : Bytes => Out) (Dig × Sig) Public (fun _ : Bytes => Out) (Bytes × Sig) :=
  ⟨Bytes, fun k => do let o ← call k.pk.encode; pure (k, take 64 o), fun x tr => (·, tr) <$> bend pre tr x,
    fun a _ => pure (pre ++ List.ofFn a.1, a.2)⟩
theorem bend_still (pre tr : Bytes) {α β : Type} (f : α → β) (p : P α) :
    (p.via (bend pre tr)).bind (fun a => .ret (f a)) =
      (p.serve (fun x tr => (·, tr) <$> bend pre tr x) tr).bind fun r => .ret (f r.1) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    simp only [Prog.via, Prog.serve, bend]
    split_ifs
    · exact congrArg _ (funext fun y => congrArg _ (funext fun r => ih r))
    · exact congrArg _ (funext fun r => ih r)
theorem bend_own {α σ : Type} (h : (x : Bytes) → σ → P (Out × σ)) (p : P α) (s : σ) :
    Law.Own (fun _ => true) (fun _ => true) h p s 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact fun r => ih r
theorem bareQuantum : BareQuantum := by
  intro pre A q d h hA
  have := (Lifting.serve _ _ _ _ _ _ _ _ A (bendCode pre) (fun _ => true) (fun _ => true) q d h 1 0 0
    (fun j => ⟨le_rfl, fun r => bend_own _ _ _⟩) (fun r s => trivial)).1 2 hA fun x s _ => ⟨bend pre s x, by
      unfold bend; split_ifs
      · exact ⟨rfl, by omega, fun y => ⟨rfl, by omega, fun _ => trivial⟩⟩
      · exact ⟨rfl, by omega, fun _ => trivial⟩, rfl⟩
  have e : ∀ p j, toMessage pre p j = (bendCode pre).run p j := fun p j =>
    congrArg (Prog.ask _) (funext fun o => bend_still pre (take 64 o) (fun a : Dig × Sig => (pre ++ List.ofFn a.1, a.2)) (p j))
  exact ⟨bendCode pre, e, this.1, fun j => e _ j ▸ this.2 j⟩
theorem bareSizes : BareSizes := by
  have a : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have b : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  simp only [BareSizes, Gains.counted, Gains.quantum]
  refine ⟨by norm_num, fun _ => ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; refine le_trans ?_ (mul_le_mul_of_nonneg_right a (by positivity)); norm_num
  · rw [div_le_iff₀ (by positivity)]; refine le_trans (mul_le_mul_of_nonneg_right b (by positivity)) ?_; norm_num
  · rw [le_div_iff₀ (by positivity)]; refine le_trans ?_ (mul_le_mul_of_nonneg_right a (by positivity)); norm_num
end Quantum.Lifting
