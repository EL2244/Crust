import MoulinCores.Proof.Plan
import Common.Tools.GaussVec
import Common.Tools.Calls

/-! # The late signer's attempts are fresh, and its steps are light -/
noncomputable section
namespace MoulinCores.Close
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal
variable {p : Profile} {N : Counts}

/-- A vector that is uniform on 768 places or more takes each value with a chance of at most `2^-3072`. -/
theorem fill_rare (P : Place → Prop) [DecidablePred P] (base w₀ : High) (h : 768 ≤ #{i | ¬ P i}) :
    mean (unif High) (fun w => ind (w₀ = fun i => if P i then base i else w i)) ≤ .ofReal (bits 3072) := by
  have e1 (w : High) : ind (w₀ = fun i => if P i then base i else w i) ≤ ∏ i, ind (¬ P i → w i = w₀ i) := by
    by_cases e : w₀ = fun i => if P i then base i else w i
    · rw [prod_eq_one fun i _ => ind_pos fun hi => by rw [e]; simp [hi]]; exact ind_le_one _
    · rw [ind_neg e]; exact zero_le
  have e2 (i : Place) : mean (unif (ZMod 16)) (fun v => ind (¬ P i → v = w₀ i)) = if ¬ P i then 16⁻¹ else 1 := by
    by_cases hi : P i
    · simp [hi, ind]
    · simp only [hi, not_false_eq_true, forall_const, if_true, mean_ind_eq, unif_apply, ZMod.card]; norm_num
  have e3 : ENNReal.ofReal (bits 3072) = 16⁻¹ ^ 768 := by
    have : bits 3072 = (16⁻¹ : ℝ) ^ 768 := by
      rw [bits, show (-3072 : ℝ) = (-4 : ℝ) * (768 : ℕ) by norm_num, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      congr 1
      rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    rw [this, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  refine (mean_mono _ fun w _ => e1 w).trans ?_
  rw [unif_pi, Gauss.mean_each_prod (fun _ => unif (ZMod 16)) fun i v => ind (¬ P i → v = w₀ i)]
  simp only [e2]
  rw [prod_ite, prod_const_one, mul_one, prod_const, e3]
  exact pow_le_pow_of_le_one zero_le (by norm_num) h

/-- The draw of an attempt that is settled meets the caps. -/
theorem allow_fill (P : Place → Prop) [DecidablePred P] (base : High) (h : 768 ≤ #{i | ¬ P i}) {n : ℕ} (hn : n < N.tries) :
    (lateCaps N).Allow n ((fun w : High => ([fun i => if P i then base i else w i], fun i => if P i then base i else w i)) <$> unif High) := by
  refine ⟨hn, fun z hz => ?_, fun w₀ => ?_⟩
  · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact ⟨List.nodup_singleton _, le_rfl⟩
  · rw [← mean_ind_true, mean_map, mean_map']
    simp only [List.mem_singleton]
    exact fill_rare P base w₀ h

theorem only_plain {S α β : Type} (P : KeyOnly.Ask S → Prop) (f : α → β) (q : PMF α) :
    Only (R := Ask.Ans) P (f <$> sample q) := fun _ _ => trivial

theorem fresh : Fresh (late p N) (lateCaps N) fun _ => True := by
  intro key x s _
  show Only _ (lateStep N key x s)
  unfold lateStep
  dsimp only
  split_ifs with hx
  swap
  · trivial
  cases x with
  | key => trivial
  | settle a msg =>
    refine ⟨fun n hn => allow_fill (fun i => p.slot i ∈ s.seen.tops a) (s.arc a) hx.2.2.2 hn, fun r => ?_⟩
    rcases r with _ | ⟨o, w⟩
    · trivial
    · exact ⟨trivial, fun _ => trivial⟩
  | verdict a v =>
    dsimp only
    split_ifs
    · exact only_plain _ _ _
    · trivial
  | _ => exact only_plain _ _ _

theorem light : Light (late p N) 2 := by
  constructor
  · intro key x s
    show (lateStep N key x s).Calls _ 2
    unfold lateStep
    dsimp only
    split_ifs with hx
    swap
    · trivial
    cases x with
    | key => trivial
    | settle a msg =>
      refine ⟨by simp, fun r => ?_⟩
      rcases r with _ | ⟨o, w⟩
      · trivial
      · exact ⟨by simp, fun _ => trivial⟩
    | verdict a v =>
      dsimp only
      split_ifs
      · exact fun _ => trivial
      · trivial
    | _ => exact fun _ => trivial
  · intro k x s
    show (simulate N k x s).Calls _ 2 ∧ Leaves (·.1.2.length ≤ 2) (simulate N k x s)
    unfold simulate
    dsimp only
    split_ifs with hx
    swap
    · exact ⟨trivial, Nat.zero_le _⟩
    cases x with
    | round a J υ v => exact ⟨fun _ => ⟨by simp, fun _ _ _ => trivial⟩, fun _ _ _ _ => Nat.zero_le _⟩
    | settle a msg => exact ⟨fun _ => trivial, fun _ => one_le_two⟩
    | low a slots c =>
      dsimp only
      split_ifs
      · exact ⟨trivial, Nat.zero_le _⟩
      · exact ⟨fun _ => trivial, fun _ => Nat.zero_le _⟩
    | verdict a v =>
      dsimp only
      split_ifs
      · exact ⟨fun _ => trivial, fun _ => Nat.zero_le _⟩
      · exact ⟨trivial, Nat.zero_le _⟩
    | _ => exact ⟨fun _ => trivial, fun _ => Nat.zero_le _⟩

end MoulinCores.Close
