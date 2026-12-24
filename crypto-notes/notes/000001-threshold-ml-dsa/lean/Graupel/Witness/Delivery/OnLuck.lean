import Graupel.Witness.Delivery.OnLuckSpec
import Graupel.Proof.OnLuckKept
import Graupel.Witness.Delivery.Blind
noncomputable section
namespace Graupel.Luck
open Classical Finset Function Common Graupel.Live Graupel.Control
theorem prfAloneOnLuck : PrfAloneOnLuck := by
  have o := KeptSide.onLuck Filter.rate
  obtain ⟨E, all, right, alike⟩ := Every.everyBlock
  refine ⟨E, right, alike, fun _ _ _ _ _ => all _, fun F msg => ?_⟩
  have k := o.1.2.2.1 E F 2 2 ∅ ⟨{0, 1}, 0⟩ {0} msg (by simp) (by decide) (by decide) (by simp)
    (by intro a m; rw [mem_singleton.1 m]; show 0 < 7 * (0 + 1); omega) (2 ^ (-990 : ℝ)) 0 (by omega) (by decide) (by simp) (by positivity) right
    alike fun _ _ _ _ _ => all _
  have one : batchPasses E ⟨{0, 1}, 0⟩ = 1 :=
    (batchPasses_const True fun _ _ => iff_true_intro fun _ _ => all _).trans (by simp)
  rw [(all_pass E all _ _).1, (all_pass E all _ 0).2, one] at k
  simpa only [Pi.zero_apply, sub_zero, mul_one] using k
theorem passing_all {E : Evaluator} (all : ∀ b, E.passes b) : Passing E (fun _ => True) 1 0 := ⟨zero_le_one, le_rfl, by
      rw [ENNReal.ofReal_one]; exact ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun _ _ => trivial).ge,
    le_of_eq_of_le ((PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun _ _ h => h.2 (all _))) zero_le⟩
/-- For an evaluator that passes each block and is right for nearly all keys, some PRF gives luck. -/
theorem some_luck {E : Evaluator} (all : ∀ b, E.passes b) (right : E.Correct (2 ^ (-990 : ℝ))) (hash T N C t I msg)
    (few : #C < T) (many : T ≤ #t.signers) (most : N ≤ 128) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty)
    (has : ∀ a ∈ I, t.Has a) : ∃ prf, 1 / 50000 ≤ luck (E := E) ⟨hash, prf⟩ T N C t I msg := by
  obtain ⟨a, mem⟩ := any
  have passing := passing_all all
  let F : Primitives E := ⟨hash, fun _ x => x.dist.support_nonempty.some⟩
  have g := Filter.rate
  have ideal : IdealLess 128 (1 / 45000) 0 := ideal_outright.2.2.2.2.mono (by have : 0.035 ≤ filterRate := g; linarith)
  have card : #t.signers ≤ 128 := (card_le_univ _).trans_eq (Fintype.card_fin 128)
  have none : #(∅ : Finset Party) < T := by rw [card_empty]; omega
  have every (j) (m : j ∈ t.signers) : j.val < N ∧ j ∉ (∅ : Finset Party) := ⟨(good j m).1, notMem_empty j⟩
  obtain ⟨f, k⟩ := Some.some_prf F T N C t I msg a fun j m => (good j m).2
  have s := Quiet.soundX E F T N ∅ t I msg none many every ⟨a, mem⟩ has a most card mem
  have ti := tiedOn E F T N ∅ t I msg none many every ⟨a, mem⟩ has _ (fun _ => True) 1 0 a most mem (by positivity) right passing
  have id := ideal (tester E fun _ => True) t 1 a (card_pos.1 (by omega)) card (has a mem) passing.streamed
  have e₂ : genIdeal (tester E fun _ => True) t a - advGeneratorOn (fun _ => True) t a ≤ genReal (tester E fun _ => True) t a :=
    below_of_abs (le_refl (advGeneratorOn (fun _ => True) t a))
  have small {e : ℝ} (h : e ≤ -30) : (2 : ℝ) ^ e ≤ 2 ^ (-30 : ℤ) := by
    rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast h)
  have z := small (e := -990) (by norm_num)
  have u := (Uniform.oneBlock (fun _ => True) t a).trans (small (by norm_num))
  refine ⟨f, le_trans ?_ (s.trans k)⟩
  simp only [one_pow, mul_one, mul_zero, Pi.zero_apply] at id ti
  generalize (2 : ℝ) ^ (-990 : ℝ) = z' at z ti
  norm_num at z u id ti ⊢
  linarith
theorem luckMet : LuckMet := by
  obtain ⟨E₀, all₀, right₀, alike₀⟩ := Every.everyBlock
  obtain ⟨E, all, right, alike, kept⟩ : ∃ E : Evaluator, (∀ b, E.passes b) ∧ E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike ∧
      ∀ T, Injective (E.eval T) := ⟨keeping E₀, fun b => all₀ b.1,
    ((Keeping.unchanged E₀ ⟨fun _ => 0, fun _ x => x.dist.support_nonempty.some⟩).2.1 _).2 right₀, keeping_alike alike₀,
    fun _ _ _ h => congrArg Prod.snd h⟩
  exact ⟨E, right, alike, passing_all all, fun _ _ _ _ _ => all _, kept, some_luck all right⟩
end Graupel.Luck
