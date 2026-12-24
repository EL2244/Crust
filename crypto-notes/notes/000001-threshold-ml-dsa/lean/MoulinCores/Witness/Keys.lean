import MoulinCores.Witness.Rates
import MoulinCores.Witness.Rows
import MoulinCores.Proof.Matrices
import MoulinCores.Proof.Hash.Ruled

/-! # Good keys and admitted challenges exist, and the premises on honest runs can be met -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Classical
open Finset hiding image
open scoped ENNReal

theorem bad_keys : mean (ideal Stock.key) (fun key => ind ¬ GoodKey key) ≤ .ofReal 0.4 := by
  have a : mean (ideal Stock.key) (fun key => ind ¬ KeyTest key.2.1) ≤ .ofReal 0.3993 := by
    simp only [ideal, mean_bind', mean_pure', mean_const]; rw [mean_ind]; exact keyFails
  have b := Hash.bad_matrices goodMatrices
  rw [AllLive.Proof.Tab.half_pow] at b
  have u := mean_ind_or_le (ideal Stock.key) (fun key => ¬ Good key.1.2) fun key => ¬ KeyTest key.2.1
  refine le_trans (mean_ind_mono _ fun key hkey h => ?_) (u.trans ((add_le_add b a).trans ?_))
  · have s : key.2 ∈ Stock.key.support := by
      simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
      obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
    by_contra c
    exact h ⟨not_not.1 (not_or.1 c).1, (Stock.key_short s).1, (Stock.key_short s).2, not_not.1 (not_or.1 c).2⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **At least 0.6 of the keys are good:** the matrix has even cosets, and the key is short and passes its test. -/
theorem goodKeys : .ofReal 0.6 ≤ (ideal Stock.key).toOuterMeasure {key | GoodKey key} :=
  (ENNReal.ofReal_le_ofReal (by norm_num)).trans (rest_le _ GoodKey (by norm_num) ((mean_ind _ _).symm.le.trans bad_keys))

/-- **A good key with two nonzero parts exists.** -/
theorem goodKey : ∃ key : Key, GoodKey key ∧ key.2.1 ≠ 0 ∧ key.2.2 ≠ 0 := by
  by_contra c
  have a : mean (ideal Stock.key) (fun key => ind (key.2.1 0 = 0)) ≤ .ofReal (1 / 9) := by
    simp only [ideal, mean_bind', mean_pure', mean_const]; rw [mean_ind]; exact partZero.1
  have b : mean (ideal Stock.key) (fun key => ind (key.2.2 0 = 0)) ≤ .ofReal (1 / 9) := by
    simp only [ideal, mean_bind', mean_pure', mean_const]; rw [mean_ind]; exact partZero.2
  have g := goodKeys
  rw [← mean_ind] at g
  have := g.trans ((mean_ind_mono _ (E' := fun key => key.2.1 0 = 0 ∨ key.2.2 0 = 0) fun key _ h => by
    by_contra n
    exact c ⟨key, h, fun e => n (.inl (congrFun e 0)), fun e => n (.inr (congrFun e 0))⟩).trans
      ((mean_ind_or_le _ _ _).trans (add_le_add a b)))
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this

/-- **Some answer of the hash gives an admitted challenge with 49 nonzero coefficients.** -/
theorem admitted : ∃ o : Out, sampleInBall o ∈ Ball ∧ Admitted (sampleInBall o) := by
  by_contra c
  have := challengesPass
  rw [← mean_ind, (mean_ind_eq_zero _ _).2 fun o _ h => c ⟨o, h⟩, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  norm_num at this

/-- Points whose factors sum to one over a crew. -/
theorem points_exist {p : Profile} (ok : p.Ok) (c : p.Crew) : ∃ s : Split p, ∑ j ∈ p.signers c, s.unit j = 1 := by
  obtain ⟨j, hj⟩ : (p.signers c).Nonempty := card_pos.1 (by have := ok.sizes.2.2 c; have := ok.sizes.1; omega)
  exact ⟨⟨fun l => if l = j then 1 else 0, 0⟩, by simp [hj]⟩

/-- **The premises on honest runs can be met on both rows,** for each crew and message, by a good key with nonzero parts and a function in place
of the hash whose challenges are admitted and have 49 nonzero coefficients. -/
theorem runs_met : ∀ p ∈ [alone, inRuns], Nonempty p.Crew ∧ ∀ (c : p.Crew) (N : Counts), 1 ≤ N.tries → 1 ≤ N.tests →
    ∃ (key : Key) (H : Bytes → Out) (v : Choices p), v.crew = c ∧ Runs key N v ∧ GoodKey key ∧ key.2.1 ≠ 0 ∧ key.2.2 ≠ 0 ∧
      (∀ i, ∃ x, p.Inside i x) ∧ 5 ≤ p.r ∧ p.r ≤ 13 ∧ ∀ y, sampleInBall (H y) ∈ Ball ∧ Admitted (sampleInBall (H y)) := by
  intro p hp
  have ok : p.Ok := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [alone_ok, inRuns_ok]
  refine ⟨?_, fun c N t t' => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [⟨⟨univ.filter fun j : Fin 25 => j.val < 13, by decide⟩⟩, ⟨⟨univ.filter fun j : Fin 25 => j.val < 17, by decide⟩⟩]
  · obtain ⟨key, g, n1, n2⟩ := goodKey
    obtain ⟨o, ho⟩ := admitted
    obtain ⟨s, hs⟩ := points_exist ok c
    obtain ⟨w, r1, r2, -⟩ := room p hp
    exact ⟨key, fun _ => o, ⟨c, 0, 0, s, default⟩, rfl, ⟨ok, t, t', hs, g.2.1, g.2.2.1, g.2.2.2⟩, g, n1, n2, w, r1, r2, fun _ => ho⟩

end MoulinCores.Witness
