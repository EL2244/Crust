import Rime.Mldsa87.Masked.Proof.Figures.Check
import Rime.Mldsa87.Masked.Proof.Sib
import Rime.Proof.Figures.PickBase
import Rime.Proof.Lemmas.Gaussian.RsdEnProb
open Common
set_option maxRecDepth 8000
namespace Rime.Mldsa87.MaskedForm.Constants
open Classical Finset Shared.Games Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball card_ball)
open scoped ENNReal
open Rime.Constants (avg_map avg_mono avg_add avg_sum avg_prod avg_coord chance_eq chance_map chance_add_not)
theorem choose_admissible {hidden t C c m} (h : choose hidden t C c = some m) : admissible (c m) = true :=
  (List.mem_filter.1 (least_spec _ h).1).2
theorem choose_eq_none {hidden t C c} : choose hidden t C c = none ↔ ∀ m, admissible (c m) = false := by
  unfold choose; rw [least_eq_none]; simp [List.filter_eq_nil_iff]
variable {g : Table}
theorem card_pos : (0 : ℝ) < (Nat.choose 256 60 : ℝ) * 2 ^ 60 := by
  have : (0 : ℝ) < Nat.choose 256 60 := by exact_mod_cast Nat.choose_pos (by norm_num)
  positivity
theorem card_cast : ((#(ball 60) : ℕ) : ℝ) = (Nat.choose 256 60 : ℝ) * 2 ^ 60 := by
  rw [card_ball, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
theorem avg_drawn (hg : EvenTable g) (s : Finset Challenge) (hs : s ⊆ ball 60) (f : Challenge → ℝ≥0∞) :
    avg (drawn g) (fun c => if c ∈ s then f c else 0) ≤ .ofReal (1 + 2 ^ (-74 : ℤ)) * ((∑ c ∈ s, f c) / #(ball 60)) := by
  rw [avg, tsum_eq_sum (s := s) fun c hc => by simp [hc], ENNReal.div_eq_inv_mul, ← mul_assoc, mul_sum]
  refine sum_le_sum fun c hc => ?_
  rw [if_pos hc]
  refine mul_le_mul_left ((hg.1 c (mem_ball.1 (hs hc)).2).trans (le_of_eq ?_)) _
  rw [ENNReal.ofReal_div_of_pos card_pos, ← card_cast, ENNReal.ofReal_natCast, div_eq_mul_inv]
theorem refused (hg : EvenTable g) : chance (drawn g) (¬ admissible ·) ≤ .ofReal 0.5801 := by
  set s := (ball 60).filter fun c => ¬ Adm 3042 c with hs
  have h1 : chance (drawn g) (¬ admissible ·) ≤ chance (drawn g) (fun c => #{k | c k ≠ 0} ≠ 60) +
      avg (drawn g) (fun c => if c ∈ s then 1 else 0) := by
    simp only [chance_eq, drawn, avg_map, ← avg_add]
    refine avg_mono fun x => ?_
    by_cases ha : admissible (sampleInBall (g x))
    · simp [ha]
    by_cases hw : #{k | sampleInBall (g x) k ≠ 0} = 60
    · have hb : sampleInBall (g x) ∈ ball 60 := mem_ball.2 ⟨Sib.trit _, hw⟩
      have : sampleInBall (g x) ∈ s := mem_filter.2 ⟨hb, fun h => ha ((admissible_iff _).2 ⟨hb, h⟩)⟩
      simp [this, ha]
    · rw [if_pos ha, if_pos hw]; exact le_self_add
  have h2 := avg_drawn hg s (filter_subset _ _) fun _ => 1
  have h3 : (#s : ℝ) ≤ (1 - 0.420) * #(ball 60) := admProb87
  have hc : (0 : ℝ) < #(ball 60) := card_cast ▸ card_pos
  have h4 : ((∑ _c ∈ s, 1 : ℝ≥0∞) / #(ball 60)) ≤ .ofReal 0.58 := by
    rw [sum_const, nsmul_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast #(ball 60), ← ENNReal.ofReal_div_of_pos hc]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hc]; linarith
  refine h1.trans ((add_le_add hg.2 (h2.trans (mul_le_mul_right h4 _))).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
attribute [local irreducible] admissible sampleInBall ball choose
theorem picks (hg : EvenTable g) (hidden t C) : (∀ c, some c ∈ (pickLaw g hidden t C).support → Picked c) ∧
    .ofReal 0.987 ≤ chance (pickLaw g hidden t C) (·.isSome) ∧ ∀ f : Challenge → ℝ≥0∞, avg (pickLaw g hidden t C) (·.elim 0 f) ≤
      8 * .ofReal (1 + 2 ^ (-74 : ℤ)) * ((∑ c ∈ ball 60 with admissible c, f c) / #(ball 60)) := by
  refine ⟨fun c hc => ?_, ?_, fun f => ?_⟩
  · obtain ⟨x, -, hx⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hx
    have ha : admissible (sampleInBall (g (x j))) = true := choose_admissible (c := fun j => sampleInBall (g (x j))) hj
    exact ⟨⟨_, rfl⟩, ha⟩
  · have h1 : chance (pickLaw g hidden t C) (¬ ·.isSome) ≤ .ofReal 0.013 := by
      have e : chance (pickLaw g hidden t C) (¬ ·.isSome) = chance (drawn g) (¬ admissible ·) ^ 8 := by
        rw [pickLaw, chance_map, chance_eq, drawn, chance_map, chance_eq]
        have := avg_prod (ι := Fin 8) fun _ (b : B 64) => if ¬ admissible (sampleInBall (g b)) then (1 : ℝ≥0∞) else 0
        rw [prod_const, card_univ, Fintype.card_fin] at this
        refine Eq.trans (congrArg _ (funext fun x => ?_)) (this.trans (by congr!))
        rw [prod_boole]
        congr 1
        simp [choose_eq_none]
      rw [e]
      refine (pow_le_pow_left' (refused hg) 8).trans ?_
      rw [← ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have h2 := chance_add_not (pickLaw g hidden t C) (·.isSome)
    have h3 : ENNReal.ofReal 0.987 + .ofReal 0.013 = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]; norm_num
    refine (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (h3.trans_le ?_)
    rw [← h2]; exact add_le_add le_rfl h1
  · set s := (ball 60).filter fun c => admissible c with hs
    have h1 : avg (pickLaw g hidden t C) (·.elim 0 f) ≤
        ∑ _j : Fin 8, avg (drawn g) (fun c => if c ∈ s then f c else 0) := by
      rw [pickLaw, avg_map, drawn, avg_map]
      have e : ∀ j : Fin 8, avg (unif (B 64)) (fun b => if sampleInBall (g b) ∈ s then f (sampleInBall (g b)) else 0) =
          avg (unif (Fin 8 → B 64)) fun x => if sampleInBall (g (x j)) ∈ s then f (sampleInBall (g (x j))) else 0 :=
        fun j => (avg_coord j _).symm
      rw [sum_congr rfl fun j _ => e j, ← avg_sum]
      refine avg_mono fun x => ?_
      cases hj : choose hidden t C fun j => sampleInBall (g (x j)) with
      | none => simp
      | some j =>
        have ha : admissible (sampleInBall (g (x j))) = true := choose_admissible (c := fun j => sampleInBall (g (x j))) hj
        have hm : sampleInBall (g (x j)) ∈ s := mem_filter.2 ⟨((admissible_iff _).1 ha).1, ha⟩
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => if sampleInBall (g (x j)) ∈ s then
          f (sampleInBall (g (x j))) else 0) (fun _ _ => zero_le) (mem_univ j))
        simp [hm]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_right (avg_drawn hg s (filter_subset _ _) f) _)
end Rime.Mldsa87.MaskedForm.Constants
