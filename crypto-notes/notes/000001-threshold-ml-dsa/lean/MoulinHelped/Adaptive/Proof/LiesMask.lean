import MoulinHelped.Adaptive.Proof.LiesMaskStep
/-! # The keys of the MACs are kept aside until a first miss -/
open Common.Hop MoulinMajority MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief
open scoped ENNReal
variable {G : Setup} {α : Type}
namespace Mask

/-- The states of the box that holds the keys, for all values of the keys and masks. -/
def family (z : Shade G) : PMF (Seen G) := (unif (Noise G)).map fun ν =>
  (veiled z.1.1 z.2.1 ν, z.1.2.1, z.1.2.2 || decide (¬ okAt z.2.2 ν))
omit [Bad] in
theorem mean_family (z : Shade G) (F : Seen G → ℝ≥0∞) (dead : ∀ b t, F (b, t, true) = 0) : avg (family z) F =
    avg (unif (Noise G)) fun ν => if z.1.2.2 = true ∨ ¬ okAt z.2.2 ν then 0 else F (veiled z.1.1 z.2.1 ν, z.1.2.1, false) := by
  rw [family, Up.mean_map]
  refine Up.mean_congr _ fun ν _ => ?_
  split_ifs with h
  · rw [show (z.1.2.2 || decide (¬ okAt z.2.2 ν)) = true by simpa only [Bool.or_eq_true, decide_eq_true_eq] using h, dead]
  · rw [show (z.1.2.2 || decide (¬ okAt z.2.2 ν)) = false from Bool.eq_false_iff.2 fun e => h (by simpa only [Bool.or_eq_true, decide_eq_true_eq] using e)]
omit [Bad] in
theorem watch_dead {h : Host G} {bad} (x) (s : Seen G) (d : s.2.2 = true) : ∀ r ∈ (watch h bad x s).support, r.2.2.2 = true := fun r hr => by
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact (Bool.or_eq_true ..).mpr (.inl d)
theorem shade_truth (x) (z : Shade G) : ∀ r ∈ (shade x z).support, r.2.1.2.1 = learn z.1.2.1 x ∧ (z.1.2.2 = true → r.2.1.2.2 = true) := by
  intro r hr
  rcases x with no | c
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨rfl, id⟩
  · simp only [shade] at hr
    split_ifs at hr
    iterate 2
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨rfl, fun d => (Bool.or_eq_true ..).mpr (.inl d)⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨rfl, id⟩
theorem family_step {l} {z : Shade G} (I : Inv l z) {x} (o : Ok l x) (F : Option Vals × Seen G → ℝ≥0∞) (dead : ∀ r b t, F (r, b, t, true) = 0) :
    avg (family z) (fun s => avg (watch boxR Breaks x s) F) = avg (shade x z) fun r => avg (family r.2) fun s => F (r.1, s) := by
  rw [mean_family _ _ fun b t => le_zero_iff.1 (Up.mean_le _ fun r hr => by
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact (dead ..).le),
    Up.mean_congr (shade x z) fun r hr => (mean_family r.2 _ (dead r.1)).trans (by rw [(shade_truth x z r hr).1])]
  obtain ⟨⟨b, t, fl⟩, g, ok⟩ := z
  cases fl
  swap
  · simp only [true_or, if_true, Up.mean_const]
    exact ((Up.mean_congr _ fun r hr => by simp only [(shade_truth x _ r hr).2 rfl, true_or, if_true, Up.mean_const]).trans (Up.mean_const ..)).symm
  refine Eq.trans (Up.mean_congr _ fun ν _ => ?_) (step I.facts I.kept I.free o fun r => F (r.1, r.2, learn t x, false))
  dsimp only
  rw [watch, Up.mean_map]
  by_cases h1 : okAt ok ν
  · by_cases h2 : Breaks (veiled b g ν) t x
    · simp only [h1, h2, decide_true, Bool.or_true, dead, Up.mean_const, or_true, if_true, ite_self]
    · simp only [h1, h2, decide_false, Bool.or_false, Bool.false_eq_true, not_true, or_self, if_false]
  · rw [if_pos (.inr h1), if_pos (.inl h1)]

def first : Shade G := (Seen.init, start, fun _ => True)
theorem inv_first : Inv ([] : Trail G) first :=
  ⟨Facts.start, fun _ h => (nomatch h), fun _ _ _ => Iff.rfl, fun _ => add_le_of_nonpos_left (Up.mean_le _ fun _ _ => (if_pos trivial).le)⟩
theorem kept (l : Trail G) (z : Shade G) (x) (I : Inv l z) (o : Rule l x) :
    ∀ r ∈ (shade x z).support, Fits x r.1 ∧ Inv ((x, r.1.isSome) :: l) r.2 := keep I o.1
variable {A : Caller G α} {fc : α → Option (Call G)}
theorem clean_real (N : Names A fc) (pay : α → Brief.Box G → Truth G → ℝ≥0∞) : clean boxR Breaks pay A = Hop.val shade (fun a z =>
    avg (unif (Noise G)) fun ν => if z.1.2.2 = true ∨ ¬ okAt z.2.2 ν then 0 else pay a (veiled z.1.1 z.2.1 ν) z.1.2.1) A first := by
  have := val_family_live (P := Rule) (h := watch boxR Breaks) (h' := shade) (fin := fun a z => if z.2.2 then 0 else pay a z.1 z.2.1)
    family Inv (·.2.2 = true) (val_fixed 0 _ (fun _ _ d => if_pos d) watch_dead) kept
    (fun l z x F I o dead => family_step I o.1 F fun r b t => dead r _ rfl) A [] first (ruled_of A [] N) inv_first
  have e : family (first : Shade G) = (unif (Noise G)).map fun _ => Seen.init := by
    simp only [family, first, okAt, not_true, decide_false, Bool.or_false]; rfl
  rw [e, Up.mean_map, Up.mean_const] at this
  refine this.trans (congrArg (fun f => Hop.val shade f A first) (funext₂ fun a z => ?_))
  rw [mean_family z _ fun _ _ => rfl]; rfl
theorem clean_ideal (pay : α → Brief.Box G → Truth G → ℝ≥0∞) (A : Caller G α) :
    clean boxI Passes pay A = Hop.val shade (fun a z => if z.1.2.2 then 0 else pay a z.1.1 z.1.2.1) A first := by
  suffices ∀ z : Shade G, Hop.val (watch boxI Passes) (fun a z => if z.2.2 then 0 else pay a z.1 z.2.1) A z.1 =
    Hop.val shade (fun a z => if z.1.2.2 then 0 else pay a z.1.1 z.1.2.1) A z from this first
  induction A with
  | ret a => intro z; rw [val_ret, val_ret]
  | draw q k ih => intro z; simp only [val_draw, ih]
  | ask x k ih => intro z; rw [val_ask, val_ask, ← shade_mean]; simp only [ih]
omit [Bad] in
theorem budget_half (h : G.maxRuns ≤ 2 ^ 168) : budget G start ≤ 2⁻¹ := by
  have c4 : 2 ^ 175 ≤ Fintype.card K := by rw [card_F4]; decide +kernel
  have c8 : 2 ^ 175 ≤ Fintype.card MacField.Kq := by rw [MacField.card_F8]; norm_num [q]
  have h4 : (Fintype.card K : ℝ≥0∞)⁻¹ ≤ (2 ^ 175)⁻¹ := ENNReal.inv_le_inv.2 (by exact_mod_cast c4)
  have h8 : (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹ ≤ (2 ^ 175)⁻¹ := ENNReal.inv_le_inv.2 (by exact_mod_cast c8)
  have n : ((G.maxRuns * 32 : ℕ) : ℝ≥0∞) ≤ 2 ^ 173 := by exact_mod_cast (by omega : G.maxRuns * 32 ≤ 2 ^ 173)
  unfold budget grid
  rw [show start.three = ∅ from rfl, show start.two = ∅ from rfl, Finset.sdiff_empty, card_product, card_range, card_range]
  refine (add_le_add (mul_le_mul' n h4) (mul_le_mul' n h8)).trans (le_of_eq ?_)
  rw [← two_mul, ← mul_assoc, ← pow_succ', show (2 : ℝ≥0∞) ^ 175 = 2 ^ 174 * 2 from pow_succ _ _,
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
end Mask
open Mask

theorem masksBoth : MasksBoth := by
  intro G α A fc small N
  refine ⟨?_, fun w => ?_⟩
  · rw [clean_real N, clean_ideal]
    refine val_obeys_le Inv kept (fun a l z I E => ?_) A [] first N inv_first
    obtain ⟨⟨b, t, fl⟩, g, ok⟩ := z
    cases fl
    swap
    · simp only [true_or, if_true, Up.mean_const]; exact le_rfl
    rcases e : fc a with _ | c
    · exact Up.mean_le _ fun ν _ => by simp
    have rare := slips_rare I.facts (E c e).1 I.kept
    refine le_trans (Up.mean_mono _ fun ν _ => ?_) ((Up.mean_add ..).trans_le (add_le_add rare (Up.mean_const ..).le))
    dsimp only
    by_cases h : ∃ c' ∈ some c, Beats (veiled b g ν) t c'
    · obtain ⟨_, ⟨⟩, hold, s | s⟩ := h
      · rw [if_pos s]; exact le_trans (by split_ifs <;> simp) le_self_add
      · rw [if_pos (show Passes b t (.inr c) from ⟨hold, s⟩)]; exact le_trans (by split_ifs <;> simp) le_add_self
    · rw [if_neg h, ite_self]; exact zero_le
  · rw [clean_real N, clean_ideal, ← val_mul]
    refine val_obeys_le Inv kept (fun a l z I _ => ?_) A [] first N inv_first
    obtain ⟨⟨b, t, fl⟩, g, ok⟩ := z
    cases fl
    swap
    · exact zero_le
    have risky : risk G ok ≤ 2⁻¹ := le_self_add.trans ((I.room rfl).trans (budget_half small))
    have one : avg (unif (Noise G)) (fun ν => if okAt ok ν then 1 else 0) + risk G ok = 1 := by
      rw [risk, ← Up.mean_add]
      exact (Up.mean_congr _ fun ν _ => by split_ifs <;> simp).trans (Up.mean_const ..)
    have half : 2⁻¹ ≤ avg (unif (Noise G)) (fun ν => if okAt ok ν then 1 else 0) :=
      (ENNReal.add_le_add_iff_right (by simp)).1 ((ENNReal.inv_two_add_inv_two.trans one.symm).trans_le (add_le_add_right risky _))
    calc _ = 2 * (w a * 2⁻¹) := by
          rw [mul_comm (w a), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]; rfl
      _ ≤ 2 * (w a * _) := mul_le_mul_right (mul_le_mul_right half _) _
      _ = _ := by
          rw [← Up.mean_mul]
          refine congrArg _ (Up.mean_congr _ fun ν _ => ?_)
          by_cases h : okAt ok ν <;> simp [h]
end MoulinHelped.Adaptive.Liar
