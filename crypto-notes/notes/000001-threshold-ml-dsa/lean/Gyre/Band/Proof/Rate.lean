import Gyre.Band.Proof.Plan
import Gyre.Online.Proof.RateCount
import Gyre.Online.Proof.RateLoop
/-! # How often uniform values are accepted, and the first draw that is not -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {H : Bytes → Out} {t d : Vec 6 Fq} {mu : Bytes}

/-- The verdict, read from the view and the opened masks. -/
def Accepted (H : Bytes → Out) (t d : Vec 6 Fq) (mu : Bytes) (e : View × Option Opened) : Prop :=
  ∃ o ∈ e.2, Accepts d (scale (cOf H mu e.1.1) (low t)) e.1 o

theorem law_flat : law (flat (fixedHash H) t d mu) =
    (unif Masks).bind fun m => (unif View).map fun v => shown t (cOf H mu v.1) d v m := by
  unfold flat
  rw [law_bind, law_sample]
  refine congrArg _ (funext fun m => ?_)
  rw [law_bind, law_sample]
  refine congrArg _ (funext fun v => ?_)
  simp only [challengeOf_fixed, pure_bind, law_pure]
  rfl

theorem val_sub {x : Fq} {n : ℕ} (h : n ≤ x.val) : (x - (n : Fq)).val = x.val - n := by
  have hx := ZMod.val_lt x
  have : x - (n : Fq) = ((x.val - n : ℕ) : Fq) := by rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
  rw [this, ZMod.val_cast_of_lt (by omega)]

theorem offset_gt (d : Fq) : -256 < offset d := by
  have := ZMod.val_lt d
  unfold offset
  unfold q at *
  omega

theorem verdict_range {d : Fq} {w : ZMod 16} {e x : ℤ} (h : verdict d w e x ≠ none) :
    0 ≤ x ∧ 3024 ≤ x + w.val ∧ x + w.val < 8377152 := by
  have := offset_gt d
  unfold verdict at h
  dsimp only at h
  split_ifs at h with c
  · obtain ⟨c1, -, c3⟩ := c
    rw [abs_lt] at c3
    omega
  · obtain ⟨c1, -, c3⟩ := c
    rw [abs_lt] at c3
    omega
  · exact absurd rfl h

/-- An accepted draw passes both range tests with all of its masks removed. -/
theorem accepted_ranges {e : Vec 6 ℤ} {v : View} {m : Masks} (h : ∃ o ∈ opened d e v m, Accepts d e v o) :
    (∀ i, 8 * 196 ≤ (v.2.1 i - 8 * ((m.1 i).val : Fq)).val ∧ (v.2.1 i - 8 * ((m.1 i).val : Fq)).val < q - 8 * 196) ∧
    ∀ k, 3024 ≤ (v.2.2 k - 16 * ((m.2 k).val : Fq)).val + (v.1 k).val ∧
      (v.2.2 k - 16 * ((m.2 k).val : Fq)).val + (v.1 k).val < 8377152 := by
  obtain ⟨o, ho, h1, h2, -⟩ := h
  unfold opened at ho
  split_ifs at ho
  swap; · exact absurd ho (by simp)
  obtain rfl := Option.some.inj ho
  refine ⟨fun i => ?_, fun k => ?_⟩
  · have := h1 i
    by_cases b : i ∈ bandZ v
    · simp only [b, if_true, Option.getD_some, Inside] at this
      unfold q at *
      omega
    · simp only [bandZ, mem_filter, mem_univ, true_and, not_not] at b
      obtain ⟨⟨b1, -⟩, -, b2⟩ := b
      have hm := (m.1 i).2
      rw [show (8 : Fq) * ((m.1 i).val : Fq) = ((8 * (m.1 i).val : ℕ) : Fq) by push_cast; rfl, val_sub (by omega)]
      unfold q at *
      omega
  · have := h2 k
    by_cases b : k ∈ bandR d e v
    · simp only [b, if_true, Option.getD_some] at this
      have := verdict_range this
      omega
    · simp only [bandR, mem_filter, mem_univ, true_and, not_not] at b
      obtain ⟨b, b1, b2⟩ := b
      have r1 := verdict_range (b1 ▸ Option.some_ne_none b)
      have r2 := verdict_range (b2 ▸ Option.some_ne_none b)
      have hm := (m.2 k).2
      rw [show (16 : Fq) * ((m.2 k).val : Fq) = ((16 * (m.2 k).val : ℕ) : Fq) by push_cast; rfl, val_sub (by omega)]
      omega

theorem low_window (w : ZMod 16) : mean (unif Fq) (fun x => ind (3024 ≤ x.val + w.val ∧ x.val + w.val < 8377152)) =
    (8374128 : ℕ) / (q : ℕ) := by
  have hw : w.val < 16 := ZMod.val_lt w
  rw [count_mean_unif_ind, ZMod.card, card_val_Ico (a := 3024 - w.val) (b := 8377152 - w.val) (by unfold q; omega)
    fun _ => by omega, show 8377152 - w.val - (3024 - w.val) = 8374128 by omega]

set_option exponentiation.threshold 2000 in
theorem flatRate_real : ((8377281 : ℝ) / q) ^ 1280 * ((8374128 : ℝ) / q) ^ 1536 ≤ 1956 / 10000 := by
  have : 8377281 ^ 1280 * 8374128 ^ 1536 * 10000 ≤ 1956 * (8380417 ^ 1280 * 8380417 ^ 1536) := by decide +kernel
  rw [div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast this

theorem unif_vec (n : ℕ) : unif (Vec n Fq) = each (n * 256) fun _ => unif Fq := (Ladder.each_unif ..).symm

/-- The chance that a uniform draw is accepted. -/
def flatRate (H : Bytes → Out) (t d : Vec 6 Fq) (mu : Bytes) : ℝ≥0∞ :=
  mean (law (flat (fixedHash H) t d mu)) fun x => ind (x.2.2 ≠ none)

theorem flatRate_le : flatRate H t d mu ≤ .ofReal (1956 / 10000) := by
  rw [flatRate, law_flat, mean_bind]
  refine mean_le _ fun m _ => ?_
  rw [mean_map]
  let E (i : Fin (5 * 256)) (x : Fq) : Prop :=
    8 * 196 ≤ (x - 8 * ((m.1 i).val : Fq)).val ∧ (x - 8 * ((m.1 i).val : Fq)).val < q - 8 * 196
  let F (w : ZMod 16) (k : Fin (6 * 256)) (x : Fq) : Prop :=
    3024 ≤ (x - 16 * ((m.2 k).val : Fq)).val + w.val ∧ (x - 16 * ((m.2 k).val : Fq)).val + w.val < 8377152
  have h1 : mean (unif (Vec 5 Fq)) (fun p => ind (∀ i, E i (p i))) = ((8377281 : ℕ) / (q : ℕ)) ^ 1280 := by
    rw [unif_vec, mean_each_all _ E]
    refine (prod_congr rfl fun i _ => (mean_unif_equiv (Equiv.subRight _) fun x : Fq =>
      ind (8 * 196 ≤ x.val ∧ x.val < q - 8 * 196)).trans psi_rate).trans ?_
    simp only [prod_const, card_univ, Fintype.card_fin]
  have h2 (w : Vec 6 (ZMod 16)) :
      mean (unif (Vec 6 Fq)) (fun p => ind (∀ k, F (w k) k (p k))) = ((8374128 : ℕ) / (q : ℕ)) ^ 1536 := by
    rw [unif_vec, mean_each_all _ fun k => F (w k) k]
    refine (prod_congr rfl fun k _ => (mean_unif_equiv (Equiv.subRight _) fun x : Fq =>
      ind (3024 ≤ x.val + (w k).val ∧ x.val + (w k).val < 8377152)).trans (low_window _)).trans ?_
    simp only [prod_const, card_univ, Fintype.card_fin]
  calc _ ≤ mean (unif View) fun v => ind (∀ i, E i (v.2.1 i)) * ind (∀ k, F (v.1 k) k (v.2.2 k)) :=
        mean_mono _ fun v _ => by
          rw [← ind_and]
          refine ind_mono fun h => accepted_ranges (d := d) (e := scale (cOf H mu v.1) (low t)) ?_
          by_contra c
          apply h
          simp only [shown]
          exact if_neg c
    _ = ((8377281 : ℕ) / (q : ℕ)) ^ 1280 * ((8374128 : ℕ) / (q : ℕ)) ^ 1536 := by
      rw [mean_unif_prod]
      refine (congrArg _ (funext fun w => ?_)).trans (mean_const _ _)
      rw [mean_unif_prod]
      simp only [mean_mul, h2, mean_mul_const, h1]
    _ ≤ _ := by
      have r (a b : ℕ) (hb : 0 < b) : ((a : ℝ≥0∞) / b) = .ofReal ((a : ℝ) / b) := by
        rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      rw [r _ _ (by norm_num [q]), r _ _ (by norm_num [q]), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_ofNat] using flatRate_real)

/-- The mean of `ψ` at the first draw that is not accepted, among `n`. -/
def atFirst (H : Bytes → Out) (t d : Vec 6 Fq) (mu : Bytes) (ψ : Shown → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  mean (law (firstSome ((fun x : Shown => if x.2.2 = none then some x else none) <$> flat (fixedHash H) t d mu) n))
    fun o => ψ (o.getD (0, none, none))

theorem atFirst_succ (ψ : Shown → ℝ≥0∞) (n : ℕ) : atFirst H t d mu ψ (n + 1) =
    mean (law (flat (fixedHash H) t d mu)) fun x => if x.2.2 = none then ψ x else atFirst H t d mu ψ n := by
  rw [atFirst, firstSome, law_bind, mean_bind, law_map, mean_map]
  refine congrArg _ (funext fun x => ?_)
  split_ifs
  · simp only [Option.elim_some, law_pure, mean_pure, Option.getD_some]
  · rfl

theorem atFirst_near {ψ : Shown → ℝ≥0∞} (hψ : ∀ x, ψ x ≤ 1) (n : ℕ) :
    atFirst H t d mu ψ (n + 1) ≤ atFirst H t d mu ψ n + flatRate H t d mu ^ n := by
  induction n with
  | zero => exact (mean_le_one _ fun _ => hψ _).trans (by rw [pow_zero]; exact le_add_self)
  | succ n ih =>
    rw [pow_succ']
    generalize flatRate H t d mu ^ n = e at ih ⊢
    rw [atFirst_succ ψ (n + 1)]
    conv_rhs => rw [atFirst_succ ψ n, flatRate, ← mean_mul_const, ← mean_add]
    refine mean_mono _ fun x _ => ?_
    split_ifs with h
    · exact le_self_add
    · rw [ind_pos h, one_mul]; exact ih

set_option exponentiation.threshold 400 in
theorem flatRate_pow : flatRate H t d mu ^ 128 ≤ .ofReal (1 / 2 ^ 301) := by
  refine (pow_le_pow_left' flatRate_le 128).trans ?_
  rw [← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end Gyre.Band
