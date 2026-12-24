import Glaze.Anchor.Proof.ImageFigures
/-! # Short images: where they exist for every matrix, and that the event can go both ways -/
noncomputable section
namespace Glaze.Anchor.Witness
open Common Classical Finset Real Split
open Glaze.Lasting (chance)
open Glaze.Samples (Q)

/-- Pigeonholes: if boxes of side `s` are fewer than vectors, two vectors have images in one box. -/
theorem boxes {p : ℕ} [NeZero p] {m k s : ℕ} (hs : 0 < s) (h : (p / s + 1) ^ m < p ^ k)
    (A : Fin m → Fin k → Fin 256 → ZMod p) : ∃ ξ ≠ 0, sqLen (act A ξ) ≤ m * 256 * s ^ 2 := by
  obtain ⟨v, w, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (α := Vec k (ZMod p)) (β := Vec m (Fin (p / s + 1)))
    (fun v i => ⟨(act A v i).val / s, Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt _).le)⟩) (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]
      exact Nat.pow_lt_pow_left h (by norm_num))
  refine ⟨v - w, sub_ne_zero.2 ne, ?_⟩
  have one : ∀ i, (act A (v - w) i).valMinAbs ^ 2 ≤ (s : ℤ) ^ 2 := fun i => by
    have h1 : (act A v i).val / s = (act A w i).val / s := congrArg Fin.val (congrFun e i)
    have h2 := ZMod.natAbs_min_of_le_div_two p (act A (v - w) i).valMinAbs ((act A v i).val - (act A w i).val)
      (by simp [act_sub]) (ZMod.natAbs_valMinAbs_le _)
    have h3 := Nat.div_add_mod (act A v i).val s
    have h4 := Nat.div_add_mod (act A w i).val s
    have h5 := Nat.mod_lt (act A v i).val hs
    have h6 := Nat.mod_lt (act A w i).val hs
    rw [h1] at h3
    rw [sq_le_sq, Int.abs_natCast, Int.abs_eq_natAbs]
    omega
  refine (sum_le_sum fun i _ => one i).trans (le_of_eq ?_)
  simp

theorem short_of_boxes {m k s : ℕ} {B : ℝ} (hs : 0 < s) (h : (Q / s + 1) ^ m < Q ^ k) (h0 : 0 ≤ B)
    (hB : (m * 256 * s ^ 2 : ℝ) ≤ B ^ 2) (A : Rows m k) : ShortImage m k B A := by
  obtain ⟨ξ, ne, l⟩ := boxes hs h A
  exact ⟨ξ, ne, (length_le_iff _ h0).2 (le_trans (by exact_mod_cast l) hB)⟩

theorem ShortImage.mono {m k : ℕ} {B B' : ℝ} {A : Rows m k} (h : ShortImage m k B A) (l : B ≤ B') : ShortImage m k B' A :=
  h.imp fun _ e => ⟨e.1, e.2.trans l⟩

theorem le_bound : (1356 * 2 ^ 62 : ℝ) ≤ 12 * X₀ + 108 * noise 69 := by
  have : 0 ≤ noise 69 := sqrt_nonneg _
  rw [X₀]; linarith

/-- Control: with 63 rows in place of 69, every matrix has a short image. -/
theorem fewer_rows (A : Rows 63 32) : ShortImage 63 32 (12 * X₀ + 108 * noise 69) A :=
  ShortImage.mono (short_of_boxes (s := 10 * 2 ^ 62) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) A) le_bound

/-- Control: with 35 columns in place of 32, every matrix of 69 rows has a short image. -/
theorem more_columns (A : Rows 69 35) : ShortImage 69 35 (12 * X₀ + 108 * noise 69) A :=
  ShortImage.mono (short_of_boxes (s := 10 * 2 ^ 62) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) A) le_bound

/-- Control: at the length `2^78` every matrix of 69 rows and 32 columns has a short image. -/
theorem longer (A : Rows 69 32) : ShortImage 69 32 (2 ^ 78) A :=
  short_of_boxes (s := 15 * 2 ^ 67) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) A

/-- Witness: at the numbers of the lemma the zero matrix has a short image, and some matrix has none. -/
theorem both_occur : ShortImage 69 32 (12 * X₀ + 108 * noise 69) 0 ∧ ∃ A, ¬ ShortImage 69 32 (12 * X₀ + 108 * noise 69) A := by
  constructor
  · have := primeQ
    refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, by norm_num⟩), le_trans (b := 0) (le_of_eq ?_)
      (le_trans (by norm_num) le_bound)⟩
    rw [show app (0 : Rows 69 32) (fun _ => 1) = 0 from act_zero _]
    simp [length]
  · by_contra h
    have one : ∀ {α : Type} [Fintype α] [Nonempty α] (E : α → Prop), (∀ a, E a) → chance E = 1 := fun E hE => by
      rw [chance, filter_true_of_mem fun a _ => hE a, card_univ, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    have c := imageClaim
    rw [ImageClaim, one _ fun A => not_not.1 fun n => h ⟨A, n⟩] at c
    exact absurd c (not_le.2 (rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)))

end Glaze.Anchor.Witness
