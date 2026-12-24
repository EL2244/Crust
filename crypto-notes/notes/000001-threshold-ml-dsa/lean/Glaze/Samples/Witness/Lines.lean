import Glaze.Samples.Proof.Column

/-! # Lines and the column test at the numbers of proofs/glaze-lasting-samples.md, with controls -/

noncomputable section

namespace Glaze.Samples.Witness

open Finset
open Glaze.Lasting (chance chance_mono)
open scoped Classical

/-- Each sample has the form that the key reads, with `|f| ≤ 1/2`. -/
theorem form_exists (ce cm os : ℤ) (h : 0 < ce) : ∃ w₀ x : ℤ, cm - os = ce * w₀ + x ∧ 2 * |x| ≤ ce := by
  refine ⟨(cm - os + ce / 2) / ce, (cm - os + ce / 2) % ce - ce / 2, ?_, ?_⟩
  · have := Int.mul_ediv_add_emod (cm - os + ce / 2) ce
    linarith
  · have := Int.emod_nonneg (cm - os + ce / 2) h.ne'
    have := Int.emod_lt_of_pos (cm - os + ce / 2) h
    rcases abs_cases ((cm - os + ce / 2) % ce - ce / 2) with e | e <;> omega

/-- With small noise and a number `θ` inside the margin, all digits form one line, so the place is straight on all sets. -/
theorem honest_straight {p : ℕ} (a : Place p) (θ : Column → ℝ) (h : ∀ c, 1024 * |a.f| ≤ θ c ∧ θ c + 1024 * |a.f| < 1)
    (G : Column → Finset Digit) : a.Straight θ G a.w₀ := by
  have line : ∀ c L, a.Line (θ c) a.w₀ L := fun c L => ⟨0, fun δ _ => by
    have h1 : (-1024 : ℝ) ≤ dig δ := by exact_mod_cast (dig_mem δ).1
    have h2 : (dig δ : ℝ) ≤ 1024 := by exact_mod_cast (dig_mem δ).2.le
    have h3 : |dig δ * a.f| ≤ 1024 * |a.f| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨h1, h2⟩) (abs_nonneg _)
    have h4 := abs_le.1 h3
    rw [Place.key, show ⌊dig δ * a.f + θ c⌋ = 0 from Int.floor_eq_zero_iff.2 ⟨by linarith [(h c).1], by linarith [(h c).2]⟩]
    push_cast; ring⟩
  exact ⟨⟨θ 0, univ, line 0 _, by rw [card_univ, Fintype.card_fin]; norm_num⟩, fun c => line c _⟩

/-- With noise and with a tag, the integer part of `θ`, a place inside the margin is straight with the value `w₀`. -/
theorem honest_tagged {p : ℕ} (a : Place p) (θ : Column → ℝ)
    (h : ∀ c, 1024 * |a.f| ≤ Int.fract (θ c) ∧ Int.fract (θ c) + 1024 * |a.f| < 1) (G : Column → Finset Digit) :
    a.Straight θ G a.w₀ := by
  have s := honest_straight a (fun c => Int.fract (θ c)) h G
  refine ⟨s.1, fun c => ?_⟩
  obtain ⟨k, hk⟩ := s.2 c
  refine ⟨k + (⌊θ c⌋ : ℤ), fun δ hδ => ?_⟩
  have := hk δ hδ
  simp only [Place.key] at this ⊢
  rw [show (dig δ : ℝ) * a.f + θ c = dig δ * a.f + Int.fract (θ c) + (⌊θ c⌋ : ℤ) by rw [Int.fract]; ring,
    Int.floor_add_intCast]
  push_cast
  linear_combination this

/-- The premise is met at `f = 2^-16` and the tag `2^40`. -/
theorem honest_tagged_met {p : ℕ} (w : ZMod p) (G : Column → Finset Digit) :
    (⟨w, 1 / 2 ^ 16⟩ : Place p).Straight (fun _ => 2 ^ 40 + 1 / 2) G w := by
  refine honest_tagged ⟨w, 1 / 2 ^ 16⟩ _ (fun _ => ?_) G
  have : Int.fract ((2 : ℝ) ^ 40 + 1 / 2) = 1 / 2 := by
    rw [Int.fract_eq_iff]; exact ⟨by norm_num, by norm_num, 2 ^ 40, by push_cast; ring⟩
  rw [this, abs_of_pos (by norm_num)]; norm_num

theorem plain_straight {p : ℕ} (w : ZMod p) (G : Column → Finset Digit) : (⟨w, 0⟩ : Place p).Straight (fun _ => 0) G w :=
  honest_straight ⟨w, 0⟩ _ (fun _ => by norm_num) G

theorem plain_key {p : ℕ} (w : ZMod p) (δ : Digit) : (⟨w, 0⟩ : Place p).key 0 δ = dig δ * w := by simp [Place.key]

/-- The digits with the numbers `r, r + q, …, r + q (n - 1)`. -/
def ladder (r q n : ℕ) : Finset Digit := univ.filter fun δ => ∃ i < n, δ.val = r + q * i

theorem mem_ladder {r q n : ℕ} {δ : Digit} : δ ∈ ladder r q n ↔ ∃ i < n, δ.val = r + q * i := by
  simp only [ladder, mem_filter, mem_univ, true_and]

theorem card_ladder {r q n : ℕ} (hq : 0 < q) (h : ∀ i < n, r + q * i < 2048) : (ladder r q n).card = n := by
  have : (ladder r q n).map Fin.valEmbedding = (range n).image fun i => r + q * i := by
    ext x
    simp only [mem_map, mem_ladder, mem_image, mem_range, Fin.valEmbedding_apply]
    exact ⟨fun ⟨_, ⟨i, hi, e⟩, e'⟩ => ⟨i, hi, e.symm.trans e'⟩, fun ⟨i, hi, e⟩ => ⟨⟨_, h i hi⟩, ⟨i, hi, rfl⟩, e⟩⟩
  rw [← card_map Fin.valEmbedding, this, card_image_of_injective _ fun i j e =>
    Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel e), card_range]

theorem line_ladder {p : ℕ} {f θ : ℝ} {σ : ZMod p} {r q n : ℕ} (e₀ u : ℤ) (hσ : σ * q = u)
    (h : ∀ i < n, ⌊((r : ℝ) + q * i - 1024) * f + θ⌋ = e₀ + u * i) : (⟨0, f⟩ : Place p).Line θ σ (ladder r q n) :=
  ⟨e₀ - σ * (r - 1024), fun δ hδ => by
    obtain ⟨i, hi, e⟩ := mem_ladder.1 hδ
    have := h i hi
    simp only [Place.key, dig, e]
    push_cast
    rw [this]
    push_cast
    linear_combination (-i : ZMod p) * hσ⟩

theorem cast_ne {p : ℕ} (hp : 2 ^ 22 < p) {x : ℕ} (h0 : 0 < x) (h1 : x ≤ 2 ^ 22) : (x : ZMod p) ≠ 0 := fun e =>
  absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff x p).1 e)) (by omega)

/-- At `f = 2/65` two slopes have lines of 64 and of 63 digits. So the product of the lemma reaches 3,906. -/
theorem two_lines (p : ℕ) [Fact p.Prime] (hp : 2 ^ 22 < p) : ∃ (a : Place p) (θ θ' : ℝ) (σ σ' : ZMod p) (L L' : Finset Digit),
    a.f = 2 / 65 ∧ σ ≠ σ' ∧ a.Line θ σ L ∧ a.Line θ' σ' L' ∧ L.card = 64 ∧ L'.card = 63 := by
  have h32 := cast_ne hp (x := 32) (by norm_num) (by norm_num)
  have h33 := cast_ne hp (x := 33) (by norm_num) (by norm_num)
  refine ⟨⟨0, 2 / 65⟩, 2112 / 65, 2048 / 65, ((32 : ℕ) : ZMod p)⁻¹, ((33 : ℕ) : ZMod p)⁻¹, ladder 0 32 64, ladder 0 33 63,
    rfl, fun e => ?_, line_ladder 0 1 (by rw [inv_mul_cancel₀ h32, Int.cast_one]) fun i hi => ?_,
    line_ladder 0 1 (by rw [inv_mul_cancel₀ h33, Int.cast_one]) fun i hi => ?_,
    card_ladder (by norm_num) fun i hi => by omega, card_ladder (by norm_num) fun i hi => by omega⟩
  · have := inv_injective e
    push_cast at this
    exact one_ne_zero (α := ZMod p) (by linear_combination -this)
  · have : (i : ℝ) ≤ 63 := by exact_mod_cast (by omega : i ≤ 63)
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  · have : (i : ℝ) ≤ 62 := by exact_mod_cast (by omega : i ≤ 62)
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith

/-- At `f = 1/2` and `w₀ = 0` the place is straight with the value `1/2` on sets `G` of `2^200` vectors. -/
theorem half_value (p : ℕ) [Fact p.Prime] (hp : 2 ^ 22 < p) : ∃ (G : Column → Finset Digit) (w : ZMod p),
    2 * w = 1 ∧ ∏ c, (G c).card = 2 ^ 200 ∧ (⟨0, 1 / 2⟩ : Place p).Straight (fun _ => 0) G w := by
  have h2 := cast_ne hp (x := 2) (by norm_num) (by norm_num)
  have c : (ladder 0 2 1024).card = 1024 := card_ladder (by norm_num) fun i hi => by omega
  have line : (⟨0, 1 / 2⟩ : Place p).Line 0 ((2 : ℕ) : ZMod p)⁻¹ (ladder 0 2 1024) :=
    line_ladder (-512) 1 (by rw [inv_mul_cancel₀ h2, Int.cast_one]) fun i _ => by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  refine ⟨fun _ => ladder 0 2 1024, _, by exact_mod_cast mul_inv_cancel₀ h2, ?_, ⟨0, _, line, by rw [c]; norm_num⟩, fun _ => line⟩
  rw [prod_const, c, card_univ, Fintype.card_fin]
  norm_num

/-- Control: modulo the prime 31 one place has two values, so the modulus must be large. -/
theorem small_modulus : ∃ a : Place 31, a.Value 0 ∧ a.Value 1 :=
  ⟨⟨0, 0⟩, (plain_straight 0 fun _ => univ).1, 0, ladder 0 31 65,
    line_ladder 0 0 (by decide) fun i _ => by simp, by rw [card_ladder (by norm_num) fun i hi => by omega]; norm_num⟩

theorem slope_unique {p : ℕ} [Fact p.Prime] (hp : 2 ^ 22 < p) {a : Place p} {θ : ℝ} {σ σ' : ZMod p} {L : Finset Digit}
    (h : a.Line θ σ L) (h' : a.Line θ σ' L) (h2 : 1 < L.card) : σ = σ' := by
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.1 h2
  obtain ⟨k, h⟩ := h
  obtain ⟨k', h'⟩ := h'
  exact mul_right_cancel₀ (dig_sub_ne hp ne) (by linear_combination h y hy - h x hx - h' y hy + h' x hx)

/-- The place with `f = 1/32`. -/
def bent (p : ℕ) : Place p := ⟨0, 1 / 32⟩

theorem bent_line (p : ℕ) [Fact p.Prime] (hp : 2 ^ 22 < p) {r : ℕ} (hr : r < 32) :
    (bent p).Line 0 ((32 : ℕ) : ZMod p)⁻¹ (ladder r 32 64) :=
  line_ladder (-32) 1 (by rw [inv_mul_cancel₀ (cast_ne hp (by norm_num) (by norm_num)), Int.cast_one]) fun i _ => by
    have : (r : ℝ) ≤ 31 := by exact_mod_cast (by omega : r ≤ 31)
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith

/-- It is straight on no sets of which one holds 64 digits that agree modulo 32. -/
theorem bent_not_straight (p : ℕ) [Fact p.Prime] (hp : 2 ^ 22 < p) {G : Column → Finset Digit} {r : ℕ} (hr : r < 32)
    (hG : ladder r 32 64 ⊆ G 0) (w : ZMod p) : ¬ (bent p).Straight (fun _ => 0) G w := fun ⟨⟨θ, L, hL, c⟩, h⟩ => by
  obtain ⟨k, hk⟩ := h 0
  obtain rfl := slope_unique hp (bent_line p hp hr) ⟨k, fun δ hδ => hk δ (hG hδ)⟩
    (by rw [card_ladder (by norm_num) fun i hi => by omega]; norm_num)
  obtain ⟨D, E, g, d0, d1, e, s, -, -, gE, hg⟩ := ends hp (bent p) (by norm_num [bent, abs_of_pos]) hL (by omega)
  have e := abs_lt.1 e
  simp only [bent] at e s
  have e1 : 32 * E - D < 32 := by exact_mod_cast (by linarith [e.2] : (32 * E - D : ℝ) < 32)
  have e2 : -32 < 32 * E - D := by exact_mod_cast (by linarith [e.1] : (-32 : ℝ) < 32 * E - D)
  have hp' : (2 : ℤ) ^ 22 < p := by exact_mod_cast hp
  have z : 32 * E - D = 0 := eq_zero_of_cast (p := p) (by
    have := mul_inv_cancel₀ (cast_ne hp (x := 32) (by norm_num) (by norm_num))
    push_cast at this s ⊢
    rw [s]; linear_combination (D : ZMod p) * this) (by rw [abs_lt]; omega)
  have := Int.le_of_dvd (by omega) gE
  omega

/-- It has no value. -/
theorem bent_no_value (p : ℕ) (hp : 2 ^ 22 < p) (w : ZMod p) : ¬ (bent p).Value w := fun ⟨θ, L, hL, c⟩ => by
  obtain ⟨D, E, g, d0, d1, e, -, g0, ⟨d, rfl⟩, ⟨e', rfl⟩, hg⟩ := ends hp (bent p) (by norm_num [bent, abs_of_pos]) hL (by omega)
  have e := abs_lt.1 e
  simp only [bent] at e
  have e1 : 32 * (g * e') - g * d < 32 := by exact_mod_cast (by push_cast at e ⊢; linarith [e.2] : (32 * ((g : ℝ) * e') - g * d : ℝ) < 32)
  have e2 : -32 < 32 * (g * e') - g * d := by exact_mod_cast (by push_cast at e ⊢; linarith [e.1] : (-32 : ℝ) < 32 * ((g : ℝ) * e') - g * d)
  have g64 : 64 ≤ g := by omega
  have z : 32 * e' - d = 0 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with h | h <;> nlinarith
  have dpos : 0 < d := by by_contra h; nlinarith
  have : 32 ≤ d := by omega
  nlinarith

/-- The event of `ColumnClaim`, with `B` for `2^120`. -/
def Fails (B : ℕ) {p V n : ℕ} (a : Fin V ⊕ Fin n → Place p) (θ : Fin V ⊕ Fin n → Column → ℝ) (Δ : Column → Digit)
    (χ : Fin n → Fin V → ZMod p) : Prop :=
  ∃ (u : Fin n → ZMod p) (y : Column → Fin n → ZMod p) (G : Column → Finset Digit),
    (∀ c, Δ c ∈ G c) ∧
    (∀ c, ∀ δ ∈ G c, ∀ l, ∑ v, χ l v * (a (.inl v)).key (θ (.inl v) c) δ + (a (.inr l)).key (θ (.inr l) c) δ
      - dig δ * u l = y c l) ∧
    B < ∏ c, (G c).card ∧
    ¬ ∃ w : Fin V ⊕ Fin n → ZMod p,
      (∀ i, (a i).Straight (θ i) G (w i)) ∧ ∀ l, u l = ∑ v, χ l v * w (.inl v) + w (.inr l)

/-- An honest prover passes at all digits under all weights, on places that are straight. -/
theorem column_honest {p V n : ℕ} (w : Fin V ⊕ Fin n → ZMod p) (χ : Fin n → Fin V → ZMod p) :
    (∀ δ l, ∑ v, χ l v * (⟨w (.inl v), 0⟩ : Place p).key 0 δ + (⟨w (.inr l), 0⟩ : Place p).key 0 δ
      - dig δ * (∑ v, χ l v * w (.inl v) + w (.inr l)) = 0) ∧ 2 ^ 120 < ∏ _c : Column, (univ : Finset Digit).card ∧
    ∀ i, (⟨w i, 0⟩ : Place p).Straight (fun _ => 0) (fun _ => univ) (w i) := by
  refine ⟨fun δ l => ?_, by rw [prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]; norm_num,
    fun i => plain_straight _ _⟩
  simp only [plain_key, mul_add, mul_sum, mul_left_comm (dig δ : ZMod p), sub_self]

/-- Straight places, with any noise, pass the column test at all digits of `G` under all weights. -/
theorem column_straight {p V n : ℕ} (a : Fin V ⊕ Fin n → Place p) (θ : Fin V ⊕ Fin n → Column → ℝ) (G : Column → Finset Digit)
    (w : Fin V ⊕ Fin n → ZMod p) (h : ∀ i, (a i).Straight (θ i) G (w i)) (χ : Fin n → Fin V → ZMod p) :
    ∃ y : Column → Fin n → ZMod p, ∀ c, ∀ δ ∈ G c, ∀ l,
      ∑ v, χ l v * (a (.inl v)).key (θ (.inl v) c) δ + (a (.inr l)).key (θ (.inr l) c) δ
        - dig δ * (∑ v, χ l v * w (.inl v) + w (.inr l)) = y c l := by
  choose k hk using fun i c => (h i).2 c
  refine ⟨fun c l => ∑ v, χ l v * k (.inl v) c + k (.inr l) c, fun c δ hδ l => ?_⟩
  simp only [← hk _ c δ hδ, mul_sub, sum_sub_distrib, mul_add, mul_sum]
  have : ∑ v, dig δ * (χ l v * w (.inl v)) = ∑ v, χ l v * (w (.inl v) * dig δ) := sum_congr rfl fun v _ => by ring
  rw [this]; ring

theorem chance_single {α : Type} [Fintype α] (x₀ : α) : chance (fun x => x = x₀) = 1 / Fintype.card α := by
  rw [chance, card_eq_one.2 ⟨x₀, by ext; simp⟩, Nat.cast_one]

/-- One place with `f = 1/32` beside honest masks. -/
def bentTest (p n : ℕ) : Fin 1 ⊕ Fin n → Place p := Sum.elim (fun _ => bent p) fun _ => ⟨0, 0⟩

/-- The event of the claim has chance at least `p^-n` on one place with `f = 1/32`, for all digits of the verifier. -/
theorem column_errs (p n : ℕ) [Fact p.Prime] (hp : 2 ^ 22 < p) (Δ : Column → Digit) :
    1 / (p : ℝ) ^ n ≤ chance (Fails (2 ^ 120) (bentTest p n) (fun _ _ => 0) Δ) := by
  refine le_trans (le_of_eq ?_) (chance_mono (E := fun χ => χ = 0) ?_)
  · rw [chance_single]; simp
  · rintro _ rfl
    refine ⟨0, 0, fun _ => univ, fun _ => mem_univ _, fun c δ _ l => by simp [bentTest, plain_key],
      by rw [prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]; norm_num, fun ⟨w, h, _⟩ => ?_⟩
    exact bent_not_straight p hp (r := 0) (by norm_num) (subset_univ _) _ (h (.inl 0))

/-- Control: if sets `G` of just `2^120` vectors count too, the event holds under all weights. -/
theorem column_bound_needed (p n : ℕ) [Fact p.Prime] (hp : 2 ^ 22 < p) (Δ : Column → Digit) (χ : Fin n → Fin 1 → ZMod p) :
    Fails (2 ^ 120 - 1) (bentTest p n) (fun _ _ => 0) Δ χ := by
  have hr : ∀ c, (Δ c).val % 32 < 32 := fun c => Nat.mod_lt _ (by norm_num)
  choose k hk using fun c => bent_line p hp (hr c)
  refine ⟨fun l => χ l 0 * ((32 : ℕ) : ZMod p)⁻¹, fun c l => χ l 0 * k c, fun c => ladder ((Δ c).val % 32) 32 64,
    fun c => mem_ladder.2 ⟨(Δ c).val / 32, by have := (Δ c).2; omega, by omega⟩, fun c δ hδ l => ?_, ?_, fun ⟨w, h, _⟩ => ?_⟩
  · simp only [bentTest, Sum.elim_inl, Sum.elim_inr, plain_key, Fin.sum_univ_one, ← hk c δ hδ]
    ring
  · rw [prod_congr rfl fun c _ => card_ladder (by norm_num) fun i hi => by have := hr c; omega, prod_const, card_univ,
      Fintype.card_fin]
    norm_num
  · exact bent_not_straight p hp (hr 0) (Subset.refl _) _ (h (.inl 0))

end Glaze.Samples.Witness

end
