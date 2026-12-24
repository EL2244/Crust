import Gyre.Circuit.Proof.Carry
/-! # Bits, trits and slots, one value at a time -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset

theorem root_sq {g : Fq} (h : IsSquare g) : root g * root g = g := by
  obtain ⟨x, rfl⟩ := h
  refine (epsilon_spec (p := fun s : Fq => s.val ≤ q / 2 ∧ s * s = x * x) ?_).2
  by_cases hx : x.val ≤ q / 2
  · exact ⟨x, hx, rfl⟩
  · refine ⟨-x, ?_, by ring⟩
    have := ZMod.val_lt x
    rw [ZMod.neg_val]; split_ifs <;> unfold q at * <;> omega
theorem two_ne : (2 : Fq) ≠ 0 := by decide +kernel

/-- A value that is 0 or 1. -/
def IsBit (x : Fq) : Prop := x = 0 ∨ x = 1
/-- The bit that `a` gives, and the value with the square of `a` that gives the bit `β`. -/
def bitVal (a : Fq) : Fq := (2 : Fq)⁻¹ • (1 + (root (a * a))⁻¹ • a)
def withBit (a β : Fq) : Fq := (2 * β - 1) * root (a * a)
theorem root_ne {a : Fq} (ha : a * a ≠ 0) : root (a * a) ≠ 0 := fun h => ha (by rw [← root_sq ⟨a, rfl⟩, h, mul_zero])
theorem withBit_sq (a : Fq) {β : Fq} (h : IsBit β) : withBit a β * withBit a β = a * a := by
  have := root_sq (g := a * a) ⟨a, rfl⟩
  rcases h with rfl | rfl <;> simp only [withBit] <;> linear_combination this
theorem bitVal_withBit {a β : Fq} (ha : a * a ≠ 0) (h : IsBit β) : bitVal (withBit a β) = β := by
  rw [bitVal, withBit_sq a h, withBit, smul_eq_mul, smul_eq_mul]
  have := root_ne ha; have := two_ne
  generalize root (a * a) = r at *
  field_simp; ring
theorem withBit_bitVal {a : Fq} (ha : a * a ≠ 0) : withBit a (bitVal a) = a := by
  rw [withBit, bitVal, smul_eq_mul, smul_eq_mul]
  have := root_ne ha; have := two_ne
  generalize root (a * a) = r at *
  field_simp; ring
theorem isBit_bitVal {a : Fq} (ha : a * a ≠ 0) : IsBit (bitVal a) := by
  have h0 := root_ne ha; have := two_ne
  rw [bitVal, smul_eq_mul, smul_eq_mul]
  generalize hr : root (a * a) = r at h0
  have : r * r = a * a := hr ▸ root_sq ⟨a, rfl⟩
  rcases mul_self_eq_mul_self_iff.1 this with rfl | rfl
  · right; field_simp; ring
  · left; have : a ≠ 0 := left_ne_zero_of_mul ha
    field_simp; ring
theorem withBit_withBit (a : Fq) {β : Fq} (h : IsBit β) (β' : Fq) : withBit (withBit a β) β' = withBit a β' := by
  rw [withBit, withBit_sq a h]; rfl
theorem isBit_bitAt (V i : ℕ) : IsBit (bitAt V i) := by
  rcases Nat.mod_two_eq_zero_or_one (V / 2 ^ i) with h | h <;> simp [IsBit, bitAt, h]
theorem exists_number {β : ℕ → Fq} {len : ℕ} (h : ∀ j < len, IsBit (β j)) : ∃ V < 2 ^ len, ∀ j < len, β j = bitAt V j := by
  induction len generalizing β with
  | zero => exact ⟨0, by norm_num, fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
    obtain ⟨V, hV, e⟩ := ih (β := fun j => β (j + 1)) fun j hj => h _ (by omega)
    obtain ⟨x, hx, e0⟩ : ∃ x : ℕ, x < 2 ∧ β 0 = x := by
      rcases h 0 (by omega) with h | h
      exacts [⟨0, by omega, by simpa using h⟩, ⟨1, by omega, by simpa using h⟩]
    refine ⟨x + 2 * V, by rw [pow_succ]; omega, fun j hj => ?_⟩
    cases j with
    | zero => rw [e0, bitAt, show (x + 2 * V) / 2 ^ 0 % 2 = x by omega]
    | succ j => rw [e j (by omega), bitAt, bitAt, pow_succ', ← Nat.div_div_eq_div_mul, show (x + 2 * V) / 2 = V by omega]

/-- A cube root of 1 with `ω - ω² = 1898495`. -/
def ω : Fq := 949247
theorem ω_sum : ω ^ 2 + ω + 1 = 0 := by decide +kernel
theorem ω_cube : ω ^ 3 = 1 := by linear_combination (ω - 1) * ω_sum
theorem divisor_ne : (1898495 : Fq) ≠ 0 := by decide +kernel
def IsTrit (x : Fq) : Prop := x = -1 ∨ x = 0 ∨ x = 1
def tritVal (t : Fq) : Fq := let r := ((t * (t * t)) ^ 1862315)⁻¹; (1898495 : Fq)⁻¹ • (r • t - r ^ 2 • (t * t))
def unit (θ : Fq) : Fq := if θ = 0 then 1 else if θ = 1 then ω else ω ^ 2
def withTrit (t θ : Fq) : Fq := (t * (t * t)) ^ 1862315 * unit θ
theorem unit_cube (θ : Fq) : unit θ ^ 3 = 1 := by
  unfold unit; split_ifs
  exacts [one_pow 3, ω_cube, by rw [← pow_mul, mul_comm, pow_mul, ω_cube, one_pow]]
theorem root_cube {x : Fq} (hx : x ≠ 0) : ((x * (x * x)) ^ 1862315) ^ 3 = x ^ 3 := by
  have h : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
  have e : 3 * (1862315 * 3) = 3 + (q - 1) * 2 := by norm_num [q]
  rw [show x * (x * x) = x ^ 3 by ring, ← pow_mul, ← pow_mul, e, pow_add, pow_mul, h, one_pow, mul_one]
theorem cube_roots {w : Fq} (h : w ^ 3 = 1) : w = 1 ∨ w = ω ∨ w = ω ^ 2 := by
  have : (w - 1) * ((w - ω) * (w - ω ^ 2)) = 0 := by
    linear_combination h - (w - 1) * w * ω_sum + (w - 1) * ω_cube
  simpa only [mul_eq_zero, sub_eq_zero] using this
theorem withTrit_cube {t : Fq} (ht : t * (t * t) ≠ 0) (θ : Fq) :
    withTrit t θ * (withTrit t θ * withTrit t θ) = t * (t * t) := by
  have h := root_cube (left_ne_zero_of_mul ht); have := unit_cube θ
  unfold withTrit
  generalize (t * (t * t)) ^ 1862315 = s at h
  linear_combination (unit θ) ^ 3 * h + t ^ 3 * this
theorem tritVal_eq {t s w : Fq} (hs : s ≠ 0) (e : (t * (t * t)) ^ 1862315 = s) (ht : t = s * w) :
    tritVal t = (1898495 : Fq)⁻¹ * (w - w ^ 2) := by
  simp only [tritVal, e, smul_eq_mul]
  rw [ht]; field_simp
theorem unit_table : ∀ θ : Fq, IsTrit θ → unit θ - unit θ ^ 2 = 1898495 * θ := by
  rintro θ (rfl | rfl | rfl) <;> decide +kernel
theorem tritVal_withTrit {t θ : Fq} (ht : t * (t * t) ≠ 0) (h : IsTrit θ) : tritVal (withTrit t θ) = θ := by
  rw [tritVal_eq (t := withTrit t θ) (w := unit θ) (pow_ne_zero 1862315 ht) (by rw [withTrit_cube ht]) rfl,
    unit_table θ h, inv_mul_cancel_left₀ divisor_ne]
theorem exists_trit {t : Fq} (ht : t * (t * t) ≠ 0) : ∃ θ, IsTrit θ ∧ withTrit t θ = t := by
  have h := root_cube (left_ne_zero_of_mul ht); have hs := pow_ne_zero 1862315 ht
  unfold withTrit
  generalize (t * (t * t)) ^ 1862315 = s at h hs
  have hw : (s⁻¹ * t) ^ 3 = 1 := by rw [mul_pow, inv_pow, ← h, inv_mul_cancel₀ (pow_ne_zero _ hs)]
  have e {w : Fq} (h : s⁻¹ * t = w) : s * w = t := by rw [← h, mul_inv_cancel_left₀ hs]
  rcases cube_roots hw with h | h | h
  · exact ⟨0, .inr (.inl rfl), by rw [show unit 0 = 1 by decide +kernel, e h]⟩
  · exact ⟨1, .inr (.inr rfl), by rw [show unit 1 = ω by decide +kernel, e h]⟩
  · exact ⟨-1, .inl rfl, by rw [show unit (-1) = ω ^ 2 by decide +kernel, e h]⟩
theorem isTrit_tritVal {t : Fq} (ht : t * (t * t) ≠ 0) : IsTrit (tritVal t) := by
  obtain ⟨θ, h, e⟩ := exists_trit ht
  rw [← e, tritVal_withTrit ht h]; exact h
theorem withTrit_tritVal {t : Fq} (ht : t * (t * t) ≠ 0) : withTrit t (tritVal t) = t := by
  obtain ⟨θ, h, e⟩ := exists_trit ht
  have : tritVal t = θ := by rw [← e, tritVal_withTrit ht h]
  rw [this, e]
theorem withTrit_withTrit {t : Fq} (ht : t * (t * t) ≠ 0) (θ θ' : Fq) : withTrit (withTrit t θ) θ' = withTrit t θ' := by
  rw [withTrit, withTrit_cube ht]; rfl
/-- The two trits of a digit in base 9. -/
def tritAt (M i : ℕ) : Fq := ((if i % 2 = 0 then M % 9 / 3 else M % 9 % 3 : ℕ) : Fq) - 1
theorem isTrit_tritAt (M i : ℕ) : IsTrit (tritAt M i) := by
  obtain ⟨x, hx, e⟩ : ∃ x : ℕ, x < 3 ∧ tritAt M i = x - 1 := ⟨_, by split_ifs <;> omega, rfl⟩
  rw [e]; interval_cases x <;> simp [IsTrit]; norm_num
theorem small_trits {θ : ℕ → Fq} {c M : ℕ} (h0 : θ (2 * c) = tritAt M 0) (h1 : θ (2 * c + 1) = tritAt M 1) :
    small θ c = (M % 9 : ℕ) - 4 := by
  have : M % 9 = 3 * (M % 9 / 3) + M % 9 % 3 := by omega
  rw [small, h0, h1, this]; simp only [tritAt, nsmul_eq_mul]; push_cast; ring
theorem exists_digit {x y : Fq} (hx : IsTrit x) (hy : IsTrit y) : ∃ M < 9, x = tritAt M 0 ∧ y = tritAt M 1 := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  exacts [⟨0, by decide +kernel⟩, ⟨1, by decide +kernel⟩, ⟨2, by decide +kernel⟩, ⟨3, by decide +kernel⟩,
    ⟨4, by decide +kernel⟩, ⟨5, by decide +kernel⟩, ⟨6, by decide +kernel⟩, ⟨7, by decide +kernel⟩, ⟨8, by decide +kernel⟩]

/-- New values `f i` at the places `p i`, `i < m`. -/
def Hit (m : ℕ) (p : ℕ → ℕ) (j : ℕ) : Prop := ∃ i < m, p i = j
def setAt {α : Type} (m : ℕ) (p : ℕ → ℕ) (f a : ℕ → α) (j : ℕ) : α := if h : Hit m p j then f h.choose else a j
theorem setAt_place {α : Type} {n m : ℕ} {P : ℕ → Prop} {p : ℕ → ℕ} (hp : places n m P = some p) (f a : ℕ → α) {i : ℕ}
    (hi : i < m) : setAt m p f a (p i) = f i := by
  have h : Hit m p (p i) := ⟨i, hi, rfl⟩
  rw [setAt, dif_pos h, places_inj hp h.choose_spec.1 hi h.choose_spec.2]
theorem setAt_other {α : Type} {m : ℕ} {p : ℕ → ℕ} (f a : ℕ → α) {j : ℕ} (h : ¬ ∃ i < m, p i = j) :
    setAt m p f a j = a j := dif_neg h
/-- To prove a fact on each entry, prove it at the places and away from them. -/
theorem place_cases (m : ℕ) (p : ℕ → ℕ) (j : ℕ) : (∃ i < m, p i = j) ∨ ¬ ∃ i < m, p i = j := Classical.em _

/-- An exchange of hidden values that composes, can keep a tape and tells draws apart gives a bijection. -/
theorem exists_swap {T D : Type} [Nonempty D] (good : T → Prop) (rw : T → D → T) (h1 : ∀ τ δ, good τ → good (rw τ δ))
    (h2 : ∀ τ δ δ', good τ → rw (rw τ δ) δ' = rw τ δ') (h3 : ∀ τ, good τ → ∃ δ, rw τ δ = τ)
    (h4 : ∀ τ δ δ', good τ → rw τ δ = rw τ δ' → δ = δ') :
    ∃ Φ : T × D ≃ T × D, ∀ τ δ, (Φ (τ, δ)).1 = if good τ then rw τ δ else τ := by
  let dr (τ : T) : D := epsilon fun δ => rw τ δ = τ
  have hdr (τ : T) (h : good τ) : rw τ (dr τ) = τ := epsilon_spec (h3 τ h)
  let F (x : T × D) : T × D := if good x.1 then (rw x.1 x.2, dr x.1) else x
  have hF : Function.Involutive F := by
    rintro ⟨τ, δ⟩
    by_cases h : good τ
    · simp only [F, h, if_true, h1 τ δ h, h2 τ δ _ h, hdr τ h]
      exact Prod.ext rfl (h4 τ _ _ h ((h2 τ δ _ h).symm.trans (hdr _ (h1 τ δ h))))
    · simp only [F, h, if_false]
  exact ⟨hF.toPerm, fun τ δ => by show (F (τ, δ)).1 = _; simp only [F]; split_ifs <;> rfl⟩
end Gyre.Circuit
