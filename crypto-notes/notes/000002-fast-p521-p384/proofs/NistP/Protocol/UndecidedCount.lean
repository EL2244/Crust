import NistP.Protocol.UndecidedDefs
import Mathlib.Data.Int.Interval

/-!
# Counting the relations of a chain

A chain of doublings and additions meets, at position `p`, an accumulator whose coefficients are near the scalars
divided by `2^p`. For fixed scalars these are few vectors. If the scalar of `G` is not fixed, its part takes few values at
high positions; at low positions the part that is still to be added does, and the equation turns the relation
into one for that part. Both counts are a multiple of `√n` in the middle. For numbers in lowest terms the scalar of `G` can be
fixed first, and the count is that for fixed scalars (`NistP.Protocol.UndecidedKey`).
-/
namespace NistP.Vartime
open Finset Curve
variable {C : Curve}

/-- `a` is within `E` of `k / 2^p`. -/
def Near (E : ℕ) (k : ℤ) (p : ℕ) (a : ℤ) : Prop := |k - 2 ^ p * a| ≤ E * 2 ^ p

/-- The routine gives up only at a relation whose coefficients are near its scalars divided by `2^p`. It writes the
scalar of `G` as `(κ₂ + κ₃ 2^c) γ`. At position 0, what is left to add is not the target. -/
def NearRel (h : ℕ) (g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C) (γ : C.S) (c c' E F top : ℕ)
    (dom : ℤ → ℤ → ℤ × ℤ × ℤ → Prop) : Prop :=
  ∀ k₀ k₁ τ, dom k₀ k₁ τ → ∀ t : C.S, ∃ κ₂ κ₃ : ℤ, ((κ₂ + κ₃ * 2 ^ c : ℤ) : C.S) * γ = t ∧
    |κ₂| ≤ 2 ^ c ∧ |κ₃| ≤ 2 ^ c' ∧ ∀ P Q, P ≠ 0 → Q ≠ 0 →
      (g k₀ k₁ (t.val % 2 ^ h : ℕ) (t.val / 2 ^ h : ℕ) true P Q).2.2 = 0 →
      ∃ p ≤ top, ∃ a₀ a₁ a₂ a₃ : ℤ, ¬ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) ∧
        Near E k₀ p a₀ ∧ Near E k₁ p a₁ ∧ Near F κ₂ p a₂ ∧ Near F κ₃ p a₃ ∧
        a₀ • P + a₁ • Q + (((a₂ + a₃ * 2 ^ c : ℤ) : C.S) * γ) • C.G = 0 ∧
        (p = 0 → ¬ (k₀ - a₀ = τ.1 ∧ k₁ - a₁ = τ.2.1 ∧
          ((κ₂ - a₂ + (κ₃ - a₃) * 2 ^ c : ℤ) : C.S) * γ = τ.2.2))

/-- The same with a bound of its own for `κ₂`, for a routine that may refuse the scalars of `T` outright. -/
def NearRel' (h : ℕ) (g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C) (γ : C.S) (c c₂ c' E F top : ℕ)
    (T : Finset C.S) (dom : ℤ → ℤ → ℤ × ℤ × ℤ → Prop) : Prop :=
  ∀ k₀ k₁ τ, dom k₀ k₁ τ → ∀ t ∉ T, ∃ κ₂ κ₃ : ℤ, ((κ₂ + κ₃ * 2 ^ c : ℤ) : C.S) * γ = t ∧
    |κ₂| ≤ 2 ^ c₂ ∧ |κ₃| ≤ 2 ^ c' ∧ ∀ P Q, P ≠ 0 → Q ≠ 0 →
      (g k₀ k₁ (t.val % 2 ^ h : ℕ) (t.val / 2 ^ h : ℕ) true P Q).2.2 = 0 →
      ∃ p ≤ top, ∃ a₀ a₁ a₂ a₃ : ℤ, ¬ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) ∧
        Near E k₀ p a₀ ∧ Near E k₁ p a₁ ∧ Near F κ₂ p a₂ ∧ Near F κ₃ p a₃ ∧
        a₀ • P + a₁ • Q + (((a₂ + a₃ * 2 ^ c : ℤ) : C.S) * γ) • C.G = 0 ∧
        (p = 0 → ¬ (k₀ - a₀ = τ.1 ∧ k₁ - a₁ = τ.2.1 ∧
          ((κ₂ - a₂ + (κ₃ - a₃) * 2 ^ c : ℤ) : C.S) * γ = τ.2.2))

/-- The integers within `E` of `x`. -/
def around (x : ℤ) (E : ℕ) : Finset ℤ := Icc (x - E) (x + E)

@[simp] theorem card_around (x : ℤ) (E : ℕ) : #(around x E) = 2 * E + 1 := by
  rw [around, Int.card_Icc]; omega

theorem mem_around_zero {a : ℤ} {E : ℕ} : a ∈ around 0 E ↔ |a| ≤ E := by simp [around, abs_le]

theorem Near.mem {E p : ℕ} {k a : ℤ} (h : Near E k p a) : a ∈ around (k / 2 ^ p) E := by
  have hp : (0 : ℤ) < 2 ^ p := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e := Int.mul_ediv_add_emod k (2 ^ p)
  have r0 := Int.emod_nonneg k hp.ne'
  have r1 := Int.emod_lt_of_pos k hp
  generalize k / 2 ^ p = q at *
  generalize (2 : ℤ) ^ p = w at *
  rw [around, mem_Icc]
  constructor
  · by_contra hc; nlinarith
  · by_contra hc; nlinarith

theorem Near.abs_le {E p c p₀ : ℕ} {k a : ℤ} (h : Near E k p a) (hk : |k| ≤ 2 ^ c) (hp : p₀ ≤ p) :
    |a| ≤ (2 ^ (c - p₀) + E : ℕ) := by
  have hp0 : (0 : ℤ) < 2 ^ p := by positivity
  have h1 : |2 ^ p * a| ≤ |k| + |k - 2 ^ p * a| := by
    have := abs_sub k (k - 2 ^ p * a); rwa [sub_sub_cancel] at this
  have h2 : (2 : ℤ) ^ c ≤ 2 ^ p * 2 ^ (c - p₀) := by
    rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
  rw [abs_mul, abs_of_pos hp0] at h1
  refine le_of_mul_le_mul_left ?_ hp0
  have : |k - 2 ^ p * a| ≤ E * 2 ^ p := h
  push_cast; linarith

theorem Near.mono {E E' p : ℕ} {k a : ℤ} (h : Near E k p a) (hE : E ≤ E') : Near E' k p a :=
  le_trans h (by gcongr)

/-- A small number is near any scalar at a position above it. -/
theorem near_of_small {D p : ℕ} {k a : ℤ} (hk : |k| ≤ 2 ^ p) (ha : |a| ≤ D) : Near (D + 1) k p a := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ p)]
  have : 2 ^ p * |a| ≤ 2 ^ p * (D : ℤ) := by gcongr
  push_cast; linarith

theorem eq_zero_of_cast {a : ℤ} (h : (a : C.S) = 0) (ha : |a| < C.n) : a = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd a C.n).1 h) ha

/-- Two short numbers are determined by `x + y 2^c` modulo `n`. -/
theorem eq_zero_of_cast_two {x y : ℤ} {c X Y : ℕ} (h : ((x + y * 2 ^ c : ℤ) : C.S) = 0) (hx : |x| ≤ X)
    (hy : |y| ≤ Y) (h1 : X < 2 ^ c) (h2 : X + Y * 2 ^ c < C.n) : x = 0 ∧ y = 0 := by
  have hc : (0 : ℤ) < 2 ^ c := by positivity
  have h3 : |y * 2 ^ c| ≤ Y * 2 ^ c := by rw [abs_mul, abs_of_pos hc]; gcongr
  have h4 : (X : ℤ) + Y * 2 ^ c < C.n := by exact_mod_cast h2
  have e := eq_zero_of_cast h ((abs_add_le _ _).trans_lt (by linarith))
  have h5 : (X : ℤ) < 2 ^ c := by exact_mod_cast h1
  have hx0 : x = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-y, by linear_combination e⟩ (hx.trans_lt h5)
  exact ⟨hx0, by rw [hx0, zero_add] at e; exact (mul_eq_zero.1 e).resolve_right hc.ne'⟩

/-! ## Fixed scalars -/

/-- A list of relations `r₁ P + r₂ G = 0`, none trivial, names at most as many points. -/
theorem seldom2_of_rels {f : C.S → C.S → C.Point → Fast C} {E N : ℕ} (bad : Finset C.S) (hb : #bad ≤ E)
    (h : ∀ a ∉ bad, ∀ b ∉ bad, ∃ R : Finset (C.S × C.S), #R ≤ N ∧
      ∀ P, P ≠ 0 → (f a b P).2.2 = 0 → ∃ r ∈ R, r ≠ 0 ∧ r.1 • P + r.2 • C.G = 0) : Seldom2 f E N := by
  classical
  refine ⟨bad, hb, fun a ha b hb => ?_⟩
  obtain ⟨R, hR, h⟩ := h a ha b hb
  refine ⟨R.image fun r => (-(r.1⁻¹ * r.2)) • C.G, card_image_le.trans hR, fun P hP h0 hz => hP ?_⟩
  obtain ⟨r, hr, hr0, e⟩ := h P h0 hz
  refine mem_image.2 ⟨r, hr, ?_⟩
  have h1 : r.1 ≠ 0 := fun h1 => hr0 (Prod.ext h1 (((smul_eq_zero_iff r.2 C.G).1
    (by rw [← e, h1]; module)).resolve_right C.G_ne_zero))
  linear_combination (norm := module) (-r.1⁻¹) • e + inv_mul_cancel₀ h1 • P

private theorem prepared_numbers {h : ℕ} (h1 : 1 ≤ h) (hh : 2 * h ≤ C.bits)
    (g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C) (b : C.S) :
    ∃ k₀ k₁ : ℤ, k₀ % 2 = 1 ∧ k₁ % 2 = 1 ∧ |k₀| ≤ 2 ^ (C.bits - h) ∧ |k₁| ≤ 2 ^ h ∧
      ((k₁ + k₀ * 2 ^ h : ℤ) : C.S) = b ∧ ∀ a P, preparedSum h g a b P =
        g k₀ k₁ (a.val % 2 ^ h : ℕ) (a.val / 2 ^ h : ℕ) true ((2 : ℤ) ^ h • P) P := by
  have hb := ZMod.val_lt b
  have hn : C.n % 2 = 1 := C.n_prime.eq_two_or_odd.resolve_left C.two_lt_n.ne'
  refine ⟨_, _, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  all_goals
    generalize hx : (if b.val % 2 = 0 then C.n - b.val else b.val) = x
    generalize hσ : (if b.val % 2 = 0 then (-1 : ℤ) else 1) = σ
    have hσ1 : σ = 1 ∨ σ = -1 := by rw [← hσ]; split <;> simp
    have hx1 : x % 2 = 1 ∧ x ≤ C.n := by rw [← hx]; split <;> omega
    have hlow := Nat.mod_lt x (show 0 < 2 ^ h by positivity)
    have h2 : 2 ^ h % 2 = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1; rw [pow_succ]; omega
    have h3 : x % 2 ^ h % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h2)]; exact hx1.1
  · rcases hσ1 with rfl | rfl <;> split <;> omega
  · rcases hσ1 with rfl | rfl <;> split <;> omega
  · have : x / 2 ^ h < 2 ^ (C.bits - h) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
      exact hx1.2.trans_lt (C.n_lt_p.trans C.p_upper)
    rw [show (2 : ℤ) ^ (C.bits - h) = (2 ^ (C.bits - h) : ℕ) by push_cast; rfl]
    generalize 2 ^ (C.bits - h) = w at *
    generalize x / 2 ^ h = y at *
    rcases hσ1 with rfl | rfl <;> split <;> rw [abs_le] <;> omega
  · rw [show (2 : ℤ) ^ h = (2 ^ h : ℕ) by push_cast; rfl]
    generalize x / 2 ^ h = y at *
    generalize x % 2 ^ h = z at *
    generalize 2 ^ h = w at *
    rcases hσ1 with rfl | rfl <;> split <;> rw [abs_le] <;> omega
  · have hxb : ((σ * x : ℤ) : C.S) = b := by
      rw [← hx, ← hσ]; split <;> simp [Nat.cast_sub hb.le]
    rw [← hxb]
    congr 1
    have e : ((x % 2 ^ h : ℕ) : ℤ) + (x / 2 ^ h : ℕ) * 2 ^ h = x := by exact_mod_cast Nat.mod_add_div' x (2 ^ h)
    rw [← e]
    split
    · rw [Nat.cast_sub hlow.le]; push_cast; ring
    · ring

variable {h : ℕ} {g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C} {γ : C.S} {c c₂ c' E F top : ℕ}
  {T : Finset C.S} {dom : ℤ → ℤ → ℤ × ℤ × ℤ → Prop}

theorem NearRel.prime (H : NearRel h g γ c c' E F top dom) : NearRel' h g γ c c c' E F top ∅ dom :=
  fun k₀ k₁ τ hτ t _ => H k₀ k₁ τ hτ t

/-- With a prepared point. From position `p₁` on no relation is trivial. -/
theorem NearRel'.prepared (H : NearRel' h g γ c c₂ c' E F top T dom) (hγ : γ ≠ 0) (h1 : 1 ≤ h) (hh : 2 * h ≤ C.bits)
    (hd : ∀ k₀ k₁ : ℤ, k₀ % 2 = 1 → k₁ % 2 = 1 → |k₀| ≤ 2 ^ (C.bits - h) → |k₁| ≤ 2 ^ h → ∃ τ, dom k₀ k₁ τ)
    (p₁ : ℕ) (n1 : 2 ^ (h - p₁) + E < 2 ^ h)
    (n2 : 2 ^ (h - p₁) + E + (2 ^ (C.bits - h - p₁) + E) * 2 ^ h < C.n) (n3 : 2 ^ (c₂ - p₁) + F < 2 ^ c)
    (n4 : 2 ^ (c₂ - p₁) + F + (2 ^ (c' - p₁) + F) * 2 ^ c < C.n) :
    Seldom2 (preparedSum h g) ((2 * (E * 2 ^ p₁) + 1) ^ 2 + #T) ((top + 1) * ((2 * E + 1) ^ 2 * (2 * F + 1) ^ 2)) := by
  classical
  refine seldom2_of_rels (((around 0 (E * 2 ^ p₁) ×ˢ around 0 (E * 2 ^ p₁)).image
    fun L => ((L.2 + L.1 * 2 ^ h : ℤ) : C.S)) ∪ T) ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (by simp [sq])) _)) fun a ha b hb => ?_
  replace hb := fun e => hb (mem_union_left _ e)
  obtain ⟨k₀, k₁, o₀, o₁, b₀, b₁, e, hg⟩ := prepared_numbers h1 hh g b
  obtain ⟨τ, hτ⟩ := hd k₀ k₁ o₀ o₁ b₀ b₁
  obtain ⟨κ₂, κ₃, -, b₂, b₃, H⟩ := H k₀ k₁ τ hτ a fun e => ha (mem_union_right _ e)
  refine ⟨((range (top + 1)).sigma fun p => (around (k₀ / 2 ^ p) E ×ˢ around (k₁ / 2 ^ p) E) ×ˢ
    around (κ₂ / 2 ^ p) F ×ˢ around (κ₃ / 2 ^ p) F).image fun x => (((x.2.1.2 + x.2.1.1 * 2 ^ h : ℤ) : C.S),
      ((x.2.2.1 + x.2.2.2 * 2 ^ c : ℤ) : C.S) * γ), card_image_le.trans (by simp [sq]), fun P hP hz => ?_⟩
  have hH : (2 : ℤ) ^ h • P ≠ 0 := by
    rw [← intCast_smul]; push_cast
    exact smul_ne_zero (pow_ne_zero _ C.two_ne_zero_S) hP
  obtain ⟨p, hp, a₀, a₁, a₂, a₃, hne, m₀, m₁, m₂, m₃, hr, -⟩ := H _ P hH hP (hg a P ▸ hz)
  refine ⟨_, mem_image.2 ⟨⟨p, (a₀, a₁), a₂, a₃⟩, by
    simp only [mem_sigma, mem_range, mem_product]
    exact ⟨by omega, ⟨m₀.mem, m₁.mem⟩, m₂.mem, m₃.mem⟩, rfl⟩, fun h0 => ?_, ?_⟩
  · obtain ⟨z₁, z₂⟩ := Prod.mk.inj h0
    rcases le_total p₁ p with hp | hp
    · have := eq_zero_of_cast_two z₁ (m₁.abs_le b₁ hp) (m₀.abs_le b₀ hp) n1 n2
      have := eq_zero_of_cast_two ((mul_eq_zero.1 z₂).resolve_right hγ) (m₂.abs_le b₂ hp) (m₃.abs_le b₃ hp) n3 n4
      tauto
    · have up {x : ℤ} (hx : |x| ≤ E * 2 ^ p) : x ∈ around 0 (E * 2 ^ p₁) :=
        mem_around_zero.2 (hx.trans (by push_cast; gcongr; exact one_le_two))
      refine hb (mem_image.2 ⟨(k₀ - 2 ^ p * a₀, k₁ - 2 ^ p * a₁), mem_product.2 ⟨up m₀, up m₁⟩, ?_⟩)
      rw [← e]
      push_cast at z₁ ⊢
      linear_combination -2 ^ p * z₁
  · rw [← hr, intCast_smul, add_zsmul, mul_zsmul, add_comm (a₁ • P)]

theorem NearRel.prepared (H : NearRel h g γ c c' E F top dom) (hγ : γ ≠ 0) (h1 : 1 ≤ h) (hh : 2 * h ≤ C.bits)
    (hd : ∀ k₀ k₁ : ℤ, k₀ % 2 = 1 → k₁ % 2 = 1 → |k₀| ≤ 2 ^ (C.bits - h) → |k₁| ≤ 2 ^ h → ∃ τ, dom k₀ k₁ τ)
    (p₁ : ℕ) (n1 : 2 ^ (h - p₁) + E < 2 ^ h)
    (n2 : 2 ^ (h - p₁) + E + (2 ^ (C.bits - h - p₁) + E) * 2 ^ h < C.n) (n3 : 2 ^ (c - p₁) + F < 2 ^ c)
    (n4 : 2 ^ (c - p₁) + F + (2 ^ (c' - p₁) + F) * 2 ^ c < C.n) :
    Seldom2 (preparedSum h g) ((2 * (E * 2 ^ p₁) + 1) ^ 2) ((top + 1) * ((2 * E + 1) ^ 2 * (2 * F + 1) ^ 2)) :=
  H.prime.prepared hγ h1 hh hd p₁ n1 n2 n3 n4

/-! ## The scalar of `G` is free -/

/-- The number of relations: below position `p₀` they are counted from below. -/
def nearCount (c c' E F p₀ top : ℕ) : ℕ := (2 * E + 1) ^ 2 * (∑ p ∈ range p₀, (2 * (F * 2 ^ p) + 1) ^ 2 +
  ∑ p ∈ Ico p₀ (top + 1), (2 * (2 ^ (c - p) + F) + 1) * (2 * (2 ^ (c' - p) + F) + 1))

theorem NearRel'.seldom4 (H : NearRel' h g γ c c₂ c' E F top T dom) (hγ : γ ≠ 0) {l : ℕ}
    (hd : ∀ k₀ k₁ τ, dom k₀ k₁ τ → |k₀| ≤ 2 ^ l ∧ |k₁| ≤ 2 ^ l ∧ |τ.1| ≤ 1 ∧ |τ.2.1| ≤ 1 ∧
      ¬ (2 ∣ k₀ - τ.1 ∧ 2 ∣ k₁ - τ.2.1))
    (p₀ : ℕ) (n1 : 2 ^ l + E + 1 < C.n) (n2 : E * 2 ^ p₀ + 1 < C.n) (n3 : 2 ^ (c₂ - p₀) + F < 2 ^ c)
    (n4 : 2 ^ (c₂ - p₀) + F + (2 ^ (c' - p₀) + F) * 2 ^ c < C.n) :
    Seldom4 h g dom (nearCount c₂ c' E F p₀ top + #T) := by
  classical
  intro k₀ k₁ τ hτ
  obtain ⟨b₀, b₁, t₀, t₁, hpar⟩ := hd k₀ k₁ τ hτ
  let low := ((range p₀).sigma fun p => (around (k₀ / 2 ^ p) E ×ˢ around (k₁ / 2 ^ p) E) ×ˢ
    around 0 (F * 2 ^ p) ×ˢ around 0 (F * 2 ^ p)).image fun x : Σ _ : ℕ, (ℤ × ℤ) × ℤ × ℤ =>
      (((τ.1 - (k₀ - 2 ^ x.1 * x.2.1.1) : ℤ) : C.S), ((τ.2.1 - (k₁ - 2 ^ x.1 * x.2.1.2) : ℤ) : C.S),
        (τ.2.2 : C.S) - ((x.2.2.1 + x.2.2.2 * 2 ^ c : ℤ) : C.S) * γ)
  let high := ((Ico p₀ (top + 1)).sigma fun p => (around (k₀ / 2 ^ p) E ×ˢ around (k₁ / 2 ^ p) E) ×ˢ
    around 0 (2 ^ (c₂ - p) + F) ×ˢ around 0 (2 ^ (c' - p) + F)).image fun x : Σ _ : ℕ, (ℤ × ℤ) × ℤ × ℤ =>
      ((x.2.1.1 : C.S), (x.2.1.2 : C.S), ((x.2.2.1 + x.2.2.2 * 2 ^ c : ℤ) : C.S) * γ)
  let out := T.image fun t : C.S => (((k₀ - τ.1 : ℤ) : C.S), ((k₁ - τ.2.1 : ℤ) : C.S), t - (τ.2.2 : C.S))
  refine ⟨(low ∪ high ∪ out).erase 0, card_erase_le.trans ((card_union_le _ _).trans
    (add_le_add ((card_union_le _ _).trans ?_) card_image_le)), notMem_erase _ _, fun t P Q hP hQ he hz => ?_⟩
  · rw [nearCount, mul_add]
    exact add_le_add (card_image_le.trans (by simp [sq, mul_sum])) (card_image_le.trans (by simp [sq, mul_sum]))
  by_cases hT : t ∈ T
  · refine ⟨_, mem_erase.2 ⟨fun h0 => ?_, mem_union_right _ (mem_image_of_mem _ hT)⟩, ?_⟩
    · simp only [Prod.mk_eq_zero] at h0
      have small {x y : ℤ} (hx : |x| ≤ 2 ^ l) (hy : |y| ≤ 1) (h : ((x - y : ℤ) : C.S) = 0) : 2 ∣ x - y := by
        have h2 : (2 : ℤ) ^ l + E + 1 < C.n := by exact_mod_cast n1
        rw [eq_zero_of_cast h (by linarith [abs_sub x y, Int.natCast_nonneg E])]
        exact dvd_zero 2
      exact hpar ⟨small b₀ t₀ h0.1, small b₁ t₁ h0.2.1⟩
    · simp only [← intCast_smul] at he
      push_cast
      linear_combination (norm := module) he
  obtain ⟨κ₂, κ₃, ht, b₂, b₃, H⟩ := H k₀ k₁ τ hτ t hT
  obtain ⟨p, hp, a₀, a₁, a₂, a₃, hne, m₀, m₁, m₂, m₃, hr, hl⟩ := H P Q hP hQ hz
  rcases lt_or_ge p p₀ with hp₀ | hp₀
  · refine ⟨_, mem_erase.2 ⟨fun h0 => ?_, mem_union_left _ <| mem_union_left _ (mem_image.2
      ⟨⟨p, (a₀, a₁), κ₂ - 2 ^ p * a₂, κ₃ - 2 ^ p * a₃⟩, by
        simp only [mem_sigma, mem_range, mem_product, mem_around_zero]
        exact ⟨hp₀, ⟨m₀.mem, m₁.mem⟩, by exact_mod_cast m₂, by exact_mod_cast m₃⟩, rfl⟩)⟩, ?_⟩
    · simp only [Prod.mk_eq_zero] at h0
      have small {x y : ℤ} (hx : |x| ≤ 1) (hy : |y| ≤ E * 2 ^ p) : |x - y| < C.n := by
        have h1 : (E : ℤ) * 2 ^ p ≤ E * 2 ^ p₀ := by gcongr; exact one_le_two
        have h2 : (E : ℤ) * 2 ^ p₀ + 1 < C.n := by exact_mod_cast n2
        linarith [abs_sub x y]
      have z₀ := eq_zero_of_cast h0.1 (small t₀ m₀)
      have z₁ := eq_zero_of_cast h0.2.1 (small t₁ m₁)
      rcases p with _ | p
      · refine hl rfl ⟨by linear_combination -z₀, by linear_combination -z₁, ?_⟩
        simpa using (sub_eq_zero.1 h0.2.2).symm
      · exact hpar ⟨⟨2 ^ p * a₀, by linear_combination -z₀⟩, ⟨2 ^ p * a₁, by linear_combination -z₁⟩⟩
    · simp only [← intCast_smul] at he hr
      rw [← ht] at he
      push_cast at he hr ⊢
      linear_combination (norm := module) (2 : C.S) ^ p • hr - he
  · refine ⟨_, mem_erase.2 ⟨fun h0 => ?_, mem_union_left _ <| mem_union_right _ (mem_image.2
      ⟨⟨p, (a₀, a₁), a₂, a₃⟩, by
        simp only [mem_sigma, mem_Ico, mem_product, mem_around_zero]
        exact ⟨⟨hp₀, by omega⟩, ⟨m₀.mem, m₁.mem⟩, m₂.abs_le b₂ le_rfl, m₃.abs_le b₃ le_rfl⟩, rfl⟩)⟩, ?_⟩
    · simp only [Prod.mk_eq_zero] at h0
      have n1' : ((2 ^ (l - 0) + E : ℕ) : ℤ) < C.n := by exact_mod_cast Nat.lt_of_succ_lt n1
      have := eq_zero_of_cast h0.1 ((m₀.abs_le b₀ p.zero_le).trans_lt n1')
      have := eq_zero_of_cast h0.2.1 ((m₁.abs_le b₁ p.zero_le).trans_lt n1')
      have := eq_zero_of_cast_two ((mul_eq_zero.1 h0.2.2).resolve_right hγ) (m₂.abs_le b₂ hp₀)
        (m₃.abs_le b₃ hp₀) n3 n4
      tauto
    · simpa only [intCast_smul] using hr

theorem NearRel.seldom4 (H : NearRel h g γ c c' E F top dom) (hγ : γ ≠ 0) {l : ℕ}
    (hd : ∀ k₀ k₁ τ, dom k₀ k₁ τ → |k₀| ≤ 2 ^ l ∧ |k₁| ≤ 2 ^ l ∧ |τ.1| ≤ 1 ∧ |τ.2.1| ≤ 1 ∧
      ¬ (2 ∣ k₀ - τ.1 ∧ 2 ∣ k₁ - τ.2.1))
    (p₀ : ℕ) (n1 : 2 ^ l + E + 1 < C.n) (n2 : E * 2 ^ p₀ + 1 < C.n) (n3 : 2 ^ (c - p₀) + F < 2 ^ c)
    (n4 : 2 ^ (c - p₀) + F + (2 ^ (c' - p₀) + F) * 2 ^ c < C.n) :
    Seldom4 h g dom (nearCount c c' E F p₀ top) :=
  H.prime.seldom4 hγ hd p₀ n1 n2 n3 n4

theorem Seldom2.mono {f : C.S → C.S → C.Point → Fast C} {E N E' N' : ℕ} (H : Seldom2 f E N) (hE : E ≤ E')
    (hN : N ≤ N') : Seldom2 f E' N' :=
  let ⟨bad, h1, h2⟩ := H
  ⟨bad, h1.trans hE, fun a ha b hb => let ⟨S, h3, h4⟩ := h2 a ha b hb; ⟨S, h3.trans hN, h4⟩⟩

theorem Seldom4.mono {M M' : ℕ} {dom' : ℤ → ℤ → ℤ × ℤ × ℤ → Prop} (H : Seldom4 h g dom M)
    (hd : ∀ k₀ k₁ τ, dom' k₀ k₁ τ → dom k₀ k₁ τ) (hM : M ≤ M') : Seldom4 h g dom' M' :=
  fun k₀ k₁ τ hτ => let ⟨S, h1, h2⟩ := H k₀ k₁ τ (hd _ _ _ hτ); ⟨S, h1.trans hM, h2⟩

theorem plainDom_ok {l : ℕ} (k₀ k₁ : ℤ) (τ) (h : plainDom l k₀ k₁ τ) : |k₀| ≤ 2 ^ l ∧ |k₁| ≤ 2 ^ l ∧
    |τ.1| ≤ 1 ∧ |τ.2.1| ≤ 1 ∧ ¬ (2 ∣ k₀ - τ.1 ∧ 2 ∣ k₁ - τ.2.1) := by
  obtain ⟨a, b, c, rfl⟩ := h
  exact ⟨a, b, by simp, by simp, by simp only; omega⟩

theorem oddDom_ok {l : ℕ} (k₀ k₁ : ℤ) (τ) (h : oddDom l k₀ k₁ τ) : |k₀| ≤ 2 ^ l ∧ |k₁| ≤ 2 ^ l ∧
    |τ.1| ≤ 1 ∧ |τ.2.1| ≤ 1 ∧ ¬ (2 ∣ k₀ - τ.1 ∧ 2 ∣ k₁ - τ.2.1) := by
  obtain ⟨a, b, c, d, e⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at e
  rcases e with rfl | rfl | rfl | rfl <;> exact ⟨a, b, by simp, by simp, by simp only; omega⟩

end NistP.Vartime
