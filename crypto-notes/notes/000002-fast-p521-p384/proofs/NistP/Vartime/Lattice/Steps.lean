import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
/-!
# The steps of the lattice reduction on two words, as steps on integers

The longer of two numbers is replaced by its distance from the shorter one, shifted to the same length.
The rows that give the two numbers from the first two stay below `2 ^ 64` divided by the leading bit of the other number.
-/
namespace NistP.Vartime.Lattice

/-- The longer and the shorter number, their rows, and the places of their leading bits. -/
structure St where
  L : ℤ
  G : ℤ
  u1 : ℤ
  u2 : ℤ
  w1 : ℤ
  w2 : ℤ
  kL : ℕ
  kG : ℕ

def St.E (s : St) : ℤ := 2 ^ (s.kL - s.kG)

/-- `k` is the place of the leading bit. -/
def Top (v : ℤ) (k : ℕ) : Prop := 2 ^ k ≤ v ∧ v < 2 * 2 ^ k

inductive Step (s : St) : St → Prop
  | keep (σ D : ℤ) (k : ℕ) : σ = 1 ∨ σ = -1 → D = σ * (s.L - s.E * s.G) → 2 ^ s.kG ≤ D → Top D k →
      Step s ⟨D, s.G, σ * (s.u1 - s.E * s.w1), σ * (s.u2 - s.E * s.w2), s.w1, s.w2, k, s.kG⟩
  | swap (σ D : ℤ) (k : ℕ) : σ = 1 ∨ σ = -1 → D = σ * (s.L - s.E * s.G) → D < 2 ^ s.kG → k < s.kG → D = 0 ∨ Top D k →
      Step s ⟨s.G, D, s.w1, s.w2, σ * (s.u1 - s.E * s.w1), σ * (s.u2 - s.E * s.w2), s.kG, k⟩

inductive Start (x y : ℤ) : St → Prop
  | first (k : ℕ) : 2 ^ 63 ≤ x → k ≤ 63 → y = 0 ∨ Top y k → Start x y ⟨x, y, 1, 0, 0, 1, 63, k⟩
  | second (k : ℕ) : 2 ^ 63 ≤ y → k < 63 → x = 0 ∨ Top x k → Start x y ⟨y, x, 0, 1, 1, 0, 63, k⟩

/-- The states after `j` steps; a step is made while the shorter number has fewer than `lim` leading zeros. -/
inductive Reach (x y : ℤ) (lim : ℕ) : ℕ → St → Prop
  | start {s} : Start x y s → Reach x y lim 0 s
  | step {j s s'} : Reach x y lim j s → 2 ^ (64 - lim) ≤ s.G → Step s s' → Reach x y lim (j + 1) s'

/-! ## One column of the rows -/

/-- The signs of the entries `u` (longer) and `w` (shorter), and what is known where they agree. -/
def Signs (T L G a b E u w : ℤ) : Prop :=
  (u ≤ 0 ∧ 0 ≤ w) ∨ (0 ≤ u ∧ u ≤ w ∧ 2 * b ≤ a) ∨
  (0 ≤ w ∧ w * L ≤ u * G ∧ w * L * b ≤ T * (G - b) ∧ (2 * E - 1) * w ≤ u ∧ ∃ j, j * w ≤ u ∧ L < j * G)

/-- The same for the new entry `r` and the new number `D`, before the two are put in order. -/
def Mid (T D G b E r w : ℤ) : Prop :=
  (r ≤ 0 ∧ 0 ≤ w) ∨ (0 ≤ w ∧ w * D ≤ r * G ∧ w * D * b ≤ T * (G - b) ∧ (E - 1) * w ≤ r ∧ ∃ j, j * w ≤ r ∧ D < j * G)

theorem mid {T L G a b E u w σ D : ℤ} (hb : 0 < b) (hE : 1 ≤ E) (ha : a = E * b) (hL : a ≤ L) (hG : b ≤ G) (hG' : G < 2 * b)
    (hσ : σ = 1 ∨ σ = -1) (hD : D = σ * (L - E * G)) (h0 : 0 ≤ D) (p2 : w * a < T) (h : Signs T L G a b E u w) :
    Mid T D G b E (σ * (u - E * w)) w := by
  have hEG : 0 ≤ E * G := by nlinarith
  have hL0 : 0 < L := by nlinarith
  have over : 0 ≤ w → D = E * G - L → w * D * b ≤ T * (G - b) := fun hw e => by
    have h1 : D ≤ E * (G - b) := by nlinarith
    have h2 : w * D * b ≤ w * (E * (G - b)) * b := by gcongr
    have h3 : w * (E * (G - b)) * b = w * a * (G - b) := by rw [ha]; ring
    nlinarith
  rcases hσ with rfl | rfl
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, h3, h4, j, h5, h6⟩
    · exact .inl ⟨by nlinarith, h2⟩
    · exact .inl ⟨by nlinarith, by linarith⟩
    · refine .inr ⟨h1, by rw [hD]; nlinarith, le_trans ?_ h3, by nlinarith, j - E, by nlinarith, by rw [hD]; nlinarith⟩
      have : D ≤ L := by linarith
      gcongr
  · have e : D = E * G - L := by linarith
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, -⟩
    · have : 0 ≤ w * L := by positivity
      have : u * G ≤ 0 := by nlinarith
      exact .inr ⟨h2, by rw [e]; nlinarith, over h2 e, by nlinarith, E, by nlinarith, by nlinarith⟩
    · have hw : 0 ≤ w := by linarith
      have : u * G ≤ w * L := by nlinarith
      exact .inr ⟨hw, by rw [e]; nlinarith, over hw e, by nlinarith, E - 1, by nlinarith, by nlinarith⟩
    · exact .inl ⟨by nlinarith, h1⟩

theorem Mid.bound {T D G b E r w : ℤ} (hb : 0 < b) (hG : b ≤ G) (h0 : 0 ≤ D) (hE : 1 ≤ E) (hN : |r * G - w * D| < T)
    (h : Mid T D G b E r w) : |r| * b < T := by
  obtain ⟨n1, n2⟩ := abs_lt.1 hN
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, -⟩
  · rw [abs_of_nonpos h1]; nlinarith
  · have : 0 ≤ r := by nlinarith
    rw [abs_of_nonneg this]
    have h5 : r * b * G < T * G := by nlinarith
    exact lt_of_mul_lt_mul_right h5 (by linarith)

theorem Mid.keep {T D G a b E E' r w : ℤ} (hE : 2 * E' ≤ E) (h : Mid T D G b E r w) : Signs T D G a b E' r w := by
  rcases h with h | ⟨h1, h2, h3, h4, h5⟩
  · exact .inl h
  · exact .inr (.inr ⟨h1, h2, h3, by nlinarith, h5⟩)

theorem Mid.swap {T D G b b' E E' r w : ℤ} (hG : 0 < G) (h0 : 0 ≤ D) (hb : 2 * b' ≤ b) (h : Mid T D G b E r w) :
    Signs T G D b b' E' w r ∨ Signs T G D b b' E' (-w) (-r) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, -, -, -, j, h5, h6⟩
  · exact .inr (.inl ⟨by linarith, by linarith⟩)
  · have : 1 ≤ j := by by_contra c; nlinarith
    exact .inl (.inr (.inl ⟨h1, by nlinarith, hb⟩))

/-- What holds of one column. -/
structure Col (s : St) (u w : ℤ) : Prop where
  p1 : |u| * 2 ^ s.kG < 2 ^ 64
  p2 : |w| * 2 ^ s.kL < 2 ^ 64
  p3 : |w| * (2 * 2 ^ s.kG) ≤ 2 ^ 64
  signs : Signs (2 ^ 64) s.L s.G (2 ^ s.kL) (2 ^ s.kG) s.E u w ∨ Signs (2 ^ 64) s.L s.G (2 ^ s.kL) (2 ^ s.kG) s.E (-u) (-w)

structure Inv (x y : ℤ) (s : St) : Prop where
  eL : s.L = s.u1 * x + s.u2 * y
  eG : s.G = s.w1 * x + s.w2 * y
  det : s.u1 * s.w2 - s.u2 * s.w1 = 1 ∨ s.u1 * s.w2 - s.u2 * s.w1 = -1
  topL : Top s.L s.kL
  topG : s.G = 0 ∨ Top s.G s.kG
  le : s.kG ≤ s.kL
  maxL : s.L ≤ max x y
  Gy : s.G ≤ y
  c1 : Col s s.u1 s.w1
  c2 : Col s s.u2 s.w2

theorem St.split {s : St} (h : s.kG ≤ s.kL) : (2 : ℤ) ^ s.kL = s.E * 2 ^ s.kG := by
  rw [St.E, ← pow_add, Nat.sub_add_cancel h]

theorem two_mul_pow_le {j k : ℕ} (h : j < k) : (2 : ℤ) * 2 ^ j ≤ 2 ^ k := by
  rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) h

theorem Top.lt_of {v : ℤ} {j k : ℕ} (h : Top v j) (hk : v < 2 ^ k) : j < k :=
  (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).1 (h.1.trans_lt hk)

theorem Top.le_of {v : ℤ} {j k : ℕ} (h : Top v j) (hk : 2 ^ k ≤ v) : k ≤ j := by
  by_contra c
  exact absurd (h.2.trans_le (two_mul_pow_le (by omega))) (not_lt.2 hk)

theorem Inv.cross {x y s} (h : Inv x y s) :
    |s.u1 * s.G - s.w1 * s.L| = |y| ∧ |s.u2 * s.G - s.w2 * s.L| = |x| := by
  have e1 : s.u1 * s.G - s.w1 * s.L = (s.u1 * s.w2 - s.u2 * s.w1) * y := by rw [h.eL, h.eG]; ring
  have e2 : s.u2 * s.G - s.w2 * s.L = -(s.u1 * s.w2 - s.u2 * s.w1) * x := by rw [h.eL, h.eG]; ring
  rw [e1, e2]
  rcases h.det with e | e <;> rw [e] <;> simp

theorem Start.inv {x y s} (hx : 0 ≤ x) (hx' : x < 2 ^ 64) (hy : 0 ≤ y) (hy' : y < 2 ^ 64) (h : Start x y s) : Inv x y s := by
  have p (k : ℕ) (hk : k ≤ 63) : (2 : ℤ) ^ k ≤ 2 ^ 63 := pow_le_pow_right₀ (by norm_num) hk
  have one (s : St) (h1 : s.kG ≤ 63) (h2 : s.kL = 63) : Col s 1 0 ∧ Col s 0 1 := by
    have := p _ h1
    refine ⟨⟨?_, ?_, ?_, .inr (.inl ⟨?_, ?_⟩)⟩, ⟨?_, ?_, ?_, .inl (.inl ⟨?_, ?_⟩)⟩⟩ <;> (try rw [h2]) <;> norm_num at this ⊢ <;> linarith
  rcases h with ⟨k, h1, h2, h3⟩ | ⟨k, h1, h2, h3⟩
  · exact ⟨by simp, by simp, by simp, ⟨h1, by norm_num at hx' ⊢; exact hx'⟩, h3, h2, le_max_left .., le_rfl, (one _ h2 rfl).1, (one _ h2 rfl).2⟩
  · refine ⟨by simp, by simp, by simp, ⟨h1, by norm_num at hy' ⊢; exact hy'⟩, h3, h2.le, le_max_right .., ?_, (one _ h2.le rfl).2, (one _ h2.le rfl).1⟩
    rcases h3 with rfl | h3
    · exact hy
    · exact (h3.2.trans_le (two_mul_pow_le h2)).le.trans h1

/-- The distance is below the leading bit of the longer number. -/
theorem Inv.dist {x y s} (h : Inv x y s) (hG : Top s.G s.kG) {σ D : ℤ} (hσ : σ = 1 ∨ σ = -1) (hD : D = σ * (s.L - s.E * s.G)) :
    D < 2 ^ s.kL := by
  have e := St.split h.le
  have hE : 0 < s.E := by unfold St.E; positivity
  obtain ⟨a, b⟩ := h.topL
  obtain ⟨c, d⟩ := hG
  rcases hσ with rfl | rfl <;> nlinarith

theorem Col.mid {x y s u w} (h : Inv x y s) (hG : Top s.G s.kG) (c : Col s u w) (hN : |u * s.G - w * s.L| < 2 ^ 64) {σ D : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hD : D = σ * (s.L - s.E * s.G)) (h0 : 0 ≤ D) :
    |σ * (u - s.E * w)| * 2 ^ s.kG < 2 ^ 64 ∧
      (Mid (2 ^ 64) D s.G (2 ^ s.kG) s.E (σ * (u - s.E * w)) w ∨ Mid (2 ^ 64) D s.G (2 ^ s.kG) s.E (-(σ * (u - s.E * w))) (-w)) := by
  have hE : 1 ≤ s.E := one_le_pow₀ (by norm_num)
  have hb : (0 : ℤ) < 2 ^ s.kG := by positivity
  have hN' : |σ * (u - s.E * w) * s.G - w * D| < 2 ^ 64 := by
    rw [show σ * (u - s.E * w) * s.G - w * D = σ * (u * s.G - w * s.L) by rw [hD]; ring]
    rcases hσ with rfl | rfl <;> simpa [abs_sub_comm] using hN
  have pa : (0 : ℤ) ≤ 2 ^ s.kL := by positivity
  rcases c.signs with k | k
  · have m := Lattice.mid hb hE (St.split h.le) h.topL.1 hG.1 hG.2 hσ hD h0
      ((mul_le_mul_of_nonneg_right (le_abs_self w) pa).trans_lt c.p2) k
    exact ⟨m.bound hb hG.1 h0 hE hN', .inl m⟩
  · have m := Lattice.mid hb hE (St.split h.le) h.topL.1 hG.1 hG.2 hσ hD h0
      ((mul_le_mul_of_nonneg_right (neg_le_abs w) pa).trans_lt c.p2) k
    rw [show σ * (-u - s.E * -w) = -(σ * (u - s.E * w)) by ring] at m
    have := m.bound hb hG.1 h0 hE (by rwa [show -(σ * (u - s.E * w)) * s.G - -w * D = -(σ * (u - s.E * w) * s.G - w * D) by ring, abs_neg])
    exact ⟨by rwa [abs_neg] at this, .inr m⟩

theorem Step.inv {x y s s'} (hx : 0 ≤ x) (hx' : x < 2 ^ 64) (hy : 0 ≤ y) (hy' : y < 2 ^ 64) (h : Inv x y s) (hG : Top s.G s.kG)
    (st : Step s s') : Inv x y s' ∧ s'.kL + s'.kG < s.kL + s.kG := by
  obtain ⟨n1, n2⟩ := h.cross
  rw [abs_of_nonneg hy] at n1
  rw [abs_of_nonneg hx] at n2
  have hb : (0 : ℤ) < 2 ^ s.kG := by positivity
  have det {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : σ * (s.u1 * s.w2 - s.u2 * s.w1) = 1 ∨ σ * (s.u1 * s.w2 - s.u2 * s.w1) = -1 := by
    rcases hσ with rfl | rfl <;> rcases h.det with e | e <;> simp [e]
  rcases st with ⟨σ, D, k, hσ, hD, h1, h2⟩ | ⟨σ, D, k, hσ, hD, h1, h2, h3⟩
  · have h0 : 0 ≤ D := hb.le.trans h1
    have lt := h.dist hG hσ hD
    have hk := h2.lt_of lt
    have hk' := h2.le_of h1
    have col {u w} (c : Col s u w) (hN : |u * s.G - w * s.L| < 2 ^ 64) :
        Col ⟨D, s.G, σ * (s.u1 - s.E * s.w1), σ * (s.u2 - s.E * s.w2), s.w1, s.w2, k, s.kG⟩ (σ * (u - s.E * w)) w := by
      obtain ⟨a, b⟩ := c.mid h hG hN hσ hD h0
      have e : 2 * (2 : ℤ) ^ (k - s.kG) ≤ s.E := two_mul_pow_le (by omega)
      exact ⟨a, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk.le) (abs_nonneg w)) c.p2, c.p3,
        b.imp (·.keep e) (·.keep e)⟩
    refine ⟨⟨?_, h.eG, ?_, h2, .inr hG, hk', (lt.le.trans h.topL.1).trans h.maxL, h.Gy, col h.c1 (by linarith), col h.c2 (by linarith)⟩,
      by simpa using hk⟩
    · show D = _; rw [hD, h.eL, h.eG]; ring
    · have := det hσ
      rwa [show σ * (s.u1 * s.w2 - s.u2 * s.w1) = σ * (s.u1 - s.E * s.w1) * s.w2 - σ * (s.u2 - s.E * s.w2) * s.w1 by ring] at this
  · have h0 : 0 ≤ D := h3.elim (·.ge) fun t => le_trans (by positivity) t.1
    have e := two_mul_pow_le h2
    have pk : (0 : ℤ) < 2 ^ k := by positivity
    have col {u w} (c : Col s u w) (hN : |u * s.G - w * s.L| < 2 ^ 64) :
        Col ⟨s.G, D, s.w1, s.w2, σ * (s.u1 - s.E * s.w1), σ * (s.u2 - s.E * s.w2), s.kG, k⟩ w (σ * (u - s.E * w)) := by
      obtain ⟨a, b⟩ := c.mid h hG hN hσ hD h0
      have p3 := c.p3
      refine ⟨?_, a, (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans a.le, ?_⟩
      · show |w| * 2 ^ k < _
        have := abs_nonneg w
        have : |w| * (2 * 2 ^ k) ≤ |w| * 2 ^ s.kG := by gcongr
        nlinarith
      · rcases b with b | b
        · exact b.swap (hb.trans_le hG.1) h0 e
        · simpa only [neg_neg] using (b.swap (hb.trans_le hG.1) h0 e).symm
    refine ⟨⟨h.eG, ?_, ?_, hG, h3, h2.le, h.Gy.trans (le_max_right ..), (h1.le.trans hG.1).trans h.Gy, col h.c1 (by linarith),
      col h.c2 (by linarith)⟩, by have := h.le; simp only; omega⟩
    · show D = _; rw [hD, h.eL, h.eG]; ring
    · have := (det hσ).symm
      rw [show σ * (s.u1 * s.w2 - s.u2 * s.w1) = -(s.w1 * (σ * (s.u2 - s.E * s.w2)) - s.w2 * (σ * (s.u1 - s.E * s.w1))) by ring] at this
      exact this.imp (by intro; linarith) (by intro; linarith)

theorem Inv.top {x y s} (h : Inv x y s) {lim : ℕ} (hG : 2 ^ (64 - lim) ≤ s.G) : Top s.G s.kG :=
  h.topG.resolve_left (ne_of_gt (lt_of_lt_of_le (by positivity) hG))

theorem Reach.inv {x y lim j s} (hx : 0 ≤ x) (hx' : x < 2 ^ 64) (hy : 0 ≤ y) (hy' : y < 2 ^ 64) (h : Reach x y lim j s) :
    Inv x y s ∧ j + s.kL + s.kG ≤ 126 := by
  induction h with
  | start h => exact ⟨h.inv hx hx' hy hy', by cases h <;> simp only <;> omega⟩
  | step _ hG st ih =>
    obtain ⟨a, b⟩ := st.inv hx hx' hy hy' ih.1 (ih.1.top hG)
    exact ⟨a, by omega⟩

end NistP.Vartime.Lattice
