import LowerBounds.Timelock.Proof.Far.Tree
/-! The earliest key inside a gap of views has a long lead, and so the far leads over an interval add up to the rate. -/
namespace LowerBounds.Timelock.Far
open Real Finset
open scoped Classical

variable {K : Type*} (S : Sched K)

def Sched.Ex (y v : ℤ) : Prop := ∃ k, S.view k = v ∧ S.made k ≤ y
noncomputable def Sched.ld (M : ℕ) (v : ℤ) : ℕ := Nat.findGreatest (fun j => S.Ex (v - j) v) M

theorem Sched.ld_ex {M : ℕ} {v : ℤ} (h : S.ld M v ≠ 0) : S.Ex (v - S.ld M v) v :=
  Nat.findGreatest_of_ne_zero (P := fun j : ℕ => S.Ex (v - j) v) rfl h

theorem Sched.le_ld {M j : ℕ} {v : ℤ} (hj : j ≤ M) (h : S.Ex (v - j) v) : j ≤ S.ld M v :=
  Nat.le_findGreatest (P := fun j : ℕ => S.Ex (v - j) v) hj h

noncomputable def cap (ε : ℝ) (T : ℕ) : ℕ := T + ⌊ε * T⌋₊

theorem lead_lemma {ε : ℝ} {T : ℕ} (hε : 0 < ε) (hR : S.Serves ε T) {a b x : ℤ} (ha : (T : ℤ) - 1 ≤ a) (hax : a < x)
    (hxb : x < b) (hmin : ∀ z, a < z → z < b → x - S.ld (cap ε T) x ≤ z - S.ld (cap ε T) z) :
    T ≤ S.ld (cap ε T) x ∨ (b - a - 1 : ℝ) ≤ ε * (S.ld (cap ε T) x + 1) := by
  by_cases hT : T ≤ S.ld (cap ε T) x
  · exact Or.inl hT
  right
  set D := S.ld (cap ε T) x with hD
  have h1 := hmin (a + 1) (by omega) (by omega)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = a + 1 - (x - D - 1) := ⟨(a + 1 - (x - D - 1)).toNat, by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hdD : d ≤ D + 1 := by omega
  have hdT : d ≤ T := by omega
  obtain ⟨k, hc, hlo, hhi⟩ := hR (x - D - 1) (by omega) d hd1 hdT
  have hfl : ⌊ε * d⌋ ≤ (⌊ε * T⌋₊ : ℤ) := by
    rw [Int.natCast_floor_eq_floor (by positivity)]
    exact Int.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast hdT) hε.le)
  have hb : b ≤ S.view k := by
    by_contra hlt
    have h2 := hmin (S.view k) (by omega) (by omega)
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = S.view k - (x - D - 1) := ⟨(S.view k - (x - D - 1)).toNat, by omega⟩
    have h3 : j ≤ S.ld (cap ε T) (S.view k) := S.le_ld (by simp only [cap]; omega) ⟨k, rfl, by omega⟩
    omega
  have h4 : ((b - a - 1 : ℤ) : ℝ) ≤ (⌊ε * d⌋ : ℤ) := by exact_mod_cast (by omega : b - a - 1 ≤ ⌊ε * d⌋)
  have h5 := Int.floor_le (ε * d)
  have h6 : ε * d ≤ ε * (D + 1) := mul_le_mul_of_nonneg_left (by exact_mod_cast hdD) hε.le
  push_cast at h4
  linarith

noncomputable def Sched.w (ε : ℝ) (T H : ℕ) (v : ℤ) : ℕ := min (S.ld (cap ε T) v) T - H

theorem w_ge {ε : ℝ} {T H : ℕ} (hε : 0 < ε) (hH : H ≤ T) {G : ℝ} {x : ℤ}
    (h : T ≤ S.ld (cap ε T) x ∨ G - 1 ≤ ε * (S.ld (cap ε T) x + 1)) :
    min (G - len ε H) (len ε T - len ε H) ≤ ε * S.w ε T H x := by
  by_cases hT : T ≤ S.ld (cap ε T) x
  · refine (min_le_right _ _).trans (le_of_eq ?_)
    simp only [Sched.w, min_eq_right hT, len, Nat.cast_sub hH]; ring
  · refine (min_le_left _ _).trans ?_
    have h1 := h.resolve_left hT
    have h2 : S.ld (cap ε T) x ≤ S.w ε T H x + H := by simp only [Sched.w]; omega
    have h3 : (S.ld (cap ε T) x : ℝ) ≤ S.w ε T H x + H := by exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_left h3 hε.le
    simp only [len]; nlinarith

theorem sum_split (f : ℤ → ℝ) {a b x : ℤ} (hax : a < x) (hxb : x < b) :
    ∑ v ∈ Ioo a b, f v = ∑ v ∈ Ioo a x, f v + f x + ∑ v ∈ Ioo x b, f v := by
  have e : Ioo a b = Ioo a x ∪ insert x (Ioo x b) := by
    ext v; simp only [mem_Ioo, mem_union, mem_insert]; omega
  have d : Disjoint (Ioo a x) (insert x (Ioo x b)) := by
    rw [Finset.disjoint_left]; intro v; simp only [mem_Ioo, mem_insert]; omega
  rw [e, sum_union d, sum_insert (by simp)]; ring

theorem len_gt {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 1 < len ε n := by
  have : 0 < ε * (n + 1) := by positivity
  simp only [len]; linarith

theorem len_mono {ε : ℝ} (hε : 0 < ε) {m n : ℕ} (h : m ≤ n) : len ε m ≤ len ε n := by
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  simp only [len]; nlinarith

theorem interval_bound {ε : ℝ} {T H : ℕ} (hε : 0 < ε) (hH : H ≤ T) (hR : S.Serves ε T) (G : ℕ) :
    ∀ a b : ℤ, (T : ℤ) - 1 ≤ a → b - a = G → 1 ≤ G →
      ((G : ℝ) ≤ len ε T → g (len ε H) G ≤ ε * ∑ v ∈ Ioo a b, (S.w ε T H v : ℝ)) ∧
      rate (len ε T) (len ε H) * G - (len ε T - len ε H) ≤ ε * ∑ v ∈ Ioo a b, (S.w ε T H v : ℝ) := by
  have l0 := len_gt hε H
  have lT := len_gt hε T
  have lm := len_mono hε hH
  induction G using Nat.strong_induction_on with
  | _ G ih =>
  intro a b ha hG h1
  have hpos : (0 : ℝ) < G := by exact_mod_cast h1
  have hr := rate_le (L := len ε T) (by linarith : 0 < len ε H) lm hpos
  by_cases hone : G = 1
  · subst hone
    have e : Ioo a b = ∅ := by ext v; simp only [mem_Ioo, notMem_empty, iff_false]; omega
    have := g_one l0.le
    rw [e]; simp only [sum_empty, mul_zero, Nat.cast_one] at *
    exact ⟨fun _ => this, by linarith⟩
  obtain ⟨x, hx, hmin⟩ := exists_min_image (Ioo a b) (fun z => z - (S.ld (cap ε T) z : ℤ))
    ⟨a + 1, by simp only [mem_Ioo]; omega⟩
  rw [mem_Ioo] at hx
  have hl := w_ge S hε hH (G := G) (x := x) (by
    have := lead_lemma S hε hR ha hx.1 hx.2 fun z h1 h2 => hmin z (mem_Ioo.2 ⟨h1, h2⟩)
    have e : (G : ℝ) = b - a := by exact_mod_cast hG.symm
    rwa [e])
  obtain ⟨p, hp⟩ : ∃ p : ℕ, x - a = p := ⟨(x - a).toNat, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, b - x = q := ⟨(b - x).toNat, by omega⟩
  have i1 := ih p (by omega) a x ha hp (by omega)
  have i2 := ih q (by omega) x b (by omega) hq (by omega)
  have e : (G : ℝ) = p + q := by exact_mod_cast (by omega : G = p + q)
  have p0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have w0 : 0 ≤ ε * (S.w ε T H x : ℝ) := by positivity
  rw [sum_split _ hx.1 hx.2, mul_add, mul_add]
  have small : (G : ℝ) ≤ len ε T → g (len ε H) G ≤ ε * ∑ v ∈ Ioo a x, (S.w ε T H v : ℝ) + ε * S.w ε T H x +
      ε * ∑ v ∈ Ioo x b, (S.w ε T H v : ℝ) := by
    intro hs
    have s := g_step (L0 := len ε H) (by linarith) p0 q0
    rw [← e] at s
    rw [min_eq_left (by linarith)] at hl
    have := max_le hl w0
    linarith [i1.1 (by linarith), i2.1 (by linarith)]
  refine ⟨small, ?_⟩
  by_cases hs : (G : ℝ) ≤ len ε T
  · exact hr.trans (small hs)
  · rw [min_eq_right (by linarith)] at hl
    rw [e, mul_add]
    linarith [i1.2, i2.2]

end LowerBounds.Timelock.Far
