import NistP.Vartime.Lattice.Stage
/-!
# What a run of steps returns
-/
namespace NistP.Vartime.Lattice

theorem two_mul_abs_le {v m : ℤ} : 2 * |v| ≤ m ↔ -m ≤ 2 * v ∧ 2 * v ≤ m := by
  rw [← abs_le, abs_mul]; norm_num

/-- What a run of steps returns. -/
def Stage (x y : ℤ) (lim : ℕ) (z : St) : Prop := (∃ j, Reach x y lim j z) ∧ z.G < 2 ^ (64 - lim)

structure Out (n U A s B t x y : ℤ) (lim : ℕ) (z : St) : Prop where
  eL : z.L = z.u1 * x + z.u2 * y
  eG : z.G = z.w1 * x + z.w2 * y
  L0 : 0 ≤ z.L
  G0 : 0 ≤ z.G
  Lm : z.L ≤ max x y
  Gy : z.G ≤ y
  ou : z.u1 * z.u2 ≤ 0
  ow : z.w1 * z.w2 ≤ 0
  u1 : |z.u1| < 2 ^ 31
  u2 : |z.u2| < 2 ^ 31
  w1 : |z.w1| < 2 ^ 31
  w2 : |z.w2| < 2 ^ 31
  shape : Shape n (z.tL A B) (z.tL s t) (z.tG A B) (z.tG s t)
  low : 3 * (2 ^ (64 - lim) * U) ≤ 4 * z.tL A B
  small : 2 * |z.tG A B| ≤ 3 * (2 ^ (64 - lim) * U)
  unit : z.L < 2 ^ 63 ∨ |z.u1| ≤ 1 ∧ |z.u2| ≤ 1
  kind : (z.u1 = 1 ∧ z.u2 = 0 ∧ z.w1 = 0 ∧ z.w2 = 1 ∧ 2 ^ 63 ≤ x) ∨ (z.u1 = 0 ∧ z.u2 = 1 ∧ z.w1 = 1 ∧ z.w2 = 0 ∧ 2 ^ 63 ≤ y) ∨
    (2 ^ 33 ≤ x ∧ 2 ^ 33 ≤ y ∧ z.L ≤ y ∧ 4 * z.tL A B ≤ 5 * (z.L * U))

theorem Stage.out {n U A s B t x y : ℤ} {lim : ℕ} {z} (hU : 0 < U) (l1 : 1 ≤ lim) (hl : lim ≤ 31) (hx : 0 ≤ x) (hx' : x < 2 ^ 64)
    (hy : 0 ≤ y) (hy' : y < 2 ^ 64) (hA : Near U A x) (hB : Near U B y) (J : Shape n A s B t) (h : Stage x y lim z) :
    Out n U A s B t x y lim z := by
  obtain ⟨⟨j, r⟩, hG⟩ := h
  have i := (r.inv hx hx' hy hy').1
  obtain ⟨sh, k⟩ := (r.ghost hU hl hx hx' hy hy' hA hB J).stop hG
  have p := pow33 hl
  have p' : (2 : ℤ) ^ (64 - lim) ≤ 2 ^ 63 := pow_le_pow_right₀ (by norm_num) (by omega)
  have G0 : 0 ≤ z.G := i.topG.elim (·.ge) fun t => le_trans (by positivity) t.1
  have L0 : 0 ≤ z.L := le_trans (by positivity) i.topL.1
  have mU := mul_le_mul_of_nonneg_right p hU.le
  have mU' := mul_le_mul_of_nonneg_right p' hU.le
  rcases k with k | k
  · obtain ⟨a1, a2⟩ := hA
    obtain ⟨b1, b2⟩ := hB
    have h2 := mul_le_mul_of_nonneg_right hG.le hU.le
    have h3 := mul_nonneg G0 hU.le
    rcases k with ⟨k, h1, -, -⟩ | ⟨k, h1, -, -⟩
    all_goals
      have := mul_le_mul_of_nonneg_right h1 hU.le
      refine ⟨i.eL, i.eG, L0, G0, i.maxL, i.Gy, by simp, by simp, by simp, by simp, by simp, by simp, sh, ?_, ?_, by simp,
        by first | exact .inl ⟨rfl, rfl, rfl, rfl, h1⟩ | exact .inr (.inl ⟨rfl, rfl, rfl, rfl, h1⟩)⟩ <;>
        simp only [St.tL, St.tG, one_mul, zero_mul, add_zero, zero_add] at h2 h3 ⊢
      · linarith
      · rw [two_mul_abs_le]; constructor <;> linarith
  · obtain ⟨x33, y33, low, Ly, r1, r2, big⟩ := k
    have q1 := i.c1.p2
    have q2 := i.c2.p2
    have top := i.topL
    have ou : z.u1 * z.u2 ≤ 0 := opposite (x := x) (y := y) (by linarith) (by linarith) (by rw [← i.eL, abs_of_nonneg L0]; exact i.maxL)
    have ow : z.w1 * z.w2 ≤ 0 :=
      opposite (x := x) (y := y) (by linarith) (by linarith) (by rw [← i.eG, abs_of_nonneg G0]; exact i.Gy.trans (le_max_right ..))
    have eu := Near.row hU hA hB ou (le_max_left ..) (le_max_right ..)
    have ew := Near.row hU hA hB ow (le_max_left ..) (le_max_right ..)
    rw [← i.eL] at eu
    rw [← i.eG] at ew
    have unit : z.L < 2 ^ 63 ∨ (2 : ℤ) ^ 63 ≤ 2 ^ z.kL := (lt_or_ge z.L (2 ^ 63)).imp_right fun h => pow_le_pow_right₀ (by norm_num) (top.le_of h)
    have tL := top.1
    generalize (2 : ℤ) ^ z.kL = b at *
    have b33 := p.trans low
    have lt {v : ℤ} (h : |v| * b < 2 ^ 64) : |v| < 2 ^ 31 := by have := abs_nonneg v; nlinarith
    have lt' {v : ℤ} (h : |v| * (2 * b) ≤ 2 ^ 64) : |v| < 2 ^ 31 := lt (by have := abs_nonneg v; nlinarith)
    have mu : max |z.u1| |z.u2| * (2 * b) ≤ 2 ^ 64 := by rcases max_choice |z.u1| |z.u2| with e | e <;> rwa [e]
    have mw : max |z.w1| |z.w2| * (1 * 2 ^ (64 - lim)) ≤ 2 ^ 64 := by
      have k {v : ℤ} (h : |v| * b < 2 ^ 64) : |v| * (1 * 2 ^ (64 - lim)) ≤ 2 ^ 64 := by have := abs_nonneg v; nlinarith
      rcases max_choice |z.w1| |z.w2| with e | e <;> rw [e]
      exacts [k q1, k q2]
    have su := mul_le_mul_of_nonneg_right (small_of b33 mu (le_max_of_le_left (abs_nonneg _)) (by norm_num)) hU.le
    have sw := mul_le_mul_of_nonneg_right (small_of p mw (le_max_of_le_left (abs_nonneg _)) (by norm_num)) hU.le
    have h1 := mul_le_mul_of_nonneg_right low hU.le
    have h2 := mul_le_mul_of_nonneg_right hG.le hU.le
    have h3 := mul_nonneg G0 hU.le
    have h4 := mul_le_mul_of_nonneg_right tL hU.le
    obtain ⟨e1, e2⟩ := abs_le.1 eu
    obtain ⟨e3, e4⟩ := abs_le.1 ew
    refine ⟨i.eL, i.eG, L0, G0, i.maxL, i.Gy, ou, ow, lt' r1, lt' r2, lt q1, lt q2, sh, by linarith, ?_, unit.imp_right fun h => ?_,
      .inr (.inr ⟨x33, y33, Ly, by unfold St.tL; linarith⟩)⟩
    · rw [two_mul_abs_le]; unfold St.tG; constructor <;> linarith
    · have k {v : ℤ} (hv : |v| * (2 * b) ≤ 2 ^ 64) : |v| ≤ 1 := by have := abs_nonneg v; nlinarith
      exact ⟨k r1, k r2⟩

end NistP.Vartime.Lattice
