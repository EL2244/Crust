import NistP.Vartime.Lattice.Out
/-!
# One round of the lattice reduction on integers

Two runs of steps, on the top 64 bits of the two numbers and then on the top 64 bits of what these give on the top 127 bits.
-/
namespace NistP.Vartime.Lattice

theorem floor_row {c A B X Y p q m : ℤ} (a1 : X * c ≤ A) (a2 : A ≤ (X + 1) * c) (b1 : Y * c ≤ B) (b2 : B ≤ (Y + 1) * c)
    (o : p * q ≤ 0) (hp : |p| ≤ m) (hq : |q| ≤ m) : |p * A + q * B - (p * X + q * Y) * c| ≤ m * c := by
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  rw [show p * A + q * B - (p * X + q * Y) * c = p * (A - X * c) + q * (B - Y * c) by ring]
  have : 0 ≤ A - X * c ∧ A - X * c ≤ c ∧ 0 ≤ B - Y * c ∧ B - Y * c ≤ c := ⟨by linarith, by linarith, by linarith, by linarith⟩
  generalize A - X * c = e at *
  generalize B - Y * c = f at *
  obtain ⟨e1, e2, f1, f2⟩ := this
  rcases mul_nonpos_iff.1 o with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

theorem unit_row {A B p q : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B) (o : p * q ≤ 0) (hp : |p| ≤ 1) (hq : |q| ≤ 1) : |p * A + q * B| ≤ max A B := by
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have := le_max_left A B
  have := le_max_right A B
  rcases mul_nonpos_iff.1 o with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

/-- The limit of a run that begins `d` places above `S`. -/
theorem limit {S M : ℤ} {d : ℕ} (hM : 0 < M) (h : S * 2 ^ d = 2 ^ 64 * M) :
    S ≤ 2 ^ (64 - min d 31) * M ∧ (d ≤ 31 → S = 2 ^ (64 - min d 31) * M) := by
  have key (hd : d ≤ 31) : S = 2 ^ (64 - min d 31) * M := by
    have : (2 : ℤ) ^ 64 = 2 ^ (64 - d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
    rw [min_eq_left hd]
    exact mul_right_cancel₀ (show (2 : ℤ) ^ d ≠ 0 by positivity) (by rw [h, this]; ring)
  refine ⟨?_, key⟩
  rcases le_total d 31 with hd | hd
  · exact (key hd).le
  · rw [min_eq_right hd]
    have : (2 : ℤ) ^ 31 ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    by_contra c
    norm_num at c
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ S by linarith)
    linarith

def sg (t : ℤ) : ℤ := if t < 0 then -1 else 1
/-- The complement of a negative number. -/
def mag (t : ℤ) : ℤ := if t < 0 then -t - 1 else t

theorem mag_near (t : ℤ) : 0 ≤ mag t ∧ mag t ≤ sg t * t ∧ sg t * t ≤ mag t + 1 ∧ (sg t = 1 ∨ sg t = -1) ∧ mag t ≤ |t| := by
  unfold sg mag
  split <;> rename_i h
  · exact ⟨by linarith, by linarith, by linarith, .inr rfl, by linarith [neg_le_abs t]⟩
  · exact ⟨by linarith, by linarith, by linarith, .inl rfl, le_abs_self t⟩

theorem Shape.signs {n A s B t σ ρ : ℤ} (h : Shape n A s B t) (hσ : σ = 1 ∨ σ = -1) (hρ : ρ = 1 ∨ ρ = -1) :
    Shape n (σ * A) (σ * s) (ρ * B) (ρ * t) := by
  rcases hσ with rfl | rfl <;> rcases hρ with rfl | rfl <;> simp only [one_mul, neg_mul]
  exacts [h, h.neg_right, h.neg_left, h.neg_left.neg_right]

/-- The numbers at the start of a round: `X`, `Y` are their top 127 bits, counted in units `c`, and the longer one has `d` places above `S`. -/
structure Top127 (A B X Y c S : ℤ) (d : ℕ) : Prop where
  c0 : 0 < c
  A0 : 0 ≤ A
  B0 : 0 ≤ B
  a1 : X * c ≤ A
  a2 : A < (X + 1) * c
  b1 : Y * c ≤ B
  b2 : B < (Y + 1) * c
  X1 : X < 2 ^ 127
  Y1 : Y < 2 ^ 127
  eS : S * 2 ^ d = 2 ^ 127 * c
  d1 : 1 ≤ d

section
variable {n A s B t X Y c S : ℤ} {d : ℕ} {z : St}

theorem Top127.words (h : Top127 A B X Y c S d) : (0 ≤ X / 2 ^ 63 ∧ X / 2 ^ 63 < 2 ^ 64) ∧ (0 ≤ Y / 2 ^ 63 ∧ Y / 2 ^ 63 < 2 ^ 64) ∧
    (X / 2 ^ 63 * (2 ^ 63 * c) ≤ A ∧ A ≤ (X / 2 ^ 63 + 1) * (2 ^ 63 * c)) ∧ Y / 2 ^ 63 * (2 ^ 63 * c) ≤ B ∧ B ≤ (Y / 2 ^ 63 + 1) * (2 ^ 63 * c) := by
  have k {A X : ℤ} (A0 : 0 ≤ A) (a1 : X * c ≤ A) (a2 : A < (X + 1) * c) (X1 : X < 2 ^ 127) : (0 ≤ X / 2 ^ 63 ∧ X / 2 ^ 63 < 2 ^ 64) ∧
      X / 2 ^ 63 * (2 ^ 63 * c) ≤ A ∧ A ≤ (X / 2 ^ 63 + 1) * (2 ^ 63 * c) := by
    have c0 := h.c0
    have X0 : 0 ≤ X := by by_contra k; nlinarith
    have e1 : X / 2 ^ 63 * 2 ^ 63 ≤ X := by omega
    have e2 : X + 1 ≤ (X / 2 ^ 63 + 1) * 2 ^ 63 := by omega
    exact ⟨⟨by omega, by omega⟩, by nlinarith, by nlinarith⟩
  have a := k h.A0 h.a1 h.a2 h.X1
  have b := k h.B0 h.b1 h.b2 h.Y1
  exact ⟨a.1, b.1, a.2, b.2⟩

theorem Top127.first (h : Top127 A B X Y c S d) (J : Shape n A s B t) (hz : Stage (X / 2 ^ 63) (Y / 2 ^ 63) (min d 31) z) :
    Out n (2 ^ 63 * c) A s B t (X / 2 ^ 63) (Y / 2 ^ 63) (min d 31) z := by
  obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩, ⟨a1, a2⟩, b1, b2⟩ := h.words
  have c0 := h.c0
  exact hz.out (by positivity) (le_min h.d1 (by norm_num)) (min_le_right ..) x0 x1 y0 y1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ J

/-- What the first run gives: on the top 127 bits, and on the numbers. -/
theorem Top127.tops (h : Top127 A B X Y c S d) (J : Shape n A s B t) (hz : Stage (X / 2 ^ 63) (Y / 2 ^ 63) (min d 31) z) :
    (2 ^ 95 ≤ z.tL X Y ∧ z.tL X Y < 2 ^ 127 ∧ |z.tG X Y| < 2 ^ 127) ∧
    |z.tL A B - z.tL X Y * c| ≤ 2 ^ 31 * c ∧ |z.tG A B - z.tG X Y * c| ≤ 2 ^ 31 * c ∧
    (z.tL A B ≤ max A B ∨ z.tL A B ≤ (2 ^ 63 + 2 ^ 31) * (2 ^ 63 * c)) ∧ |z.tG A B| ≤ (2 ^ 63 + 2 ^ 31) * (2 ^ 63 * c) ∧
    z.tL A B ≤ max A B + 2 ^ 31 * (2 ^ 63 * c) ∧ |z.tG A B| ≤ max A B + 2 ^ 31 * (2 ^ 63 * c) := by
  have o := h.first J hz
  obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩, ⟨a1, a2⟩, b1, b2⟩ := h.words
  have c0 := h.c0
  have e0 := floor_row h.a1 h.a2.le h.b1 h.b2.le o.ou o.u1.le o.u2.le
  have e1 := floor_row h.a1 h.a2.le h.b1 h.b2.le o.ow o.w1.le o.w2.le
  have f0 := abs_le.1 (floor_row a1 a2 b1 b2 o.ou o.u1.le o.u2.le)
  have f1 := abs_le.1 (floor_row a1 a2 b1 b2 o.ow o.w1.le o.w2.le)
  rw [← o.eL] at f0
  rw [← o.eG] at f1
  have p := mul_le_mul_of_nonneg_right (pow33 (min_le_right d 31)) (show 0 ≤ 2 ^ 63 * c by positivity)
  have G63 : z.G < 2 ^ 63 := hz.2.trans_le (pow_le_pow_right₀ (by norm_num) (by have := h.d1; omega))
  have low := o.low
  have X0 : 0 ≤ X := by omega
  have Y0 : 0 ≤ Y := by omega
  have gU := mul_le_mul_of_nonneg_right G63.le (show 0 ≤ 2 ^ 63 * c by positivity)
  have g0 := mul_nonneg o.G0 (show 0 ≤ 2 ^ 63 * c by positivity)
  have mA := le_max_left A B
  have mB := le_max_right A B
  have mx {v : ℤ} (hv : v ≤ max (X / 2 ^ 63) (Y / 2 ^ 63)) : v * (2 ^ 63 * c) ≤ max A B := by
    rcases le_max_iff.1 hv with e | e <;> have := mul_le_mul_of_nonneg_right e (show 0 ≤ 2 ^ 63 * c by positivity) <;> linarith
  have mL := mx o.Lm
  have mG := mx (o.Gy.trans (le_max_right ..))
  have gB : |z.tG A B| ≤ (2 ^ 63 + 2 ^ 31) * (2 ^ 63 * c) := by rw [abs_le]; unfold St.tG; constructor <;> linarith [f1.1, f1.2]
  obtain ⟨e2, e3⟩ := abs_le.1 e0
  obtain ⟨e4, e5⟩ := abs_le.1 e1
  obtain ⟨g1, g2⟩ := abs_le.1 gB
  have up : (z.tL X Y < 2 ^ 127) ∧ (z.tL A B ≤ max A B ∨ z.tL A B ≤ (2 ^ 63 + 2 ^ 31) * (2 ^ 63 * c)) := by
    rcases o.unit with k | ⟨k1, k2⟩
    · have := mul_le_mul_of_nonneg_right k.le (show 0 ≤ 2 ^ 63 * c by positivity)
      exact ⟨lt_of_mul_lt_mul_right (by unfold St.tL; linarith [f0.2]) c0.le, .inr (by unfold St.tL; linarith [f0.2])⟩
    · exact ⟨((le_abs_self _).trans (unit_row X0 Y0 o.ou k1 k2)).trans_lt (max_lt h.X1 h.Y1),
        .inl ((le_abs_self _).trans (unit_row h.A0 h.B0 o.ou k1 k2))⟩
  refine ⟨⟨le_of_mul_le_mul_right (by unfold St.tL at *; linarith) c0, up.1, ?_⟩, e0, e1, up.2, gB, by unfold St.tL; linarith [f0.2], ?_⟩
  · rw [abs_lt]
    unfold St.tG at *
    exact ⟨lt_of_mul_lt_mul_right (by linarith) c0.le, lt_of_mul_lt_mul_right (by linarith) c0.le⟩
  · rw [abs_le]; unfold St.tG; constructor <;> linarith [f1.1, f1.2, h.A0]

/-- The rows of the second run, on the top words of `τ₀` and `τ₁`; it is left out if these are below `S`. -/
def Second (τ0 τ1 : ℤ) (up d : ℕ) (p0 q0 p1 q1 : ℤ) : Prop :=
  (d < up ∧ p0 = 1 ∧ q0 = 0 ∧ p1 = 0 ∧ q1 = 1) ∨
  (up ≤ d ∧ ∃ z, Stage (τ0 / 2 ^ (64 - up)) (τ1 / 2 ^ (64 - up)) (min (d + 1 - up) 31) z ∧ p0 = z.u1 ∧ q0 = z.u2 ∧ p1 = z.w1 ∧ q1 = z.w2)

theorem near_of {c V τ U : ℤ} (c0 : 0 < c) (hU : 2 ^ 32 ≤ U) (h1 : τ * c - 2 ^ 31 * c ≤ V) (h2 : V ≤ (τ + 1) * c + 2 ^ 31 * c) :
    Near (U * c) V (τ / U) := by
  have U0 : 0 < U := by linarith
  have e1 : τ / U * U ≤ τ := Int.ediv_mul_le _ U0.ne'
  have e2 : τ + 1 ≤ (τ / U + 1) * U := Int.lt_ediv_add_one_mul_self _ U0
  have := mul_le_mul_of_nonneg_right e1 c0.le
  have := mul_le_mul_of_nonneg_right e2 c0.le
  have := mul_le_mul_of_nonneg_right hU c0.le
  constructor <;> nlinarith

/-- The words of the second run, and what they stand for. -/
theorem Top127.second (h : Top127 A B X Y c S d) (J : Shape n A s B t) (hz : Stage (X / 2 ^ 63) (Y / 2 ^ 63) (min d 31) z) {up : ℕ}
    (top : Top (max (mag (z.tL X Y)) (mag (z.tG X Y))) (127 - up)) (u64 : up ≤ 127) :
    let U : ℤ := 2 ^ (64 - up)
    let x := mag (z.tL X Y) / U
    let y := mag (z.tG X Y) / U
    (1 ≤ up ∧ up ≤ 32) ∧ (0 ≤ x ∧ x < 2 ^ 64 ∧ 0 ≤ y ∧ y < 2 ^ 64 ∧ 2 ^ 63 ≤ max x y) ∧ sg (z.tL X Y) = 1 ∧
      Near (U * c) (z.tL A B) x ∧ Near (U * c) (sg (z.tG X Y) * z.tG A B) y := by
  intro U x y
  obtain ⟨⟨t1, t2, t3⟩, e0, e1, -⟩ := h.tops J hz
  have s0 : sg (z.tL X Y) = 1 := if_neg (by linarith)
  have m0 : mag (z.tL X Y) = z.tL X Y := if_neg (by linarith)
  obtain ⟨k1, k2, k3, k4, k5⟩ := mag_near (z.tG X Y)
  have lo : 95 ≤ 127 - up := top.le_of (le_max_of_le_left (by rw [m0]; exact t1))
  have hi : 127 - up < 127 := top.lt_of (max_lt (by rw [m0]; exact t2) (k5.trans_lt t3))
  have hU : 2 ^ 32 ≤ U := pow_le_pow_right₀ (by norm_num) (by omega)
  have U0 : 0 < U := by positivity
  have e : (2 : ℤ) ^ (127 - up) = 2 ^ 63 * U := by rw [← pow_add]; congr 1; omega
  obtain ⟨a, b⟩ := top
  rw [e] at a b
  have lt {τ : ℤ} (h0 : 0 ≤ τ) (h1 : τ < 2 * (2 ^ 63 * U)) : 0 ≤ τ / U ∧ τ / U < 2 ^ 64 :=
    ⟨Int.ediv_nonneg h0 U0.le, Int.ediv_lt_of_lt_mul U0 (by linarith)⟩
  have hx := lt (mag_near (z.tL X Y)).1 ((le_max_left ..).trans_lt b)
  have hy := lt k1 ((le_max_right ..).trans_lt b)
  obtain ⟨f1, f2⟩ := abs_le.1 e0
  obtain ⟨f3, f4⟩ := abs_le.1 e1
  have c0 := h.c0
  refine ⟨⟨by omega, by omega⟩, ⟨hx.1, hx.2, hy.1, hy.2, ?_⟩, s0, near_of (τ := mag (z.tL X Y)) c0 hU (by rw [m0]; linarith) (by rw [m0]; linarith), ?_⟩
  · rcases le_max_iff.1 a with a | a
    exacts [le_max_of_le_left (Int.le_ediv_of_mul_le U0 a), le_max_of_le_right (Int.le_ediv_of_mul_le U0 a)]
  · have h2 := mul_le_mul_of_nonneg_right k2 c0.le
    have h3 := mul_le_mul_of_nonneg_right k3 c0.le
    rcases k4 with k | k <;> rw [k] at h2 h3 ⊢ <;> exact near_of (τ := mag (z.tG X Y)) c0 hU (by linarith) (by linarith)

theorem opposite' {A B p q : ℤ} (hA : 0 < A) (hB : 0 < B) (h : |p * A + q * B| < A + B) : p * q ≤ 0 := by
  by_contra c
  obtain ⟨a, b⟩ := abs_lt.1 h
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos (not_le.1 c) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith

theorem entry_lt {p q σ u w : ℤ} (hσ : σ = 1 ∨ σ = -1) (hp : |p| < 2 ^ 31) (hq : |q| < 2 ^ 31) (hu : |u| < 2 ^ 31) (hw : |w| < 2 ^ 31) :
    |p * u + q * (σ * w)| < 2 ^ 63 := by
  have e : |σ * w| = |w| := by rcases hσ with rfl | rfl <;> simp
  have := abs_add_le (p * u) (q * (σ * w))
  rw [abs_mul, abs_mul, e] at this
  have a := mul_lt_mul'' hp hu (abs_nonneg _) (abs_nonneg _)
  have b := mul_lt_mul'' hq hw (abs_nonneg _) (abs_nonneg _)
  linarith

/-- What the second run gives, on the numbers `V`, `W` with the cofactors `s`, `t`. -/
structure Sec (n V s W t U S : ℤ) (d : ℕ) (p0 q0 p1 q1 : ℤ) : Prop where
  o0 : p0 * q0 ≤ 0
  o1 : p1 * q1 ≤ 0
  b : |p0| < 2 ^ 31 ∧ |q0| < 2 ^ 31 ∧ |p1| < 2 ^ 31 ∧ |q1| < 2 ^ 31
  shape : Shape n (p0 * V + q0 * W) (p0 * s + q0 * t) (p1 * V + q1 * W) (p1 * s + q1 * t)
  low : 3 * S ≤ 4 * (p0 * V + q0 * W)
  a : p0 * V + q0 * W = V ∨ p0 * V + q0 * W ≤ |W| + (2 ^ 32 + 1) * U
  g : |p1 * V + q1 * W| ≤ |W| + (2 ^ 32 + 1) * U
  near : d ≤ 31 → 2 * |p1 * V + q1 * W| ≤ 3 * S
  far : 2 ^ 27 * (|p1 * V + q1 * W| * |p1 * s + q1 * t|) ≤ n ∨ (p0 * V + q0 * W < 2 ^ 31 * S ∧ |p1 * V + q1 * W| < 2 ^ 31 * S) ∨
    (5 * (p0 * V + q0 * W) ≤ 13 * |W| ∧ 5 * |p1 * V + q1 * W| ≤ 13 * |W|)

theorem Stage.sec {V W U x y : ℤ} (hU : 0 < U) (d1 : 1 ≤ d) (eS : S * 2 ^ d = 2 ^ 64 * U) (hx : 0 ≤ x) (hx' : x < 2 ^ 64)
    (hy : 0 ≤ y) (hy' : y < 2 ^ 64) (hV : Near U V x) (hW : Near U W y) (J : Shape n V s W t) (h : Stage x y (min d 31) z) :
    Sec n V s W t U S d z.u1 z.u2 z.w1 z.w2 := by
  have o := h.out hU (le_min d1 (by norm_num)) (min_le_right ..) hx hx' hy hy' hV hW J
  obtain ⟨l1, l2⟩ := limit hU eS
  have eu := abs_le.1 (Near.row hU hV hW o.ou o.u1.le o.u2.le)
  have ew := abs_le.1 (Near.row hU hV hW o.ow o.w1.le o.w2.le)
  rw [← o.eL] at eu
  rw [← o.eG] at ew
  obtain ⟨v1, v2⟩ := hV
  obtain ⟨w1, w2⟩ := hW
  have aW := le_abs_self W
  have aW0 := abs_nonneg W
  have G0 := mul_nonneg o.G0 hU.le
  have Gy := mul_le_mul_of_nonneg_right o.Gy hU.le
  have low := o.low
  have sm := o.small
  have sh := o.shape
  have n0 : 0 ≤ n := J.det ▸ abs_nonneg _
  have p := mul_le_mul_of_nonneg_right (pow33 (min_le_right d 31)) hU.le
  have ra := sh.ratio
  unfold St.tL St.tG at *
  rw [abs_of_nonneg (show 0 ≤ z.u1 * V + z.u2 * W by linarith)] at ra
  refine ⟨o.ou, o.ow, ⟨o.u1, o.u2, o.w1, o.w2⟩, sh, by linarith, ?_, by rw [abs_le]; constructor <;> linarith [ew.1, ew.2],
    fun k => by rw [l2 k]; exact sm, ?_⟩
  · rcases o.kind with ⟨a, b, -⟩ | ⟨a, b, -⟩ | ⟨-, -, a, -⟩
    · exact .inl (by rw [a, b]; ring)
    · exact .inr (by rw [a, b]; linarith)
    · have := mul_le_mul_of_nonneg_right a hU.le
      exact .inr (by linarith [eu.2])
  · rcases o.kind with ⟨a, b, e, f, k⟩ | ⟨a, b, e, f, k⟩ | ⟨-, k, a, b⟩
    · have eG := o.eG
      have hG := h.2
      simp only [a, b, e, f, one_mul, zero_mul, add_zero, zero_add] at *
      have xU := mul_le_mul_of_nonneg_right k hU.le
      have yU := mul_nonneg hy hU.le
      rcases le_or_gt 31 d with hd | hd
      · rw [min_eq_right hd, eG] at hG
        have := mul_le_mul_of_nonneg_right hG.le hU.le
        have hW : 2 ^ 28 * |W| ≤ V - 2 ^ 28 * |W| - 2 ^ 28 * |W| := by
          rcases abs_cases W with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num at * <;> linarith
        have := J.tA
        rw [abs_of_nonneg (show 0 ≤ V by linarith)] at this
        have := abs_nonneg t
        exact .inl (by nlinarith)
      · have h30 : (2 : ℤ) ^ d ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) (by omega)
        have S0 : 0 < S := by by_contra c; have : (0 : ℤ) < 2 ^ d := by positivity
                              nlinarith
        have := mul_le_mul_of_nonneg_left h30 S0.le
        have := mul_le_mul_of_nonneg_right hx'.le hU.le
        have := mul_le_mul_of_nonneg_right hy'.le hU.le
        exact .inr (.inl ⟨by linarith, by rw [abs_lt]; constructor <;> linarith⟩)
    · simp only [a, b, e, f, one_mul, zero_mul, add_zero, zero_add] at *
      exact .inr (.inr ⟨by linarith, by linarith⟩)
    · have := mul_le_mul_of_nonneg_right a hU.le
      have := mul_le_mul_of_nonneg_right k hU.le
      unfold St.tL at b
      exact .inr (.inr ⟨by linarith, by linarith⟩)

/-- What a round gives: the matrix with the rows `(P₀, Q₀)` and `(P₁, Q₁)`. -/
structure Next (n A s B t c S : ℤ) (d : ℕ) (P0 Q0 P1 Q1 : ℤ) : Prop where
  o0 : P0 * Q0 ≤ 0
  o1 : P1 * Q1 ≤ 0
  b : |P0| < 2 ^ 63 ∧ |Q0| < 2 ^ 63 ∧ |P1| < 2 ^ 63 ∧ |Q1| < 2 ^ 63
  shape : Shape n (P0 * A + Q0 * B) (P0 * s + Q0 * t) (P1 * A + Q1 * B) (P1 * s + Q1 * t)
  low : 3 * S ≤ 4 * (P0 * A + Q0 * B)
  a : P0 * A + Q0 * B ≤ max A B ∨ P0 * A + Q0 * B ≤ (2 ^ 63 + 2 ^ 34) * (2 ^ 63 * c)
  g : |P1 * A + Q1 * B| ≤ (2 ^ 63 + 2 ^ 34) * (2 ^ 63 * c)
  near : d ≤ 31 → |P1 * A + Q1 * B| < 2 * S
  far : 32 ≤ d → 2 ^ 27 * (|P1 * A + Q1 * B| * |P1 * s + Q1 * t|) ≤ n ∨
    (P0 * A + Q0 * B < 2 ^ 31 * S ∧ |P1 * A + Q1 * B| < 2 ^ 31 * S) ∨ (P0 * A + Q0 * B < 2 ^ 98 * c ∧ |P1 * A + Q1 * B| < 2 ^ 98 * c)

theorem Top127.next (h : Top127 A B X Y c S d) (J : Shape n A s B t) (hz : Stage (X / 2 ^ 63) (Y / 2 ^ 63) (min d 31) z) {up : ℕ}
    (top : Top (max (mag (z.tL X Y)) (mag (z.tG X Y))) (127 - up)) (u64 : up ≤ 127) {p0 q0 p1 q1 : ℤ}
    (sec : Second (mag (z.tL X Y)) (mag (z.tG X Y)) up d p0 q0 p1 q1) :
    Next n A s B t c S d (p0 * z.u1 + q0 * (sg (z.tG X Y) * z.w1)) (p0 * z.u2 + q0 * (sg (z.tG X Y) * z.w2))
      (p1 * z.u1 + q1 * (sg (z.tG X Y) * z.w1)) (p1 * z.u2 + q1 * (sg (z.tG X Y) * z.w2)) := by
  have o := h.first J hz
  obtain ⟨-, -, -, ta, tb, tc, td⟩ := h.tops J hz
  obtain ⟨⟨u1, u2⟩, ⟨x0, x1, y0, y1, -⟩, -, nV, nW⟩ := h.second J hz top u64
  obtain ⟨⟨X0, -⟩, ⟨Y0, -⟩, ⟨a1, a2⟩, b1, b2⟩ := h.words
  have hσ := (mag_near (z.tG X Y)).2.2.2.1
  have σ0 : 0 ≤ z.tG X Y → sg (z.tG X Y) = 1 := fun k => if_neg (not_lt.2 k)
  have c0 := h.c0
  have S0 : 0 < S := by by_contra k; have : (0 : ℤ) < 2 ^ d := by positivity
                        nlinarith [h.eS]
  generalize sg (z.tG X Y) = σ at *
  have J1 : Shape n (z.tL A B) (z.tL s t) (σ * z.tG A B) (σ * z.tG s t) := by simpa using o.shape.signs (.inl rfl) hσ
  have aσ (v : ℤ) : |σ * v| = |v| := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨l1, l2⟩ := limit (d := d) (S := S) (M := 2 ^ 63 * c) (by positivity) (by rw [h.eS]; ring)
  have low := o.low
  have sm := o.small
  have U1 : 2 ^ (64 - up) * c ≤ 2 ^ 63 * c := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) c0.le
  have U0 : 0 < 2 ^ (64 - up) * c := by positivity
  have k : Sec n (z.tL A B) (z.tL s t) (σ * z.tG A B) (σ * z.tG s t) (2 ^ (64 - up) * c) S d p0 q0 p1 q1 ∨ (d < up ∧ p0 = 1 ∧ q0 = 0 ∧ p1 = 0 ∧ q1 = 1) := by
    rcases sec with k | ⟨ud, z2, st, rfl, rfl, rfl, rfl⟩
    · exact .inr k
    · have := st.sec U0 (by omega) (S := S) (by
        refine mul_right_cancel₀ (show (2 : ℤ) ^ (up - 1) ≠ 0 by positivity) ?_
        have e : (2 : ℤ) ^ 127 = 2 ^ 64 * 2 ^ (64 - up) * 2 ^ (up - 1) := by rw [← pow_add, ← pow_add]; congr 1; omega
        rw [mul_assoc, ← pow_add, show d + 1 - up + (up - 1) = d by omega, h.eS, e]; ring) x0 x1 y0 y1 nV nW J1
      exact .inl { this with near := fun k => this.near (by omega) }
  have k : Sec n (z.tL A B) (z.tL s t) (σ * z.tG A B) (σ * z.tG s t) (2 ^ (64 - up) * c) S d p0 q0 p1 q1 := by
    rcases k with k | ⟨k, rfl, rfl, rfl, rfl⟩
    · exact k
    · have d31 : d ≤ 31 := by omega
      rw [← l2 d31] at sm
      refine ⟨by simp, by simp, by simp, by simpa using J1, by linarith, .inl (by ring), ?_, fun _ => ?_, .inr (.inl ⟨?_, ?_⟩)⟩ <;>
        simp only [one_mul, zero_mul, add_zero, zero_add, aσ]
      · linarith
      · linarith
      · have := nV.2
        have := mul_le_mul_of_nonneg_right x1.le U0.le
        have e : (2 : ℤ) ^ d * 2 ^ (64 - up) ≤ 2 ^ 63 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have : 2 ^ 64 * (2 ^ (64 - up) * c) ≤ S := by
          refine le_of_mul_le_mul_right ?_ (show (0 : ℤ) < 2 ^ d by positivity)
          rw [h.eS]; nlinarith
        linarith
      · linarith
  have e (p q a b : ℤ) : (p * z.u1 + q * (σ * z.w1)) * a + (p * z.u2 + q * (σ * z.w2)) * b = p * z.tL a b + q * (σ * z.tG a b) := by
    unfold St.tL St.tG; ring
  obtain ⟨o0, o1, ⟨k1, k2, k3, k4⟩, sh, lo, ka, kg, kn, kf⟩ := k
  rw [aσ] at ka kg kf
  have op (p q : ℤ) (hp : p * q ≤ 0) (hv : |p * z.tL A B + q * (σ * z.tG A B)| ≤ max A B + (2 ^ 32 + 2 ^ 31 + 1) * (2 ^ 63 * c)) :
      (p * z.u1 + q * (σ * z.w1)) * (p * z.u2 + q * (σ * z.w2)) ≤ 0 := by
    rcases o.kind with ⟨a, b, e, f, -⟩ | ⟨a, b, e, f, -⟩ | ⟨a, b, -⟩
    · rw [σ0 (by simp only [St.tG, e, f]; omega), a, b, e, f]; linarith
    · rw [σ0 (by simp only [St.tG, e, f]; omega), a, b, e, f]; linarith
    · have := mul_le_mul_of_nonneg_right a (show 0 ≤ 2 ^ 63 * c by positivity)
      have := mul_le_mul_of_nonneg_right b (show 0 ≤ 2 ^ 63 * c by positivity)
      refine opposite' (A := A) (B := B) (by linarith) (by linarith) ?_
      rw [e]
      rcases max_choice A B with m | m <;> rw [m] at hv <;> linarith
  refine ⟨op _ _ o0 ?_, op _ _ o1 (by linarith), ⟨entry_lt hσ k1 k2 o.u1 o.w1, entry_lt hσ k1 k2 o.u2 o.w2, entry_lt hσ k3 k4 o.u1 o.w1,
    entry_lt hσ k3 k4 o.u2 o.w2⟩, ?_, ?_, ?_, ?_, ?_, fun far => ?_⟩ <;> try simp only [e]
  · rw [abs_of_nonneg (by linarith)]
    rcases ka with ka | ka <;> linarith
  · exact sh
  · exact lo
  · rcases ka with ka | ka
    · rw [ka]; exact ta.imp_right fun k => by linarith
    · exact .inr (by linarith)
  · linarith
  · exact fun k => by linarith [kn k]
  · rw [min_eq_right (by omega)] at sm
    exact kf.imp_right (Or.imp_right fun k => ⟨by norm_num at sm ⊢; linarith [k.1], by norm_num at sm ⊢; linarith [k.2]⟩)

end

end NistP.Vartime.Lattice
