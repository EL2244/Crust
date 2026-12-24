import NistP.Vartime.Lattice.Steps
/-!
# A run of steps on two words that stand for two long numbers

The words are the long numbers up to an error of less than a unit and a half. The rows that the steps give keep the shape of a basis
of the lattice.
-/
namespace NistP.Vartime.Lattice

/-- Two vectors `(A, s)` and `(B, t)` of determinant `±n`, in the shape that the reduction keeps. -/
structure Shape (n A s B t : ℤ) : Prop where
  det : |t * A - s * B| = n
  sB : 2 * (|s| * |B|) ≤ 11 * n
  tA : 2 * (|t| * |A|) ≤ 11 * n
  gap : 2 * (|t| * (|B| - |A|)) ≤ 9 * n
  ratio : |B| ≤ 2 * |A|

/-- `V` is `x` units, from half a unit less to one and a half more. -/
def Near (U V x : ℤ) : Prop := -U ≤ 2 * (V - x * U) ∧ 2 * (V - x * U) ≤ 3 * U

theorem opposite {x y p q : ℤ} (hx : 0 < x) (hy : 0 < y) (h : |p * x + q * y| ≤ max x y) : p * q ≤ 0 := by
  by_contra c
  obtain ⟨a, b⟩ := abs_le.1 h
  have m : max x y < x + y := max_lt (by linarith) (by linarith)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos (not_le.1 c) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith

theorem Near.row {U A B x y p q m : ℤ} (hU : 0 < U) (hA : Near U A x) (hB : Near U B y) (o : p * q ≤ 0) (hp : |p| ≤ m) (hq : |q| ≤ m) :
    |p * A + q * B - (p * x + q * y) * U| ≤ 2 * m * U := by
  obtain ⟨a1, a2⟩ := hA
  obtain ⟨b1, b2⟩ := hB
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  rw [show p * A + q * B - (p * x + q * y) * U = p * (A - x * U) + q * (B - y * U) by ring]
  generalize A - x * U = e at *
  generalize B - y * U = f at *
  rcases mul_nonpos_iff.1 o with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

theorem Shape.neg_left {n A s B t : ℤ} (h : Shape n A s B t) : Shape n (-A) (-s) B t := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨?_, by simpa using b, by simpa using c, by simpa using d, by simpa using e⟩
  rwa [show t * -A - -s * B = -(t * A - s * B) by ring, abs_neg]

theorem Shape.neg_right {n A s B t : ℤ} (h : Shape n A s B t) : Shape n A s (-B) (-t) := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨?_, by simpa using b, by simpa using c, by simpa using d, by simpa using e⟩
  rwa [show -t * A - s * -B = -(t * A - s * B) by ring, abs_neg]

theorem small_of {m b c : ℤ} (hb : 2 ^ 33 ≤ b) (h : m * (c * b) ≤ 2 ^ 64) (hm : 0 ≤ m) (hc : 0 ≤ c) : 4 * c * m ≤ b := by
  have : m * c * 2 ^ 33 ≤ m * c * b := by gcongr
  nlinarith

/-- The shape after a step that makes the distance the shorter number; `g` and `d` are the long numbers that `G` and `D` stand for. -/
theorem swap_shape {n U b G D g d cg cd : ℤ} (hU : 0 < U) (hb : 0 < b) (hG : b ≤ G) (hD : 0 ≤ D) (hD' : D < b)
    (det : |cd * g - cg * d| = n) (M : |cg| * b * U ≤ 3 * n) (eg : 4 * |g - G * U| ≤ b * U) (ed : 2 * |d - D * U| ≤ b * U)
    (gap : 2 * (d - g) ≤ b * U) : Shape n g cg d cd ∧ 3 * (b * U) ≤ 4 * g := by
  obtain ⟨g1, g2⟩ := abs_le.1 (le_refl |g - G * U|)
  obtain ⟨d1, d2⟩ := abs_le.1 (le_refl |d - D * U|)
  have bU : 0 < b * U := by positivity
  have GU : b * U ≤ G * U := by gcongr
  have DU : D * U ≤ b * U := by gcongr
  have DU0 : 0 ≤ D * U := by positivity
  have lo : 3 * (b * U) ≤ 4 * g := by linarith
  have g0 : 0 < g := by linarith
  have ad : 2 * |d| ≤ 3 * (b * U) := by
    rcases abs_cases d with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
  have c0 := abs_nonneg cg
  have c1 := abs_nonneg cd
  have e1 : 2 * (|cg| * |d|) ≤ 9 * n := by nlinarith
  have e2 : 2 * (|cd| * g) ≤ 11 * n := by
    have : |cd * g| ≤ |cd * g - cg * d| + |cg * d| := by simpa using abs_add_le (cd * g - cg * d) (cg * d)
    rw [det, abs_mul, abs_mul, abs_of_pos g0] at this
    linarith
  have n0 : 0 ≤ n := det ▸ abs_nonneg _
  refine ⟨⟨det, by linarith, by rwa [abs_of_pos g0], ?_, by rw [abs_of_pos g0]; linarith⟩, lo⟩
  rw [abs_of_pos g0]
  have : 3 * (|d| - g) ≤ 2 * g := by
    rcases abs_cases d with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
  nlinarith

theorem col_gap {b G D r w : ℤ} (b33 : 2 ^ 33 ≤ b) (hG : b ≤ G) (h0 : 0 ≤ D) (h1 : D < b) (hr : |r| * b ≤ 2 ^ 64)
    (hw : |w| * (2 * b) ≤ 2 ^ 64) (hN : |w * D - r * G| < 2 ^ 64) : 4 * |r - w| ≤ b + 2 * (G - D) := by
  have a1 := small_of (c := 1) b33 (by rwa [one_mul]) (abs_nonneg r) (by norm_num)
  have a2 := small_of b33 hw (abs_nonneg _) (by norm_num)
  obtain ⟨a4, a5⟩ := abs_lt.1 hN
  have big : 2 ^ 33 * 2 ^ 33 ≤ b * G := by gcongr; linarith
  have G0 : 0 < G := by linarith
  rcases abs_cases r with ⟨e1, s1⟩ | ⟨e1, s1⟩ <;> rcases abs_cases w with ⟨e2, s2⟩ | ⟨e2, s2⟩ <;> rw [e1] at a1 <;> rw [e2] at a2
  · rcases abs_cases (r - w) with ⟨e3, -⟩ | ⟨e3, -⟩ <;> linarith
  · rw [abs_of_nonneg (by linarith)]
    refine le_of_mul_le_mul_right ?_ G0
    have : (-w) * (G - D) * 2 ≤ G * (G - D) := by nlinarith
    nlinarith
  · rw [abs_of_nonpos (by linarith)]
    refine le_of_mul_le_mul_right ?_ G0
    have : w * (G - D) * 2 ≤ G * (G - D) := by nlinarith
    nlinarith
  · rcases abs_cases (r - w) with ⟨e3, -⟩ | ⟨e3, -⟩ <;> linarith

theorem swap_errors {U A B x y b G D w1 w2 r1 r2 : ℤ} (hU : 0 < U) (hA : Near U A x) (hB : Near U B y) (x0 : 0 < x) (y0 : 0 < y)
    (b33 : 2 ^ 33 ≤ b) (hG : b ≤ G) (Gm : G ≤ max x y) (h0 : 0 ≤ D) (h1 : D < b) (eG : G = w1 * x + w2 * y) (eD : D = r1 * x + r2 * y)
    (q1 : |r1| * b ≤ 2 ^ 64) (q2 : |r2| * b ≤ 2 ^ 64) (t1 : |w1| * (2 * b) ≤ 2 ^ 64) (t2 : |w2| * (2 * b) ≤ 2 ^ 64)
    (n1 : |w1 * D - r1 * G| < 2 ^ 64) (n2 : |w2 * D - r2 * G| < 2 ^ 64) :
    4 * |w1 * A + w2 * B - G * U| ≤ b * U ∧ 2 * |r1 * A + r2 * B - D * U| ≤ b * U ∧
    2 * (r1 * A + r2 * B - (w1 * A + w2 * B)) ≤ b * U ∧ (2 ^ 34 ≤ b → 15 * (b * U) ≤ 16 * (w1 * A + w2 * B)) := by
  have ow : w1 * w2 ≤ 0 := opposite x0 y0 (by rw [← eG, abs_of_nonneg (by linarith)]; exact Gm)
  have or : r1 * r2 ≤ 0 := opposite x0 y0 (by rw [← eD, abs_of_nonneg h0]; linarith)
  have eDG : D - G = (r1 - w1) * x + (r2 - w2) * y := by rw [eD, eG]; ring
  have od : (r1 - w1) * (r2 - w2) ≤ 0 := opposite x0 y0 (by rw [← eDG, abs_le]; constructor <;> linarith)
  have eg := Near.row hU hA hB ow (le_max_left ..) (le_max_right ..)
  have ed := Near.row hU hA hB or (le_max_left ..) (le_max_right ..)
  have e := (abs_le.1 (Near.row hU hA hB od (le_max_left ..) (le_max_right ..))).2
  rw [← eG] at eg
  rw [← eD] at ed
  rw [← eDG] at e
  have mw : max |w1| |w2| * (2 * b) ≤ 2 ^ 64 := by rcases max_choice |w1| |w2| with e | e <;> rwa [e]
  have mr : max |r1| |r2| * (1 * b) ≤ 2 ^ 64 := by rcases max_choice |r1| |r2| with e | e <;> rwa [e, one_mul]
  have mm : 4 * max |r1 - w1| |r2 - w2| ≤ b + 2 * (G - D) := by
    rcases max_choice |r1 - w1| |r2 - w2| with e | e <;> rw [e]
    exacts [col_gap b33 hG h0 h1 q1 t1 n1, col_gap b33 hG h0 h1 q2 t2 n2]
  have w0 : 0 ≤ max |w1| |w2| := le_max_of_le_left (abs_nonneg _)
  have r0 : 0 ≤ max |r1| |r2| := le_max_of_le_left (abs_nonneg _)
  generalize max |w1| |w2| = mw' at *
  generalize max |r1| |r2| = mr' at *
  generalize max |r1 - w1| |r2 - w2| = md at *
  have sw := mul_le_mul_of_nonneg_right (small_of b33 mw w0 (by norm_num)) hU.le
  have sr := mul_le_mul_of_nonneg_right (small_of b33 mr r0 (by norm_num)) hU.le
  have sd := mul_le_mul_of_nonneg_right mm hU.le
  refine ⟨by linarith, by linarith, by linarith, fun b34 => ?_⟩
  have : mw' * 2 * 2 ^ 34 ≤ mw' * 2 * b := by gcongr
  have h32 : 32 * mw' ≤ b := by linarith
  have := mul_le_mul_of_nonneg_right h32 hU.le
  have := mul_le_mul_of_nonneg_right hG hU.le
  have := (abs_le.1 eg).1
  linarith

/-- The first step on two numbers of the same length. -/
theorem equal_shape {n U A s B t x y : ℤ} (hU : 0 < U) (hA : Near U A x) (hB : Near U B y) (x1 : 2 ^ 63 ≤ x) (x2 : x < 2 ^ 64)
    (y1 : 2 ^ 63 ≤ y) (y2 : y < 2 ^ 64) (J : Shape n A s B t) : Shape n B t (A - B) (s - t) ∧ 3 * (2 ^ 63 * U) ≤ 4 * B := by
  obtain ⟨a1, a2⟩ := hA
  obtain ⟨b1, b2⟩ := hB
  have := mul_le_mul_of_nonneg_right x1 hU.le
  have := mul_le_mul_of_nonneg_right x2.le hU.le
  have := mul_le_mul_of_nonneg_right y1 hU.le
  have := mul_le_mul_of_nonneg_right y2.le hU.le
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  obtain ⟨det, sB, tA, gap, -⟩ := J
  rw [abs_of_pos A0] at tA gap
  rw [abs_of_pos B0] at sB gap
  have n0 : 0 ≤ n := det ▸ abs_nonneg _
  have t0 := abs_nonneg t
  have det' : |(s - t) * B - t * (A - B)| = n := by rwa [show (s - t) * B - t * (A - B) = -(t * A - s * B) by ring, abs_neg]
  have e1 : 2 * (|t| * |A - B|) ≤ 9 * n := by
    rcases abs_cases (A - B) with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
    · have : 11 * (A - B) ≤ 9 * A := by linarith
      nlinarith
    · linarith
  have e2 : 2 * (|s - t| * B) ≤ 11 * n := by
    have : |(s - t) * B| ≤ |(s - t) * B - t * (A - B)| + |t * (A - B)| := by
      simpa using abs_add_le ((s - t) * B - t * (A - B)) (t * (A - B))
    rw [det', abs_mul, abs_mul, abs_of_pos B0] at this
    linarith
  have d : 2 * |A - B| ≤ 3 * B := by rcases abs_cases (A - B) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
  refine ⟨⟨det', by linarith, by rwa [abs_of_pos B0], ?_, by rw [abs_of_pos B0]; linarith⟩, by linarith⟩
  rw [abs_of_pos B0]
  have := abs_nonneg (s - t)
  nlinarith

section
variable (n U A s B t : ℤ)

/-- The long numbers and their cofactors under the rows of a state. -/
def St.tL (z : St) (A B : ℤ) : ℤ := z.u1 * A + z.u2 * B
def St.tG (z : St) (A B : ℤ) : ℤ := z.w1 * A + z.w2 * B

def Start.Equal (x y : ℤ) (z : St) : Prop := z = ⟨x, y, 1, 0, 0, 1, 63, 63⟩

/-- After at least one step. -/
structure Moved (x y : ℤ) (lim : ℕ) (z : St) : Prop where
  x33 : 2 ^ 33 ≤ x
  y33 : 2 ^ 33 ≤ y
  low : 2 ^ (64 - lim) ≤ (2 : ℤ) ^ z.kL
  Ly : z.L ≤ y
  r1 : |z.u1| * (2 * 2 ^ z.kL) ≤ 2 ^ 64
  r2 : |z.u2| * (2 * 2 ^ z.kL) ≤ 2 ^ 64
  big : 3 * (2 ^ z.kL * U) ≤ 4 * z.tL A B

structure Ghost (x y : ℤ) (lim : ℕ) (z : St) : Prop where
  go : 2 ^ (64 - lim) ≤ z.G → (2 ^ 33 ≤ x ∧ 2 ^ 33 ≤ y) ∧ (|z.tG s t| * 2 ^ z.kG * U ≤ 3 * n ∨ Start.Equal x y z)
  stop : z.G < 2 ^ (64 - lim) → Shape n (z.tL A B) (z.tL s t) (z.tG A B) (z.tG s t) ∧ (Start x y z ∨ Moved U A B x y lim z)
end

theorem Inv.det' {x y z n A s B t} (h : Inv x y z) (d : |t * A - s * B| = n) :
    |z.tG s t * z.tL A B - z.tL s t * z.tG A B| = n := by
  rw [show z.tG s t * z.tL A B - z.tL s t * z.tG A B = (z.u1 * z.w2 - z.u2 * z.w1) * (t * A - s * B) by unfold St.tG St.tL; ring]
  rcases h.det with e | e <;> rw [e] <;> simpa [abs_sub_comm] using d

theorem pow33 {lim : ℕ} (h : lim ≤ 31) : (2 : ℤ) ^ 33 ≤ 2 ^ (64 - lim) := pow_le_pow_right₀ (by norm_num) (by omega)

variable {n U A s B t x y : ℤ} {lim : ℕ}

theorem Start.ghost (hU : 0 < U) (hl : lim ≤ 31) (hA : Near U A x) (hB : Near U B y) (J : Shape n A s B t) {z} (h : Start x y z) :
    Ghost n U A s B t x y lim z := by
  have p := pow33 hl
  obtain ⟨a1, a2⟩ := hA
  obtain ⟨b1, b2⟩ := hB
  have n0 : 0 ≤ n := J.det ▸ abs_nonneg _
  have half {c V v : ℤ} {k : ℕ} (hk : k < 63) (hv : 2 ^ 63 ≤ v) (e : -U ≤ 2 * (V - v * U)) (b : 2 * (|c| * |V|) ≤ 11 * n) :
      |c| * 2 ^ k * U ≤ 3 * n := by
    have h1 := two_mul_pow_le hk
    have h2 : 2 ^ 63 * U ≤ v * U := by gcongr
    have h3 : 2 * 2 ^ k * U ≤ 2 ^ 63 * U := by gcongr
    have h4 := le_abs_self V
    have h5 : 11 * (2 ^ k * U) ≤ 6 * |V| := by linarith
    have := abs_nonneg c
    nlinarith
  have h' := h
  rcases h with ⟨k, h1, h2, h3⟩ | ⟨k, h1, h2, h3⟩
  · refine ⟨fun g => ⟨⟨by linarith, p.trans g⟩, ?_⟩, fun _ => ⟨by simpa [St.tL, St.tG] using J, .inl h'⟩⟩
    rcases h2.lt_or_eq with h2 | rfl
    · exact .inl (by simpa [St.tG] using half h2 h1 a1 J.tA)
    · exact .inr rfl
  · refine ⟨fun g => ⟨⟨p.trans g, by linarith⟩, .inl (by simpa [St.tG] using half h2 h1 b1 J.sB)⟩, fun _ => ⟨?_, .inl h'⟩⟩
    have xl : 0 ≤ x ∧ x < 2 ^ 63 := by
      rcases h3 with rfl | h3
      · norm_num
      · exact ⟨le_trans (by positivity) h3.1, h3.2.trans_le (two_mul_pow_le h2)⟩
    have h4 : 2 ^ 63 * U ≤ y * U := by gcongr
    have h5 : x * U ≤ (2 ^ 63 - 1) * U := by gcongr; omega
    have h6 : 0 ≤ x * U := by have := xl.1; positivity
    have hB : 0 < B := by linarith
    have hA : |A| ≤ B + U := by rw [abs_le]; constructor <;> linarith
    simp only [St.tL, St.tG, one_mul, zero_mul, add_zero, zero_add]
    refine ⟨by rw [abs_sub_comm]; exact J.det, J.tA, J.sB, ?_, by rw [abs_of_pos hB]; linarith⟩
    have := J.sB
    rw [abs_of_pos hB] at this ⊢
    have := abs_nonneg s
    have h7 : 4 * (|A| - B) ≤ B := by linarith
    nlinarith

theorem Step.ghost (hU : 0 < U) (hl : lim ≤ 31) (hx : 0 ≤ x) (hx' : x < 2 ^ 64) (hy : 0 ≤ y) (hy' : y < 2 ^ 64)
    (hA : Near U A x) (hB : Near U B y) (J : Shape n A s B t) {z z'} (i : Inv x y z) (g : Ghost n U A s B t x y lim z)
    (hG : 2 ^ (64 - lim) ≤ z.G) (st : Step z z') : Ghost n U A s B t x y lim z' := by
  have top := i.top hG
  obtain ⟨i', -⟩ := st.inv hx hx' hy hy' i top
  obtain ⟨⟨x33, y33⟩, M⟩ := g.go hG
  have p := pow33 hl
  have hb : 2 ^ (64 - lim) ≤ (2 : ℤ) ^ z.kG := pow_le_pow_right₀ (by norm_num) (top.le_of hG)
  have b33 := p.trans hb
  have n0 : 0 ≤ n := J.det ▸ abs_nonneg _
  rcases st with ⟨σ, D, k, hσ, hD, h1, h2⟩ | ⟨σ, D, k, hσ, hD, h1, h2, h3⟩
  · refine ⟨fun _ => ⟨⟨x33, y33⟩, .inl (M.resolve_right fun e => ?_)⟩, fun c => absurd hG (not_le.2 c)⟩
    have := i.dist top hσ hD
    rw [e] at this h1
    exact absurd h1 (not_le.2 this)
  · have det := i'.det' J.det
    have h0 : 0 ≤ D := h3.elim (·.ge) fun t => le_trans (by positivity) t.1
    have x0 : 0 < x := by linarith
    have y0 : 0 < y := by linarith
    have G0 : 0 ≤ z.G := by linarith
    have Gm : z.G ≤ max x y := i.Gy.trans (le_max_right ..)
    generalize hr1 : σ * (z.u1 - z.E * z.w1) = r1 at *
    generalize hr2 : σ * (z.u2 - z.E * z.w2) = r2 at *
    have eD : D = r1 * x + r2 * y := i'.eG
    have eG := i.eG
    have q1 : |r1| * 2 ^ z.kG < 2 ^ 64 := i'.c1.p2
    have q2 : |r2| * 2 ^ z.kG < 2 ^ 64 := i'.c2.p2
    have t1 := i.c1.p3
    have t2 := i.c2.p3
    obtain ⟨n1, n2⟩ := i'.cross
    have err := swap_errors hU hA hB x0 y0 b33 top.1 Gm h0 h1 eG eD q1.le q2.le t1 t2 (n1.trans_lt (by rwa [abs_of_nonneg hy]))
      (n2.trans_lt (by rwa [abs_of_nonneg hx]))
    have key : (Shape n (z.tG A B) (z.tG s t) (r1 * A + r2 * B) (r1 * s + r2 * t) ∧ 3 * (2 ^ z.kG * U) ≤ 4 * z.tG A B) ∧
        (2 ^ 33 ≤ D → 15 * (2 ^ z.kG * U) ≤ 16 * z.tG A B) := by
      refine ⟨?_, fun d33 => err.2.2.2 ?_⟩
      · rcases M with M | M
        · exact swap_shape hU (by linarith) top.1 h0 h1 det M err.1 err.2.1 err.2.2.1
        · subst M
          simp only [St.E, St.tG, Nat.sub_self, pow_zero, mul_zero, mul_one, sub_zero, zero_sub, zero_mul, one_mul, zero_add] at hr1 hr2 top ⊢
          have x63 : 2 ^ 63 ≤ x := i.topL.1
          have := equal_shape hU hA hB x63 hx' top.1 hy' J
          rcases hσ with rfl | rfl <;> subst hr1 hr2
          · simpa [sub_eq_add_neg] using this
          · simpa [sub_eq_add_neg, add_comm] using And.intro this.1.neg_right this.2
      · exact le_trans (by norm_num) (two_mul_pow_le ((pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).1 (d33.trans_lt h1)))
    refine ⟨fun c => ⟨⟨x33, y33⟩, .inl ?_⟩, fun _ => ⟨key.1.1, .inr ⟨x33, y33, hb, i.Gy, t1, t2, key.1.2⟩⟩⟩
    have a := key.1.1.tA
    have lo := key.2 (p.trans c)
    have e := two_mul_pow_le h2
    have pos : 0 < z.tG A B := by have : 0 < 2 ^ z.kG * U := by positivity
                                  linarith
    rw [abs_of_pos pos] at a
    change |r1 * s + r2 * t| * 2 ^ k * U ≤ _
    have := abs_nonneg (r1 * s + r2 * t)
    have : 2 * 2 ^ k * U ≤ 2 ^ z.kG * U := by gcongr
    have : 15 * (2 ^ k * U) ≤ 8 * z.tG A B := by linarith
    nlinarith

theorem Reach.ghost (hU : 0 < U) (hl : lim ≤ 31) (hx : 0 ≤ x) (hx' : x < 2 ^ 64) (hy : 0 ≤ y) (hy' : y < 2 ^ 64)
    (hA : Near U A x) (hB : Near U B y) (J : Shape n A s B t) {j z} (h : Reach x y lim j z) : Ghost n U A s B t x y lim z := by
  induction h with
  | start h => exact h.ghost hU hl hA hB J
  | step r hG st ih => exact st.ghost hU hl hx hx' hy hy' hA hB J (r.inv hx hx' hy hy').1 ih hG

end NistP.Vartime.Lattice
