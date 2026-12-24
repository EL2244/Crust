import NistP.Models.Vartime.P384Ifma128

/-!
# P-384, IFMA on two lanes, variable time: four numbers of half the length

`[a] P + [b] Q + [d + 2 ^ 192 e] G` by 39 digits of five bits each. The three points of a place are added first, by two
levels of affine sums over a common denominator; Horner's rule is that of `P384Ifma128.lean`.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime.P384Ifma128.Half
open NistP.Formulas NistP.Vartime

/-- The bits `h` of place `j`; the digit is `2 h - 31`. Place 39 repeats place 38. -/
def five (u j : ℕ) : ℕ := u / 32 ^ min j 38 % 32

def index (h : ℕ) : ℕ := if h < 16 then 15 - h else h - 16

/-- Place `j` as a step; its sign is that of the digit of `e`. -/
def steps (e : ℕ) : List PosStep := (List.range 39).map fun j => ⟨5 * j, j, 0, five e j < 16⟩

section Model
variable {R : Type} [CommRing R]

/-- `2 P = (U, V)` and an odd multiple `(e, f)` of `P` over one `Z`. -/
structure Co (R : Type) where
  U : R
  V : R
  e : R
  f : R
  Z : R

/-- The multiple `2 i + 1` of the affine point `p`, by additions of the double. -/
def co (p : R × R) : ℕ → Co R
  | 0 =>
    let S := 4 * p.1 * p.2 ^ 2
    let M := 3 * (p.1 ^ 2 - 1)
    let U := M ^ 2 - 2 * S
    ⟨U, -(M * (U - S)) - 8 * p.2 ^ 4, S, 8 * p.2 ^ 4, 2 * p.2⟩
  | i + 1 =>
    let s := co p i
    let h := s.U - s.e
    let U := h ^ 2 * s.U
    let E := h ^ 2 * s.e
    let e := (s.V - s.f) ^ 2 - U - E
    ⟨U, s.V * (U - E), e, (s.V - s.f) * (U - e) - s.V * (U - E), s.Z * h⟩

/-- The factor that brings multiple `15 - j` to the last `Z` times `o`. -/
def lift (c : ℕ → Co R) (o : R) : ℕ → R
  | 0 => o
  | j + 1 => lift c o j * ((c (14 - j)).U - (c (14 - j)).e)

/-- `(x, 2 y)` of multiple `i` over the last `Z` times `o`. -/
def multiple (c : ℕ → Co R) (o : R) (i : ℕ) : R × R :=
  ((c i).e * lift c o (15 - i) ^ 2, 2 * (c i).f * lift c o (15 - i) ^ 3)

/-- The product of `d 0 .. d (n - 1)` without `d i`. -/
def without (d : ℕ → R) (i : ℕ) : ℕ → R
  | 0 => 1
  | n + 1 => if n = i then without d i n else without d i n * d n

/-- The sums of 40 pairs of points `(x, 2 y)`; the denominator is multiplied by `2 * without d 40 40`. -/
def level (p q : ℕ → R × R) (i : ℕ) : R × R :=
  let d := fun j => (q j).1 - (p j).1
  let w := without d 40 40
  let u := without d i 40 * ((p i).2 - (q i).2)
  let c := 4 * w ^ 2 * -((p i).1 + (q i).1)
  (u ^ 2 + c, 4 * w ^ 3 * -((p i).2 + (q i).2) + u * (c + 2 * (u ^ 2 + c)))

def factor (p q : ℕ → R × R) : R := 2 * without (fun j => (q j).1 - (p j).1) 40 40

def signed (b : Bool) (q : R × R) : R × R := (q.1, if b then -q.2 else q.2)

variable (tP tQ g : ℕ → R × R) (a b d e : ℕ)

def ofP (j : ℕ) : R × R := tP (index (five a j))

def ofQ (j : ℕ) : R × R := signed (decide (five a j < 16) ^^ decide (five b j < 16)) (tQ (index (five b j)))

/-- The entry of the constant table over `f`. -/
def ofG (f : R) (j : ℕ) : R × R :=
  let q := g ((if five e j < 16 then 31 - five d j else five d j) + 32 * index (five e j))
  (f ^ 2 * q.1, 2 * f ^ 3 * q.2)

/-- The sum from the sums `s` of the first level, over `f`. -/
def second (third quarter f : R) (s : ℕ → R × R) : R × R × R :=
  let s' := fun j => signed (decide (five a j < 16) ^^ decide (five e j < 16)) (s j)
  run third quarter (f * factor (ofG g d e f) s')
    (fun j => (6 * (level (ofG g d e f) s' j).1, 18 * (level (ofG g d e f) s' j).2)) (steps e)

/-- The sum from the tables `tP`, `tQ` over `f` and the bits of the four numbers. -/
def sum (third quarter f : R) : R × R × R :=
  second g a d e third quarter (f * factor (ofP tP a) (ofQ tQ a b)) (level (ofP tP a) (ofQ tQ a b))

end Model

/-- `d` and `e` made odd; `d + 2 ^ 192 e` keeps its value modulo `n`. -/
def oddPair (d e : ℤ) : ℤ × ℤ :=
  let x := if d % 2 = 0 then (d + (params384.n % 2 ^ 192 : ℕ), e + (params384.n / 2 ^ 192 : ℕ)) else (d, e)
  if x.2 % 2 = 0 then (x.1 - 2 ^ 192, x.2 + 1) else x

def bits (x : ℤ) : ℕ := (x / 2 + 2 ^ 194).toNat

/-- The tests on the numbers. -/
def Ok (a b d e : ℤ) : Prop :=
  a % 2 = 1 ∧ b % 2 = 1 ∧ a.natAbs < 2 ^ 193 ∧ b.natAbs < 2 ^ 193 ∧ d.natAbs < 2 ^ 193 ∧ e.natAbs < 2 ^ 193

instance (a b d e) : Decidable (Ok a b d e) := by unfold Ok; infer_instance

/-- `[a] P + [b] Q + [d + 2 ^ 192 e] G`, Jacobian; `Z = 0` if inconclusive. The model describes the method for numbers
below `2 ^ 384` in size. -/
def coreHalf {R : Type} [CommRing R] (g : ℕ → R × R) (third quarter : R) (a b d e : ℤ) (good : Bool) (p q : R × R) :
    R × R × R :=
  if good ∧ Ok a b d e then
    sum (multiple (co p) (co q 15).Z) (multiple (co q) (co p 15).Z) g (bits a) (bits b) (bits (oddPair d e).1)
      (bits (oddPair d e).2) third quarter ((co q 15).Z * (co p 15).Z)
  else (0, 0, 0)

private theorem without_far (d : ℕ → P384.F) {i j n : ℕ} (hi : n ≤ i) (hj : n ≤ j) : without d i n = without d j n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [without, without, ite_eq_right (by omega), ite_eq_right (by omega), ih (by omega) (by omega)]

private theorem mul_without (d : ℕ → P384.F) {i j n : ℕ} (hi : i < n) (hj : n ≤ j) :
    d i * without d i n = without d j n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [without, without, ite_eq_right (show n ≠ j by omega)]
    split
    · subst_vars; rw [without_far d le_rfl (show n ≤ j by omega), mul_comm]
    · rw [← ih (by omega) (by omega), mul_assoc]

theorem level_ok {p q : ℕ → P384.F × P384.F} {A B : P384.Point} {f : P384.F} {i : ℕ} (hi : i < 40)
    (hA : Rep.jacN A (p i).1 (p i).2 f) (hB : Rep.jacN B (q i).1 (q i).2 f) (hz : f * factor p q ≠ 0) :
    Rep.jacN (A + B) (level p q i).1 (level p q i).2 (f * factor p q) := by
  have e := mul_without (fun j => (q j).1 - (p j).1) hi le_rfl
  simp only [level, factor] at hz ⊢
  generalize without (fun j => (q j).1 - (p j).1) 40 40 = w at *
  generalize without (fun j => (q j).1 - (p j).1) i 40 = o at *
  subst e
  exact (Over.chord two_ne384 hA.over.1 hB.over.1 (-2 * o) _ _ hz rfl (by ring) rfl (by ring) (by ring)).1.jacN hz

private theorem signed_ok {A : P384.Point} {q : P384.F × P384.F} {f : P384.F} (h : Rep.jacN A q.1 q.2 f) (b : Bool) :
    Rep.jacN (sgn b • A) (signed b q).1 (signed b q).2 f := by
  cases b
  · simpa [sgn, signed] using h
  · simpa [sgn, signed] using h.over.1.neg.jacN h.over.2

private theorem co_ok {P : P384.Point} {p : P384.F × P384.F} (hP : IsAff P p.1 p.2) (i : ℕ) (hi : i ≤ 15) :
    (co p i).Z ≠ 0 ∧ Over (P + P) (co p i).Z (co p i).U (2 * (co p i).V) ∧
      Over ((2 * (i : ℤ) + 1) • P) (co p i).Z (co p i).e (2 * (co p i).f) := by
  have nz := fun m h0 h => P384.small_smul_ne hP.ne_zero (m := m) h0 h
  induction i with
  | zero =>
    have hy : 2 * p.2 ≠ 0 := fun e => nz 2 (by norm_num) (by norm_num) (by
      rw [two_zsmul]; exact hP.add_self_eq_zero_iff.2 e)
    have o : Over P 1 p.1 (2 * p.2) := ⟨_, _, hP, by ring, by ring⟩
    exact ⟨hy, (o.tangent two_ne384 rfl 1 (2 * p.2) _ hy (one_mul _).symm (mul_one _).symm rfl
      (by simp only [co]; ring) (by simp only [co]; ring)).1,
      by
        rw [Nat.cast_zero, mul_zero, zero_add, one_smul]
        exact o.lift (2 * p.2) (one_mul _).symm (by simp only [co]; ring) (by simp only [co]; ring)⟩
  | succ i ih =>
    obtain ⟨z, u, e⟩ := ih (by omega)
    have hi' : (i : ℤ) < 15 := by omega
    have hh : (co p i).U - (co p i).e ≠ 0 := (Over.sub_ne_zero_iff z u e).2 ⟨fun h => by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact hP.ne_zero (by simpa using h)
      · exact nz (2 * i - 1) (by omega) (by omega) (by linear_combination (norm := module) -h),
      fun h => nz (2 * i + 3) (by omega) (by omega) (by linear_combination (norm := module) h)⟩
    have z' := mul_ne_zero z hh
    rw [co]
    generalize co p i = s at *
    refine ⟨z', u.lift _ rfl (by ring) (by ring), ?_⟩
    rw [show (2 * ((i + 1 : ℕ) : ℤ) + 1) • P = P + P + (2 * (i : ℤ) + 1) • P by push_cast; module]
    exact (u.chord two_ne384 e 1 _ _ z' rfl (mul_one _).symm rfl (by ring) (by ring)).1

theorem multiple_ok {P : P384.Point} {p : P384.F × P384.F} (hP : IsAff P p.1 p.2) {o : P384.F} (ho : o ≠ 0) (i : ℕ)
    (hi : i < 16) : Rep.jacN ((2 * (i : ℤ) + 1) • P) (multiple (co p) o i).1 (multiple (co p) o i).2
      (o * (co p 15).Z) := by
  have e : ∀ j ≤ 15, o * (co p 15).Z = (co p (15 - j)).Z * lift (co p) o j := by
    intro j
    induction j with
    | zero => intro; exact mul_comm _ _
    | succ j ih =>
      intro hj
      rw [ih (by omega), lift, show 15 - j = 14 - j + 1 by omega, show 15 - (j + 1) = 14 - j by omega, co]
      ring
  have := e (15 - i) (by omega)
  rw [show 15 - (15 - i) = i by omega] at this
  exact ((co_ok hP i (by omega)).2.2.lift _ this rfl rfl).jacN (mul_ne_zero ho (co_ok hP 15 le_rfl).1)

/-- Entry `h + 32 i` of the constant table is `[2 h - 31 + 2 ^ 192 (2 i + 1)] G`. -/
def Constants (g : ℕ → P384.F × P384.F) : Prop := ∀ h : ℕ, h < 32 → ∀ i : ℕ, i < 16 →
  IsAff ((2 * (h : ℤ) - 31 + 2 ^ 192 * (2 * i + 1)) • P384.G) (g (h + 32 * i)).1 (g (h + 32 * i)).2

private theorem five_lt (u j : ℕ) : five u j < 32 := Nat.mod_lt _ (by omega)

private theorem index_spec {h : ℕ} (hh : h < 32) :
    index h < 16 ∧ 2 * (index h : ℤ) + 1 = sgn (decide (h < 16)) * (2 * h - 31) := by
  unfold index sgn
  split <;> simp only [*, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false] <;> omega

/-- The value of the digits from place `c` up. -/
def upper (s c : ℕ) : ℤ := 2 * (s / 32 ^ c : ℕ) + 1 - 32 ^ (39 - c)

private theorem upper_step (s : ℕ) {c : ℕ} (hc : c < 39) :
    upper s c = 32 * upper s (c + 1) + (2 * five s c - 31) := by
  have : s / 32 ^ c = 32 * (s / 32 ^ (c + 1)) + five s c := by
    rw [five, min_eq_left (by omega), pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
  rw [upper, upper, this, show 39 - c = 39 - (c + 1) + 1 by omega, pow_succ]
  push_cast; ring

private theorem step_at (e : ℕ) {j : ℕ} (hj : j < 39) :
    (steps e).getD j default = ⟨5 * j, j, 0, five e j < 16⟩ := by simp [steps, hj]

private theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> rfl

theorem sum_correct {third quarter : P384.F} (h3 : 3 * third = 1) (h4 : 4 * quarter = 1) {P Q : P384.Point}
    {tP tQ g : ℕ → P384.F × P384.F} {f : P384.F}
    (hP : ∀ i : ℕ, i < 16 → Rep.jacN ((2 * (i : ℤ) + 1) • P) (tP i).1 (tP i).2 f)
    (hQ : ∀ i : ℕ, i < 16 → Rep.jacN ((2 * (i : ℤ) + 1) • Q) (tQ i).1 (tQ i).2 f) (hg : Constants g) {a b d e : ℕ}
    (ha : a < 32 ^ 39) (hb : b < 32 ^ 39) (hd : d < 32 ^ 39) (he : e < 32 ^ 39) {r : P384.F × P384.F × P384.F}
    (er : r = sum tP tQ g a b d e third quarter f) (hz : r.2.2 ≠ 0) :
    Rep.jac (upper a 0 • P + upper b 0 • Q + (upper d 0 + upper e 0 * 2 ^ 192) • P384.G) r.1 r.2.1 r.2.2 := by
  subst er
  let tot := fun c => upper a c • P + upper b c • Q + (upper d c + upper e c * 2 ^ 192) • P384.G
  let col := fun j => (2 * (five a j : ℤ) - 31) • P + (2 * (five b j : ℤ) - 31) • Q +
    (2 * (five d j : ℤ) - 31 + (2 * (five e j : ℤ) - 31) * 2 ^ 192) • P384.G
  have st : ∀ c < 39, tot c = (2 : ℤ) ^ 5 • tot (c + 1) + col c := fun c hc => by
    simp only [tot, col, upper_step _ hc]
    generalize (2 : ℤ) ^ 192 = w
    module
  have top : tot 39 = 0 := by
    have : ∀ {s}, s < 32 ^ 39 → upper s 39 = 0 := fun h => by rw [upper, Nat.div_eq_of_lt h]; rfl
    simp [tot, this ha, this hb, this hd, this he]
  have op : ∀ j < 39, ((steps e).getD j default).operand (fun j => sgn (decide (five e j < 16)) • col j) = col j :=
    fun j hj => by
      rw [step_at e hj, PosStep.operand, PosStep.digit, smul_smul]
      cases decide (five e j < 16) <;> simp [sgn]
  have len : (steps e).length = 39 := by simp [steps]
  have f₂ := left_ne_zero_of_mul hz
  have f₁ := left_ne_zero_of_mul f₂
  have := run_correct h3 h4 (T := fun j => sgn (decide (five e j < 16)) • col j) (steps := steps e)
    (by simp [steps, List.range, List.range.loop, rising]) (fun h => by simp [h] at len) (fun j hj => by
      rw [len] at hj
      obtain ⟨ia, ea⟩ := index_spec (five_lt a j)
      obtain ⟨ib, eb⟩ := index_spec (five_lt b j)
      obtain ⟨ie, ee⟩ := index_spec (five_lt e j)
      have l₁ := level_ok (p := ofP tP a) (q := ofQ tQ a b) (i := j) (by omega) (hP _ ia)
        (signed_ok (hQ _ ib) _) f₁
      have ld := five_lt d j
      have hG := hg (if five e j < 16 then 31 - five d j else five d j) (by split <;> omega) _ ie
      obtain ⟨x, y, h, -, ex, ey⟩ := level_ok (p := ofG g d e _) (i := j) (by omega)
        ⟨_, _, hG, f₁, by simp only [ofG]; ring, by simp only [ofG]; ring⟩ (signed_ok l₁ _) f₂
      refine ⟨x, y, ?_, mul_ne_zero (num_ne two_ne384 three_ne384 1 1 (by norm_num)) f₂,
        by simp only [ex]; ring, by simp only [ey]; ring⟩
      rw [op j hj, step_at e hj]
      convert h using 1
      have ed : (((if five e j < 16 then 31 - five d j else five d j : ℕ) : ℤ)) * 2 - 31 =
          sgn (decide (five e j < 16)) * (2 * five d j - 31) := by
        unfold sgn
        split <;> simp only [*, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false] <;> omega
      rw [mul_comm 2, ed, ea, eb, ee, sgn_xor, sgn_xor]
      simp only [col]
      generalize (2 : ℤ) ^ 192 = w
      cases decide (five a j < 16) <;> cases decide (five b j < 16) <;> cases decide (five e j < 16) <;>
        simp only [sgn, ite_true, Bool.false_eq_true, ite_false] <;> module) hz
  have hh : ∀ m ≤ 38, hornerDown (stepGap (steps e))
      (fun i => ((steps e).getD i default).operand fun j => sgn (decide (five e j < 16)) • col j) m (tot m) = tot 0 := by
    intro m
    induction m with
    | zero => intro; rfl
    | succ m ih =>
      intro hm
      rw [hornerDown, op m (by omega), stepGap, step_at e (j := m) (by omega), step_at e (j := m + 1) (by omega),
        show 5 * (m + 1) - 5 * m = 5 by omega, ← st m (by omega), ih (by omega)]
  have e38 : col 38 = tot 38 := by rw [st 38 (by omega), top, zsmul_zero, zero_add]
  rwa [runSteps, len, op 38 (by omega), e38, hh 38 le_rfl, step_at e (j := 0) (by omega), Nat.mul_zero, pow_zero,
    one_smul] at this

private theorem bits_spec {x : ℤ} (ho : x % 2 = 1) (h : x.natAbs < 2 ^ 195) :
    bits x < 32 ^ 39 ∧ upper (bits x) 0 = x := by
  have e : (bits x : ℤ) = x / 2 + 2 ^ 194 := Int.toNat_of_nonneg (by omega)
  generalize bits x = u at *
  simp only [upper, pow_zero, Nat.div_one, Nat.sub_zero]
  omega

private theorem oddPair_spec {d e : ℤ} (hd : d.natAbs < 2 ^ 193) (he : e.natAbs < 2 ^ 193) :
    (oddPair d e).1 % 2 = 1 ∧ (oddPair d e).2 % 2 = 1 ∧ (oddPair d e).1.natAbs < 2 ^ 195 ∧
      (oddPair d e).2.natAbs < 2 ^ 195 ∧
      ((oddPair d e).1 + (oddPair d e).2 * 2 ^ 192) • P384.G = (d + e * 2 ^ 192) • P384.G := by
  have hn : (params384.n % 2 ^ 192) % 2 = 1 ∧ params384.n % 2 ^ 192 < 2 ^ 192 ∧ params384.n / 2 ^ 192 < 2 ^ 192 ∧
      ((params384.n % 2 ^ 192 : ℕ) : ℤ) + (params384.n / 2 ^ 192 : ℕ) * 2 ^ 192 = params384.n := by decide +kernel
  have hG : (params384.n : ℤ) • P384.G = 0 := by rw [natCast_zsmul]; exact P384.n_smul _
  unfold oddPair
  generalize params384.n % 2 ^ 192 = u at *
  generalize params384.n / 2 ^ 192 = v at *
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hn
  rw [← h₄] at hG
  by_cases c₁ : d % 2 = 0
  · simp only [c₁, ite_true]
    split
    · exact ⟨by omega, by omega, by omega, by omega, by linear_combination (norm := module) hG⟩
    · exact ⟨by omega, by omega, by omega, by omega, by linear_combination (norm := module) hG⟩
  · simp only [c₁, ite_false]
    split
    · exact ⟨by omega, by omega, by omega, by omega, by module⟩
    · exact ⟨by omega, by omega, by omega, by omega, rfl⟩

/-- STATUS: P-384, IFMA on two lanes, variable time: if the constant table is right, the model for half-size numbers gives
`Z = 0`, or the mask is set and the result is `[a] P + [b] Q + [d + 2 ^ 192 e] G`. -/
theorem coreHalf_correct {third quarter : P384.F} (h3 : 3 * third = 1) (h4 : 4 * quarter = 1)
    {g : ℕ → P384.F × P384.F} (hg : Constants g) {P Q : P384.Point} {p q : P384.F × P384.F} (hP : IsAff P p.1 p.2)
    (hQ : IsAff Q q.1 q.2) (a b d e : ℤ) (good : Bool) :
    let r := coreHalf g third quarter a b d e good p q
    r.2.2 ≠ 0 → good ∧ Rep.jac (a • P + b • Q + (d + e * 2 ^ 192) • P384.G) r.1 r.2.1 r.2.2 := by
  rw [coreHalf]
  split
  swap
  · exact fun hz => absurd rfl hz
  rename_i h
  obtain ⟨h₀, oa, ob, la, lb, ld, le⟩ := h
  obtain ⟨od, oe, md, me, eG⟩ := oddPair_spec ld le
  have sa := bits_spec oa (by omega)
  have sb := bits_spec ob (by omega)
  have sd := bits_spec od md
  have se := bits_spec oe me
  intro r hz
  have := sum_correct h3 h4 (multiple_ok hP (co_ok hQ 15 le_rfl).1)
    (mul_comm (co p 15).Z _ ▸ multiple_ok hQ (co_ok hP 15 le_rfl).1) hg sa.1 sb.1 sd.1 se.1 (r := r) rfl hz
  rw [sa.2, sb.2, sd.2, se.2, eG] at this
  exact ⟨h₀, this⟩

/-! ## The stored constant table -/

open Isa NistP.Word NistP.Sched

asm_words halfWords "tables/P384Ifma128Half.S" "half"

/-- 512 entries of twelve words, `x` and `y`. -/
def stored : List (List (Int × Int)) :=
  [(rows 12 512 halfWords).map fun r => ((packWords (r.take 6) : Nat), (packWords (r.drop 6) : Nat))]

def sums : List Table := [⟨2 ^ 196, [1, 2, 4, 8, 16, 2 ^ 192, 2 ^ 193, 2 ^ 194, 2 ^ 195]⟩]

theorem stored_check : areCombs params384 ⟨1, 0, 1, 0⟩ (params384.gx, params384.gy) sums stored = true := by
  decide +kernel

def pair (i : ℕ) : P384.F × P384.F := (tabX ⟨1, 0, 1, 0⟩ stored 0 i, tabY ⟨1, 0, 1, 0⟩ stored 0 i)

/-- STATUS: The stored table holds `[2 h - 31 + 2 ^ 192 (2 i + 1)] G` at `h + 32 i`. -/
theorem constants : Constants pair := fun h hh i hi => by
  have e : ∀ h : ℕ, h < 32 → ∀ i : ℕ, i < 16 →
      (sums.getD 0 default).entry (h + 32 * i) = 2 * (h : ℤ) - 31 + 2 ^ 192 * (2 * i + 1) := by decide +kernel
  rw [← e h hh i hi]
  exact holds_of_areCombs P384.G_isAff stored_check 0 (by decide) _ (show _ < 512 by omega)

end NistP.Models.Vartime.P384Ifma128.Half
