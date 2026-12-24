import NistP.Models.Common.Chars
import NistP.Formulas.OverRep
import NistP.Formulas.Shipped.OddMultiplesTwoTablesFourLanes
import NistP.Formulas.Shipped.SlopeStartFrame
import NistP.Formulas.Shipped.Dbl2SlopeFrame
import NistP.Formulas.Shipped.Dbl2SlopeLastFrame4m6s
import NistP.Formulas.Shipped.MaddSlopeFrame
import NistP.Scalar.RecodeThm
import NistP.Spec.Module
import NistP.Spec.P521

/-!
# P-521, AVX2, variable time: `[a] G + [b] P` and sums of four multiples of half the length

The windows of ten signs of `[k] P`, with ten-bit digits of fixed points added over a common denominator; then one
ladder.  Nothing tests for exceptional additions: they make the denominator or `Z` zero, and zero stays.  The method forms
the products of differences lane by lane, the model as products over all pairs: the values are the same.
Nothing is said about when `Z ≠ 0`; `P521Avx2/VtRuns` has inputs for which it is.
-/
set_option exponentiation.threshold 600
set_option maxRecDepth 4000

namespace NistP.Models.Vartime.P521Avx2
open NistP.Formulas Finset

section Model
variable {F : Type} [Field F]

/-! ## Sums of `m` pairs of points over one denominator -/

def gap (a b : ℕ → F × F) (i : ℕ) : F := (b i).1 - (a i).1

/-- The factor by which the denominator grows. -/
def factor (m : ℕ) (a b : ℕ → F × F) : F := ∏ i ∈ range m, gap a b i

def levelSum (m : ℕ) (a b : ℕ → F × F) (i : ℕ) : F × F :=
  let d := factor m a b
  let s := ((b i).2 - (a i).2) * ∏ j ∈ (range m).erase i, gap a b j
  let x := s ^ 2 - ((a i).1 + (b i).1) * d ^ 2
  (x, s * ((a i).1 * d ^ 2 - x) - (a i).2 * d ^ 3)

def lift (t : F) (p : F × F) : F × F := (p.1 * t ^ 2, p.2 * t ^ 3)

def negIf (s : Bool) (p : F × F) : F × F := (p.1, if s then -p.2 else p.2)

/-- The point for the odd digit `d` from a table of odd multiples. -/
def signedEntry (tab : ℕ → F × F) (d : ℤ) : F × F := negIf (d < 0) (tab (d.natAbs / 2))

/-! ## The ladder -/

/-- The sum in Jacobian coordinates, and as the state of the doublings. -/
structure Acc (F : Type) where
  (X Y Z nu m U k : F)

def accOf (r : List F) : Acc F := ⟨r.getD 0 0, r.getD 1 0, r.getD 2 0, r.getD 3 0, r.getD 4 0, r.getD 5 0, r.getD 6 0⟩

def start (f : F) (p : F × F) : Acc F := accOf ([p.1, p.2, 1] ++ slope_start_frame.prog.eval [p.1, p.2, f, 2⁻¹])

def tenDoublings (s : Acc F) : List F :=
  dbl2_slope_last_frame_4m6s.prog.eval (dbl2_slope_frame.prog.eval^[4] [s.nu, s.m, s.U, s.k, s.Y, s.Z])

def add (r : List F) (q : F × F) : Acc F := accOf (madd_slope_frame.prog.eval (r ++ [q.1, q.2, 2⁻¹]))

/-- For `j = m - 1` down to `0`: ten doublings and the addition of entry `j`. -/
def ladder (e : ℕ → F × F) : ℕ → Acc F → Acc F
  | 0, s => s
  | j + 1, s => ladder e j (add (tenDoublings s) (e j))

/-! ## The windows -/

def ten (x j : ℕ) : ℕ := x / 1024 ^ j % 1024

/-- The tables of a point: odd multiples of `P` and of `32 P`, and their denominator. -/
def tables (p : F × F) : List F := odd_multiples_two_tables_four_lanes.prog.eval [p.1, p.2]

def lowTable (T : List F) (i : ℕ) : F × F := (T.getD i 0, T.getD (16 + i) 0)

def highTable (T : List F) (i : ℕ) : F × F := (T.getD (32 + i) 0, T.getD (48 + i) 0)

def tableFrame (T : List F) : F := 2 * T.getD 64 0 * T.getD 65 0 * T.getD 66 0

/-- The points of `m` lanes and their denominator.  Ten signs `v i` choose `32 a + b`; the digit `d i` chooses the
entry of the fixed table `g`. -/
def windows (T : List F) (g : ℕ → F × F) (m : ℕ) (v : ℕ → ℕ) (d : ℕ → ℤ) : (ℕ → F × F) × F × F :=
  let lo := fun i => signedEntry (lowTable T) (2 * (v i % 32 : ℕ) - 31)
  let hi := fun i => signedEntry (highTable T) (2 * (v i / 32 : ℕ) - 31)
  let f := tableFrame T * factor m lo hi
  let w := levelSum m lo hi
  let e := fun i => lift f (signedEntry g (d i))
  (levelSum m w e, f * factor m w e, factor m lo hi * factor m w e)

/-- Digit `j` of the odd number `2 x + 1` in `m` digits, all negated if `s` is set; the top digit takes what is left. -/
def digit (s : Bool) (x m j : ℕ) : ℤ := sgn s * (if j + 1 = m then 2 * (ten x j : ℤ) + 1 else 2 * (ten x j : ℤ) - 1023)

def mul2FromTables (T : List F) (g : ℕ → F × F) (a K : ℕ) : F × F × F :=
  let A := makeOdd params521.n a
  let w := windows T g 52 (ten (K / 2 + 2 ^ 519)) (digit A.2 (A.1 / 2) 52)
  let r := ladder w.1 51 (start w.2.1 (w.1 51))
  let r := if K % 2 = 0 then add [r.X, r.Y, r.Z] (negIf true (lift w.2.2 (lowTable T 0))) else r
  (r.X, r.Y, r.Z * w.2.1)

/-- `[a] G + [b] P`, Jacobian; `Z = 0` if inconclusive. -/
def coreMul2 (g : ℕ → F × F) (a b : ℕ) (p : F × F) : F × F × F :=
  let K := makeShort 520 params521.n b
  mul2FromTables (tables (negIf K.2 p)) g a K.1

/-- Lane 0 is idle, lane `j + 1` holds window `j`. -/
def halfWindows (T : List F) (g : ℕ → F × F) (k : ℕ) (s : Bool) (x : ℕ) : (ℕ → F × F) × F × F :=
  windows T g 28 (ten (1024 * (k / 2 + 2 ^ 269) + 512)) fun i => digit s x 27 (i - 1)

def halfFromTables (T₀ T₁ : List F) (g h : ℕ → F × F) (k₀ k₁ : ℕ) (s : Bool) (low high : ℕ) : F × F × F :=
  let w₀ := halfWindows T₀ g k₀ s (low / 2)
  let w₁ := halfWindows T₁ h k₁ s (high / 2)
  let p := fun i => lift (2 * w₁.2.1) (w₀.1 i)
  let q := fun i => lift (2 * w₀.2.1) (w₁.1 i)
  let f := 2 * w₀.2.1 * w₁.2.1 * factor 28 p q
  let e := fun j => levelSum 28 p q (j + 1)
  let r := ladder e 26 (start f (e 26))
  (r.X, r.Y, r.Z * f)

/-- `±[k 0] P₀ ± [k 1] P₁ ± ([k 2] G + [k 3] 2 ^ 260 G)`, Jacobian; `Z = 0` if inconclusive.  The mask `good` of the method is added in `Protocol/VartimeBackends521`. -/
def coreHalf (g h : ℕ → F × F) (k : ℕ → ℕ) (s : ℕ → Bool) (p₀ p₁ : F × F) : F × F × F :=
  let t := k 2 + 2 ^ 260 * k 3
  let A := makeOdd params521.n t
  let c := 1 - A.1 / 2 ^ 260 % 2
  if k 0 % 2 = 1 ∧ k 1 % 2 = 1 ∧ k 0 < 2 ^ 262 ∧ k 1 < 2 ^ 262 ∧ k 2 < 2 ^ 260 ∧ k 3 < 2 ^ 262 ∧ s 2 = s 3 ∧
      t ≤ params521.n ∧ 2 ^ 260 ≤ A.1 then
    halfFromTables (tables (negIf (s 0) p₀)) (tables (negIf (s 1) p₁)) g h (k 0) (k 1) (A.2 ^^ s 2)
      (A.1 % 2 ^ 260 + 2 ^ 260 * c) (A.1 / 2 ^ 260 - c)
  else (0, 0, 0)

end Model

local notation "𝔽" => P521.F

/-- The pair stands for the point over the denominator `f`. -/
abbrev On (P : P521.Point) (p : 𝔽 × 𝔽) (f : 𝔽) : Prop := Rep.jac P p.1 p.2 f

private theorem h2 : (2 : 𝔽) ≠ 0 := P521.two_ne'
private theorem h3 : (3 : 𝔽) ≠ 0 := P521.three_ne'
private theorem hh : (2 : 𝔽) * 2⁻¹ = 1 := mul_inv_cancel₀ h2

variable {P Q : P521.Point} {f t : 𝔽} {p : 𝔽 × 𝔽}

theorem lift_on (h : On P p f) (ht : t ≠ 0) : On P (lift t p) (f * t) := by
  obtain ⟨x, y, a, hf, e1, e2⟩ := h
  exact ⟨x, y, a, mul_ne_zero hf ht, by rw [lift, e1]; ring, by rw [lift, e2]; ring⟩

theorem negIf_on (h : On P p f) (s : Bool) : On (sgn s • P) (negIf s p) f := by
  obtain ⟨x, y, a, hf, e1, e2⟩ := h
  cases s
  · exact ⟨x, y, by simpa [sgn] using a, hf, e1, e2⟩
  · exact ⟨x, -y, by simpa [sgn] using a.neg, hf, e1, by simp [negIf, e2]⟩

theorem signedEntry_on {tab : ℕ → 𝔽 × 𝔽} {n : ℕ} (h : ∀ i < n, On ((2 * (i : ℤ) + 1) • P) (tab i) f) {d : ℤ}
    (odd : d % 2 = 1) (hd : d.natAbs < 2 * n) : On (d • P) (signedEntry tab d) f := by
  have := negIf_on (h (d.natAbs / 2) (by omega)) (d < 0)
  rwa [smul_smul, show sgn (decide (d < 0)) * (2 * ((d.natAbs / 2 : ℕ) : ℤ) + 1) = d by
    by_cases c : d < 0 <;> simp only [c, sgn, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false] <;> omega] at this

/-- STATUS: Sums of pairs of points over one denominator: if the product of the differences of `x` is not zero, each sum
is right. -/
theorem levelSum_on {m i : ℕ} {a b : ℕ → 𝔽 × 𝔽} (hz : factor m a b ≠ 0) (hi : i < m) (hP : On P (a i) f)
    (hQ : On Q (b i) f) : On (P + Q) (levelSum m a b i) (f * factor m a b) := by
  have e : factor m a b = gap a b i * ∏ j ∈ (range m).erase i, gap a b j :=
    (mul_prod_erase _ _ (mem_range.2 hi)).symm
  obtain ⟨x, y, u, hf, e1, e2⟩ := hP
  obtain ⟨x', y', w, -, e3, e4⟩ := hQ
  simp only [On, levelSum]
  generalize ∏ j ∈ (range m).erase i, gap a b j = c at *
  have hg : (x' - x) * f ^ 2 ≠ 0 := by
    have := left_ne_zero_of_mul (e ▸ hz)
    rwa [gap, e1, e3, ← sub_mul] at this
  have hx := left_ne_zero_of_mul hg
  have := u.add w (l := (y' - y) / (x' - x)) (sub_ne_zero.1 hx).symm (by field_simp; ring)
  refine ⟨_, _, this, mul_ne_zero hf hz, ?_, ?_⟩ <;> rw [e, gap, e1, e2, e3, e4] <;> field_simp <;> ring

/-- `Z = 0`, or the accumulator stands for `S`. -/
def AccOk (S : P521.Point) (f : 𝔽) (s : Acc 𝔽) : Prop :=
  s.Z ≠ 0 → Rep.jacSlope S s.nu s.m s.U s.k s.Y (s.Z * f) ∧ Rep.jac S s.X s.Y (s.Z * f)

theorem start_ok (h : On P p f) : AccOk P f (start f p) := by
  obtain ⟨nu, m, U, k, e⟩ := slope_start_frame.shape p.1 p.2 f 2⁻¹
  simp only [AccOk, start, e, accOf, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, one_mul]
  exact fun _ => ⟨slope_start_frame.correct h2 h3 hh h e, h⟩

private theorem four_ne {P : P521.Point} (h : P ≠ 0) : (4 : ℤ) • P ≠ 0 :=
  P521.small_smul_ne h (m := 4) (by norm_num) (by norm_num)

theorem tenDoublings_ok {s : Acc 𝔽} (h : AccOk P f s) :
    ∃ X Y Z, tenDoublings s = [X, Y, Z] ∧ (Z ≠ 0 → Rep.jac ((1024 : ℤ) • P) X Y (Z * f)) := by
  have all : ∀ d, ∃ nu m U k Y Z, dbl2_slope_frame.prog.eval^[d] [s.nu, s.m, s.U, s.k, s.Y, s.Z] = [nu, m, U, k, Y, Z] ∧
      (Z ≠ 0 → Rep.jacSlope ((4 : ℤ) ^ d • P) nu m U k Y (Z * f)) := fun d => by
    induction d with
    | zero => exact ⟨_, _, _, _, _, _, rfl, fun hz => by simpa using (h hz).1⟩
    | succ d ih =>
      obtain ⟨nu, m, U, k, Y, Z, e, j⟩ := ih
      obtain ⟨_, _, _, _, _, Z', e'⟩ := dbl2_slope_frame.shape nu m U k Y Z
      refine ⟨_, _, _, _, _, _, by rw [Function.iterate_succ_apply', e, e'], fun hz => ?_⟩
      have j := j fun h0 => hz (dbl2_slope_frame.lines e' (by intros; simp [*]))
      obtain ⟨_, _, a, -⟩ := id j
      rw [pow_succ', mul_smul]
      exact dbl2_slope_frame.correct h2 h3 j e' (four_ne a.ne_zero)
  obtain ⟨nu, m, U, k, Y, Z, e, j⟩ := all 4
  obtain ⟨X', Y', Z', e'⟩ := dbl2_slope_last_frame_4m6s.shape nu m U k Y Z
  refine ⟨X', Y', Z', by rw [tenDoublings, e, e'], fun hz => ?_⟩
  have j := j fun h0 => hz (dbl2_slope_last_frame_4m6s.lines e' (by intros; simp [*]))
  obtain ⟨_, _, a, -⟩ := id j
  have := dbl2_slope_last_frame_4m6s.correct h2 h3 j e' (four_ne a.ne_zero)
  rwa [smul_smul] at this

theorem add_ok {X Y Z : 𝔽} (h : Z ≠ 0 → Rep.jac P X Y (Z * f)) (hQ : On Q p f) : AccOk (P + Q) f (add [X, Y, Z] p) := by
  obtain ⟨X', Y', Z', nu, m, U, k, e⟩ := madd_slope_frame.shape X Y Z p.1 p.2 2⁻¹
  simp only [AccOk, add, e, accOf, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  intro hz
  have z : Z' = (p.1 * Z ^ 2 - X) * Z := madd_slope_frame.lines e (by intros; subst_vars; rfl)
  rw [z] at hz
  have j := h (right_ne_zero_of_mul hz)
  obtain ⟨x, y, a, -, e1, -⟩ := id j
  obtain ⟨x', y', b, -, e2, -⟩ := id hQ
  have : x ≠ x' := fun c => left_ne_zero_of_mul hz (by rw [e1, e2, c]; ring)
  exact madd_slope_frame.correct h2 h3 hh j hQ e (fun c => this ((a.x_eq_iff b).2 (.inl c)))
    fun c => this ((a.x_eq_iff b).2 (.inr c))

/-- STATUS: The ladder gives `Z = 0` or the value of Horner's rule in base 1024. -/
theorem ladder_ok {e : ℕ → 𝔽 × 𝔽} {E S : ℕ → P521.Point} : ∀ {m : ℕ} {s : Acc 𝔽}, (∀ j < m, On (E j) (e j) f) →
    (∀ j < m, S j = (1024 : ℤ) • S (j + 1) + E j) → AccOk (S m) f s → AccOk (S 0) f (ladder e m s)
  | 0, _, _, _, h => h
  | j + 1, s, he, hS, h => by
    obtain ⟨X, Y, Z, q, r⟩ := tenDoublings_ok h
    rw [ladder]
    refine ladder_ok (fun i hi => he i (by omega)) (fun i hi => hS i (by omega)) ?_
    rw [q, hS j (by omega)]
    exact add_ok r (he j (by omega))

def TablesOk (P : P521.Point) (T : List 𝔽) : Prop := ∀ i : ℕ, i < 16 →
  On ((2 * (i : ℤ) + 1) • P) (lowTable T i) (tableFrame T) ∧
    On ((2 * (i : ℤ) + 1) • (32 : ℤ) • P) (highTable T i) (tableFrame T)

theorem tables_ok (h : On P p 1) : TablesOk P (tables p) := by
  obtain ⟨x, y, a, -, e1, e2⟩ := h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, t, r, s, e⟩ :=
    odd_multiples_two_tables_four_lanes.shape p.1 p.2
  have nz := fun m h0 h => P521.small_smul_ne a.ne_zero (m := m) h0 h
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    odd_multiples_two_tables_four_lanes.correct h2 h3 ⟨x, y, a, by simpa using e1, by simpa using e2⟩ e
    (nz 512 (by norm_num) (by norm_num)) (nz 768 (by norm_num) (by norm_num)) (nz 96 (by norm_num) (by norm_num))
    (nz 160 (by norm_num) (by norm_num)) (nz 224 (by norm_num) (by norm_num)) (nz 288 (by norm_num) (by norm_num))
    (nz 352 (by norm_num) (by norm_num)) (nz 416 (by norm_num) (by norm_num)) (nz 480 (by norm_num) (by norm_num))
    (nz 544 (by norm_num) (by norm_num)) (nz 608 (by norm_num) (by norm_num)) (nz 672 (by norm_num) (by norm_num))
    (nz 736 (by norm_num) (by norm_num)) (nz 800 (by norm_num) (by norm_num)) (nz 864 (by norm_num) (by norm_num))
    (nz 928 (by norm_num) (by norm_num)) (nz 992 (by norm_num) (by norm_num)) (nz 33 (by norm_num) (by norm_num))
    (nz 35 (by norm_num) (by norm_num)) (nz 37 (by norm_num) (by norm_num)) (nz 39 (by norm_num) (by norm_num))
  intro i hi
  rw [tables, e, smul_smul]
  interval_cases i
  · exact ⟨by simpa [lowTable, tableFrame] using l0, h0⟩
  all_goals exact ⟨by assumption, by assumption⟩

theorem windows_on {T : List 𝔽} (hT : TablesOk P T) {g : ℕ → 𝔽 × 𝔽} {n m : ℕ}
    (hg : ∀ i < n, On ((2 * (i : ℤ) + 1) • Q) (g i) 1) {v : ℕ → ℕ} {d : ℕ → ℤ} (hz : (windows T g m v d).2.1 ≠ 0) :
    (windows T g m v d).2.1 = tableFrame T * (windows T g m v d).2.2 ∧
    ∀ i < m, v i < 1024 → d i % 2 = 1 → (d i).natAbs < 2 * n →
      On ((2 * (v i : ℤ) - 1023) • P + d i • Q) ((windows T g m v d).1 i) (windows T g m v d).2.1 := by
  refine ⟨mul_assoc .., fun i hi hv odd hd => ?_⟩
  simp only [windows] at hz ⊢
  have hf := left_ne_zero_of_mul hz
  have w := levelSum_on (right_ne_zero_of_mul hf) hi
    (signedEntry_on (fun i h => (hT i h).1) (d := 2 * (v i % 32 : ℕ) - 31) (by omega) (by omega))
    (signedEntry_on (fun i h => (hT i h).2) (d := 2 * (v i / 32 : ℕ) - 31) (by omega) (by omega))
  have e := lift_on (signedEntry_on hg odd hd) hf
  rw [one_mul] at e
  convert levelSum_on (right_ne_zero_of_mul hz) hi w e using 2
  rw [smul_smul, ← add_zsmul]
  congr 1
  omega

/-! ## The digits -/

private theorem ten_lt (x j : ℕ) : ten x j < 1024 := Nat.mod_lt _ (by norm_num)

private theorem peel (x j : ℕ) : ((x / 1024 ^ j : ℕ) : ℤ) = 1024 * (x / 1024 ^ (j + 1) : ℕ) + ten x j := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ten]; omega

private theorem top {x m : ℕ} (h : x < 1024 ^ (m + 1)) : x / 1024 ^ m = ten x m :=
  (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_succ]))).symm

private theorem digit_odd (s : Bool) (x m j : ℕ) : digit s x m j % 2 = 1 := by
  unfold digit sgn; split <;> split <;> omega

private theorem digit_lt (s : Bool) (x m j : ℕ) : (digit s x m j).natAbs < 2 * 1024 := by
  have := ten_lt x j
  unfold digit sgn; split <;> split <;> omega

private theorem digit_lt' (s : Bool) {x : ℕ} (h : x < 2 ^ 260) (j : ℕ) : (digit s x 27 j).natAbs < 2 * 512 := by
  have := ten_lt x j
  have t : j + 1 = 27 → ten x j = 0 := fun e => by
    obtain rfl : j = 26 := by omega
    rw [ten, Nat.div_eq_of_lt (by norm_num at h ⊢; exact h)]
  unfold digit sgn; split <;> split <;> omega

/-- What has been added down to window `j`, of signs `x` in `m` windows and of the digits of `2 y + 1`. -/
private noncomputable def part (P Q : P521.Point) (s : Bool) (x y m j : ℕ) : P521.Point :=
  (2 * (x / 1024 ^ j : ℕ) + 1 - 1024 ^ (m - j) : ℤ) • P + (sgn s * (2 * (y / 1024 ^ j : ℕ) + 1)) • Q

private theorem part_step {s : Bool} {x y m j : ℕ} (h : j + 1 < m) : part P Q s x y m j =
    (1024 : ℤ) • part P Q s x y m (j + 1) + ((2 * (ten x j : ℤ) - 1023) • P + digit s y m j • Q) := by
  rw [part, part, digit, ite_eq_right (by omega), peel x j, peel y j, show m - j = m - (j + 1) + 1 by omega, pow_succ]
  module

private theorem part_top {s : Bool} {x y m : ℕ} (hx : x < 1024 ^ (m + 1)) (hy : y < 1024 ^ (m + 1)) :
    part P Q s x y (m + 1) m = (2 * (ten x m : ℤ) - 1023) • P + digit s y (m + 1) m • Q := by
  rw [part, digit, ite_eq_left rfl, top hx, top hy, Nat.add_sub_cancel_left]
  module

private theorem part_zero {s : Bool} {x y m c : ℕ} (h : 1024 ^ m = 2 * c) :
    part P Q s (x + c) y m 0 = (2 * x + 1 : ℤ) • P + (sgn s * (2 * y + 1)) • Q := by
  have : (1024 : ℤ) ^ m = 2 * c := by exact_mod_cast h
  rw [part, pow_zero, Nat.div_one, Nat.div_one, Nat.sub_zero, this]
  push_cast
  module

private theorem odd_value {k : ℕ} (hk : k ≤ params521.n) : (makeOdd params521.n k).1 % 2 = 1 ∧
    (makeOdd params521.n k).1 < 2 ^ 521 ∧ (sgn (makeOdd params521.n k).2 * (makeOdd params521.n k).1) • P521.G = k • P521.G := by
  have hn : params521.n < 2 ^ 521 := by decide +kernel
  have ho : params521.n % 2 = 1 := by decide +kernel
  have z : (params521.n : ℤ) • P521.G = 0 := (P521.zsmul_eq_zero_iff P521.G_ne_zero _).2 dvd_rfl
  unfold makeOdd
  split
  · exact ⟨by assumption, by omega, by simp [sgn]⟩
  · refine ⟨by omega, by omega, ?_⟩
    rw [Nat.cast_sub hk, show sgn true * ((params521.n : ℤ) - k) = k - params521.n by simp [sgn], sub_zsmul, z,
      natCast_zsmul, neg_zero, add_zero]

/-- The table holds `n` odd multiples of `Q`. -/
def FixedOk (Q : P521.Point) (n : ℕ) (g : ℕ → 𝔽 × 𝔽) : Prop := ∀ i < n, On ((2 * (i : ℤ) + 1) • Q) (g i) 1

variable {g h : ℕ → 𝔽 × 𝔽}

theorem mul2FromTables_correct {T : List 𝔽} (hT : TablesOk P T) (hg : FixedOk P521.G 1024 g) {a K : ℕ}
    (ha : a ≤ P521.n) (hK : K < 2 ^ 520) :
    let r := mul2FromTables T g a K
    r.2.2 ≠ 0 → Rep.jac (K • P + a • P521.G) r.1 r.2.1 r.2.2 := by
  intro r hz
  obtain ⟨odd, lt, val⟩ := odd_value ha
  simp only [r, mul2FromTables] at hz ⊢
  generalize makeOdd params521.n a = A at *
  have hf := right_ne_zero_of_mul hz
  obtain ⟨fr, w⟩ := windows_on hT hg hf
  have w := fun i hi => w i hi (ten_lt _ _) (digit_odd ..) (digit_lt ..)
  have l := ladder_ok (S := part P P521.G A.2 (K / 2 + 2 ^ 519) (A.1 / 2) 52) (m := 51) (fun j hj => w j (by omega))
    (fun j hj => part_step (by omega)) (by
      have e : 1024 ^ (51 + 1) = 2 * 2 ^ 519 ∧ 2 ^ 520 = 2 * 2 ^ 519 ∧ 2 ^ 521 = 4 * 2 ^ 519 := by decide +kernel
      rw [part_top (m := 51) (by omega) (by omega)]; exact start_ok (w 51 (by omega)))
  rw [part_zero (by decide +kernel), show (2 * ((A.1 / 2 : ℕ) : ℤ) + 1) = A.1 by omega, val] at l
  split at hz <;> rename_i c
  · rw [ite_eq_left c]
    have o := negIf_on (lift_on (hT 0 (by omega)).1 (right_ne_zero_of_mul (fr ▸ hf))) true
    rw [← fr] at o
    convert (add_ok (fun h => (l h).2) o (left_ne_zero_of_mul hz)).2 using 1
    rw [← natCast_zsmul P, show (K : ℤ) = 2 * (K / 2 : ℕ) by omega, sgn]
    simp only [ite_true, Nat.cast_zero]
    module
  · rw [ite_eq_right c]
    convert (l (left_ne_zero_of_mul hz)).2 using 2
    rw [← natCast_zsmul]; congr 1; omega

/-- STATUS: P-521, AVX2, variable time: from a right table of `G`, the model gives `Z = 0` or Jacobian coordinates of
`[a] G + [b] P`, for every finite point `P` of the curve and all `a, b < n`. -/
theorem coreMul2_correct (hP : IsAff P p.1 p.2) (hg : FixedOk P521.G 1024 g) {a b : ℕ} (ha : a < P521.n)
    (hb : b < P521.n) :
    let r := coreMul2 g a b p
    r.2.2 ≠ 0 → Rep.jac (a • P521.G + b • P) r.1 r.2.1 r.2.2 := by
  intro r hz
  obtain ⟨lt, -, c⟩ := makeShort_spec (t := 520) (n := params521.n) (by decide +kernel) hb
  have := mul2FromTables_correct (tables_ok (negIf_on ⟨_, _, hP, one_ne_zero, by simp, by simp⟩
    (makeShort 520 params521.n b).2)) hg ha.le lt hz
  rwa [← natCast_zsmul, smul_smul, mul_comm, (Curve.zsmul_eq_zsmul_iff hP.ne_zero _ b).2 (Int.modEq_iff_dvd.2 c).symm,
    natCast_zsmul, add_comm] at this

private theorem ten_shift (x j : ℕ) : ten (1024 * x + 512) (j + 1) = ten x j := by
  rw [ten, ten, pow_succ', ← Nat.div_div_eq_div_mul, show (1024 * x + 512) / 1024 = x by omega]

private theorem halfWindows_on {T : List 𝔽} (hT : TablesOk P T) {n k x : ℕ} {s : Bool} (hg : FixedOk Q n g)
    (hd : ∀ j, (digit s x 27 j).natAbs < 2 * n) (hz : (halfWindows T g k s x).2.1 ≠ 0) {j : ℕ} (hj : j < 27) :
    On ((2 * (ten (k / 2 + 2 ^ 269) j : ℤ) - 1023) • P + digit s x 27 j • Q) ((halfWindows T g k s x).1 (j + 1))
      (halfWindows T g k s x).2.1 := by
  have := (windows_on hT hg hz).2 (j + 1) (by omega) (ten_lt _ _) (digit_odd ..) (hd _)
  rwa [ten_shift] at this

theorem halfFromTables_correct {P₀ P₁ H : P521.Point} {T₀ T₁ : List 𝔽} (t₀ : TablesOk P₀ T₀) (t₁ : TablesOk P₁ T₁)
    (hg : FixedOk Q 1024 g) (hh : FixedOk H 512 h) {k₀ k₁ low high : ℕ} {s : Bool} (a₀ : k₀ % 2 = 1 ∧ k₀ < 2 ^ 262)
    (a₁ : k₁ % 2 = 1 ∧ k₁ < 2 ^ 262) (hl : low % 2 = 1 ∧ low < 2 ^ 261) (hi : high % 2 = 1 ∧ high < 2 ^ 261) :
    let r := halfFromTables T₀ T₁ g h k₀ k₁ s low high
    r.2.2 ≠ 0 → Rep.jac (k₀ • P₀ + k₁ • P₁ + sgn s • (low • Q + high • H)) r.1 r.2.1 r.2.2 := by
  intro r hz
  simp only [r, halfFromTables] at hz ⊢
  have hf := right_ne_zero_of_mul hz
  have f₀ := left_ne_zero_of_mul (left_ne_zero_of_mul hf)
  have f₁ := right_ne_zero_of_mul (left_ne_zero_of_mul hf)
  have w₀ := fun j hj => lift_on (halfWindows_on t₀ hg (digit_lt _ _ _) (right_ne_zero_of_mul f₀) (j := j) hj)
    (mul_ne_zero h2 f₁)
  have w₁ := fun j hj => lift_on (halfWindows_on t₁ hh (digit_lt' _ (by omega)) f₁ (j := j) hj) f₀
  generalize halfWindows T₀ g k₀ s (low / 2) = u₀ at *
  generalize halfWindows T₁ h k₁ s (high / 2) = u₁ at *
  rw [show u₀.2.1 * (2 * u₁.2.1) = 2 * u₀.2.1 * u₁.2.1 by ring] at w₀
  rw [mul_comm u₁.2.1] at w₁
  have w := fun j hj => levelSum_on (i := j + 1) (right_ne_zero_of_mul hf) (by omega) (w₀ j hj) (w₁ j hj)
  have l := ladder_ok (S := fun j => part P₀ Q s (k₀ / 2 + 2 ^ 269) (low / 2) 27 j +
      part P₁ H s (k₁ / 2 + 2 ^ 269) (high / 2) 27 j) (m := 26) (fun j hj => w j (by omega))
    (fun j hj => by rw [part_step (j := j) (by omega), part_step (j := j) (by omega)]; module) (by
      have e : 1024 ^ (26 + 1) = 512 * 2 ^ 261 ∧ 2 ^ 269 = 256 * 2 ^ 261 ∧ 2 ^ 262 = 2 * 2 ^ 261 := by decide +kernel
      rw [part_top (m := 26) (by omega) (by omega), part_top (m := 26) (by omega) (by omega)]
      exact start_ok (w 26 (by omega)))
  have e : ∀ k : ℕ, k % 2 = 1 → (2 * ((k / 2 : ℕ) : ℤ) + 1 : ℤ) = k := fun k hk => by omega
  rw [part_zero (by decide +kernel), part_zero (by decide +kernel), e _ a₀.1, e _ a₁.1, e _ hl.1, e _ hi.1] at l
  convert (l (left_ne_zero_of_mul hz)).2 using 1
  simp only [← natCast_zsmul]
  module

private theorem halves {A : ℕ} (odd : A % 2 = 1) (lt : A < 2 ^ 521) (big : 2 ^ 260 ≤ A) :
    let c := 1 - A / 2 ^ 260 % 2
    ((A % 2 ^ 260 + 2 ^ 260 * c) % 2 = 1 ∧ A % 2 ^ 260 + 2 ^ 260 * c < 2 ^ 261) ∧
      ((A / 2 ^ 260 - c) % 2 = 1 ∧ A / 2 ^ 260 - c < 2 ^ 261) ∧
      ((A % 2 ^ 260 + 2 ^ 260 * c : ℕ) : ℤ) + (A / 2 ^ 260 - c : ℕ) * 2 ^ 260 = A := by
  norm_num only at lt big ⊢
  omega

/-- STATUS: P-521, AVX2, variable time: from right tables of `G` and `2 ^ 260 G`, the model gives `Z = 0` or Jacobian
coordinates of `±[k₀] P₀ ± [k₁] P₁ ± [k₂] G ± [k₃] 2 ^ 260 G`, for all finite points of the curve, numbers and signs.  It gives
`Z = 0` outright for even `k₀` or `k₁`, long numbers, different signs of `k₂` and `k₃`, `k₂ + 2 ^ 260 k₃ > n`, and if the odd one of that number
and `n` less it is below `2 ^ 260`. -/
theorem coreHalf_correct {P₀ P₁ : P521.Point} {p₀ p₁ : 𝔽 × 𝔽} (a₀ : IsAff P₀ p₀.1 p₀.2) (a₁ : IsAff P₁ p₁.1 p₁.2)
    (hg : FixedOk P521.G 1024 g) (hh : FixedOk ((2 : ℤ) ^ 260 • P521.G) 512 h) (k : ℕ → ℕ) (s : ℕ → Bool) :
    let r := coreHalf g h k s p₀ p₁
    r.2.2 ≠ 0 → Rep.jac (sgn (s 0) • k 0 • P₀ + sgn (s 1) • k 1 • P₁ + sgn (s 2) • k 2 • P521.G +
      sgn (s 3) • k 3 • (2 : ℤ) ^ 260 • P521.G) r.1 r.2.1 r.2.2 := by
  intro r hz
  simp only [r, coreHalf] at hz ⊢
  split at hz
  swap
  · exact absurd rfl hz
  rename_i c
  rw [ite_eq_left c]
  obtain ⟨o₀, o₁, b₀, b₁, -, -, es, ht, big⟩ := c
  obtain ⟨odd, lt, val⟩ := odd_value ht
  generalize makeOdd params521.n (k 2 + 2 ^ 260 * k 3) = A at *
  obtain ⟨hl, hi, sum⟩ := halves odd lt big
  convert halfFromTables_correct (tables_ok (negIf_on ⟨_, _, a₀, one_ne_zero, by simp, by simp⟩ (s 0)))
    (tables_ok (negIf_on ⟨_, _, a₁, one_ne_zero, by simp, by simp⟩ (s 1))) hg hh ⟨o₀, b₀⟩ ⟨o₁, b₁⟩ hl hi hz using 1
  have x : sgn (A.2 ^^ s 2) = sgn (s 2) * sgn A.2 := by cases A.2 <;> cases s 2 <;> rfl
  rw [← natCast_zsmul P521.G, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← sum] at val
  simp only [← natCast_zsmul, ← es, x]
  generalize (2 : ℤ) ^ 260 = B at *
  linear_combination (norm := module) -(sgn (s 2) • val)

end NistP.Models.Vartime.P521Avx2
