import Glaze.Statement.CombTable

/-! # The comb's figures: exact arithmetic on Gaussian integers

Complex numbers are kept as Gaussian integers over the scale `3⁵¹`, a little above `2⁸⁰`. The functions below evaluate each intermediate value
before they go on, so that the kernel runs them in linear time, and the lemmas say what they compute. The scale and
the arguments are odd, since the kernel's tables tell large numbers apart by their low bits. -/
namespace Glaze.Proof.Table
open Finset

/-- Evaluates `n` and passes it on. -/
def forceN {α : Type} (n : ℕ) (k : ℕ → α) : α := match n with | 0 => k 0 | m + 1 => k (m + 1)
def forceI {α : Type} (a : ℤ) (k : ℤ → α) : α :=
  match a with | .ofNat n => forceN n fun n => k (.ofNat n) | .negSucc n => forceN n fun n => k (.negSucc n)
def forceG {α : Type} (z : GaussianInt) (k : GaussianInt → α) : α := forceI z.re fun a => forceI z.im fun b => k ⟨a, b⟩

@[simp] lemma forceN_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceN n k = k n := by cases n <;> rfl
@[simp] lemma forceI_eq {α : Type} (a : ℤ) (k : ℤ → α) : forceI a k = k a := by cases a <;> simp [forceI]
@[simp] lemma forceG_eq {α : Type} (z : GaussianInt) (k : GaussianInt → α) : forceG z k = k z := by simp [forceG]

def gmul (x y : GaussianInt) : GaussianInt := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def gadd (x y : GaussianInt) : GaussianInt := ⟨x.re + y.re, x.im + y.im⟩
def gscale (x : GaussianInt) (c : ℕ) : GaussianInt := ⟨x.re * c, x.im * c⟩
@[simp] lemma gmul_eq (x y : GaussianInt) : gmul x y = x * y := by ext <;> simp [gmul]; ring
@[simp] lemma gadd_eq (x y : GaussianInt) : gadd x y = x + y := by ext <;> simp [gadd]
@[simp] lemma gscale_eq (x : GaussianInt) (c : ℕ) : gscale x c = x * c := by ext <;> simp [gscale]

/-- The scale. -/
def sc : ℕ := 3 ^ 51

/-- The numerator of a Taylor sum of the exponential at `z / sc`. -/
def tay (z : GaussianInt) : ℕ → ℕ → GaussianInt → GaussianInt → GaussianInt
  | 0, _, A, _ => A
  | f + 1, m, A, P => forceG (gscale (gadd A P) (sc * (m + 1))) fun A' => forceG (gmul P z) fun P' =>
      forceN (m + 1) fun m' => tay z f m' A' P'

/-- The exponential at `z / sc`, over the scale. -/
def ex (z : GaussianInt) : GaussianInt :=
  forceG (tay z 60 0 ⟨0, 0⟩ ⟨1, 0⟩) fun A => forceN (sc ^ 59 * Nat.factorial 60) fun D => ⟨A.re / D, A.im / D⟩

lemma sc_pos : (0 : ℝ) < sc := by unfold sc; positivity

lemma tay_spec (z : GaussianInt) : ∀ (f m : ℕ) (A P : GaussianInt), (P : ℂ) = (z : ℂ) ^ m →
    (A : ℂ) = (sc : ℂ) ^ m * m.factorial * ∑ i ∈ range m, ((z : ℂ) / sc) ^ i / i.factorial →
    (tay z f m A P : ℂ) = (sc : ℂ) ^ (m + f) * (m + f).factorial * ∑ i ∈ range (m + f), ((z : ℂ) / sc) ^ i / i.factorial := by
  have hs : (sc : ℂ) ≠ 0 := by exact_mod_cast sc_pos.ne'
  intro f
  induction f with
  | zero => intro m A P _ hA; simpa [tay] using hA
  | succ f ih =>
    intro m A P hP hA
    simp only [tay, forceG_eq, forceN_eq, gmul_eq, gadd_eq, gscale_eq]
    rw [ih (m + 1), show m + 1 + f = m + (f + 1) by ring]
    · rw [map_mul, hP, pow_succ]
    · have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      rw [map_mul, map_add, hA, hP, map_natCast, sum_range_succ, Nat.factorial_succ, div_pow]
      push_cast
      field_simp
      ring

lemma abs_ediv_sub (a : ℤ) {D : ℕ} (hD : 0 < D) : |((a / D : ℤ) : ℝ) - a / D| ≤ 1 := by
  have h0 : (0 : ℝ) < D := by exact_mod_cast hD
  have e : (a : ℝ) = D * ((a / D : ℤ) : ℝ) + ((a % D : ℤ) : ℝ) := by exact_mod_cast (Int.mul_ediv_add_emod a D).symm
  have h1 : (0 : ℝ) ≤ ((a % D : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg a (by exact_mod_cast hD.ne')
  have h2 : ((a % D : ℤ) : ℝ) ≤ D := by exact_mod_cast (Int.emod_lt_of_pos a (by exact_mod_cast hD)).le
  have : ((a / D : ℤ) : ℝ) - a / D = -(((a % D : ℤ) : ℝ) / D) := by rw [e]; field_simp; ring
  rw [this, abs_neg, abs_of_nonneg (by positivity), div_le_one h0]
  exact h2

/-- The computed exponential is near the true one. -/
lemma ex_near {z : ℂ} {g : GaussianInt} {η c : ℝ} (hz : ‖z‖ ≤ 7) (h : ‖(g : ℂ) / sc - z‖ ≤ η) (h1 : η ≤ 1)
    (hc : ‖Complex.exp z‖ ≤ c) : ‖(ex g : ℂ) / sc - Complex.exp z‖ ≤ 2 * c * η + 3 / 2 ^ 80 := by
  have hs : (sc : ℂ) ≠ 0 := by exact_mod_cast sc_pos.ne'
  set x : ℂ := (g : ℂ) / sc with hx
  have hx8 : ‖x‖ ≤ 8 := by
    have := norm_add_le (x - z) z
    rw [sub_add_cancel] at this; linarith
  have a1 : ‖Complex.exp x - Complex.exp z‖ ≤ 2 * c * η := by
    have : Complex.exp x - Complex.exp z = Complex.exp z * (Complex.exp (x - z) - 1) := by
      rw [mul_sub, ← Complex.exp_add]; simp
    rw [this, norm_mul]
    have b := Complex.norm_exp_sub_one_le (h.trans h1)
    calc _ ≤ c * (2 * η) := mul_le_mul hc (b.trans (by linarith)) (norm_nonneg _) ((norm_nonneg _).trans hc)
      _ = _ := by ring
  have a2 : ‖Complex.exp x - ∑ m ∈ range 60, x ^ m / m.factorial‖ ≤ 1 / 2 ^ 80 := by
    refine (Complex.exp_bound' (n := 60) (by rw [div_le_iff₀ (by positivity)]; push_cast; linarith)).trans ?_
    calc ‖x‖ ^ 60 / (Nat.factorial 60 : ℕ) * 2 ≤ 8 ^ 60 / (Nat.factorial 60 : ℕ) * 2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have a3 : ‖(ex g : ℂ) / sc - ∑ m ∈ range 60, x ^ m / m.factorial‖ ≤ 2 / 2 ^ 80 := by
    have t := tay_spec g 60 0 ⟨0, 0⟩ ⟨1, 0⟩ (by simp [GaussianInt.toComplex_def']) (by simp [GaussianInt.toComplex_def'])
    simp only [ex, forceG_eq, forceN_eq, zero_add] at t ⊢
    set A := tay g 60 0 ⟨0, 0⟩ ⟨1, 0⟩
    set D : ℕ := sc ^ 59 * Nat.factorial 60 with hD
    have D0 : 0 < D := by rw [hD]; unfold sc; positivity
    have Dc : (D : ℂ) ≠ 0 := by exact_mod_cast D0.ne'
    have e : ∑ m ∈ range 60, x ^ m / m.factorial = (A : ℂ) / D / sc := by
      have hf : ((Nat.factorial 60 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero 60)
      rw [t, hD, ← hx]; push_cast
      generalize ((Nat.factorial 60 : ℕ) : ℂ) = F at hf ⊢
      field_simp
    rw [e, ← sub_div, norm_div, Complex.norm_natCast, div_le_iff₀ sc_pos]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have r1 := abs_ediv_sub A.re D0
    have r2 := abs_ediv_sub A.im D0
    simp only [Complex.sub_re, Complex.sub_im, Complex.div_natCast_re, Complex.div_natCast_im,
      ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
    have : 2 ≤ (2 : ℝ) / 2 ^ 80 * sc := by unfold sc; norm_num
    linarith
  calc _ = ‖((ex g : ℂ) / sc - ∑ m ∈ range 60, x ^ m / m.factorial) -
        (Complex.exp x - ∑ m ∈ range 60, x ^ m / m.factorial) + (Complex.exp x - Complex.exp z)‖ := by congr 1; ring
    _ ≤ _ := by
      refine (norm_add_le _ _).trans ?_
      have := norm_sub_le ((ex g : ℂ) / sc - ∑ m ∈ range 60, x ^ m / m.factorial)
        (Complex.exp x - ∑ m ∈ range 60, x ^ m / m.factorial)
      linarith

/-- `ln 2`, `π` and the denominator of the unit, over the scale. -/
def lnTwo : ℕ := 1492826898294797825195722
def piInt : ℕ := 6766029132478859699653018
def den : ℕ := 3 * 2 ^ 37

/-- An odd number next to `a / den`. -/
def near (a : ℕ) : ℕ := 2 * (a / (2 * den)) + 1

/-- `2^x` and `e^{-2πix}` at `x = n / den`. -/
def growth (n : ℕ) : GaussianInt := ex ⟨near (n * lnTwo), 0⟩
def turn (n : ℕ) : GaussianInt := ex ⟨0, -(near (2 * n * piInt) : ℤ)⟩

def start {α : Type} : List ℕ → (List (GaussianInt × GaussianInt) → α) → α
  | [], k => k []
  | n :: l, k => forceG (growth n) fun e => forceG (turn n) fun w => start l fun l' => k ((e, w) :: l')

/-- One more power in each term, and the sum of the terms. -/
def step {α : Type} : List (GaussianInt × GaussianInt) → (List (GaussianInt × GaussianInt) → GaussianInt → α) → α
  | [], k => k [] ⟨0, 0⟩
  | p :: l, k => forceG (gmul p.1 p.2) fun q => step l fun l' s => forceG (gadd q s) fun s' => k ((q, p.2) :: l') s'

/-- Checks each sum against its bound, given in units of `2⁻⁶⁴`. -/
def run : List ℕ → ℕ → List (GaussianInt × GaussianInt) → Bool
  | [], _, _ => true
  | b :: bs, d, l => step l fun l' s => forceN (d * sc) fun d' =>
      decide ((s.re * s.re + s.im * s.im) * 2 ^ 128 ≤ ((b * d' : ℕ) : ℤ) * ((b * d' : ℕ) : ℤ)) && run bs d' l'

lemma start_eq {α : Type} (l : List ℕ) : ∀ k : List (GaussianInt × GaussianInt) → α,
    start l k = k (l.map fun n => (growth n, turn n)) := by
  induction l with
  | nil => intro k; rfl
  | cons n l ih => intro k; simp [start, ih]

lemma step_eq {α : Type} (l : List (GaussianInt × GaussianInt)) :
    ∀ k : List (GaussianInt × GaussianInt) → GaussianInt → α,
    step l k = k (l.map fun p => (p.1 * p.2, p.2)) (l.map fun p => p.1 * p.2).sum := by
  induction l with
  | nil => intro k; rfl
  | cons p l ih => intro k; simp [step, ih]

lemma run_spec (bs : List ℕ) : ∀ (d : ℕ) (l : List (GaussianInt × GaussianInt)), run bs d l = true →
    ∀ i < bs.length, ‖(((l.map fun p => p.1 * p.2 ^ (i + 1)).sum : GaussianInt) : ℂ)‖ ≤
      (bs.getD i 0 : ℝ) / 2 ^ 64 * (d * sc ^ (i + 1)) := by
  induction bs with
  | nil => intro d l _ i hi; simp at hi
  | cons b bs ih =>
    intro d l h i hi
    simp only [run, step_eq, forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero =>
      simp only [zero_add, pow_one, List.getD_cons_zero]
      set s := (l.map fun p => p.1 * p.2).sum
      have h1 : ((s.re : ℝ) * s.re + s.im * s.im) * 2 ^ 128 ≤ ((b : ℝ) * (d * sc)) * (b * (d * sc)) := by exact_mod_cast h.1
      have := sc_pos
      refine le_of_sq_le_sq_of_nonneg' ?_ (by positivity)
      rw [Complex.sq_norm, Complex.normSq_apply, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
      rw [← le_div_iff₀ (by positivity)] at h1
      exact h1.trans (le_of_eq (by ring))
    | succ i =>
      have := ih _ _ h.2 i (by simpa using hi)
      simp only [List.map_map, Function.comp_def, List.getD_cons_succ] at this ⊢
      rw [show (fun p : GaussianInt × GaussianInt => p.1 * p.2 ^ (i + 1 + 1)) = fun p => p.1 * p.2 * p.2 ^ (i + 1) from
        funext fun p => by ring]
      refine this.trans (le_of_eq ?_)
      push_cast; ring
where le_of_sq_le_sq_of_nonneg' {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

end Glaze.Proof.Table
