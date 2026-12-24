import Rime.Mldsa87.Model.StampedRows
import Rust.Rime.Funs.Narrow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! # narrow.rs: the table holds the rounded cosines

Twice the cosine of π/256 is a nested square root, which seven whole numbers enclose at the scale 2^800. The recurrence
cos ((e + 2) θ) = 2 cos θ cos ((e + 1) θ) - cos (e θ) carries intervals along the table. -/
namespace Rime.Mldsa87.StampedTie.Narrow
open Real Aeneas Aeneas.Std rime

/-- Entry e mod 512 of the table. -/
def tab (e : ℕ) : ℤ := (narrow.COSINES.val[e % 512]!).val
def unit : ℤ := 2 ^ 800
/-- Each number is the root of 2 plus the number before it, rounded down at the scale, and i + 1 more is an upper bound. -/
def roots : List ℤ := [9429996445078231801233065465716119830855164118503916206529035475618504742415321469613762947916277697997733360456222231766987421122565584938954553407229230310815925507361109738982337487762541032125302158201679415264656492303236580735879696711,
  12320884114055105296336281979076592202304987700078450661901030003736693377368275583654337574010354706828355171983263000204139995842841281945812760479035874014570536393434705195124729105868982712457166135293769679955520828228626382087117558957,
  13079780810569711070225226309257995395212853728824861185481839845351398952039782355310292373446096229627554068017823577268187787720484470473018506877406048297645263470670010997036172240465576048215528131953838420003504638283539123681212910493,
  13271812241663603411775113197352302810033563697147980714259784488635766721124507178380136409243354676865360538215545866327173330363733830337279347127334616279572790301816922687548492384569993889226957089268932314098710317978165596388946584361,
  13319965034941815837487450152993240413254462880400028434011382278476240189692385976857580263189125817631730322912410874882665522492142447547706280986768400334351721102676503291138340487655271194120671382737561116331129886971878434564808021508,
  13332012303198460883547328388408806626794719593502752326875497384818462528701148493442643911640403693639155429690333741579758718358499316548486665550972073281252260229159917722320199285963204257715731949072660314017832378088867453606193541261,
  13335024687313001528141492294723196643978462599023942024676928854820004347778374464826474298476181163810715980541790185531307166282090993188228507848427380267357293793348145171713034205636540543132122780938065294360057903491276331766053465754]
def Encloses : ℤ → ℤ → List ℤ → Bool
  | _, _, [] => true
  | lo, d, x :: l => 0 ≤ x && x * x ≤ (2 * unit + lo) * unit && (2 * unit + lo + d) * unit ≤ (x + d + 1) * (x + d + 1) && Encloses x (d + 1) l
theorem unit_pos : (0 : ℝ) < unit := by unfold unit; positivity
theorem encloses : ∀ (l : List ℤ) (lo d : ℤ) (n : ℕ), 0 ≤ d → Encloses lo d l → lo ≤ unit * sqrtTwoAddSeries 0 n →
    unit * sqrtTwoAddSeries 0 n ≤ lo + d → (l.getLastD lo : ℝ) ≤ unit * sqrtTwoAddSeries 0 (n + l.length) ∧
      unit * sqrtTwoAddSeries 0 (n + l.length) ≤ l.getLastD lo + (d + l.length : ℤ)
  | [], _, _, _, _, _, a, b => ⟨a, by simpa using b⟩
  | x :: l, lo, d, n, hd, h, a, b => by
    simp only [Encloses, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    have u := unit_pos
    have s0 := sqrtTwoAddSeries_zero_nonneg n
    have e : (unit * sqrtTwoAddSeries 0 (n + 1)) ^ 2 = (2 * unit + unit * sqrtTwoAddSeries 0 n) * unit := by
      rw [sqrtTwoAddSeries, mul_pow, sq_sqrt (by linarith)]; ring
    have p := mul_nonneg u.le (sqrtTwoAddSeries_zero_nonneg (n + 1))
    have h0' : (0 : ℝ) ≤ x := by exact_mod_cast h0
    have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
    have h1' : (x : ℝ) * x ≤ (2 * unit + lo) * unit := by exact_mod_cast h1
    have h2' : (2 * unit + lo + d : ℝ) * unit ≤ (x + d + 1) * (x + d + 1) := by exact_mod_cast h2
    have := encloses l x (d + 1) (n + 1) (by omega) h3 (by
        have : (x : ℝ) ^ 2 ≤ (unit * sqrtTwoAddSeries 0 (n + 1)) ^ 2 := by rw [e]; nlinarith [mul_le_mul_of_nonneg_right a u.le]
        exact (abs_le_of_sq_le_sq' this p).2)
      (by
        have : (unit * sqrtTwoAddSeries 0 (n + 1)) ^ 2 ≤ ((x : ℝ) + d + 1) ^ 2 := by rw [e]; nlinarith [mul_le_mul_of_nonneg_right b u.le]
        have := abs_le_of_sq_le_sq' this (by linarith); push_cast; linarith [this.2])
    rw [List.getLastD_cons, List.length_cons, show n + (l.length + 1) = n + 1 + l.length by omega]
    exact ⟨this.1, this.2.trans_eq (by push_cast; ring)⟩
def low : ℤ := roots.getLastD 0
theorem twice : (low : ℝ) ≤ unit * (2 * cos (π / 256)) ∧ unit * (2 * cos (π / 256)) ≤ (low + 7 : ℤ) := by
  have := encloses roots 0 0 0 le_rfl (by decide +kernel) (by simp) (by simp)
  have c := cos_pi_over_two_pow 7
  rw [show (2 : ℝ) ^ (7 + 1) = 256 by norm_num] at c
  rw [c, mul_div_cancel₀ _ two_ne_zero]
  exact ⟨this.1, this.2.trans_eq (by rw [show roots.length = 7 from rfl, low]; push_cast; ring)⟩

/-- An interval at the scale, and the next one of the recurrence. -/
def Holds (a : ℤ × ℤ) (e : ℕ) : Prop := (a.1 : ℝ) ≤ unit * cos (π * e / 256) ∧ unit * cos (π * e / 256) ≤ a.2
def next (a b : ℤ × ℤ) : ℤ × ℤ :=
  (min (low * b.1) ((low + 7) * b.1) / unit - a.2, max (low * b.2) ((low + 7) * b.2) / unit + 1 - a.1)
theorem holds_next {a b : ℤ × ℤ} {e : ℕ} (ha : Holds a e) (hb : Holds b (e + 1)) : Holds (next a b) (e + 2) := by
  have u := unit_pos
  have l0 : (0 : ℝ) ≤ low := by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ low)
  have r : cos (π * (e + 2 : ℕ) / 256) = 2 * cos (π / 256) * cos (π * (e + 1 : ℕ) / 256) - cos (π * e / 256) := by
    have a := cos_add (π * (e + 1 : ℕ) / 256) (π / 256)
    have b := cos_sub (π * (e + 1 : ℕ) / 256) (π / 256)
    rw [show π * (e + 1 : ℕ) / 256 + π / 256 = π * (e + 2 : ℕ) / 256 by push_cast; ring] at a
    rw [show π * (e + 1 : ℕ) / 256 - π / 256 = π * e / 256 by push_cast; ring] at b
    linarith
  obtain ⟨c1, c2⟩ := twice
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  unfold Holds
  rw [r]
  generalize 2 * cos (π / 256) = c at *
  generalize cos (π * (e + 1 : ℕ) / 256) = y at *
  generalize cos (π * e / 256) = x at *
  have c0 : 0 ≤ unit * c := l0.trans c1
  have ui : (0 : ℤ) < unit := by exact_mod_cast u
  have lo : ((min (low * b.1) ((low + 7) * b.1) : ℤ) : ℝ) ≤ unit * c * (unit * y) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b1 c0)
    push_cast at c2 ⊢
    rcases le_total 0 (b.1 : ℝ) with s | s
    exacts [(min_le_left _ _).trans (mul_le_mul_of_nonneg_right c1 s), (min_le_right _ _).trans (mul_le_mul_of_nonpos_right c2 s)]
  have hi : unit * c * (unit * y) ≤ ((max (low * b.2) ((low + 7) * b.2) : ℤ) : ℝ) := by
    refine (mul_le_mul_of_nonneg_left b2 c0).trans ?_
    push_cast at c2 ⊢
    rcases le_total 0 (b.2 : ℝ) with s | s
    exacts [(mul_le_mul_of_nonneg_right c2 s).trans (le_max_right _ _), (mul_le_mul_of_nonpos_right c1 s).trans (le_max_left _ _)]
  simp only [next]
  generalize unit = U at *
  generalize min (low * b.1) ((low + 7) * b.1) = m at *
  generalize max (low * b.2) ((low + 7) * b.2) = M at *
  have d1 : ((m / U : ℤ) : ℝ) * U ≤ m := by exact_mod_cast Int.ediv_mul_le m ui.ne'
  have d2 : (M : ℝ) ≤ ((M / U : ℤ) + 1) * U := by exact_mod_cast (Int.lt_ediv_add_one_mul_self M ui).le
  have e1 : ((m / U : ℤ) : ℝ) ≤ U * (c * y) := le_of_mul_le_mul_right (by nlinarith) u
  have e2 : U * (c * y) ≤ ((M / U : ℤ) : ℝ) + 1 := le_of_mul_le_mul_right (by nlinarith) u
  rw [Int.cast_sub, Int.cast_sub, Int.cast_add, Int.cast_one]
  constructor <;> linarith [mul_sub (U : ℝ) (c * y) x]
/-- Each value of the list is the rounding of 2^14 times every number in its interval. -/
def Rounds : ℤ × ℤ → ℤ × ℤ → List ℤ → Bool
  | _, _, [] => true
  | a, b, t :: l => (2 * t - 1) * unit ≤ 2 ^ 15 * a.1 && 2 ^ 15 * a.2 < (2 * t + 1) * unit && Rounds b (next a b) l
theorem rounds : ∀ (l : List ℤ) (a b : ℤ × ℤ) (e : ℕ), Holds a e → Holds b (e + 1) → Rounds a b l → ∀ i (h : i < l.length), cs (e + i) = l[i]
  | t :: l, a, b, e, ha, hb, h, i, hi => by
    simp only [Rounds, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | succ i => exact (congrArg cs (by omega)).trans (rounds l _ _ (e + 1) hb (holds_next ha hb) h.2 i (by simpa using hi))
    | zero =>
      have u := unit_pos
      have h1 : (2 * t - 1 : ℝ) * unit ≤ 2 ^ 15 * a.1 := by exact_mod_cast h.1.1
      have h2 : (2 ^ 15 * a.2 : ℝ) < (2 * t + 1) * unit := by exact_mod_cast h.1.2
      obtain ⟨a1, a2⟩ := ha
      show round (2 ^ 14 * cos (π * e / 256)) = t
      rw [round_eq, Int.floor_eq_iff]
      constructor
      · exact le_of_mul_le_mul_right (by nlinarith) u
      · exact lt_of_mul_lt_mul_right (by nlinarith) u.le
theorem cs_tab (e : ℕ) : cs e = tab e := by
  have p : cs e = cs (e % 512) := by
    unfold cs
    rw [show π * e / 256 = π * (e % 512 : ℕ) / 256 + (e / 512 : ℕ) * (2 * π) by
      conv_lhs => rw [← Nat.mod_add_div e 512]
      push_cast; ring, cos_add_nat_mul_two_pi]
  have l : (narrow.COSINES.val.map (·.val)).length = 512 := by simp
  have b := twice
  have := rounds (narrow.COSINES.val.map (·.val)) (unit, unit) (low / 2, (low + 7) / 2 + 1) 0 (by simp [Holds])
    (by
      have d1 : ((low / 2 : ℤ) : ℝ) * 2 ≤ low := by exact_mod_cast Int.ediv_mul_le low two_ne_zero
      have d2 : ((low + 7 : ℤ) : ℝ) ≤ (((low + 7) / 2 : ℤ) + 1) * 2 := by exact_mod_cast (Int.lt_ediv_add_one_mul_self (low + 7) two_pos).le
      simp only [Holds, zero_add, Nat.cast_one, mul_one, Int.cast_add (R := ℝ) _ 1, Int.cast_one]
      constructor <;> linarith [b.1, b.2])
    (by unfold narrow.COSINES; decide +kernel) (e % 512) (l.symm ▸ Nat.mod_lt e (by decide))
  rw [p, ← Nat.zero_add (e % 512), this, List.getElem_map, tab, getElem!_pos]
theorem tab_facts : ∀ a < 512, |tab a| ≤ 2 ^ 14 ∧ tab (512 - a) = tab a ∧ tab (a + 256) = -tab a := by
  unfold tab narrow.COSINES; decide +kernel
theorem tab_le (a : ℕ) : |tab a| ≤ 2 ^ 14 := by
  have := (tab_facts (a % 512) (Nat.mod_lt _ (by decide))).1; rwa [tab, Nat.mod_mod] at this
theorem tab_congr {a b : ℕ} (h : a % 512 = b % 512) : tab a = tab b := by rw [tab, h, tab]
theorem tab_even {a b : ℕ} (h : (a + b) % 512 = 0) : tab a = tab b :=
  (tab_congr (by omega)).trans ((tab_facts (b % 512) (Nat.mod_lt _ (by decide))).2.1.trans (tab_congr (Nat.mod_mod _ _)))
theorem tab_odd {a b : ℕ} (h : (a + b) % 512 = 256) : tab a = -tab b := by
  rw [tab_even (b := b % 512 + 256) (by omega), (tab_facts (b % 512) (Nat.mod_lt _ (by decide))).2.2, tab_congr (Nat.mod_mod b 512)]
theorem tab_zero {a : ℕ} (h : a % 256 = 128) : tab a = 0 := by have := tab_odd (a := a) (b := a) (by omega); omega
end Rime.Mldsa87.StampedTie.Narrow
