import Quantum.Weak.Witness.Examples
/-! # A run on which the full test alone costs the root of the depth -/
noncomputable section
namespace Quantum.Weak.Witness
open Classical Common Matrix Reset Puncture Puncture.Witness
open Textbook (M)
open scoped ENNReal

/-- One slot whose input is a qubit. -/
abbrev qubit : Regs := { X := Fin 2, V := Unit, W := Unit, K := 1 }
def amps (a b : ℝ) (z : qubit.Basis) : ℂ := if z.1 0 = 0 then a else b
def turn (θ : ℝ) : Matrix qubit.Basis qubit.Basis ℂ := fun z z' =>
  if z.1 0 = z'.1 0 then (Real.cos θ : ℝ) else if z.1 0 = 0 then (-Real.sin θ : ℝ) else (Real.sin θ : ℝ)
def look (o : Fin 2) : Matrix qubit.Basis qubit.Basis ℂ := .diagonal fun z => if z.1 0 = o then 1 else 0
def query (x : Fin 2) : Prog (Fin 2) (fun _ => Unit) Unit := .ask x fun _ => .ret ()
/-- It turns the qubit by θ before each of n queries, and then measures it. -/
def turns (θ : ℝ) : ℕ → Tree qubit (Fin 2) (fun _ => Unit) (Fin 2)
  | 0 => .act 1 look .ret
  | n + 1 => .act 0 (fun _ => turn θ) fun _ => .layer {0} query (turns θ n)
def turner (θ : ℝ) (d : ℕ) : Attacker Unit (Fin 2) (fun _ => Unit) (Fin 2) := ⟨qubit, amps 1 0, fun _ => turns θ d⟩
/-- A game whose answers carry nothing. -/
def idle : Layer Unit (fun _ : Fin 2 => Unit) (Fin 2) Unit (fun _ : Empty => Unit) (Fin 2) :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), fun _ => (fun _ => ((), ())) <$> Common.sample (.pure ()),
    fun _ s => .ret ((), s), fun a _ => .ret a⟩
/-- The set holds the point 1. With no test the qubit ends at 1 with chance sin² (d θ). Full tests keep it at 0 and find
with chance 1 - cos^(2d) θ. At θ = 1/(8 d) the gap of roots is within 1/256 of sqrt (d F), the value of Last at y = 0. So
at each depth the factor sqrt d is needed for a bound by the full test alone. -/
def Turns : Prop := ∀ d : ℕ, let p θ w := event idle .closed () (turner θ d) (fun _ x => x = 1) none' w (· = 1)
  let F θ := found idle .closed () (turner θ d) (fun _ x => x = 1) none' 0
  (∀ θ, Fits idle .closed (turner θ d) (fun _ => true) (fun _ => true) (fun _ => true) 0 d d 0 ∧
    p θ 1 = Real.sin (d * θ) ^ 2 ∧ p θ 0 = 0 ∧ F θ = 1 - Real.cos θ ^ (2 * d)) ∧
  (0 < d → 255 / 256 * (√d * √(F (1 / (8 * d)))) ≤ √(p (1 / (8 * d)) 1) - √(p (1 / (8 * d)) 0))

def pt (x : Fin 2) : qubit.Basis := (fun _ => x, fun _ => (), ())
theorem pt_eq (z : qubit.Basis) : pt (z.1 0) = z :=
  Prod.ext (funext fun i => congrArg z.1 (Subsingleton.elim 0 i)) (Subsingleton.elim _ _)
theorem sum_qubit {β : Type} [AddCommMonoid β] (F : qubit.Basis → β) : ∑ z, F z = F (pt 0) + F (pt 1) := by
  rw [← Fin.sum_univ_two fun x => F (pt x)]
  exact Fintype.sum_equiv ⟨fun z : qubit.Basis => z.1 (0 : Fin 1), pt, pt_eq, fun _ => rfl⟩ _ _ fun z => congrArg F (pt_eq z).symm
theorem two (x : Fin 2) : x = 0 ∨ x = 1 := by omega
theorem mass_amps (a b : ℝ) : mass (amps a b) = a ^ 2 + b ^ 2 := by simp [mass, sum_qubit, amps, pt]
theorem turn_amps (θ a b : ℝ) : turn θ *ᵥ amps a b = amps (Real.cos θ * a - Real.sin θ * b) (Real.sin θ * a + Real.cos θ * b) := by
  funext z; rcases two (z.1 0) with h | h <;> simp [mulVec, dotProduct, sum_qubit, turn, amps, pt, h, sub_eq_add_neg]
theorem turn_keeps (θ : ℝ) : (turn θ)ᴴ * turn θ = 1 := by
  have e : (Complex.cos θ) ^ 2 + (Complex.sin θ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  have c : (starRingEnd ℂ) (Complex.cos θ) = Complex.cos θ := by rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have s : (starRingEnd ℂ) (Complex.sin θ) = Complex.sin θ := by rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  ext z z'
  have same : z = z' ↔ z.1 0 = z'.1 0 :=
    ⟨fun h => h ▸ rfl, fun h => by rw [← pt_eq z, h, pt_eq]⟩
  rcases two (z.1 0) with h | h <;> rcases two (z'.1 0) with h' | h' <;>
    simp [mul_apply, sum_qubit, turn, pt, one_apply, same, h, h', c, s] <;> first | linear_combination e | ring
theorem look_keeps : ∑ o, (look o)ᴴ * look o = 1 := by
  rw [Fin.sum_univ_two]; simp only [look, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_add, ← diagonal_one]
  exact congrArg _ (funext fun z => by rcases two (z.1 0) with h | h <;> simp [h])
theorem look_amps (a b : ℝ) : look 0 *ᵥ amps a b = amps a 0 ∧ look 1 *ᵥ amps a b = amps 0 b := by
  constructor <;> funext z <;> rcases two (z.1 0) with h | h <;> simp [look, mulVec_diagonal, amps, h]
theorem meets_one (z : qubit.Basis) : Meets (S := qubit) (· = 1) {0} query z ↔ z.1 0 = 1 :=
  ⟨fun ⟨v, _, x, k, e, hx⟩ => by cases e; rw [Subsingleton.elim 0 v]; exact hx, fun h => ⟨0, by simp, _, _, rfl, h⟩⟩
theorem caps_turns (θ : ℝ) (n : ℕ) : (turns θ n).Caps (fun _ => true) (Law.Plain (fun _ => true) · 1) n n 0 := by
  induction n with
  | zero => exact ⟨by convert look_keeps, fun _ => trivial⟩
  | succ n ih => exact ⟨by rw [Fin.sum_univ_one]; convert turn_keeps θ, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, by simp, by simp, by simpa using ih⟩⟩
variable {ε : Type} (E : (y : Empty ⊕ idle.Z) → ε → PMF (Two (fun _ : Empty => Unit) idle.V y × ε))
  (val : ε → Prog (Empty ⊕ idle.Z) (Two (fun _ : Empty => Unit) idle.V) qubit.V → qubit.V)
theorem step {w : ℝ} (hw : w ^ 2 ≤ 1) (θ n φ) (a b : ℝ) (e) :
    fm E val (weak idle.host idle.last (fun _ x => x = 1) none' w (turns θ (n + 1)) ()) φ (amps a b) e =
      fm E val (weak idle.host idle.last (fun _ x => x = 1) none' w (turns θ n) ()) φ
        (amps (Real.cos θ * a - Real.sin θ * b) (w * (Real.sin θ * a + Real.cos θ * b))) e +
      φ (.found true) * (.ofReal (1 - w ^ 2) * .ofReal ((Real.sin θ * a + Real.cos θ * b) ^ 2)) := by
  change ∑ _o : Fin 1, fm E val (weak idle.host idle.last (fun _ x => x = 1) none' w (.layer {0} query (turns θ n)) ()) φ
    (turn θ *ᵥ amps a b) e = _
  rw [Fin.sum_univ_one, turn_amps]
  refine (fm_weak_layer E val idle.host idle.last hw _ none' {0} query (turns θ n) () φ _ e).trans ?_
  generalize Real.cos θ * a - Real.sin θ * b = a'
  generalize Real.sin θ * a + Real.cos θ * b = b'
  have c : cut (Meets (S := qubit) (· = 1) {0} query) (amps a' b') = amps 0 b' := funext fun z => by
    unfold cut; split_ifs with m
    · simp [amps, (meets_one z).1 m]
    · simp [amps, (two (z.1 0)).resolve_right fun h => m ((meets_one z).2 h)]
  have s (v) : shift {0} v (scale w (Meets (S := qubit) (· = 1) {0} query) (amps a' b')) = amps a' (w * b') := funext fun z => by
    unfold shift scale; split_ifs with m
    · simp [amps, show z.1 0 = 1 from (meets_one _).1 m]
    · simp [amps, (two (z.1 0)).resolve_right fun h => m ((meets_one _).2 h)]
  rw [c, s, M, mass_amps]; simp
theorem last_step (w θ φ) (a b : ℝ) (e) :
    fm E val (weak idle.host idle.last (fun _ x => x = 1) none' w (turns θ 0) ()) φ (amps a b) e =
      φ (.done 0) * .ofReal (a ^ 2) + φ (.done 1) * .ofReal (b ^ 2) := by
  change ∑ o : Fin 2, φ (.done o) * M (look o *ᵥ amps a b) = _
  rw [Fin.sum_univ_two]
  simp [M, mass_amps, (look_amps a b).1, (look_amps a b).2]
abbrev ends : Verdict (Fin 2) → ℝ≥0∞ := Textbook.ind fun v => ∃ b, v = .done b ∧ b = 1
theorem free (θ t : ℝ) (n : ℕ) (e) : fm E val (weak idle.host idle.last (fun _ x => x = 1) none' 1 (turns θ n) ()) ends
    (amps (Real.cos t) (Real.sin t)) e = .ofReal (Real.sin (t + n * θ) ^ 2) := by
  induction n generalizing t with
  | zero => rw [last_step]; simp [Textbook.ind]
  | succ n ih =>
    rw [step E val (by norm_num), one_mul, ← Real.cos_add, ← Real.sin_add, ih]
    simp [Textbook.ind]; congr 3; ring
theorem held (θ a : ℝ) (n : ℕ) (e) :
    fm E val (weak idle.host idle.last (fun _ x => x = 1) none' 0 (turns θ n) ()) ends (amps a 0) e = 0 ∧
    fm E val (weak idle.host idle.last (fun _ x => x = 1) none' 0 (turns θ n) ()) (Textbook.ind (· = .found true)) (amps a 0) e =
      .ofReal (a ^ 2 * (1 - Real.cos θ ^ (2 * n))) := by
  induction n generalizing a with
  | zero => simp [last_step, Textbook.ind]
  | succ n ih =>
    have c : Real.cos θ ^ (2 * n) ≤ 1 := by rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) (Real.cos_sq_le_one θ)
    simp only [step E val (w := 0) (by norm_num), zero_mul, mul_zero, sub_zero, add_zero, ih]
    refine ⟨by simp [Textbook.ind], ?_⟩
    simp only [Textbook.ind, if_true, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, ENNReal.ofReal_one]
    rw [← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sub_nonneg.2 c)) (sq_nonneg _)]
    congr 1
    have := Real.sin_sq_add_cos_sq θ
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; linear_combination a ^ 2 * this
theorem turns_hold : Turns := by
  intro d p F
  have all (θ : ℝ) : Fits idle .closed (turner θ d) (fun _ => true) (fun _ => true) (fun _ => true) 0 d d 0 ∧
      p θ 1 = Real.sin (d * θ) ^ 2 ∧ p θ 0 = 0 ∧ F θ = 1 - Real.cos θ ^ (2 * d) := by
    have fit : Sits idle .closed (turner θ d) (fun _ => true) (fun _ => true) (fun _ => true) 0 d d 0 :=
      ⟨⟨(mass_amps 1 0).trans (by norm_num), fun _ => caps_turns θ d⟩, fun x s _ => ⟨.ret (), trivial, rfl⟩, fun x => x.elim⟩
    have c : Real.cos θ ^ (2 * d) ≤ 1 := by rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) (Real.cos_sq_le_one θ)
    refine ⟨fit.fits, ?_, ?_, ?_⟩
    · refine (tested_eq fit (.pure ()) (fun _ => ((), ())) rfl _ none' zero_le_one le_rfl _ (fun _ => .ofReal (Real.sin (d * θ) ^ 2))
        fun g _ e => ?_).trans (by rw [avg_const, ENNReal.toReal_ofReal (sq_nonneg _)])
      have := free (tab .closed g) (sure .closed g) θ 0 d e
      rwa [Real.cos_zero, Real.sin_zero, zero_add] at this
    · exact (tested_eq fit (.pure ()) (fun _ => ((), ())) rfl _ none' le_rfl zero_le_one _ (fun _ => 0)
        fun g _ e => (held _ _ θ 1 d e).1).trans (by rw [avg_const]; rfl)
    · exact (tested_eq fit (.pure ()) (fun _ => ((), ())) rfl _ none' le_rfl zero_le_one _ _
        fun g _ e => (held _ _ θ 1 d e).2).trans (by rw [avg_const, ENNReal.toReal_ofReal (by nlinarith)]; ring)
  refine ⟨all, fun hd => ?_⟩
  have d0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨-, h1, h0, hF⟩ := all (1 / (8 * d))
  set θ : ℝ := 1 / (8 * d)
  have e : d * θ = 1 / 8 := by simp only [θ]; field_simp
  have s := Real.sin_gt_sub_cube (x := 1 / 8) (by norm_num)
  have b : 1 - Real.cos θ ^ (2 * d) ≤ d * θ ^ 2 := by
    have := one_add_mul_le_pow (a := -Real.sin θ ^ 2) (by nlinarith [Real.sin_sq_le_one θ]) d
    rw [pow_mul, Real.cos_sq', sub_eq_add_neg 1 (Real.sin θ ^ 2)]
    nlinarith [Real.sin_sq_le_sq (x := θ)]
  have r : √d * √(F θ) ≤ 1 / 8 := by
    rw [← Real.sqrt_mul d0.le, hF]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  rw [h1, h0, e, Real.sqrt_sq (by linarith), Real.sqrt_zero]; linarith
end Quantum.Weak.Witness
