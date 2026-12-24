import NistP.Protocol.Vartime
import NistP.Models.Common.Chars
import NistP.Models.Common.Frame
import NistP.Formulas.OverRep
import NistP.Formulas.Shipped.LadderDouble4m4s
import NistP.Formulas.Shipped.LadderDoubleLast3m3s
import NistP.Formulas.Shipped.LadderAdd10m3s
import NistP.Formulas.Shipped.OddMultiples31Over
import NistP.Formulas.Shipped.Odd31FrameOver

/-!
# Sums of public multiples on field elements

The model of the routine that runs a list of steps: tables of odd multiples of one or two points on one frame, constant
tables brought to that frame, and Horner's rule without tests for exceptional cases. The plain design
(`coreSum`) and the signed design (`coreSumSigned`) differ in the program that makes a table and in the place where signs
are set; the signed design also moves the frame into `Z` for a constant entry, which gives the same values. The method bounds
positions and the number of steps; the model does not, and describes the method for lists within those bounds.
-/
namespace NistP.Models.Vartime
open NistP.Formulas NistP.Vartime

variable {C : Curve}

/-- A pair `(x, 2 y)` over `l` times its scale. -/
def rescale (l : C.F) (q : C.F × C.F) : C.F × C.F := (q.1 * l ^ 2, q.2 * l ^ 3)

/-- Entry `i` of `[x₁, u₁, x₃, u₃, .., x₃₁, u₃₁, F]`. -/
def entryOf (T : List C.F) (i : ℕ) : C.F × C.F := (T.getD (2 * i) 0, T.getD (2 * i + 1) 0)

/-- A program `make x y E` for tables: from `P = (x / E^2, y / E^3)` it makes the odd multiples up to `31 P` over
`E` times its last result. -/
def MakesTables (make : C.F → C.F → C.F → List C.F) : Prop :=
  ∀ (P : C.Point) (x y E : C.F), Rep.jac P x y E → ∀ i : ℕ, i < 16 →
    Rep.jacN ((2 * (i : ℤ) + 1) • P) (entryOf (make x y E) i).1 (entryOf (make x y E) i).2
      (E * (make x y E).getD 32 0)

/-- The program of the plain design. -/
def makePortable (half x y E : C.F) : List C.F := odd_multiples_31_over.prog.eval [x, 2 * y, E, half]

/-- The program of the signed design, for P-384. -/
def makeSteps (x y E : C.F) : List C.F := odd_31_frame_over.prog.eval [x, y, E ^ 4]

private theorem of_list {P : C.Point} {x1 u1 x3 u3 x5 u5 x7 u7 x9 u9 x11 u11 x13 u13 x15 u15 x17 u17 x19 u19 x21 u21 x23 u23 x25 u25 x27 u27 x29 u29 x31 u31 F f : C.F}
    (h : Rep.jacN (P) x1 u1 f ∧
      Rep.jacN ((3 : ℤ) • P) x3 u3 f ∧
      Rep.jacN ((5 : ℤ) • P) x5 u5 f ∧
      Rep.jacN ((7 : ℤ) • P) x7 u7 f ∧
      Rep.jacN ((9 : ℤ) • P) x9 u9 f ∧
      Rep.jacN ((11 : ℤ) • P) x11 u11 f ∧
      Rep.jacN ((13 : ℤ) • P) x13 u13 f ∧
      Rep.jacN ((15 : ℤ) • P) x15 u15 f ∧
      Rep.jacN ((17 : ℤ) • P) x17 u17 f ∧
      Rep.jacN ((19 : ℤ) • P) x19 u19 f ∧
      Rep.jacN ((21 : ℤ) • P) x21 u21 f ∧
      Rep.jacN ((23 : ℤ) • P) x23 u23 f ∧
      Rep.jacN ((25 : ℤ) • P) x25 u25 f ∧
      Rep.jacN ((27 : ℤ) • P) x27 u27 f ∧
      Rep.jacN ((29 : ℤ) • P) x29 u29 f ∧
      Rep.jacN ((31 : ℤ) • P) x31 u31 f)
    (i : ℕ) (hi : i < 16) :
    Rep.jacN ((2 * (i : ℤ) + 1) • P) (entryOf [x1, u1, x3, u3, x5, u5, x7, u7, x9, u9, x11, u11, x13, u13, x15, u15, x17, u17, x19, u19, x21, u21, x23, u23, x25, u25, x27, u27, x29, u29, x31, u31, F] i).1
      (entryOf [x1, u1, x3, u3, x5, u5, x7, u7, x9, u9, x11, u11, x13, u13, x15, u15, x17, u17, x19, u19, x21, u21, x23, u23, x25, u25, x27, u27, x29, u29, x31, u31, F] i).2 f := by
  obtain ⟨h1, h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23, h25, h27, h29, h31⟩ := h
  interval_cases i
  · simpa [entryOf] using h1
  all_goals assumption

theorem makePortable_ok {half : C.F} (hh : 2 * half = 1) : MakesTables (makePortable half) := by
  intro P x y E hP
  obtain ⟨x1, u1, x3, u3, x5, u5, x7, u7, x9, u9, x11, u11, x13, u13, x15, u15, x17, u17, x19, u19, x21, u21, x23, u23, x25, u25, x27, u27, x29, u29, x31, u31, F, e⟩ := odd_multiples_31_over.shape x (2 * y) E half
  have nz := fun m h0 h => C.small_smul_ne hP.over.1.ne_zero (m := m) h0 h
  rw [makePortable, e]
  exact of_list (odd_multiples_31_over.correct C.two_ne' C.three_ne' hh (hP.over.1.jacN hP.over.2) e
    (nz 24 (by norm_num) (by norm_num)) (nz 5 (by norm_num) (by norm_num)) (nz 7 (by norm_num) (by norm_num)) (nz 9 (by norm_num) (by norm_num)) (nz 11 (by norm_num) (by norm_num)) (nz 13 (by norm_num) (by norm_num)) (nz 15 (by norm_num) (by norm_num)) (nz 17 (by norm_num) (by norm_num)) (nz 19 (by norm_num) (by norm_num)) (nz 21 (by norm_num) (by norm_num)) (nz 23 (by norm_num) (by norm_num)) (nz 25 (by norm_num) (by norm_num)) (nz 27 (by norm_num) (by norm_num)) (nz 29 (by norm_num) (by norm_num)) (nz 31 (by norm_num) (by norm_num)))

theorem makeSteps_ok : MakesTables (C := C) makeSteps := by
  intro P x y E hP
  obtain ⟨x1, u1, x3, u3, x5, u5, x7, u7, x9, u9, x11, u11, x13, u13, x15, u15, x17, u17, x19, u19, x21, u21, x23, u23, x25, u25, x27, u27, x29, u29, x31, u31, F, e⟩ := odd_31_frame_over.shape x y (E ^ 4)
  have nz := fun m h0 h => C.small_smul_ne hP.over.1.ne_zero (m := m) h0 h
  rw [makeSteps, e]
  exact of_list (odd_31_frame_over.correct C.two_ne' C.three_ne' hP rfl e
    (nz 24 (by norm_num) (by norm_num)) (nz 5 (by norm_num) (by norm_num)) (nz 7 (by norm_num) (by norm_num)) (nz 9 (by norm_num) (by norm_num)) (nz 11 (by norm_num) (by norm_num)) (nz 13 (by norm_num) (by norm_num)) (nz 15 (by norm_num) (by norm_num)) (nz 17 (by norm_num) (by norm_num)) (nz 19 (by norm_num) (by norm_num)) (nz 21 (by norm_num) (by norm_num)) (nz 23 (by norm_num) (by norm_num)) (nz 25 (by norm_num) (by norm_num)) (nz 27 (by norm_num) (by norm_num)) (nz 29 (by norm_num) (by norm_num)) (nz 31 (by norm_num) (by norm_num)))

section Model
variable (make : C.F → C.F → C.F → List C.F) (two : Bool) (p₀ p₁ : C.F × C.F) (g h : ℕ → C.F × C.F)

def first : List C.F := make p₀.1 p₀.2 1

/-- The second point is moved to the scale of the first table. -/
def second : List C.F :=
  let f := (first make p₀).getD 32 0
  make (p₁.1 * f ^ 2) (p₁.2 * f ^ 3) f

/-- The common scale. -/
def frame : C.F :=
  if two then (first make p₀).getD 32 0 * (second make p₀ p₁).getD 32 0 else (first make p₀).getD 32 0

/-- Entry `i` of table `t` at the common scale; `g` and `h` are the constant tables of pairs `(x, 2 y)`. -/
def entry : (t i : ℕ) → C.F × C.F
  | 0, i =>
    if two then rescale ((second make p₀ p₁).getD 32 0) (entryOf (first make p₀) i) else entryOf (first make p₀) i
  | 1, i => entryOf (second make p₀ p₁) i
  | 2, i => rescale (frame make two p₀ p₁) (g i)
  | _, i => rescale (frame make two p₀ p₁) (h i)

/-- The operand of a step. -/
def operand (s : PosStep) : C.F × C.F :=
  let q := entry make two p₀ p₁ g h s.table s.index
  (q.1, if s.neg then -q.2 else q.2)

/-- The state `(X, N, Z, L)`, and whether it holds minus the sum. -/
abbrev State (F : Type) := (F × F × F × F) × Bool

def doublings (d : ℕ) (s : State C.F) : State C.F := (tanDbls d s.1, s.2 ^^ d % 2 == 1)

/-- For `i = m - 1` down to `0`: double `gap i` times, add operand `i`. -/
def loop (gap : ℕ → ℕ) (q : ℕ → C.F × C.F) : (m : ℕ) → State C.F → State C.F
  | 0, s => s
  | i + 1, s =>
    let t := doublings (gap i) s
    loop gap q i (tanAdd t.1 (if t.2 then ((q i).1, -(q i).2) else q i), !t.2)

/-- The last state; the first operand is negated if `b` is set. -/
def lastState (b : Bool) (steps : List PosStep) : State C.F :=
  let f := frame make two p₀ p₁
  let q := fun i => operand make two p₀ p₁ g h (steps.getD i default)
  let q₀ := q (steps.length - 1)
  doublings (steps.getD 0 default).pos (loop (stepGap steps) q (steps.length - 1)
    ((q₀.1, if b then -q₀.2 else q₀.2, 1, 3 * (q₀.1 - f ^ 2) * (q₀.1 + f ^ 2)), b))

/-- The sum of the steps, Jacobian; `Z = 0` if inconclusive. The sign is set right at the end. -/
def coreSum (steps : List PosStep) : C.F × C.F × C.F :=
  if steps = [] then (0, 0, 0) else
  let r := lastState make two p₀ p₁ g h false steps
  (r.1.1, if r.2 then -(r.1.2.1 / 2) else r.1.2.1 / 2, r.1.2.2.1 * frame make two p₀ p₁)

/-- Whether the number of doublings and additions is odd. -/
def oddCount (steps : List PosStep) : Bool :=
  ((steps.getD (steps.length - 1) default).pos + (steps.length - 1)) % 2 == 1

/-- The same with the signs chosen beforehand, so that the last state holds the sum itself. -/
def coreSumSigned (steps : List PosStep) : C.F × C.F × C.F :=
  if steps = [] then (0, 0, 0) else
  let r := lastState make two p₀ p₁ g h (oddCount steps) steps
  (r.1.1, r.1.2.1 / 2, r.1.2.2.1 * frame make two p₀ p₁)

end Model

private theorem rescale_jacN {P : C.Point} {q : C.F × C.F} {f l : C.F} (h : Rep.jacN P q.1 q.2 f) (hl : l ≠ 0) :
    Rep.jacN P (rescale l q).1 (rescale l q).2 (f * l) :=
  (h.over.1.lift l rfl rfl rfl).jacN (mul_ne_zero h.over.2 hl)

variable {make : C.F → C.F → C.F → List C.F} {two : Bool} {p₀ p₁ : C.F × C.F} {g h : ℕ → C.F × C.F}
  {P₀ P₁ : C.Point} {w ng nh : ℕ}

/-- The constant tables hold the odd multiples of `G` and of `2 ^ w G`. -/
structure Constants (w ng nh : ℕ) (g h : ℕ → C.F × C.F) : Prop where
  g : ∀ i < ng, Rep.affN ((2 * (i : ℤ) + 1) • C.G) (g i).1 (g i).2
  h : ∀ i < nh, Rep.affN ((2 * (i : ℤ) + 1) • (2 : ℤ) ^ w • C.G) (h i).1 (h i).2

theorem entry_ok (hm : MakesTables make) (h₀ : IsAff P₀ p₀.1 p₀.2) (h₁ : two → IsAff P₁ p₁.1 p₁.2)
    (hc : Constants w ng nh g h) {t i : ℕ} (hi : i < [16, if two then 16 else 0, ng, nh].getD t 0) :
    Rep.jacN ((2 * (i : ℤ) + 1) • tables w P₀ P₁ t) (entry make two p₀ p₁ g h t i).1
      (entry make two p₀ p₁ g h t i).2 (frame make two p₀ p₁) := by
  have a := hm P₀ p₀.1 p₀.2 1 ⟨_, _, h₀, one_ne_zero, by ring, by ring⟩
  simp only [one_mul] at a
  have fa : (first make p₀).getD 32 0 ≠ 0 := (a 0 (by omega)).over.2
  have b := fun ht => hm P₁ _ _ _ ⟨_, _, h₁ ht, fa, rfl, rfl⟩
  have hf : frame make two p₀ p₁ ≠ 0 := by
    unfold frame; split
    · exact (b ‹_› 0 (by omega)).over.2
    · exact fa
  match t, hi with
  | 0, hi =>
    cases two
    · exact a i hi
    · exact rescale_jacN (a i hi) (right_ne_zero_of_mul (b rfl 0 (by omega)).over.2)
  | 1, hi =>
    cases two
    · simp at hi
    · exact b rfl i hi
  | 2, hi => have := rescale_jacN ((hc.g i hi).over.jacN one_ne_zero) hf; rwa [one_mul] at this
  | 3, hi => have := rescale_jacN ((hc.h i hi).over.jacN one_ne_zero) hf; rwa [one_mul] at this
  | _ + 4, hi => simp at hi

private theorem loop_eq {a b : C.F} {gap : ℕ → ℕ} {q : ℕ → C.F × C.F} (m : ℕ) (s : State C.F) :
    loop gap q m s = (tangentOps a b C.two_ne_zero_F).runDown gap q m s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => rw [loop, ih]; rfl

private theorem lastState_spec (hm : MakesTables make) (h₀ : IsAff P₀ p₀.1 p₀.2) (h₁ : two → IsAff P₁ p₁.1 p₁.2)
    (hc : Constants w ng nh g h) {steps : List PosStep} {ks : List ℤ}
    (hs : checkSteps [16, if two then 16 else 0, ng, nh] ks steps) (hne : steps ≠ []) (b : Bool) :
    let r := lastState make two p₀ p₁ g h b steps
    SumResult w P₀ P₁ steps r.1.1 (if r.2 then -(r.1.2.1 / 2) else r.1.2.1 / 2)
      (r.1.2.2.1 * frame make two p₀ p₁) := by
  intro r hZ
  have hf := right_ne_zero_of_mul hZ
  have hz := left_ne_zero_of_mul hZ
  have h2 := C.two_ne_zero_F
  have hl := List.length_pos_iff.2 hne
  have key : ∀ i < steps.length, IsAff (frameHom hf ((steps.getD i default).operand (tables w P₀ P₁)))
      (operand make two p₀ p₁ g h (steps.getD i default)).1
      ((operand make two p₀ p₁ g h (steps.getD i default)).2 / 2) := fun i hi => by
    have hmem : steps.getD i default ∈ steps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    obtain ⟨x, y, a, ex, ey⟩ := affN_frameHom (entry_ok hm h₀ h₁ hc
      ((runSteps_of_check hs hne (tables w P₀ P₁)).1 _ hmem).2)
    generalize steps.getD i default = s at *
    rw [operand, PosStep.operand, PosStep.digit, ex, ey]
    cases s.neg
    · rw [show (if false = true then -(2 * y) else 2 * y) / 2 = y by simp [h2]]
      exact_mod_cast a
    · rw [show (if true = true then -(2 * y) else 2 * y) / 2 = -y by simp [neg_div, h2], ite_eq_left rfl, neg_zsmul,
        map_neg]
      exact_mod_cast a.neg
  let o := tangentOps (-3 * frame make two p₀ p₁ ^ 4) ((C.b : C.F) * frame make two p₀ p₁ ^ 6) h2
  have er : r = o.dblsBit _ (o.runDown _ _ _ _) := congrArg (doublings _) (loop_eq _ _)
  rw [er] at hz
  have s₁ := (o.runDown_exact _ _ (fun i hi => key i (by omega)) fun e => hz (o.dbls_zero _ e)).2
    (frameHom hf ((steps.getD (steps.length - 1) default).operand (tables w P₀ P₁))) (by
      have a := key _ (Nat.sub_lt hl one_pos)
      cases b
      · exact ⟨_, _, a, by simp, by simp; field_simp, fun _ => by simp only; ring⟩
      · exact ⟨_, _, a.neg, by simp, by simp; field_simp, fun _ => by simp only; ring⟩)
  have s₂ := o.dbls_exact _ s₁ hz
  rw [TurnOps.signed_dbls] at s₂
  have hh : ∀ m A, hornerDown (stepGap steps)
      (fun i => frameHom hf ((steps.getD i default).operand (tables w P₀ P₁))) m (frameHom hf A) =
      frameHom hf (hornerDown (stepGap steps) (fun i => (steps.getD i default).operand (tables w P₀ P₁)) m A) := by
    intro m
    induction m with
    | zero => intro; rfl
    | succ m ih => intro A; rw [hornerDown, hornerDown, ← ih, map_add, map_zsmul]
  rw [hh, ← map_zsmul] at s₂
  change TanRel false (o.dblsBit _ _).1 (TurnOps.signed (o.dblsBit _ _).2 (frameHom hf (runSteps _ steps))) at s₂
  rw [← er] at s₂ hz
  obtain ⟨x, y, a, hX, hN, -⟩ := s₂
  have j : Rep.jac (runSteps (tables w P₀ P₁) steps) r.1.1 (if r.2 then -(r.1.2.1 / 2) else r.1.2.1 / 2)
      (r.1.2.2.1 * frame make two p₀ p₁) := by
    refine (jac_frameHom_iff hf).1 ?_
    generalize r.2 = t at *
    cases t
    · exact ⟨x, y, a, hz, hX, by rw [hN]; simp; field_simp⟩
    · exact ⟨x, -y, by simpa [TurnOps.signed] using a.neg, hz, hX, by rw [hN]; simp; field_simp⟩
  obtain ⟨x', y', a', -, eX, eY⟩ := j
  refine ⟨hne, ?_⟩
  rwa [eX, eY, mul_div_cancel_right₀ _ (pow_ne_zero 2 hZ), mul_div_cancel_right₀ _ (pow_ne_zero 3 hZ)]

/-- STATUS: Variable-time sums, for either curve and constant tables that are right: for a list of steps that passes
the check, the field-level model (tables made at the call, constant tables, Horner's rule without tests) gives `Z = 0`
or Jacobian coordinates of the sum. -/
theorem coreSum_correct (hm : MakesTables make) (h₀ : IsAff P₀ p₀.1 p₀.2) (h₁ : two → IsAff P₁ p₁.1 p₁.2)
    (hc : Constants w ng nh g h) {steps : List PosStep} {ks : List ℤ}
    (hs : checkSteps [16, if two then 16 else 0, ng, nh] ks steps) :
    let r := coreSum make two p₀ p₁ g h steps
    SumResult w P₀ P₁ steps r.1 r.2.1 r.2.2 := by
  intro r
  by_cases hne : steps = []
  · exact fun hz => absurd (by simp only [r, coreSum, hne, ite_true]) hz
  · simpa only [r, coreSum, hne, ite_false] using lastState_spec hm h₀ h₁ hc hs hne false

private theorem rising_le : ∀ {l : List PosStep}, rising l → ∀ i, i + 1 < l.length →
    (l.getD i default).pos ≤ (l.getD (i + 1) default).pos
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: r, h, i, hi => by
    simp only [rising, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact rising_le h.2 i (by simpa using hi)

private theorem xor_odd (a b : ℕ) : ((a % 2 == 1) ^^ (b % 2 == 1)) = ((a + b) % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;>
    simp [Nat.add_mod, h, h']

private theorem loop_bit {l : List PosStep} (hr : rising l) {q : ℕ → C.F × C.F} (m : ℕ) (hm : m < l.length)
    (s : State C.F) (hs : s.2 = (((l.getD m default).pos + m) % 2 == 1)) :
    (loop (stepGap l) q m s).2 = ((l.getD 0 default).pos % 2 == 1) := by
  induction m generalizing s with
  | zero => exact hs
  | succ m ih =>
    refine ih (by omega) _ ?_
    have := rising_le hr m hm
    change (!(s.2 ^^ stepGap l m % 2 == 1)) = _
    rw [hs, xor_odd, stepGap, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
    omega

/-- STATUS: The same for the model whose operands are signed beforehand. -/
theorem coreSumSigned_correct (hm : MakesTables make) (h₀ : IsAff P₀ p₀.1 p₀.2) (h₁ : two → IsAff P₁ p₁.1 p₁.2)
    (hc : Constants w ng nh g h) {steps : List PosStep} {ks : List ℤ}
    (hs : checkSteps [16, if two then 16 else 0, ng, nh] ks steps) :
    let r := coreSumSigned make two p₀ p₁ g h steps
    SumResult w P₀ P₁ steps r.1 r.2.1 r.2.2 := by
  intro r
  by_cases hne : steps = []
  · exact fun hz => absurd (by simp only [r, coreSumSigned, hne, ite_true]) hz
  have hr : rising steps := by
    simp only [checkSteps, Bool.and_eq_true] at hs; exact hs.1.1.2
  have e : (lastState make two p₀ p₁ g h (oddCount steps) steps).2 = false := by
    change ((loop _ _ _ _).2 ^^ _) = false
    rw [loop_bit hr _ (Nat.sub_lt (List.length_pos_iff.2 hne) one_pos) _ rfl, Bool.xor_self]
  have := lastState_spec hm h₀ h₁ hc hs hne (oddCount steps)
  simp only [e, Bool.false_eq_true, ite_false] at this
  simpa only [r, coreSumSigned, hne, ite_false] using this

/-! ## The steps of the loop are the programs of the catalogue -/

theorem double_eq (X N Z L : C.F) : ladder_double_4m4s.prog.eval [X, N, Z, L] =
    let r := tanDbl true (X, N, Z, L); [r.1, r.2.1, r.2.2.1, r.2.2.2] := by
  obtain ⟨X', N', Z', L', e⟩ := ladder_double_4m4s.shape X N Z L
  rw [e]
  refine ladder_double_4m4s.lines e ?_
  intros; subst_vars
  simp only [tanDbl, ite_true, List.cons.injEq, and_true]
  repeat' constructor
  all_goals ring

theorem doubleLast_eq (X N Z L : C.F) : ladder_double_last_3m3s.prog.eval [X, N, Z, L] =
    let r := tanDbl false (X, N, Z, L); [r.1, r.2.1, r.2.2.1] := by
  obtain ⟨X', N', Z', e⟩ := ladder_double_last_3m3s.shape X N Z L
  rw [e]
  refine ladder_double_last_3m3s.lines e ?_
  intros; subst_vars
  simp only [tanDbl, List.cons.injEq, and_true]
  repeat' constructor
  all_goals ring

theorem add_eq (X N Z L x u : C.F) : ladder_add_10m3s.prog.eval [X, N, Z, x, u, 2⁻¹] =
    let r := tanAdd (X, N, Z, L) (x, u); [r.1, r.2.1, r.2.2.1, r.2.2.2] := by
  obtain ⟨X', N', Z', L', e⟩ := ladder_add_10m3s.shape X N Z x u 2⁻¹
  rw [e]
  refine ladder_add_10m3s.lines e ?_
  intros; subst_vars
  simp only [tanAdd, List.cons.injEq, and_true]
  repeat' constructor
  all_goals ring

end NistP.Models.Vartime
