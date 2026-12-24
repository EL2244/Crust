import Isa.Kernel.Eval
import NistP.Kernel.Ours
import NistP.Cores.Key.Columns
import NistP.Formulas.Over
import NistP.Arith.NetSound
import NistP.Models.Common.Chars
/-!
# P-521, AArch64: what the three stages do to points, where the new scale is not zero
-/
namespace NistP.Cores.KeyP521A64
open NistP.Arith.Net

section
variable {F : Type*} [Field F] [DecidableEq F] {a b : F} (h2 : (2 : F) ≠ 0)
include h2

/-- A chord, written about the midpoint; it gives minus the sum. -/
theorem mid {P Q : Pt a b} {f X₁ N₁ X₂ N₂ f' X N : F} (h₁ : Over P f X₁ N₁) (h₂ : Over Q f X₂ N₂) (g t u : F) (hf' : f' ≠ 0)
    (hf : f' = f * t) (ht : t = (X₁ - X₂) * g) (hu : 2 * u = (N₁ - N₂) * g) (hX : X = u ^ 2 - t ^ 2 * (X₁ + X₂))
    (hN : 2 * N = 2 * u * (2 * X - t ^ 2 * (X₁ + X₂)) + t ^ 3 * (N₁ + N₂)) : Over (-(P + Q)) f' X N := by
  refine (Over.chord h2 h₁ h₂ g t (2 * u) hf' hf ht hu (X := X) (by rw [hX]; ring) rfl).1.neg.congr rfl rfl rfl ?_
  apply mul_left_cancel₀ h2
  linear_combination hN + t ^ 2 * (X₁ - X₂) * hu - t ^ 2 * (N₁ - N₂) * ht

omit h2 in
theorem aff {P : Pt a b} {x y : F} (h : IsAff P x y) : Over P 1 x (2 * y) := ⟨x, y, h, by ring, by ring⟩

/-- The chord that ends the sum. -/
theorem final {U V : Pt a b} {f XU NU XV NV X Y Z : F} (hU : Over U f XU NU) (hV : Over V f XV NV) (h : Z ≠ 0) (hZ : Z = f * (2 * (XU - XV)))
    (hX : X = (NU - NV) ^ 2 - 4 * (XU - XV) ^ 2 * (XU + XV))
    (hY : Y = (NU - NV) * (4 * (XU - XV) ^ 2 * XV - X) - 4 * (XU - XV) ^ 3 * NV) : Rep.jac (U + V) X Y Z := by
  obtain ⟨x, y, hp, hx, hy⟩ := (Over.chord h2 hV hU (-2) (2 * (XU - XV)) (2 * (NU - NV)) h hZ (by ring) (by ring)
    (X := X) (by rw [hX]; ring) rfl).1
  exact ⟨x, y, add_comm V U ▸ hp, h, hx, mul_left_cancel₀ h2 (by rw [hY]; linear_combination hy)⟩

omit h2 in
theorem apart {P Q : Pt a b} {f X₁ N₁ X₂ N₂ : F} (hf : f ≠ 0) (h₁ : Over P f X₁ N₁) (h₂ : Over Q f X₂ N₂) (h : P ≠ Q ∧ P ≠ -Q) : X₁ - X₂ ≠ 0 :=
  (Over.sub_ne_zero_iff hf h₁ h₂).2 ⟨sub_ne_zero.2 h.1, fun c => h.2 (add_eq_zero_iff_eq_neg.1 c)⟩

end

/-- `X t N F L0 L1`, the values of `s`, hold minus `S`, ready for a row with the x-coordinates `z`. -/
def State (S : P521.Point) (s z : Nat → P521.F) : Prop :=
  Over (-S) (s 3) (s 0) (s 2 + s 1) ∧ s 3 = (z 0 - z 1) * s 4 ∧ s 3 = (z 2 - z 3) * s 5

/-- Four points from place `o` on. -/
def Row (P : Nat → P521.Point) (a : List P521.F) (o : Nat) : Prop := ∀ i < 4, IsAff (P i) (a.getD (o + 2 * i) 0) (a.getD (o + 2 * i + 1) 0)

def First (a b : List P521.F) : Prop := b.getD 3 0 ≠ 0 → ∀ P, Row P a 0 →
  State (-(P 0 + P 1 + P 2 + P 3)) (b.getD · 0) fun i => a.getD (8 + i) 0

def Column (a b : List P521.F) : Prop := b.getD 3 0 ≠ 0 → a.getD 3 0 ≠ 0 ∧ ∀ S P, Row P a 6 → State S (a.getD · 0) (fun i => a.getD (6 + 2 * i) 0) →
  State ((2 : ℤ) • S + (P 0 + P 1 + P 2 + P 3)) (b.getD · 0) fun i => a.getD (14 + i) 0

def Last (a b : List P521.F) : Prop := b.getD 2 0 ≠ 0 → a.getD 3 0 ≠ 0 ∧ ∀ S P, Row P a 6 → State S (a.getD · 0) (fun i => a.getD (6 + 2 * i) 0) →
  Rep.jac ((2 : ℤ) • S + (P 0 + P 1 + P 2 + P 3)) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0)

/-- The scales are not zero if no sum is exceptional. -/
def FirstNz (a b : List P521.F) : Prop := ∀ P, Row P a 0 → Apart (P 0) (P 1) → Apart (P 2) (P 3) → Apart (P 0 + P 1) (P 2 + P 3) →
  a.getD 8 0 - a.getD 9 0 ≠ 0 → a.getD 10 0 - a.getD 11 0 ≠ 0 → b.getD 3 0 ≠ 0

def Meet (S : P521.Point) (P : Nat → P521.Point) : Prop := Apart S (P 0 + P 1) ∧ Apart S (P 2 + P 3) ∧ Apart (S + (P 0 + P 1)) (S + (P 2 + P 3))

def ColumnNz (a b : List P521.F) : Prop := a.getD 3 0 ≠ 0 → ∀ S P, Row P a 6 → State S (a.getD · 0) (fun i => a.getD (6 + 2 * i) 0) → Meet S P →
  a.getD 14 0 - a.getD 15 0 ≠ 0 → a.getD 16 0 - a.getD 17 0 ≠ 0 → b.getD 3 0 ≠ 0

def LastNz (a b : List P521.F) : Prop := a.getD 3 0 ≠ 0 → ∀ S P, Row P a 6 → State S (a.getD · 0) (fun i => a.getD (6 + 2 * i) 0) → Meet S P → b.getD 2 0 ≠ 0

/-! ## The sequence of stages -/

def vars (s n : Nat) : List Lin := (List.range' s n).map .var
def abscissas (r : Nat) : List Lin := [0, 2, 4, 6].map fun i => .var (8 * r + i)

/-- Stage 1 on rows 0 and 1, stage 0 on rows `j + 1` and `j + 2`, stage 2 on row 35. -/
def steps : List FStep :=
  ⟨1, vars 0 8 ++ abscissas 1, 288, 6⟩ :: (List.range 34).map (fun j => ⟨0, vars (288 + 6 * j) 6 ++ vars (8 * (j + 1)) 8 ++ abscissas (j + 2), 294 + 6 * j, 6⟩) ++
    [⟨2, vars 492 6 ++ vars 280 8, 498, 3⟩]

def rel (id : Nat) (a b : List P521.F) : Prop :=
  if id = 0 then Column a b ∧ ColumnNz a b else if id = 1 then First a b ∧ FirstNz a b else if id = 2 then Last a b ∧ LastNz a b else True

def partialSum {A : Type} [AddCommGroup A] (E : Nat → A) : Nat → A
  | 0 => -(E 0 + E 1 + E 2 + E 3)
  | j + 1 => (2 : ℤ) • partialSum E j + (E (4 * (j + 1)) + E (4 * (j + 1) + 1) + E (4 * (j + 1) + 2) + E (4 * (j + 1) + 3))

theorem partialSum_eq {A : Type} [AddCommGroup A] (E : Nat → A) (j : Nat) : partialSum E j = keySum (j + 1) 1 E := by
  induction j with
  | zero => simp [partialSum, keySum, keyWeight, List.range_succ]; abel
  | succ j ih =>
    have two : ∀ l : List Nat, (∀ i ∈ l, i < 4 * (j + 1)) →
        (l.map fun i => keyWeight (j + 1 + 1) 1 i • E i).sum = (2 : ℤ) • (l.map fun i => keyWeight (j + 1) 1 i • E i).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons i l k =>
        have hi := hl i (by simp)
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, k fun x hx => hl x (by simp [hx]), smul_add, smul_smul]
        congr 2
        unfold keyWeight
        rw [show j + 1 + 1 - 1 - i / 4 = (j + 1 - 1 - i / 4) + 1 by omega, pow_succ]; ring
    have w : ∀ i < 4, keyWeight (j + 1 + 1) 1 (4 * (j + 1) + i) = 1 := fun i hi => by
      unfold keyWeight
      rw [show (4 * (j + 1) + i) / 4 = j + 1 by omega, Nat.testBit_succ]; simp
    rw [partialSum, ih, keySum, keySum, show 4 * (j + 1 + 1) = 4 * (j + 1) + 1 + 1 + 1 + 1 by ring]
    simp only [List.range_succ (n := 4 * (j + 1) + _), List.range_succ (n := 4 * (j + 1)), List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [two _ fun i hi => List.mem_range.1 hi]
    have := w 0 (by omega); have := w 1 (by omega); have := w 2 (by omega); have := w 3 (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at *
    simp only [*, one_smul]; abel

theorem columnSum_eq {A : Type} [AddCommGroup A] (E : Nat → A) : ∀ j, columnSum (-1) E j = partialSum E j
  | 0 => neg_one_smul _ _
  | j + 1 => by rw [columnSum, partialSum, columnSum_eq E j]

theorem apart_ok : apartOk P521.n key521.cols key521.teeth 1 (columnLins key521.cols (-1)) = true := by kernel_decide

/-- STATUS: P-521 on the 64-bit words of AArch64: the three stages, run on the rows in turn, add up the points of the rows, the first row negated, unless Z is 0;
on the points that a number of `High` picks it is not. -/
theorem sound {a b : List P521.F} (ha : a.length = 288) (h : Rel rel steps (vars 498 3) a b) : KeyRel P521 key521 1 a b := by
  obtain ⟨v, hv, hs, rfl⟩ := h
  rw [ha] at hv
  suffices all : ∀ E, KeyIn P521 key521 a E → (((vars 498 3).map (·.eval v)).getD 2 0 ≠ 0 → Rep.jac (keySum key521.cols 1 E) (((vars 498 3).map (·.eval v)).getD 0 0)
      (((vars 498 3).map (·.eval v)).getD 1 0) (((vars 498 3).map (·.eval v)).getD 2 0)) ∧ (Columns 36 (-1) E → ((vars 498 3).map (·.eval v)).getD 2 0 ≠ 0) from
    ⟨fun E hE => (all E hE).1, fun P k hP hk hE => (all _ hE).2 (columns_comb P521 apart_ok hP hk)⟩
  intro E hE
  have pt : ∀ i < 144, IsAff (E i) (v (2 * i)) (v (2 * i + 1)) := fun i hi => by
    have := hE i hi
    rw [hv] at this
    simpa [key521, List.getD_eq_getElem?_getD, show 2 * i < 288 by omega, show 2 * i + 1 < 288 by omega] using this
  have ev : ∀ i, (Lin.var i).eval v = v i := Lin.eval_var v
  have row : ∀ r < 36, ∀ (l : List P521.F) o, (∀ i < 8, l.getD (o + i) 0 = v (8 * r + i)) → Row (fun i => E (4 * r + i)) l o := fun r hr l o h i hi => by
    rw [h _ (by omega), Nat.add_assoc, h _ (by omega)]
    convert pt (4 * r + i) (by omega) using 2 <;> ring
  have e1 := hs _ (List.mem_cons_self ..)
  have e2 := fun j (hj : j < 34) => hs _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hj))))
  have e3 := hs _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
  simp only [FStep.Holds, rel, vars, abscissas, List.range', List.map_append, List.map_cons, List.map_nil, ev, List.cons_append, List.nil_append,
    ite_true, reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero] at e1 e2 e3 ⊢
  have state : ∀ j ≤ 34, v (288 + 6 * j + 3) ≠ 0 → State (partialSum E j) (fun i => v (288 + 6 * j + i)) fun i => v (8 * (j + 1) + 2 * i) := by
    intro j
    induction j with
    | zero => exact fun _ f => e1.1 f (fun i => E (4 * 0 + i)) (row 0 (by omega) _ _ fun i hi => by interval_cases i <;> rfl)
    | succ j ih =>
      intro hj f
      obtain ⟨c, k⟩ := (e2 j (by omega)).1 (by rw [show 288 + 6 * (j + 1) + 3 = 294 + 6 * j + 1 + 1 + 1 by ring] at f; exact f)
      have := k _ _ (row (j + 1) (by omega) _ _ fun i hi => by interval_cases i <;> rfl) (ih (by omega) c)
      rw [show 288 + 6 * (j + 1) = 294 + 6 * j by ring]
      exact this
  refine ⟨fun hz => ?_, fun c => ?_⟩
  rotate_left
  · have gap : ∀ i, i + 1 < 144 → Apart (E i) (E (i + 1)) → v (2 * i) - v (2 * (i + 1)) ≠ 0 := fun i hi n =>
      apart one_ne_zero (aff (pt i (by omega))) (aff (pt _ hi)) n
    have low : ∀ r < 36, v (8 * r) - v (8 * r + 2) ≠ 0 := fun r hr => by
      convert gap (4 * r) (by omega) (c.low r hr) using 3 <;> omega
    have high : ∀ r < 36, v (8 * r + 4) - v (8 * r + 6) ≠ 0 := fun r hr => by
      convert gap (4 * r + 2) (by omega) (c.high r hr) using 3 <;> omega
    have meet : ∀ j, j + 1 < 36 → Meet (partialSum E j) fun i => E (4 * (j + 1) + i) := fun j hj =>
      columnSum_eq E j ▸ ⟨c.nextLow j hj, c.nextHigh j hj, c.pair hj⟩
    have nz : ∀ j ≤ 34, v (288 + 6 * j + 3) ≠ 0 := by
      intro j
      induction j with
      | zero =>
        exact fun _ => e1.2 (fun i => E (4 * 0 + i)) (row 0 (by omega) _ _ fun i hi => by interval_cases i <;> rfl) (c.low 0 (by omega)) (c.high 0 (by omega))
          (c.halves 0 (by omega)) (low 1 (by omega)) (high 1 (by omega))
      | succ j ih =>
        intro hj
        rw [show 288 + 6 * (j + 1) + 3 = 294 + 6 * j + 1 + 1 + 1 by ring]
        exact (e2 j (by omega)).2 (ih (by omega)) _ _ (row (j + 1) (by omega) _ _ fun i hi => by interval_cases i <;> rfl) (state j (by omega) (ih (by omega)))
          (meet j (by omega)) (low (j + 2) (by omega)) (high (j + 2) (by omega))
    obtain ⟨s1, s2, s3⟩ := state 34 le_rfl (nz 34 le_rfl)
    exact e3.2 (nz 34 le_rfl) (partialSum E 34) _ (row 35 (by omega) _ _ fun i hi => by interval_cases i <;> rfl) ⟨s1, s2, s3⟩ (meet 34 (by omega))
  obtain ⟨c, k⟩ := e3.1 hz
  obtain ⟨s1, s2, s3⟩ := state 34 le_rfl c
  have := k (partialSum E 34) _ (row 35 (by omega) _ _ fun i hi => by interval_cases i <;> rfl) ⟨s1, s2, s3⟩
  rw [show keySum key521.cols 1 E = keySum (35 + 1) 1 E from rfl, ← partialSum_eq, partialSum]
  exact this

end NistP.Cores.KeyP521A64
