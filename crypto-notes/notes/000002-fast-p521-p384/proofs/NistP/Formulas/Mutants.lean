import NistP.Formulas.Doubling.DblTangent4m3s
import NistP.Formulas.Doubling.PlaneDbl4m4s
import NistP.Formulas.Common.Tree8
import NistP.Formulas.Common.Column4Prepared31m8s
import NistP.Formulas.Zeros
import NistP.Formulas.Over
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Field.ZMod

/-!
# Wrong programs do not meet the statements

For four main formulas the statement of `correct` is written as a property of an arbitrary program, over the field with 10007
elements. It fails for each of a list of programs that differ from the formula's in one operation, operand, constant or result,
with changes at every place, and for programs without lines. The tests compare the results with those of the formula at one input.
-/
set_option maxRecDepth 100000
namespace NistP.Formulas.Mutants

/-- Expressions that differ in one place. -/
def em : Expr → List Expr
  | .var i => [.var (if i = 0 then 1 else i - 1)]
  | .const c => [.const (c + 1)]
  | .add a b => .sub a b :: a :: b :: ((em a).map (.add · b) ++ (em b).map (.add a ·))
  | .sub a b => .add a b :: .sub b a :: a :: ((em a).map (.sub · b) ++ (em b).map (.sub a ·))
  | .neg a => a :: (em a).map .neg
  | .smul c a => .smul (c + 1) a :: a :: (em a).map (.smul c)
  | .mul a b => a :: b :: .sq a :: ((em a).map (.mul · b) ++ (em b).map (.mul a ·))
  | .sq a => a :: (em a).map .sq
/-- Programs that differ in one place, and three without lines. -/
def muts (p : Slp) : List Slp :=
  (p.lines.zipIdx.flatMap fun (e, i) => (em e).map fun e' => { p with lines := p.lines.set i e' }) ++
  (p.outs.zipIdx.map fun (o, i) => { p with outs := p.outs.set i (o - 1) }) ++
  [{ p with lines := [] }, { p with lines := [], outs := p.outs.map fun _ => 0 }, { p with lines := [], outs := List.range p.outs.length }]

/-- Fifty of them, so that the kernel evaluates long lists in parts. -/
def part (p : Slp) (i : Nat) : List Slp := ((muts p).drop (50 * i)).take 50

abbrev K := ZMod 10007
local instance : Fact (Nat.Prime 10007) := ⟨by norm_num⟩
theorem h2 : (2 : K) ≠ 0 := by decide +kernel
theorem h3 : (3 : K) ≠ 0 := by decide +kernel

theorem same {P : Pt (-3 : K) 5} {X N Z X' N' Z' : K} (h : Rep.jacN P X N Z) (h' : Rep.jacN P X' N' Z') :
    Z' ≠ 0 ∧ X * Z' ^ 2 = X' * Z ^ 2 ∧ N * Z' ^ 3 = N' * Z ^ 3 := by
  obtain ⟨x, y, h, -, rfl, rfl⟩ := h
  obtain ⟨x', y', h', hz, rfl, rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := h.unique h'
  exact ⟨hz, by ring, by ring⟩

/-! ## Doubling in tangent coordinates -/

def TStmt (p : Slp) : Prop := ∀ {X N Z L X' N' Z' L' : K} {P : Pt (-3 : K) 5}, Rep.jacL P X N Z L →
  p.eval [X, N, Z, L] = [X', N', Z', L'] → (2 : ℤ) • P ≠ 0 → Rep.jacL ((-2 : ℤ) • P) X' N' Z' L'
example : TStmt dbl_tangent_4m3s.prog := fun a b c => dbl_tangent_4m3s.correct h2 h3 a b c
def tin : List K := [8150,2470,7,913]
def tOk (p : Slp) : Bool :=
  match dbl_tangent_4m3s.prog.eval tin, p.eval tin with
  | [X, N, Z, _], [X', N', Z', L'] => Z' ≠ 0 ∧ X * Z' ^ 2 = X' * Z ^ 2 ∧ N * Z' ^ 3 = N' * Z ^ 3 ∧ L' = 3 * X' ^ 2 + -3 * Z' ^ 4
  | _, _ => true

theorem t_sound (p : Slp) (h : TStmt p) : tOk p = true := by
  obtain ⟨P8, p8⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 779) (y := 237) (by decide +kernel) (by decide +kernel)
  have hP : Rep.jacL P8 8150 2470 7 913 := ⟨_, _, p8, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have h0 : (2 : ℤ) • P8 ≠ 0 := by rw [two_zsmul, Ne, p8.add_self_eq_zero_iff]; decide +kernel
  unfold tOk
  split
  · rename_i e e'
    obtain ⟨x, y, a, b, c, d, -⟩ := dbl_tangent_4m3s.correct h2 h3 hP e h0
    obtain ⟨x', y', a', b', c', d', l⟩ := h hP e' h0
    have := same ⟨x, y, a, b, c, d⟩ ⟨x', y', a', b', c', d'⟩
    simp only [decide_eq_true_eq]; exact ⟨this.1, this.2.1, this.2.2, l⟩
  · rfl
/-- STATUS: None of the 75 changed programs meets the statement of `dbl-tangent-4m3s`. -/
theorem tangent_refused : ∀ m ∈ muts dbl_tangent_4m3s.prog, ¬ TStmt m := fun m hm h => by
  have : (muts dbl_tangent_4m3s.prog).all (!tOk ·) = true := by decide +kernel
  simpa [t_sound m h] using List.all_eq_true.1 this m hm

/-! ## Doubling on the slope plane -/

def PStmt (p : Slp) : Prop := ∀ {e t s eta k e' t' s' eta' F k' : K} {P : Pt (-3 : K) 5}, Rep.planeEta P e t s eta k →
  p.eval [e, t, s, eta] = [e', t', s', eta', F] → k' = k * e * F → (6 : ℤ) • P ≠ 0 → (8 : ℤ) • P ≠ 0 →
  Rep.planeEta ((2 : ℤ) • P) e' t' s' eta' k'
example : PStmt plane_dbl_4m4s.prog := fun a b c d e => plane_dbl_4m4s.correct h2 h3 a b c d e
def pin : List K := [2862,6995,4040,2958]
def pOk (p : Slp) : Bool :=
  match plane_dbl_4m4s.prog.eval pin, p.eval pin with
  | [e, t, s, _, F], [e', t', s', eta', F'] =>
    let k := 1529 * 2862 * F
    let k' := 1529 * 2862 * F'
    k' ≠ 0 ∧ ((s + e + 2 * t) ^ 2 + 4 * s * t) * k' ^ 2 = ((s' + e' + 2 * t') ^ 2 + 4 * s' * t') * k ^ 2 ∧
      s * t * (s + e + t) * k' ^ 3 = s' * t' * (s' + e' + t') * k ^ 3 ∧
      s * t * (s + e + t) * (s + e + 2 * t) * k' ^ 4 = s' * t' * (s' + e' + t') * (s' + e' + 2 * t') * k ^ 4 ∧ eta' ^ 3 * s' = k' ^ 3
  | _, _ => true

theorem p_sound (p : Slp) (h : PStmt p) : pOk p = true := by
  obtain ⟨P8, p8⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 779) (y := 237) (by decide +kernel) (by decide +kernel)
  have hP : Rep.planeEta P8 2862 6995 4040 2958 1529 :=
    ⟨_, _, p8, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨e, t, s, eta, F, ε⟩ := plane_dbl_4m4s.shape (𝔽 := K) 2862 6995 4040 2958
  have h6 : (6 : ℤ) • P8 ≠ 0 := fun h => absurd (plane_dbl_4m4s.case1 h2 h3 hP ε rfl h).1 (by decide +kernel)
  have hF : F ≠ 0 := by
    have : F = (plane_dbl_4m4s.prog.eval pin).getD 4 0 := by rw [pin, ε]; rfl
    rw [this]; decide +kernel
  have h8 : (8 : ℤ) • P8 ≠ 0 := fun h => hF (plane_dbl_4m4s.case2 h2 h3 hP ε rfl h).1
  unfold pOk
  split
  · rename_i e e'
    obtain ⟨x, y, a, -, c, d, f, -⟩ := plane_dbl_4m4s.correct h2 h3 hP e rfl h6 h8
    obtain ⟨x', y', a', b', c', d', f', g'⟩ := h hP e' rfl h6 h8
    obtain ⟨rfl, rfl⟩ := a.unique a'
    simp only [decide_eq_true_eq]
    refine ⟨b', ?_, ?_, ?_, g'⟩
    · rw [← c, ← c']; ring
    · rw [← d, ← d']; ring
    · rw [← f, ← f']; ring
  · rfl
/-- STATUS: None of the 54 changed programs meets the statement of `plane-dbl-4m4s`. -/
theorem plane_refused : ∀ m ∈ muts plane_dbl_4m4s.prog, ¬ PStmt m := fun m hm h => by
  have : (muts plane_dbl_4m4s.prog).all (!pOk ·) = true := by decide +kernel
  simpa [p_sound m h] using List.all_eq_true.1 this m hm

/-! ## The tree of eight points -/

def RStmt (p : Slp) : Prop := ∀ {x0 n0 x1 n1 x2 n2 x3 n3 x4 n4 x5 n5 x6 n6 x7 n7 X N Z : K} {P0 P1 P2 P3 P4 P5 P6 P7 : Pt (-3 : K) 5},
  Rep.affN P0 x0 n0 → Rep.affN P1 x1 n1 → Rep.affN P2 x2 n2 → Rep.affN P3 x3 n3 → Rep.affN P4 x4 n4 → Rep.affN P5 x5 n5 →
  Rep.affN P6 x6 n6 → Rep.affN P7 x7 n7 → p.eval [x0, n0, x1, n1, x2, n2, x3, n3, x4, n4, x5, n5, x6, n6, x7, n7] = [X, N, Z] →
  P0 ≠ P1 → P0 ≠ -P1 → P2 ≠ P3 → P2 ≠ -P3 → P4 ≠ P5 → P4 ≠ -P5 → P6 ≠ P7 → P6 ≠ -P7 → P0 + P1 ≠ P2 + P3 → P0 + P1 ≠ -P2 - P3 →
  P4 + P5 ≠ P6 + P7 → P4 + P5 ≠ -P6 - P7 → P0 + P1 + P2 + P3 ≠ P4 + P5 + P6 + P7 → P0 + P1 + P2 + P3 ≠ -P4 - P5 - P6 - P7 →
  Rep.jacN (P0 + P1 + P2 + P3 + P4 + P5 + P6 + P7) X N Z
example : RStmt tree_8.prog := fun a b c d e f g h => tree_8.correct h2 h3 a b c d e f g h
def rin : List K := [9768,5835,1003,2233,8972,7121,1956,284,531,8982,1672,9234,415,6399,2147,7059]
def rOk (p : Slp) : Bool :=
  match tree_8.prog.eval rin, p.eval rin with
  | [X, N, Z], [X', N', Z'] => Z = 0 ∨ (Z' ≠ 0 ∧ X * Z' ^ 2 = X' * Z ^ 2 ∧ N * Z' ^ 3 = N' * Z ^ 3)
  | _, _ => true

theorem r_sound (p : Slp) (h : RStmt p) : rOk p = true := by
  obtain ⟨P0, p0⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 9768) (y := 7921) (by decide +kernel) (by decide +kernel)
  have q0 : Rep.affN P0 9768 5835 := ⟨_, _, p0, rfl, by decide +kernel⟩
  obtain ⟨P1, p1⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 1003) (y := 6120) (by decide +kernel) (by decide +kernel)
  have q1 : Rep.affN P1 1003 2233 := ⟨_, _, p1, rfl, by decide +kernel⟩
  obtain ⟨P2, p2⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 8972) (y := 8564) (by decide +kernel) (by decide +kernel)
  have q2 : Rep.affN P2 8972 7121 := ⟨_, _, p2, rfl, by decide +kernel⟩
  obtain ⟨P3, p3⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 1956) (y := 142) (by decide +kernel) (by decide +kernel)
  have q3 : Rep.affN P3 1956 284 := ⟨_, _, p3, rfl, by decide +kernel⟩
  obtain ⟨P4, p4⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 531) (y := 4491) (by decide +kernel) (by decide +kernel)
  have q4 : Rep.affN P4 531 8982 := ⟨_, _, p4, rfl, by decide +kernel⟩
  obtain ⟨P5, p5⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 1672) (y := 4617) (by decide +kernel) (by decide +kernel)
  have q5 : Rep.affN P5 1672 9234 := ⟨_, _, p5, rfl, by decide +kernel⟩
  obtain ⟨P6, p6⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 415) (y := 8203) (by decide +kernel) (by decide +kernel)
  have q6 : Rep.affN P6 415 6399 := ⟨_, _, p6, rfl, by decide +kernel⟩
  obtain ⟨P7, p7⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 2147) (y := 8533) (by decide +kernel) (by decide +kernel)
  have q7 : Rep.affN P7 2147 7059 := ⟨_, _, p7, rfl, by decide +kernel⟩
  unfold rOk
  split
  · rename_i X N Z X' N' Z' e e'
    simp only [decide_eq_true_eq]
    by_cases hz : Z = 0
    · exact .inl hz
    obtain ⟨-, ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, r⟩ := tree_8.core h2 h3 q0 q1 q2 q3 q4 q5 q6 q7 e (.inl hz)
    exact .inr (same r (h q0 q1 q2 q3 q4 q5 q6 q7 e' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13))
  · rfl

private theorem r0 : (part tree_8.prog 0).all (!rOk ·) = true := by decide +kernel
private theorem r1 : (part tree_8.prog 1).all (!rOk ·) = true := by decide +kernel
private theorem r2 : (part tree_8.prog 2).all (!rOk ·) = true := by decide +kernel
private theorem r3 : (part tree_8.prog 3).all (!rOk ·) = true := by decide +kernel
private theorem r4 : (part tree_8.prog 4).all (!rOk ·) = true := by decide +kernel
private theorem r5 : (part tree_8.prog 5).all (!rOk ·) = true := by decide +kernel
private theorem r6 : (part tree_8.prog 6).all (!rOk ·) = true := by decide +kernel
private theorem r7 : (part tree_8.prog 7).all (!rOk ·) = true := by decide +kernel
private theorem r8 : (part tree_8.prog 8).all (!rOk ·) = true := by decide +kernel

/-- STATUS: None of the 450 changed programs meets the statement of `tree-8`. -/
theorem tree_refused : ∀ m ∈ muts tree_8.prog, ¬ RStmt m := fun m hm h => by
  have : (muts tree_8.prog).all (!rOk ·) = true := by
    rw [show muts tree_8.prog = [0, 1, 2, 3, 4, 5, 6, 7, 8].flatMap (part tree_8.prog) by decide +kernel]
    simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, r0, r1, r2, r3, r4, r5, r6, r7, r8, Bool.and_self]
  simpa [r_sound m h] using List.all_eq_true.1 this m hm

/-! ## The column of four -/

def CStmt (p : Slp) : Prop := ∀ {X N F L0 L1 x0 y0 x1 y1 x2 y2 x3 y3 d2 d3 z X' N' F' L0' L1' Z' : K} {P0 P1 P2 P3 R : Pt (-3 : K) 5},
  Rep.aff P0 x0 y0 → Rep.aff P1 x1 y1 → Rep.aff P2 x2 y2 → Rep.aff P3 x3 y3 → Rep.jacN R X (-N) F → d2 ≠ 0 → d3 ≠ 0 →
  L0 = (x2 - x3) * z → L1 = (x0 - x1) * z → F = (x0 - x1) * (x2 - x3) * z →
  p.eval [X, N, F, L0, L1, x0, y0, x1, y1, x2, y2, x3, y3, d2, d3] = [X', N', F', L0', L1', Z'] →
  R ≠ P0 + P1 → R ≠ -P0 - P1 → R ≠ P2 + P3 → R ≠ -P2 - P3 → R + P0 + P1 ≠ R + P2 + P3 → R + P0 + P1 ≠ -R - P2 - P3 →
  Rep.jacN ((2 : ℤ) • R + P0 + P1 + P2 + P3) X' (-N') F' ∧ L0' = d3 * Z' ∧ L1' = d2 * Z' ∧ F' = d2 * d3 * Z'
example : CStmt column_4_prepared_31m8s.prog := fun a b c d e f g h i j k => column_4_prepared_31m8s.correct h2 h3 a b c d e f g h i j k
def cin : List K := [1697,4650,4461,7127,6352,9768,7921,1003,6120,8972,8564,1956,142,123,4567]
def cOk (p : Slp) : Bool :=
  match column_4_prepared_31m8s.prog.eval cin, p.eval cin with
  | [X, N, F, _, _, _], [X', N', F', L0, L1, Z] => F = 0 ∨ ((F' ≠ 0 ∧ X * F' ^ 2 = X' * F ^ 2 ∧ -N * F' ^ 3 = -N' * F ^ 3) ∧
      L0 = 4567 * Z ∧ L1 = 123 * Z ∧ F' = 123 * 4567 * Z)
  | _, _ => true

theorem c_sound (p : Slp) (h : CStmt p) : cOk p = true := by
  obtain ⟨P0, p0⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 9768) (y := 7921) (by decide +kernel) (by decide +kernel)
  have q0 : Rep.aff P0 9768 7921 := ⟨_, _, p0, rfl, rfl⟩
  obtain ⟨P1, p1⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 1003) (y := 6120) (by decide +kernel) (by decide +kernel)
  have q1 : Rep.aff P1 1003 6120 := ⟨_, _, p1, rfl, rfl⟩
  obtain ⟨P2, p2⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 8972) (y := 8564) (by decide +kernel) (by decide +kernel)
  have q2 : Rep.aff P2 8972 8564 := ⟨_, _, p2, rfl, rfl⟩
  obtain ⟨P3, p3⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 1956) (y := 142) (by decide +kernel) (by decide +kernel)
  have q3 : Rep.aff P3 1956 142 := ⟨_, _, p3, rfl, rfl⟩
  obtain ⟨P8, p8⟩ := isAff_of_not_singular (a := (-3 : K)) (b := 5) (x := 779) (y := 237) (by decide +kernel) (by decide +kernel)
  have q8 : Rep.jacN P8 1697 (-4650) 4461 := ⟨_, _, p8, by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold cOk
  split
  · rename_i X N F _ _ _ X' N' F' L0 L1 Z e e'
    simp only [decide_eq_true_eq]
    by_cases hz : F = 0
    · exact .inl hz
    obtain ⟨-, ⟨a0, a1, a2, a3, a4, a5⟩, r, -⟩ := column_4_prepared_31m8s.core (z := 11) h2 h3 q0 q1 q2 q3 q8 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) e (.inl hz)
    have := h (z := 11) q0 q1 q2 q3 q8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) e' a0 a1 a2 a3 a4 a5
    exact .inr ⟨same r this.1, this.2⟩
  · rfl

private theorem c0 : (part column_4_prepared_31m8s.prog 0).all (!cOk ·) = true := by decide +kernel
private theorem c1 : (part column_4_prepared_31m8s.prog 1).all (!cOk ·) = true := by decide +kernel
private theorem c2 : (part column_4_prepared_31m8s.prog 2).all (!cOk ·) = true := by decide +kernel
private theorem c3 : (part column_4_prepared_31m8s.prog 3).all (!cOk ·) = true := by decide +kernel
private theorem c4 : (part column_4_prepared_31m8s.prog 4).all (!cOk ·) = true := by decide +kernel
private theorem c5 : (part column_4_prepared_31m8s.prog 5).all (!cOk ·) = true := by decide +kernel
private theorem c6 : (part column_4_prepared_31m8s.prog 6).all (!cOk ·) = true := by decide +kernel

/-- STATUS: None of the 324 changed programs meets the statement of `column-4-prepared-31m8s`. -/
theorem column_refused : ∀ m ∈ muts column_4_prepared_31m8s.prog, ¬ CStmt m := fun m hm h => by
  have : (muts column_4_prepared_31m8s.prog).all (!cOk ·) = true := by
    rw [show muts column_4_prepared_31m8s.prog = [0, 1, 2, 3, 4, 5, 6].flatMap (part column_4_prepared_31m8s.prog) by decide +kernel]
    simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, c0, c1, c2, c3, c4, c5, c6, Bool.and_self]
  simpa [c_sound m h] using List.all_eq_true.1 this m hm

example : [dbl_tangent_4m3s.prog, plane_dbl_4m4s.prog, tree_8.prog, column_4_prepared_31m8s.prog].map (fun p => (muts p).length) =
    [75, 54, 450, 324] := by decide +kernel

end NistP.Formulas.Mutants
