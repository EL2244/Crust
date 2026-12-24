import NistP.Formulas.Lanes.Win4Full8r4TwiceReady
import NistP.Formulas.Shipped.LanesHornerStep
/-!
# P-384 in doubles: the chain R = 4R + column, which ends both routines

A column is `[x, n, d, d², d³]`, and a state `[a1, a2, P1, P2, X, Z]`.  All denominators have the factor `c`, the scale, which is kept apart.
The code stores half of `a1`.
-/
namespace NistP.Routines.Doubles
open NistP.Formulas

section
variable {F : Type*} [CommRing F]

def chainStart (col : List F) (c : F) : List F :=
  let x := col.getD 0 0; let q := c ^ 2 * col.getD 3 0
  [0, -col.getD 1 0, 3 * (x - q) * (x + q), 0, x, col.getD 2 0]

def chainStep (st col : List F) : List F := win4_full_8r4_twice_ready.prog.eval (st ++ col)

/-- Jacobian coordinates. -/
def chainEnd (st : List F) (c : F) : List F := [4 * st.getD 4 0, 4 * (st.getD 0 0 - st.getD 1 0), 2 * c * st.getD 5 0]
end

variable {F : Type*} [Field F] [DecidableEq F] {b c : F}

def Column (c : F) (B : Pt (-3) b) (l : List F) : Prop := ∃ x n d, l = [x, n, d, d ^ 2, d ^ 3] ∧ Rep.jacN B x n (d * c)

def State (c : F) (R : Pt (-3) b) (l : List F) : Prop := ∃ a1 a2 P1 P2 X Z, l = [a1, a2, P1, P2, X, Z] ∧ Rep.jacL R X (a1 - a2) (Z * c) (P1 - P2)

/-- No step of the window is exceptional. -/
def Window {A : Type*} [AddCommGroup A] (R B : A) : Prop := (2 : ℤ) • R ≠ 0 ∧ (2 : ℤ) • R ≠ B ∧ (2 : ℤ) • R ≠ -B ∧ (4 : ℤ) • R + B ≠ 0

theorem Column.start {B : Pt (-3) b} {l} (h : Column c B l) : State c B (chainStart l c) := by
  obtain ⟨x, n, d, rfl, u, v, r, hZ, e1, e2⟩ := h
  refine ⟨_, _, _, _, _, _, rfl, u, v, r, hZ, e1, ?_, ?_⟩ <;> simp only [List.getD_cons_succ, List.getD_cons_zero]
  · rw [← e2]; ring
  · ring

theorem State.step (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {R B : Pt (-3) b} {s l} (h : State c R s) (k : Column c B l) (w : Window R B) :
    State c ((4 : ℤ) • R + B) (chainStep s l) := by
  obtain ⟨a1, a2, P1, P2, X, Z, rfl, r⟩ := h
  obtain ⟨x, n, d, rfl, k⟩ := k
  obtain ⟨a1', a2', P1', P2', X', Z', e⟩ := win4_full_8r4_twice_ready.shape a1 a2 P1 P2 X Z x n d (d ^ 2) (d ^ 3)
  obtain ⟨b1, b2, p, K', Y, W', _, _, e'⟩ := lanes_horner_step.shape a1 a2 (P1 - P2) 0 X Z d (d ^ 2) x n 0 0 0 0 0 0
  have r' := (lanes_horner_step.correct h₂ h₃ (by rwa [mul_zero, zero_add]) k rfl e' w.1 w.2.1 w.2.2.1 w.2.2.2).1
  refine ⟨_, _, _, _, _, _, e, ?_⟩
  suffices a1' = b1 ∧ a2' = b2 ∧ X' = Y ∧ Z' = W' ∧ P1' - P2' = (b1 - b2) * K' + p by
    obtain ⟨rfl, rfl, rfl, rfl, q⟩ := this; rwa [q]
  refine win4_full_8r4_twice_ready.lines e ?_
  intro N L g A Z1 bb G ZZ X1 M U1 U2 ZZZ N1 h S1 S2 I w r RR V J w2 E rE t ee K KK W eee Kt en
    eN eL eg eA eZ1 ebb eG eZZ eX1 eM eU1 eU2 eZZZ eN1 eh eS1 eS2 eI ew er eRR eV eJ ew2 eE erE et eee' eZ eK eKK eW eeee eKt een ea1 ea2 eP1 eP2 eX
  refine lanes_horner_step.lines e' ?_
  intro N' L' ddd g' Z1' A' u X1' N1' q U S h' r' I' V' J' E' t' ee' W'' G' KK' en'
    fN fL fddd fg fZ1 fA fu fX1 fN1 fq fU fS fh fr fI fV fJ fE ft fK fee fW fG fKK fen fX fZ _ fa1 fa2 fP _
  obtain rfl : N' = N := by rw [fN, eN]
  obtain rfl : L' = L := by rw [fL, eL]; ring
  obtain rfl : g' = g := by rw [fg, eg]
  obtain rfl : Z1' = Z1 := by rw [fZ1, eZ1]
  obtain rfl : A' = A := by rw [fA, eA]
  obtain rfl : u = bb := by rw [fu, ebb]
  obtain rfl : X1' = X1 := by rw [fX1, eX1]
  obtain rfl : N1' = N1 := by rw [fN1, eN1, eM, eG]
  obtain rfl : q = ZZ := by rw [fq, eZZ]
  obtain rfl : U = U1 := by rw [fU, eU1]
  obtain rfl : S = S1 := by rw [fS, eS1, fddd]; ring
  obtain rfl : h' = h := by rw [fh, eh, eU2]
  obtain rfl : r' = r := by rw [fr, er, eS2, eZZZ]
  obtain rfl : I' = I := by rw [fI, eI]
  have hV : V' = 4 * V := by rw [fV, eV]
  have hJ : J' = 4 * J := by rw [fJ, eJ]
  obtain rfl : E' = E := by rw [fE, eE, eRR, hV, hJ]; ring
  obtain rfl : t' = t := by rw [ft, et, hJ]; ring
  obtain rfl : K' = K := by rw [fK, eK, erE]
  obtain rfl : ee' = ee := by rw [fee, eee']
  obtain rfl : W'' = W := by rw [fW, eW, hV]
  obtain rfl : G' = eee := by rw [fG, eeee]
  obtain rfl : KK' = KK := by rw [fKK, eKK]
  obtain rfl : en' = en := by rw [fen, een]
  refine ⟨by rw [ea1, fa1]; ring, by rw [ea2, fa2], by rw [eX, fX], by rw [eZ, fZ, ew2, ew], ?_⟩
  rw [eP1, eP2, eKt, fa1, fa2, fP]; linear_combination (2 * en') * fKK

theorem State.finish (h₂ : (2 : F) ≠ 0) {R : Pt (-3) b} {s} (h : State c R s) : ∃ X Y Z, chainEnd s c = [X, Y, Z] ∧ Rep.jac R X Y Z := by
  obtain ⟨a1, a2, P1, P2, X, Z, rfl, x, y, r, hZ, e1, e2, -⟩ := h
  refine ⟨_, _, _, rfl, x, y, r, ?_, ?_, ?_⟩ <;> simp only [List.getD_cons_succ, List.getD_cons_zero]
  · rw [mul_assoc, mul_comm c]; exact mul_ne_zero h₂ hZ
  · rw [e1]; ring
  · rw [e2]; ring

/-- The chain from column `top` down: `B` are the points of the columns `C`, and `R` those of the states `St`. -/
theorem chain_rel (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {top : ℕ} {B R : ℕ → Pt (-3) b} {C St : ℕ → List F} (hC : ∀ i ≤ top, Column c (B i) (C i))
    (hR : R 0 = B top) (hW : ∀ i < top, R (i + 1) = (4 : ℤ) • R i + B (top - 1 - i) ∧ Window (R i) (B (top - 1 - i)))
    (h0 : St 0 = chainStart (C top) c) (hS : ∀ i < top, St (i + 1) = chainStep (St i) (C (top - 1 - i))) :
    ∃ X Y Z, chainEnd (St top) c = [X, Y, Z] ∧ Rep.jac (R top) X Y Z := by
  have : ∀ i ≤ top, State c (R i) (St i) := fun i hi => by
    induction i with
    | zero => rw [h0, hR]; exact (hC top le_rfl).start
    | succ i ih => rw [hS i hi, (hW i hi).1]; exact (ih (by omega)).step h₂ h₃ (hC _ (by omega)) (hW i hi).2
  exact (this top le_rfl).finish h₂

end NistP.Routines.Doubles
