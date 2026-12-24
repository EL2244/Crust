import NistP.Formulas.Shipped.ThreeCommon9m6s
import NistP.Models.Link.Interp
import NistP.Models.Specs.Rep.Jac
import NistP.Models.P521Adx.Lemmas
import NistP.Models.Specs.Rep.JacN
import NistP.Models.Specs.Rep.JacL

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

namespace NistP.Link.Specs.three_scaled

/-- three-common-9m6s on the first two Jacobian coordinates. -/
def prog : Slp where
  nIn := 3
  lines := [
    .smul 2 (.var 1),  -- n = 2 y
    .sq (.var 3),  -- G = n^2
    .sub (.smul 3 (.sq (.var 0))) (.smul 3 (.sq (.sq (.var 2)))),  -- L = 3 x^2 - 3 z^4
    .mul (.var 0) (.var 4),  -- V = x G
    .sq (.var 4),  -- H = G^2
    .sub (.sq (.var 5)) (.smul 3 (.var 6)),  -- h = L^2 - 3 V
    .smul 2 (.add (.var 7) (.mul (.var 5) (.var 8))),  -- r = 2 (H + L h)
    .sq (.var 8),  -- A = h^2
    .mul (.var 8) (.var 10),  -- J = h A
    .smul 2 (.mul (.var 3) (.var 8)),  -- Z = 2 (n h)
    .smul 4 (.mul (.var 6) (.var 10)),  -- X1 = 4 (V A)
    .smul 8 (.mul (.var 7) (.var 11)),  -- N1 = 8 (H J)
    .sub (.sub (.sq (.var 9)) (.smul 4 (.var 11))) (.smul 2 (.var 13)),  -- X3 = r^2 - 4 J - 2 X1
    .sub (.var 15) (.var 13),  -- S = X3 - X1
    .sub (.var 14) (.smul 2 (.mul (.var 9) (.var 16))),  -- N3 = N1 - 2 (r S)
    .sub (.mul (.var 16) (.sub (.var 16) (.smul 4 (.var 11)))) (.mul (.var 9) (.var 17))  -- L3 = S (S - 4 J) - r N3
  ]
  outs := [13, 14, 15, 17, 12, 18]

theorem correct {F : Type*} [Field F] [DecidableEq F] (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {b x y z X1 N1 X3 N3 Z L3 : F} {P : Pt (-3 : F) b}
    (π : Rep.jac P x y z) (ε : prog.eval [x, y, z] = [X1, N1, X3, N3, Z, L3]) (ξ₀ : (2 : ℤ) • P ≠ 0) (ξ₁ : (3 : ℤ) • P ≠ 0) :
    Rep.jacN P X1 N1 (Z * z) ∧ Rep.jacL ((-3 : ℤ) • P : Pt (-3 : F) b) X3 N3 (Z * z) L3 := by
  obtain ⟨u, v, h, hz, rfl, rfl⟩ := π
  obtain ⟨a, b, c, d, e, f, ε'⟩ := Formulas.three_common_9m6s.shape u v
  obtain ⟨⟨u', v', h', he, e1, e2⟩, q⟩ := Formulas.three_common_9m6s.correct h₂ h₃ ⟨u, v, h, rfl, rfl⟩ ε' ξ₀ ξ₁
  have k : [X1, N1, X3, N3, Z, L3] = [a * z ^ 24, b * z ^ 36, c * z ^ 24, d * z ^ 36, e * z ^ 11, f * z ^ 48] := by
    refine Formulas.three_common_9m6s.lines ε' fun n G L V H h r A J S en eG eL eV eH eh er eA eJ eZ eX1 eN1 eX3 eS eN3 eL3 => ?_
    have w : prog.eval [u * z ^ 2, v * z ^ 3, z] =
        let n := 2 * (v * z ^ 3); let G := n ^ 2; let L := 3 * (u * z ^ 2) ^ 2 - 3 * (z ^ 2) ^ 2; let V := u * z ^ 2 * G; let H := G ^ 2
        let h := L ^ 2 - 3 * V; let r := 2 * (H + L * h); let A := h ^ 2; let J := h * A; let Z := 2 * (n * h); let X1 := 4 * (V * A)
        let N1 := 8 * (H * J); let X3 := r ^ 2 - 4 * J - 2 * X1; let S := X3 - X1; let N3 := N1 - 2 * (r * S)
        [X1, N1, X3, N3, Z, S * (S - 4 * J) - r * N3] := by
      simp [prog, Slp.eval, Slp.runLines, Expr.eval, pow_two]
    have gn : 2 * (v * z ^ 3) = n * z ^ 3 := by rw [en]; ring
    have gG : (n * z ^ 3) ^ 2 = G * z ^ 6 := by rw [eG]; ring
    have gL : 3 * (u * z ^ 2) ^ 2 - 3 * (z ^ 2) ^ 2 = L * z ^ 4 := by rw [eL]; ring
    have gV : u * z ^ 2 * (G * z ^ 6) = V * z ^ 8 := by rw [eV]; ring
    have gH : (G * z ^ 6) ^ 2 = H * z ^ 12 := by rw [eH]; ring
    have gh : (L * z ^ 4) ^ 2 - 3 * (V * z ^ 8) = h * z ^ 8 := by rw [eh]; ring
    have gr : 2 * (H * z ^ 12 + L * z ^ 4 * (h * z ^ 8)) = r * z ^ 12 := by rw [er]; ring
    have gA : (h * z ^ 8) ^ 2 = A * z ^ 16 := by rw [eA]; ring
    have gJ : h * z ^ 8 * (A * z ^ 16) = J * z ^ 24 := by rw [eJ]; ring
    have g1 : 4 * (V * z ^ 8 * (A * z ^ 16)) = a * z ^ 24 := by rw [eX1]; ring
    have g2 : 8 * (H * z ^ 12 * (J * z ^ 24)) = b * z ^ 36 := by rw [eN1]; ring
    have g3 : (r * z ^ 12) ^ 2 - 4 * (J * z ^ 24) - 2 * (a * z ^ 24) = c * z ^ 24 := by rw [eX3]; ring
    have gS : c * z ^ 24 - a * z ^ 24 = S * z ^ 24 := by rw [eS]; ring
    have g4 : b * z ^ 36 - 2 * (r * z ^ 12 * (S * z ^ 24)) = d * z ^ 36 := by rw [eN3]; ring
    rw [← ε, w]
    simp only [gn, gG, gL, gV, gH, gh, gr, gA, gJ, g1, g2, g3, gS, g4]
    rw [eZ, eL3]; congr 5; ring; congr 1; ring
  simp only [List.cons.injEq, and_true] at k
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := k
  refine ⟨⟨u', v', h', mul_ne_zero (mul_ne_zero he (pow_ne_zero _ hz)) hz, by rw [e1]; ring, by rw [e2]; ring⟩, ?_⟩
  have := Lemmas.jacL_scale q (u := z ^ 24) (v := z ^ 36) (c := z ^ 12) rfl rfl (by ring) (by ring) (pow_ne_zero _ hz)
  convert this using 1 <;> ring

/-- Arguments: x y z. Ghosts: none. Results: X1 N1 X3 N3 Z L3. New ghosts: none. Points: P. -/
def spec : Spec where
  nArg := 3
  nOut := 6
  nG := 0
  nH := 0
  nPt := 1
  nBit := 0
  pre := [{ rep := 852448, pt := [(1, 0)], args := [(.var 0), (.var 1), (.var 2)] }]
  forbid := [[(2, 0)], [(3, 0)]]
  post := [{ rep := 934303, pt := [(1, 0)], args := [(.var 3), (.var 4), (.mul (.var 7) (.var 2))] },
    { rep := 24755, pt := [(-3, 0)], args := [(.var 5), (.var 6), (.mul (.var 7) (.var 2)), (.var 8)] }]

def rule : Rule := .virt prog spec

theorem sound (𝒞 : Curve) (𝓘 : Interp 𝒞.Point 𝒞.F) (x₀ : Nat)
    (h_jac : Has 𝓘 (E.jac 𝒞) := by rfl)
    (h_jacN : Has 𝓘 (E.jacN 𝒞) := by rfl)
    (h_jacL : Has 𝓘 (E.jacL 𝒞) := by rfl)
    : spec.Sound 𝓘 x₀ fun a b => prog.eval a = b := by
  intro la lg lb lP y₀ ha hg hb hP _ hR hpre hfb
  change la.length = 3 at ha
  obtain ⟨x, la, rfl, _⟩ := cons_of_len ha; clear ha; rename_i ha
  obtain ⟨y, la, rfl, _⟩ := cons_of_len ha; clear ha; rename_i ha
  obtain ⟨z, la, rfl, _⟩ := cons_of_len ha; clear ha; rename_i ha
  obtain rfl := List.length_eq_zero_iff.1 ha
  change lg.length = 0 at hg
  obtain rfl := List.length_eq_zero_iff.1 hg
  change lb.length = 6 at hb
  obtain ⟨X1, lb, rfl, _⟩ := cons_of_len hb; clear hb; rename_i hb
  obtain ⟨N1, lb, rfl, _⟩ := cons_of_len hb; clear hb; rename_i hb
  obtain ⟨X3, lb, rfl, _⟩ := cons_of_len hb; clear hb; rename_i hb
  obtain ⟨N3, lb, rfl, _⟩ := cons_of_len hb; clear hb; rename_i hb
  obtain ⟨Z, lb, rfl, _⟩ := cons_of_len hb; clear hb; rename_i hb
  obtain ⟨L3, lb, rfl, _⟩ := cons_of_len hb; clear hb; rename_i hb
  obtain rfl := List.length_eq_zero_iff.1 hb
  change lP.length = 1 at hP
  obtain ⟨P, lP, rfl, _⟩ := cons_of_len hP; clear hP; rename_i hP
  obtain rfl := List.length_eq_zero_iff.1 hP
  obtain p0 := List.forall_iff_forall_mem.2 hpre
  obtain ⟨f0, f1⟩ := List.forall_iff_forall_mem.2 hfb
  have π0 : Rep.jac P x y z := h_jac.elim p0 (show ((1 : ℤ) • P + 0 : 𝒞.Point) = P by module) (show ([x, y, z] : List 𝒞.F) = [x, y, z] from rfl)
  obtain ⟨q0, q1⟩ := correct (two_ne 𝒞) (three_ne 𝒞) π0 hR (ne_of_lin f0 (by show ((2 : ℤ) • P + 0 : 𝒞.Point) = (2 : ℤ) • P - (0); module)) (ne_of_lin f1 (by show ((3 : ℤ) • P + 0 : 𝒞.Point) = (3 : ℤ) • P - (0); module))
  refine ⟨[], rfl, List.forall_iff_forall_mem.1 ⟨?_, ?_⟩⟩
  · exact h_jacN.intro (show ((1 : ℤ) • P + 0 : 𝒞.Point) = P by module) (show ([X1, N1, Z * z] : List 𝒞.F) = [X1, N1, Z * z] from rfl) q0
  · exact h_jacL.intro (show ((-3 : ℤ) • P + 0 : 𝒞.Point) = (-3 : ℤ) • P by module) (show ([X3, N3, Z * z, L3] : List 𝒞.F) = [X3, N3, Z * z, L3] from rfl) q1

end NistP.Link.Specs.three_scaled
