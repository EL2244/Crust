import Frm.TestStd
import Frm.UovInst
import Frm.UovMore
/-! Tests of oil and vinegar covering the public key, the condition on a scheme, and signers that redraw vinegar values. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Oil Frm.Ov

/-- Entries below the diagonal move above it, and the diagonal stays. -/
theorem upper_values : let M (a b : Fin 2) : Int := 2 ^ (2 * a.val + b.val)
    [upper M 0 0, upper M 0 1, upper M 1 0, upper M 1 1] = [1, 6, 0, 8] := by
  decide

/-- With O = (2 3), P⁽¹⁾ = (5) and P⁽²⁾ = (7 11): the third part of the public key, and the public map on and off the oil space. -/
theorem uov_values :
    let S := uov (K := Int) (Sa := Int) (v := 1) (o := 2) (m := 1) .zero .zero
    let k : UKey Int 1 2 1 := (fun _ a => 2 + a.val, fun _ _ _ => 5, fun _ _ a => 7 + 4 * a.val)
    let P3 := (S.pub k).2.2 0
    let y (a : Fin 2) : Int := 1 + 2 * a.val
    [P3 0 0, P3 0 1, P3 1 0, P3 1 1] = [-34, -103, 0, -78] ∧ (S.oil k y).1 0 = 11 ∧ S.P (S.pub k) (S.oil k y) 0 = 0 ∧
      S.P (S.pub k) (fun _ => 1, y) 0 = -1000 ∧ S.P (S.pub k) (S.vin fun _ => 3) 0 = 45 := by
  decide +kernel

/-- One vinegar and one oil variable, and one equation. -/
def oilOne {K : Type} [Lean.Grind.CommRing K] (P : K → K → K) (oil : K → K) : Oil K K Unit K K K (K × K) (Fin 1) :=
  ⟨.pure 0, fun _ => (), .pure 0, fun _ s _ => P s.1 s.2, (·, 0), fun _ y => (0, oil y)⟩

/-- The map x y meets the condition. A cubic map, an oil space without 0, and maps that are not 0 on all of the oil space fail it. -/
theorem oil_ok : (oilOne (K := Int) (· * ·) id).Ok ∧ ¬ (oilOne (K := Int) (fun x y => x * x * y) id).Ok ∧
    ¬ (oilOne (K := Int) (· * ·) (· + 1)).Ok ∧ ¬ (oilOne (K := Int) (fun x y => x * y + y * y) id).Ok := by
  refine ⟨⟨fun _ a b c r _ => ?_, fun _ x y r => Prod.ext (by show (0 : Int) = 0 + r * 0; grind) rfl, fun _ y _ => Int.zero_mul y⟩,
    fun h => absurd (h.quad () (1, 1) (1, 0) (1, 0) 1 0) (by decide), fun h => absurd (h.lin 0 0 0 1) (by decide),
    fun h => absurd (h.vanish 0 1 0) (by decide)⟩
  show (a.1 + (b.1 + r * c.1)) * (a.2 + (b.2 + r * c.2)) - _ - (b.1 + r * c.1) * (b.2 + r * c.2) =
    (a.1 + b.1) * (a.2 + b.2) - a.1 * a.2 - b.1 * b.2 + r * ((a.1 + c.1) * (a.2 + c.2) - a.1 * a.2 - c.1 * c.2)
  simp only [oilOne]; grind

private theorem univ3 : univ (Fin 3) = [0, 1, 2] := by decide

/-- A round keeps an element that has the property and otherwise draws from the next law. After the last round there is no output. -/
theorem retry_values (G : Fin 3 → Rat) : (retry (· = 1) (.pure 2)).E G = (G 1 + 2 * G 2) / 3 ∧ (tries (· = 1) 0).E G = 0 ∧
    (tries (· = 1) 2).E G = 5 / 9 * G 1 := by
  simp +decide only [tries, retry, Unif.unifT, univ3, E_bind, E_unif, Skel.lsum, List.length, if_true, if_false, E_pure, E_zero_dist]
  grind

/-- Modulo 3 with P = x y and target 2, one draw of x gives the solution of x y = 2 unless x = 0. -/
theorem capped_values (x G) : ((((oilOne (K := Fin 3) (· * ·) id).capped Unit Nat 1).eval x 8).run
    (fun (_ : Unit) _ => .pure (fun _ => 2, ())) ()).E G = (G ((0, 1, 2), ()) + G ((0, 2, 1), ())) / 3 := by
  have full : ∀ k v : Fin 3, (oilOne (K := Fin 3) (· * ·) id).Full k ((oilOne (K := Fin 3) (· * ·) id).vin v) ↔ v ≠ 0 := fun k v =>
    ⟨fun h => let ⟨y, e⟩ := h fun _ => 1; by have := congrFun e 0; clear e h; revert this y v k; decide,
     fun h t => ⟨v * t 0, funext fun j => by rw [Subsingleton.elim j 0]; generalize t 0 = a; revert a v k; decide⟩⟩
  simp +decide only [Oil.capped, Prog.run, E_bind, E_pure, tries, retry, Ov.cond, Unif.unifT, univ3, full]
  simp +decide [oilOne, E_unif, funext_iff, List.filter, dec_true, dec_false]
  show 3⁻¹ * (1⁻¹ * G ((0, 1, 2), ()) + 1⁻¹ * G ((0, 2, 1), ())) = _; grind

end Frm.Test
