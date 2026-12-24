import Frm.TestStd
import Frm.SigBip
import Frm.SigPre
import Frm.SigVrf
import Frm.SigTweak
import Frm.SigWide
import Frm.EvGuard
import Frm.EvUnit
import Frm.EvLatInst
import Frm.EvRsa
import Frm.UovCond
/-! Tests of the online programs for signatures from a linear map and for evaluation, and of the values made from their outputs. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Sig Frm.Ev

/-- The key is 5, φ doubles, and the challenge is the answer of H. -/
def doubling : Sigma Int Int Int Int (List Int) Int :=
  ⟨(2 * ·), fun a b r => by show 2 * (a + r * b) = 2 * a + r * (2 * b); grind, .pure 5, [3], fun y r m => [y, r, m], id⟩
/-- The outcomes of T if H answers with the sum of its input. -/
def summed {α : Type} (T : Prog (List Int) Int α) : List α := (T.run (fun (_ : Unit) l => .pure (l.sum, ())) ()).atoms.map (·.1.1)
/-- Use, records, set and echo of slot 1, and the values that open on the input 8. -/
def slotRun {Pb X O : Type} (Γ : Prg Nat Pb Int Nat X O (List Int) Int) (p : List Pb) (v : Nat → X) :=
  (Γ.once, Γ.G 1, Γ.W 1 p, Γ.o0, summed (Std.trace Γ 1 p 8 v 9 []).prog)

/-- With record g holding 10^g: the records and the set of slot 1, and what opens. A seeded slot needs one set for nonce and seed. -/
theorem sigma_slots :
    let v (g : Nat) : Int := 10 ^ g
    slotRun (late doubling) [.key 2, .slot [3] none] v = (true, [0, 2], some [3], (0, 0), [[(200, 0), (0, 310)]]) ∧
    slotRun (early doubling) [.key 2, .slot [3] (some 7)] v = (true, [0, 2], some [3], (0, 0), [[(0, 117)]]) ∧
    slotRun (bip doubling fun _ => -1) [.key 2, .slot [3] none] v = (true, [0, 2], some [3], (0, 0), [[(200, 0), (0, -290)]]) ∧
    slotRun (pair doubling fun y r r' m => [y, 10 * r, 100 * r', m]) [.inl 2, .inr ([3], 4, 1)] (fun g => (v g, 3 * v g)) =
      (true, [0, 2], some [3], 0, [[45264]]) ∧
    let Γ := seeded (Pt := Nat) doubling
    (Γ.once, Γ.G 1, Γ.G 2, Γ.o0) = (true, [0, 3, 4], [0, 5, 6], (0, 0)) ∧ Γ.W 1 [.key 2, .slot [3] (some 7), .slot [3] none] = some [3] ∧
      Γ.W 1 [.key 2, .slot [3] (some 7), .slot [4] none] = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, if_pos rfl, if_neg (by decide)⟩ <;> simp only [Prod.ext_iff] <;> decide +kernel

/-- The program of the VRF opens (x Q, k P, k Q) and then k + c x, and the simulator finds these values from the proof (Γ, c, s). -/
theorem vrf_values :
    let V : Vrf Int Int Int (List Int) Int := ⟨2, .zero, [], fun y m => [y, m], (· + 1), fun a b c d e => [a, 2 * b, 3 * c, 4 * d, 5 * e], id⟩
    slotRun V.prg [.key 10, .slot [3] none] (fun g => if g = 0 then 5 else if g = 2 then 3 else 0) =
      (true, [0, 2], some [3], ((0, 0, 0), 0), [[((95, 6, 57), 0), ((0, 0, 0), 3213)]]) ∧
    summed (V.sim (Pt := Nat) 1 [.key 10] 8 (95, 642, 3213)) = [[((95, 6, 57), 0), ((0, 0, 0), 3213)]] := by
  simp only [Prod.ext_iff]; decide +kernel

/-- The opened values from a signature: R and z, with either sign of R for BIP 340 and with R = φ z − c y for the short form.
A response for a tweaked key loses c τ. -/
theorem sigma_from_outputs :
    summed (simLate (K := Int) (Pt := Nat) 0 [] 8 ((6, 53) : Int × Int)) = [[(6, 0), (0, 53)]] ∧
    summed (simBip (K := Int) (Pt := Nat) 0 [] 8 ((6, 53) : Int × Int)) = [[(6, 0), (0, 53)], [(-6, 0), (0, 53)]] ∧
    summed (simShort (Pt := Nat) doubling 0 [.key 10] 8 (10, 53)) = [[(6, 0), (0, 53)]] ∧
    summed (untweak doubling (3 * ·) (fun y => .ret (((2 : Int), 8), y + 1, 500)) 10) = [((2, 8), 11, 254)] ∧
    com doubling 10 (10, 53) = 6 ∧ [even 0, even 1, even 2, even 3] = [true, false, true, false] := by
  decide +kernel

/-- In the integers modulo 14 the subgroup of order 7 has the even residues. A commitment outside it is read as 0. -/
theorem subgroup_values :
    let := intMod (Fin 14)
    let S := eddsaSub (G := Fin 14) (L := 7) 2 (by decide) .zero (fun y r (m : Nat) => [y.val, r.val, m]) fun h : Int => h + 1
    (S.φ 3).1 = 6 ∧ (S.φ 3 + S.φ 5).1 = 2 ∧ S.chal 9 = 3 ∧ S.uX.length = 7 ∧ S.enc (S.φ 1) (S.φ 2) 8 = [2, 4, 8] ∧
      (toSub (G := Fin 14) (L := 7) (4, 5)).1.1 = 4 ∧ (toSub (G := Fin 14) (L := 7) (3, 5)).1.1 = 0 ∧ (toSub (G := Fin 14) (L := 7) (3, 5)).2 = 5 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, congrArg Subtype.val (dif_pos (by decide)),
    congrArg Subtype.val (dif_neg (by decide)), rfl⟩

/-- The programs of the evaluation classes open one map of the key, or of key and noise, on inputs that pass the test. -/
theorem evaluation_programs (once : Bool) :
    let v (g : Nat) : Int := 10 ^ g
    let L : Lev Int Int Int Int Int (List Int) Int :=
      ⟨.zero, id, fun p m => .ask [p, m] fun h => .ret (if m = 0 then none else some (h * ·)), fun _ _ => id, fun _ _ => id, fun _ _ _ => rfl⟩
    let F : Fev Int Int Int Int Int Int (List Int) Int :=
      ⟨.zero, id, fun p m => .ask [p, m] fun h => .ret (if m = 0 then none else some h), (· + ·), fun p t k => 100 * p + t * k, fun _ _ => id⟩
    let N : Gev Int Int Int Int Int (List Int) Int :=
      ⟨.zero, .zero, id, fun p m => .ret (p < m), fun _ _ => True, fun m k e => m * k + e, fun _ _ => 0, fun _ _ => .zero⟩
    let opens (Γ : Prg Nat Int Int (Unit × List Nat) Int Int (List Int) Int) (m : Int) :=
      (Γ.once, Γ.G ((), [3]), Γ.W ((), [3]) [2], Γ.o0, summed (Std.trace Γ ((), [3]) [2] m v 9 []).prog)
    opens (L.prg once 4) 8 = (once, [0], some [3], 4, [[10]]) ∧ opens (L.prg once 4) 0 = (once, [0], some [3], 4, [[]]) ∧
    opens (F.prg once 4) 8 = (once, [0], some [3], 4, [[210]]) ∧ opens (F.prg once 4) 0 = (once, [0], some [3], 4, [[]]) ∧
    slotRun (N.prg (fun q => some [q.toNat]) 4) [2, 3] v = (true, [0, 2], some [3], 4, [[108]]) ∧
    slotRun (N.prg (fun q => some [q.toNat]) 4) [9, 3] v = (true, [0, 2], some [3], 4, [[]]) ∧
    summed (Std.trace (N.prg (Pt := Nat) (fun _ => none) 4) 2 [2, 3] 8 v 9 []).prog = [[1008]] := by
  cases once <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Noise on an interval and along coordinates, scaling, unit vectors and inner products. -/
theorem lattice_values : (ival (-1) 3).atoms = [(-1, 1 / 3), (0, 1 / 3), (1, 1 / 3)] ∧
    (spread Int 1 2 [(10 : Int), 100]).atoms = [(110, 1 / 4), (210, 1 / 4), (120, 1 / 4), (220, 1 / 4)] ∧ scale 17 4 (3 : Fin 4) = 12 ∧
    (List.finRange 3).map (unit (K := Int) 1) = [0, 1, 0] ∧ inner (l := 2) (w := 1) (fun i => (i.val + 2 : Int)) (fun i => 10 ^ i.val) = 32 := by
  decide +kernel

/-- Sums, products, Lagrange weights, inverses and powers, and the list of all functions on two places. -/
theorem arithmetic_values : lprod [2, 3, 4] (fun a : Int => a + 1) = 60 ∧
    [1, 2, 4].map (fun i => lag (fun j : Nat => (j : Rat)) [1, 2, 4] i 0) = [8 / 3, -2, 1 / 3] ∧
    ((3 : Zp 7)⁻¹ = 5 ∧ (3 : Zp 7) ^ (2 : Int) = 2 ∧ (3 : Zp 7) ^ (-2 : Int) = 4 ∧ (3 : Zp 7) ^ (-1 : Int) = 5) ∧
    (pw (2 : Fin 9) 5 2 = 4 ∧ pw (2 : Fin 9) 5 (-2) = 7 ∧ pw (2 : Fin 9) 5 0 = 1) ∧
    (Ov.funs [1, 2] 2).map (fun f => [f 0, f 1]) = [[1, 1], [1, 2], [2, 1], [2, 2]] ∧ pairs [1, 2] [5, 6] = [(1, 5), (1, 6), (2, 5), (2, 6)] := by
  decide +kernel

/-- There are N residues modulo N. A number is read as a unit at its own modulus, and as 1 at other moduli or if it is no unit.
The RSA simulator opens it if H(m) is a unit. -/
theorem unit_values : card (Zn 15) = 15 ∧ (unitAt 15 22 15).1.val = 7 ∧ (unitAt 15 22 9).1.val = 1 ∧ (unitAt 15 6 15).1.val = 1 ∧
    ((unitAt 15 7 + unitAt 15 2) 15).1.val = 14 ∧ (Mod.smul (2 : Int) (unitAt 15 7) 15).1.val = 4 ∧
    ∀ G, ((rsaSim (fun p (m : Nat) => p.1 + m) ((), ([] : List Nat)) [(15, 3)] 1 7).run add 2).E G = G ([unitAt 15 7], 18) ∧
      ((rsaSim (fun p (m : Nat) => p.1 + m) ((), ([] : List Nat)) [(15, 2)] 1 7).run add 3).E G = G ([], 19) := by
  have u : ∀ a (h : Nat.gcd a (15 - 1 + 1) = 1), unitAt 15 a 15 = ⟨Zn.of 15 a, unit_of_gcd h⟩ := fun a h => dif_pos ⟨rfl, h⟩
  refine ⟨by decide, by rw [u _ rfl]; rfl, by unfold unitAt; rw [dif_neg (by decide)]; rfl, by unfold unitAt; rw [dif_neg (by decide)]; rfl, ?_, ?_,
    fun G => by unfolds [rsaSim, add]⟩
  · show ((unitAt 15 7 15).1 * (unitAt 15 2 15).1).val = 14; rw [u _ rfl, u _ rfl]; rfl
  · show ((unitAt 15 7 15).1 ^ 2 * _ ^ 0).val = 4; rw [u _ rfl, Lean.Grind.Semiring.pow_zero]; rfl

end Frm.Test
