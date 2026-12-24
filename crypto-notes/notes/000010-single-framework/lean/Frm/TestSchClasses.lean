import Frm.TestInv
import Frm.InvStored
import Frm.InvSigns
import Frm.InvPreBbs
import Frm.InvTwo
import Frm.InvCurve
import Frm.SumPreEx
/-! Tests of the classes and programs for signatures with an inversion, over the rationals with the key x = 3 (and y = 6). -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Inv

private theorem decide_inst (p : Prop) [i : Decidable p] : @decide p (Classical.propDecidable p) = @decide p i := by congr
private theorem ite_inst {α : Type} (p : Prop) [i : Decidable p] (a b : α) : @ite α p (Classical.propDecidable p) a b = @ite α p i a b := by congr
/-- The outcomes of d in order. -/
def outcomes {α : Type} (d : Dist α) : List α := d.atoms.map (·.1)
/-- The point of H for every input. -/
def ptQ (_ : Rat) : Unit := ()
/-- The outcomes of T if H answers 5. -/
def under5 {α : Type} (T : Prog Unit Rat α) : List α := outcomes ((T.run (fun (_ : Unit) _ => .pure (5, ())) ()).map (·.1))
/-- Use, records, set and echo of slot 1, and the values that open on the input 8, for the key 30 and the public part 20. -/
def slotOne {X O : Type} (Γ : Prg Nat (Pub Nat Rat Rat) Rat Nat X O Unit Rat) (v : Nat → X) :=
  (Γ.once, Γ.G 1, Γ.W 1 [.key 30, .slot [4] 20], Γ.o0, under5 (Std.trace Γ 1 [.key 30, .slot [4] 20] 8 v 9 []).prog)

/-- Records and opened values add and scale place by place. -/
theorem record_modules :
    vadd ((1, 2, 3, 4) : V Rat) (10, 20, 30, 40) = (11, 22, 33, 44) ∧ vsmul 5 ((1, 2, 3, 4) : V Rat) = (5, 10, 15, 20) ∧
    (modV (K := Rat)).add (1, 2, 3, 4) ((modV (K := Rat)).smul 2 (1, 2, 3, 4)) = (3, 6, 9, 12) ∧ (modV (K := Rat)).zero = (0, 0, 0, 0) ∧
    (modW (K := Rat) (G := Rat)).add (1, 2, 3) (10, 20, 30) = (11, 22, 33) ∧ (modW (K := Rat) (G := Rat)).smul 5 (1, 2, 3) = (5, 10, 15) ∧
    (modW (K := Rat) (G := Rat)).zero = (0, 0, 0) ∧
    form (1, 2, 3, 4) (0, 0, 1, 0) (0, 1, 0, 0) (9 : Rat) (7, 7, 7, 7) ((1, 10, 100, 1000) : V Rat) = (4321, 100, 90) := by
  decide +kernel

/-- The slots of each class for values drawn from 2 and 5, and its public key and key record. -/
theorem class_slots :
    let B (m h : Rat) := m + h
    let u : List Rat := [2, 5]
    (let C := bbCls u (10 : Rat) ptQ (4 : Rat) B
     outcomes (C.slot 3) = [((), 2, 6, 0, 0), ((), 5, 15, 0, 0)] ∧ C.pk 3 = 30 ∧ C.kval 3 = (3, 0, 0, 0)) ∧
    (let C := bbsCls u (10 : Rat) ptQ fun m h s : Rat => m + h * s
     (outcomes (C.slot 3)).map (·.2) = [(2, 6, 2, 2), (5, 15, 2, 2), (2, 6, 2, 5), (5, 15, 2, 5), (2, 6, 5, 2), (5, 15, 5, 2), (2, 6, 5, 5),
       (5, 15, 5, 5)] ∧ C.pk 3 = 30 ∧ C.kval 3 = (3, 0, 0, 0)) ∧
    (outcomes ((bbsTwoCls u (10 : Rat) ptQ B).slot 3)).map (·.2) = [(2, 6, 2, 0), (5, 15, 2, 0), (2, 6, 5, 0), (5, 15, 5, 0)] ∧
    (outcomes ((bbsOneCls u (10 : Rat) ptQ B).slot 3)).map (·.2) = [(2, 0, 1 / 5, 0), (5, 0, 1 / 8, 0)] ∧
    (let C := bbFullCls u (10 : Rat) ptQ (4 : Rat) B
     (outcomes (C.slot (3, 6))).map (·.2) = [(2, 2, 30, 0), (2, 5, 75, 0), (5, 2, 66, 0), (5, 5, 165, 0)] ∧
       outcomes C.gen = [(2, 2), (2, 5), (5, 2), (5, 5)] ∧ C.pk (3, 6) = (30, 60) ∧ C.kval (3, 6) = (3, 6, 0, 0)) ∧
    (let C := ecdsaSeed u (10 : Rat) (· + 1) ptQ (id : Rat → Rat)
     outcomes (C.slot 3) = [(20, 2, 2, 4, 6), (20, 2, 5, 10, 15), (20, 5, 2, 4, 6), (20, 5, 5, 10, 15), (50, 2, 2, 10, 6), (50, 2, 5, 25, 15),
       (50, 5, 2, 10, 6), (50, 5, 5, 25, 15)] ∧ C.pk 3 = 30 ∧ C.kval 3 = (3, 0, 0, 0)) ∧
    let F := bbsPre (Pt := Unit) u (10 : Rat) ptQ B
    outcomes F.gen = [(2, 0, 0, 0), (5, 0, 0, 0)] ∧ outcomes (F.pre (3, 9, 9, 9)) = [(2, 2, 6, 2, 0), (2, 5, 15, 2, 0), (5, 2, 6, 5, 0), (5, 5, 15, 5, 0)] ∧
      F.pub (3, 9, 9, 9) = .key 30 ∧ F.fin (3, 9, 9, 9) 2 (0, 0, 0, 0) 8 = .ask () fun h => .ret ((3 + 2 : Rat)⁻¹ * (8 + h), 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, congrArg Pub.key ?_, rfl⟩ <;> decide +kernel

/-- Keys and nonces that have to be invertible leave out 0, and so do the exponents θ with x + θ = 0 and the nonces with r = 0 or s = 0. -/
theorem class_nonzero :
    let B (m h : Rat) := m + h
    (let C := ecdsaLate [0, 2] (10 : Rat) (· + 1) ptQ (id : Rat → Rat)
     outcomes C.gen = [2] ∧ outcomes (C.slot 3) = [((), 2, 1 / 2, 3 / 2, 0)] ∧ C.pk 3 = 30 ∧ C.kval 3 = (3, 0, 0, 0)) ∧
    outcomes (ecdsaSeed [0, 2] (10 : Rat) (· + 1) ptQ (id : Rat → Rat)).gen = [2] ∧
    outcomes (bbStdCls [0, 2, 5] (10 : Rat) ptQ (4 : Rat) B).gen = [(2, 2), (2, 5), (5, 2), (5, 5)] ∧
    outcomes ((bbsInvCls (K := Rat) [-3, 0, 3] (10 : Rat) ptQ B).slot 3) = [((), 0, 0, 1 / 3, 0), ((), 3, 0, 1 / 6, 0)] ∧
    good [0, 1, 2, 3] (10 : Rat) (· - 10) 3 (-30) = [(3 : Rat)] := by
  simp only [ecdsaLate, ecdsaSeed, bbStdCls, bbsInvCls, good, nz, having, ne_eq, decide_not, Bool.decide_and, decide_inst]
  decide +kernel

/-- The values that open on a slot, for the input 8 and the answer 5 of H. Places that a class leaves empty hold 7 and are not read. -/
theorem class_values :
    let B (m h : Rat) := m + h
    (ecdsaLate [] (10 : Rat) (· + 1) ptQ id).go 3 ((), 2, 1 / 2, 3 / 2, 7) 8 5 9 [] = [(0, 0, 20), (34, 0, 0)] ∧
    (ecdsaSeed [] (10 : Rat) (· + 1) ptQ id).go 3 (20, 4, 11, 22, 33) 8 5 9 [] = [(4, 0, 0), (66, 2068, 0)] ∧
    (bbCls [] (10 : Rat) ptQ (4 : Rat) B).go 3 ((), 2, 6, 7, 7) 8 5 9 [] = [(32, 0, 8)] ∧
    (bbFullCls [] (10 : Rat) ptQ (4 : Rat) B).go (3, 6) ((), 2, 5, 75, 7) 8 5 9 [] = [(2, 140, 20)] ∧
    (bbsCls [] (10 : Rat) ptQ fun m h s : Rat => m + h * s).go 3 ((), 2, 6, 11, 4) 8 5 9 [] = [(11, 4, 0), (28, 0, 56)] ∧
    (bbsOne (K := Rat) [] (10 : Rat) ptQ B 100).go 3 ((), 2, 4, 1 / 5, 4 / 5) 8 5 9 [] = [(2, 4, 413 / 5)] ∧
    bbOut [((32 : Rat), 9, (8 : Rat))] = 1 / 4 ∧ bbsOut [((11 : Rat), 4, (0 : Rat)), (28, 9, 56)] = (2, 11) ∧
      bbsOut [((2 : Rat), 4, (7 : Rat))] = (7, 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The programs on presignatures are for one use and read the key record and record 2 for slot 1. The masked form has slots below n only. -/
theorem presignature_programs :
    slotOne (ecdsaP (K := Rat) (· + 1) ptQ id) (fun g => if g = 2 then (1 / 2, 3 / 2) else (7, 7)) = (true, [0, 2], some [4], 0, [[34]]) ∧
    slotOne (ecdsaM (K := Rat) (· + 1) ptQ id 2) (fun g => if g = 2 then ((1 / 2, 3 / 2), 4) else ((7, 7), 7)) =
      (true, [0, 2], some [4], 0, [[0, 13 / 2, 55 / 2]]) ∧
    (ecdsaM (Pt := Nat) (G := Rat) (· + 1) ptQ (id : Rat → Rat) 2).W 2 [.key 30, .slot [4] 20] = none ∧
    slotOne (bbsP (K := Rat) ptQ fun m h : Rat => m + h) (fun g => if g = 2 then (2, 6, 7, 7) else (9, 9, 9, 9)) =
      (true, [0, 2], some [4], (0, 0, 0), [[(46, 0, 26)]]) := by
  simp only [Prod.ext_iff]; decide +kernel

/-- Values made from an output: a signature split in two, the masked pair of BBS, and for ECDSA with a seed the pair (t, t s),
with 0 where the public data show k + δ = 0 or h + r x = 0. -/
theorem from_outputs :
    let L := seedBehind (Pt := Unit) [2] (10 : Rat) (· + 1) ptQ (id : Rat → Rat)
    (under5 ((extM (Pt := Unit) (G := Rat) [2, 5] (.key 0) 0 () (34 : Rat)).bind (simM (Pt := Unit) (G := Rat) 0 [] ())) = [[0, 2, 32], [0, 5, 29]]) ∧
    (under5 (bbsSim (Pt := Unit) (K := Rat) [2] (10 : Rat) ptQ (fun m h : Rat => m + h) 0 [.key 30] 8 (4, 11)) = [[(2, 0, 8)]] ∧
      under5 (bbsSim (Pt := Unit) (K := Rat) [2] (10 : Rat) ptQ (fun m h : Rat => m + h) 0 [.key 30] 8 (0, -3)) = [[(0, 0, 26)]]) ∧
    (under5 (L.fake (30 : Rat) 20 8 (4, 6)) = [[(4, 0, 0), (2, 12, 0)]] ∧ under5 (L.fake (30 : Rat) 20 8 (-2, 0)) = [[(-2, 0, 0), (0, 2, 0)]] ∧
      under5 (L.fake (-50 : Rat) 20 8 (-2, 0)) = [[(-2, 0, 0), (0, 0, 0)]]) ∧
    outcomes ((seedBehind (Pt := Unit) [2, 5] (10 : Rat) (· + 1) ptQ (id : Rat → Rat)).ext 3 (70, 7)) =
      [(2, 2, 14, 6), (2, 5, 35, 15), (5, 2, 14, 6), (5, 5, 35, 15)] := by
  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩ <;>
    simp only [bbsSim, seedBehind, fakeInv, ne_eq, ite_not, ite_inst] <;> decide +kernel

/-- A list of the field has each element once, the fibres of conv (k g) are counted over nonzero nonces, and quotients round up. -/
theorem counts : (Inv.All ([0, 1, 2, 3, 4, 5, 6] : List (Zp 7)) ∧ ¬ Inv.All ([0, 1, 2, 3, 4, 5] : List (Zp 7)) ∧
      ¬ Inv.All ([0, 1, 2, 3, 4, 5, 6, 6] : List (Zp 7))) ∧
    (Fibres [0, 1, -1, 2] (1 : Rat) (fun R : Rat => R * R) 2 ∧ ¬ Fibres [0, 1, -1, 2] (1 : Rat) (fun R : Rat => R * R) 1 ∧
      slotErr ([0, 1, -1, 2] : List Rat) 2 = 2 / 3) ∧ [ceilDiv 14 7, ceilDiv 15 7, ceilDiv 13 7, ceilDiv 0 7] = [2, 3, 2, 0] := by
  refine ⟨⟨⟨by decide, (by decide : ∀ x : Fin 7, x ∈ [0, 1, 2, 3, 4, 5, 6])⟩, fun h => absurd (h.mem 6) (by decide),
    fun h => absurd h.nodup (by decide)⟩, ⟨fun c => ?_, fun h => ?_, ?_⟩, by decide⟩
  · have : nz ([0, 1, -1, 2] : List Rat) = [1, -1, 2] := by simp only [nz, ne_eq, decide_not, decide_inst]; decide +kernel
    simp only [this, Mod.smul, List.filter]; repeat' split
    all_goals grind
  · have := h 1; revert this; simp only [nz, ne_eq, decide_not, decide_inst]; decide +kernel
  · simp only [slotErr, nz, ne_eq, decide_not, decide_inst]; decide +kernel

end Frm.Test
