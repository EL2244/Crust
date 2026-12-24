import Frm.TestStd
import Frm.SumProd
import Frm.SumRuns
import Frm.SumPrePlain
import Frm.SumSeed
/-! Tests of small parts of the results on sums (products of records, kinds of steps, masks beside keys and the sets for seeds). -/
namespace Frm.Test.SumParts
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Sum

private theorem shape {G : List Nat} {f : (Nat → Int) → Int} (h : Quad Int G f) :
    (∀ a b, (∀ g ∈ G, a g = b g) → f a = f b) ∧ G ≠ [] ∧ ∀ v, f (fun g => 3 * v g) + 3 * f v = 3 * f fun g => 2 * v g := by
  obtain ⟨φ, β, g, g', l, h1, h2, m, m', rfl⟩ := h
  refine ⟨fun a b e => by simp only [l.reads a b e, e g m, e g' m'], List.ne_nil_of_mem m, fun v => ?_⟩
  have s (r : Int) : φ (fun g => (1 + r) * v g) = φ v + r * φ v := (congrArg φ (funext fun g => by show _ = v g + r * v g; grind)).trans (l.lin v v r)
  have t (r : Int) : β ((1 + r) * v g) ((1 + r) * v g') = (1 + r) * ((1 + r) * β (v g) (v g')) := by
    have a : β (v g + r * v g) (v g' + r * v g') = β (v g) (v g' + r * v g') + r * β (v g) (v g' + r * v g') := h1 _ _ _ _
    have b : β (v g) (v g' + r * v g') = β (v g) (v g') + r * β (v g) (v g') := h2 _ _ _ _
    rw [show (1 + r) * v g = v g + r * v g by grind, show (1 + r) * v g' = v g' + r * v g' by grind, a, b]; grind
  have := s 1; have := s 2; have := t 1; have := t 2
  simp only [Int.reduceAdd] at *; omega

/-- A linear map plus a product of two named records is admitted. Constants, cubes, other records and empty lists of records are not. -/
theorem quad_sides : Quad Int [1, 2] (fun v : Nat → Int => v 1 + 2 * v 2 + v 1 * v 2) ∧ Quad Int [1] (fun v : Nat → Int => v 1 + v 1 * v 1) ∧
    ¬ Quad Int [1] (fun v : Nat → Int => v 1 + 1) ∧ ¬ Quad Int [1, 2] (fun v : Nat → Int => v 1 * v 1 * v 2) ∧
    ¬ Quad Int [1, 2] (fun v : Nat → Int => v 1 * (v 2 * v 2)) ∧ ¬ Quad Int [1] (fun v : Nat → Int => v 1 * v 2) ∧
    ¬ Quad Int [1] (fun v : Nat → Int => v 2 * v 1) ∧ ¬ Quad Int [] fun _ : Nat → Int => (0 : Int) := by
  have m : (∀ y : Int, Hom Int (· * y)) ∧ ∀ x : Int, Hom Int (x * ·) :=
    ⟨fun y a b r => show (a + r * b) * y = a * y + r * (b * y) by grind, fun x a b r => show x * (a + r * b) = x * a + r * (x * b) by grind⟩
  refine ⟨⟨_, (· * ·), 1, 2, lin_sides.1, m.1, m.2, by simp, by simp, rfl⟩,
    ⟨(· 1), (· * ·), 1, 1, ⟨fun _ _ _ => rfl, fun _ _ h => h 1 (by simp)⟩, m.1, m.2, by simp, by simp, rfl⟩,
    fun h => absurd ((shape h).2.2 fun _ => 0) (by decide), fun h => absurd ((shape h).2.2 fun _ => 1) (by decide),
    fun h => absurd ((shape h).2.2 fun _ => 1) (by decide), fun h => absurd ((shape h).1 (↑·) (fun _ => 1) (by simp)) (by decide),
    fun h => absurd ((shape h).1 (↑·) (fun _ => 1) (by simp)) (by decide), fun h => (shape h).2.1 rfl⟩

/-- The kinds of the first steps, and lists in which the claimed second value is or is not the sum of the earlier ones plus 1. -/
theorem kinds : [1, 2, 3].map first = [.sum, .gated, .gated] ∧ [1, 2, 3].map twoSums = [.sum, .sum, .gated] ∧
    let K := Kept (fun n => if n = 2 then .silent else .sum) fun l : List Nat => l.sum + 1
    K [4, 5, 0] ∧ K [4] ∧ ¬ K [4, 6, 11] := by
  refine ⟨by decide, by decide, fun k v h e => ?_, fun k v h e => ?_, fun h => absurd (h 1 6 rfl rfl) (by decide)⟩ <;>
    cases show k = 1 by simpa using e
  · cases h; rfl
  · cases h

/-- A mask is drawn beside the key and beside each presignature, and public data and leaves do not read it. -/
theorem padded :
    let F := padTwo two' (unif [1, 2]) fun _ _ _ _ => (.ret 0 : Prog Nat Nat Nat)
    F.gen.atoms = [((5, 1), 1 / 2), ((5, 2), 1 / 2)] ∧ F.pub (5, 1) = 6 ∧ (F.pre (5, 9)).atoms = [((5, 105, 1), 1 / 2), ((5, 105, 2), 1 / 2)] ∧
      F.leaf 3 (5, 9) = (8, 9) ∧ (padAlg (bit 3) (unif [1, 2])).pub (5, 1) = 6 ∧
      (((padAlg (bit 3) (unif [1, 2])).eval (5, 1) 0).out ⟨Unit, .pure (), fun _ x => .pure (x, ())⟩).atoms = [(8, 1)] := by
  decide +kernel

/-- The simulator extends the output by the public key, the public part, the input and a value of H, and stops on an unknown name. -/
theorem extSim_run : Says ((extSim fun y p m o => .ask m fun h => .ret (o ++ [y, p, m, h])).on (Pre.preRes two' pol [7]))
    [adv .pub (.pub 6), adv (.give 3) .unit, hon (.key 3) (.key (some 6)), adv (.pre 2) (.part 7), adv (.pre 1) (.part 6), hon (.approve (3, 8, none)) .unit,
     hon (.approve (4, 8, none)) .unit, adv .appr (.appr [(4, 8, none), (3, 8, none)]), stops (.fin 3 8), adv (.hash 1) (.y 7),
     adv (.fin 2 8) (.out [5, 7, 107, 8, 7, 6, 7, 8, 7])] := by
  steps [Simu.on, extSim, Pre.liftH, Pre.getAppr, Pre.getPub, Pre.preRes, two', pol, lazy, look, E_one, Pol.Signed, Pol.Gate, Approved]

/-- The hidden value is drawn once and enters each record beside its number. -/
theorem withMask_run : answers (withMask drift (unif [100, 200]) fun u g x => u + g + x).sys [.inl (3, 1), .inl (1, 2), .inr (), .inl (3, 2)] =
    [([.inl (some (1, 111)), .inl none, .inr 2, .inl (some (4, 124))], 1 / 2), ([.inl (some (1, 211)), .inl none, .inr 2, .inl (some (4, 224))], 1 / 2)] := by
  decide +kernel

/-- The mask of slot a lies in record 2 a + 2, sets have 2 deg + 1 members of one committee, and all functions on two points are listed. -/
theorem seeds {D : Dist (Covers (Zp 7) (4 + 1) 1)} (h : Flat (Zp 7) D) :
    let x (a : Nat) (W G : List Nat) : GReq Nat (Lab Nat Nat) (Zp 7) (Zp 7) := ⟨⟨(a, 0, 2), W, G, fun _ => 0⟩, [], true⟩
    let S := seedSets (In := Nat) 4 1 (fun _ => [1, 2, 3]) h .zero
    (S (x 1 [1, 2, 3] [4]) ∧ ¬ S (x 1 [1, 2, 3] [3]) ∧ ¬ S (x 2 [1, 2, 3] [6]) ∧ ¬ S { x 1 [1, 2] [4] with gate := false }) ∧
      (seedSh 1 (fun _ : Nat => (1 : Zp 7)) (fun _ => 1) []).com 5 = 0 ∧
      (@univ _ (finFun (Fin 2) 2)).map (fun f => (f 0, f 1)) = [(0, 0), (0, 1), (1, 0), (1, 1)] := by
  refine ⟨?_, rfl, by decide⟩
  simp [seedSets, GateSets, seedRec, finCover, fieldCover, errs]
  exact ⟨fun _ => 0, trivial⟩

end Frm.Test.SumParts
