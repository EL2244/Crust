import Frm.TestInv
import Frm.AbbSlots
import Frm.InvStored
/-! Tests of the source of the inversion class, of runs on the arithmetic black box and of the conditions on them. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Inv

private theorem E_two {α : Type} (a b : α) (f : α → Rat) : (unif [a, b]).E f = (f a + f b) / 2 := by
  simp only [E, unif, List.map, Skel.lsum, List.length]; grind

/-- The set of each of the n slots is named once, and a slot goes only to members of its set. -/
theorem cls_src : Says (cls.src (Pt := Nat) 2)
    [hon (3, 0) none, adv .pub (.pk 105), adv (.give 3) (.bit true), hon (3, 0) (some (.key 105, 10)), hon (4, 0) none,
     adv (.hand 1 3) (.bit false), adv (.new 2 [3]) (.bit false), adv (.hand 2 3) (.bit false), adv (.new 1 [3, 4]) (.sp 6),
     adv (.new 1 [5]) (.bit false), hon (3, 2) none, adv (.hand 1 5) (.bit false), adv (.hand 0 3) (.bit false), adv (.hand 1 3) (.bit true),
     hon (3, 2) (some (.slot [3, 4] 6, 15)), hon (4, 2) none, hon (5, 2) none, hon (3, 1) none] := by
  steps [Cls.src, Cls.slots, ans, cls, prodF, List.range, List.range.loop, setAt]

/-- The program of slot 1 applies the maps of the class to the key in record 0 and the slot in record 2. -/
theorem cls_prg : Std.trace (cls.prg (Pt := Nat)) 1 [.key 105, .slot [3] 6] 8 (fun g => 10 ^ g) 5 [] =
    .ask 9 fun h => .ask 9 fun h' => .ask 9 fun _ => .ret [206, 320 + h'] := by
  simp +decide [Std.trace, Std.hbind, Cls.prg, cls]

/-- The key comes from gen, a slot holds a value from l, and it opens as it is. -/
def plainCls (gen : Dist Nat) (l : Nat → List Nat) : Cls Nat Nat Unit Nat Nat Nat Nat Nat :=
  ⟨gen, (· + 100), id, fun k => (unif (l k)).map ((), ·), (), 0, 0, id,
    fun _ _ _ _ vs => match vs with | [] => some fun _ x => x | _ => none, 1, fun _ _ _ _ vs h => by match vs, h with | _ :: _, _ => rfl⟩
/-- Coins w from draw, the relation k + w, the test that it is even, and the output w + 10 z. -/
def rnd (x : Nat) (draw sim : Dist Nat) : Round (plainCls (.pure 5) fun _ => [x]) Nat Nat :=
  ⟨draw, 0, 0, (· + ·), (· % 2 = 0), fun w z => w + 10 * z, sim⟩

/-- A run shows its true value. Its slot is handed out only if the adversary's first choice was that value and it passes the test. -/
theorem round_box : Says ((rnd 0 (.pure 1) .zero).box (Pt := Nat) 3)
    [adv (.reveal 2) (.vals 6), adv (.reveal 3) (.bit false), adv (.src .pub) (.src (.pk 105)), adv (.src (.new 0 [3])) (.src (.sp ())),
     adv (.src (.new 1 [3])) (.src (.sp ())), adv (.src (.hand 0 3)) (.bit false), adv (.fix 0 6) (.bit true), adv (.fix 0 7) (.bit false),
     adv (.fix 1 8) (.bit true), adv (.fix 1 6) (.bit false), adv (.src (.hand 1 3)) (.bit false), hon (3, 1) none,
     adv (.src (.hand 0 4)) (.src (.bit false)), adv (.src (.hand 0 3)) (.src (.bit true)), hon (3, 1) (some (.slot [3] (), 61)), hon (3, 2) none,
     adv (.fix 2 6) (.bit true), adv (.src (.hand 2 3)) (.src (.bit false)), adv (.fix 3 5) (.bit true), adv (.src (.hand 3 3)) (.bit false)] ∧
    Says ((rnd 0 (.pure 2) .zero).box (Pt := Nat) 1)
      [adv (.src (.new 0 [3])) (.src (.sp ())), adv (.fix 0 7) (.bit true), adv (.src (.hand 0 3)) (.bit false), hon (3, 1) none] := by
  constructor <;> steps [Round.box, Round.wrapSrc, Round.own, Cls.src, ans, rnd, plainCls, prodF, List.range, List.range.loop, setAt]

/-- The simulator shows its own values for the n runs, and passes a slot on under the same rule. -/
theorem round_simu : Says (((rnd 61 .zero (.pure 6)).simu (Pt := Nat) 1).on ((plainCls (.pure 5) fun _ => [61]).src 1))
    [adv (.reveal 0) (.vals 6), adv (.reveal 1) (.bit false), adv (.src (.new 0 [3])) (.src (.sp ())), adv (.src (.hand 0 3)) (.bit false),
     adv (.fix 0 6) (.bit true), adv (.fix 0 6) (.bit false), adv (.src (.hand 0 3)) (.src (.bit true)), hon (3, 1) (some (.slot [3] (), 61)),
     adv (.fix 1 0) (.bit true), adv (.src (.hand 1 3)) (.bit false)] := by
  steps [Simu.on, Round.simu, Round.act, Round.zs, Round.own, Cls.src, Cls.slots, ans, rnd, plainCls, prodF, List.range, List.range.loop, setAt, E_one]

/-- Coins, opened value and slot are related if the value is the true one and, where it passes the test, the slot holds the outputs. -/
theorem round_rel : let B := rnd 0 .zero .zero
    B.Rel 5 1 6 ((), 61) ∧ ¬ B.Rel 5 1 6 ((), 62) ∧ B.Rel 5 2 7 ((), 0) ∧ B.Rel 5 2 7 ((), 72) ∧ ¬ B.Rel 5 1 8 ((), 81) ∧ ¬ B.Rel 5 1 7 ((), 0) := by
  simp [Round.Rel, rnd]

/-- The coupling holds for the right law of opened values and slot, and where no coins are drawn. It fails for another law or slot. -/
theorem round_couples :
    let B (x : Nat) (draw sim : Dist Nat) : Round (plainCls (.pure 5) fun _ => [x]) Nat Nat := { rnd x draw sim with sh := fun _ w => 5 + w }
    (B 61 (unif [0, 1]) (unif [5, 6])).Couples ∧ (B 0 .zero (.pure 0)).Couples ∧ ¬ (B 61 (unif [0, 1]) (.pure 5)).Couples ∧
      ¬ (B 62 (unif [0, 1]) (unif [5, 6])).Couples := by
  refine ⟨fun k f f' _ h => ?_, fun k f f' h _ => ?_, fun h => ?_, fun h => ?_⟩
  · have := h 0 5 ((), 61) (by simp [Round.Rel, rnd]); have := h 1 6 ((), 61) (by simp [Round.Rel, rnd])
    simp only [rnd, plainCls, E_map, E_one, E_two]; grind
  · simpa [rnd, plainCls, E_one] using h 0 ((), 0)
  · refine absurd (h 0 (fun w => ind (w == 1)) (fun z _ => ind (z == 6)) (fun _ _ => ind_nonneg _) ?_) (by decide +kernel)
    rintro w z x ⟨rfl, -⟩
    exact le_of_eq' (congrArg ind (by simp only [rnd]; grind))
  · refine absurd (h 0 (fun w => ind (w == 1)) (fun _ x => ind (x.2 == 61)) (fun _ _ => ind_nonneg _) fun w z x ⟨e, r⟩ => ?_) (by decide +kernel)
    by_cases c : w = 1
    · subst c e; rw [r rfl]; decide +kernel
    · rw [beq_false_of_ne c]; exact ind_nonneg _

/-- The opened value has to be close to the one made from the output, for the keys that can be generated and for no other. -/
theorem plain_hides :
    let L (gen : Dist Nat) : Plain (plainCls gen fun k => [5, k]) Nat := ⟨fun _ _ _ => .pure 2, fun _ _ _ o => .pure [o + 3]⟩
    (L (.pure 5)).Hides 0 ∧ ¬ (L (.pure 6)).Hides (1 / 3) ∧ (L (.pure 6)).Hides (1 / 2) := by
  refine ⟨fun k hk m h g hg => ?_, fun h => ?_, fun k hk m h g hg => ?_⟩
  · cases supp_pure hk; simp only [plainCls, Cls.go, E_map, E_bind, E_pure, E_two]; grind
  · exact absurd (h 6 ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩ 0 0 (fun l => ind (l == [6])) fun _ => ⟨ind_nonneg _, ind_le_one _⟩)
      (by decide +kernel)
  · cases supp_pure hk; have := hg [5]; have := hg [6]
    simp only [plainCls, Cls.go, E_map, E_bind, E_pure, E_two]; grind

/-- The values that open in a run on the coins w, and the slot that the run gives. -/
def opened {Ky Pk X O Ω Z : Type} {D : Cls Ky Pk Unit Unit X O Unit Unit} (B : Round D Ω Z) (k : Ky) (w : Ω) : Z × X :=
  (B.sh k w, B.out w (B.sh k w))

/-- Runs over Z/7 give the slots of their classes: on the key x = 3 the pairs (ρ, ρ x) with their exponents, the inverse of x + θ,
and (k, 1/k, x/k) for ECDSA. -/
theorem rounds_values :
    let p (_ : Unit) := ()
    let B (_ _ : Unit) : Zp 7 := 1
    let u : List (Zp 7) := []
    opened (bbRound u (1 : Zp 7) p (1 : Zp 7) B) 3 (2, 4) = (2, 2, 6, 0, 0) ∧
    opened (bbsRound u (1 : Zp 7) p B) 3 (5, 2, 1) = (5, 2, 6, 5, 0) ∧
    opened (bbsPlusRound u (1 : Zp 7) p fun _ (_ : Unit) s => s) 3 (5, 4, 2, 3) = (3, 2, 6, 5, 4) ∧
    opened (bbFullRound u (1 : Zp 7) p (1 : Zp 7) B) (3, 6) (5, 2, 1, 4) = ((1, 6), 5, 2, 3, 0) ∧
    opened (bbsInvRound u (1 : Zp 7) p B) 3 (2, 4) = (6, 2, 0, 3, 0) ∧
    opened (ecdsaRound u (1 : Zp 7) id p fun _ : Unit => 0) 3 (2, 6, 1) = ((5, 3), 2, 4, 5, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The simulator draws opened products uniformly and independently. A product with a nonce is 0 if the nonce is. -/
theorem rounds_sim :
    let p (_ : Unit) := ()
    (bbFullRound (K := Zp 7) (HY := Unit) [1, 2] (1 : Zp 7) p (1 : Zp 7) fun _ _ => 1).sim.atoms =
      [((1, 1), 1 / 4), ((1, 2), 1 / 4), ((2, 1), 1 / 4), ((2, 2), 1 / 4)] ∧
    ∀ G, (ecdsaRound (K := Zp 7) [0, 2] (1 : Zp 7) id p fun _ : Unit => 0).sim.E G = (3 * G (0, 0) + 3 * G (0, 2) + G (2, 0) + G (2, 2)) / 8 ∧
      (ecdsaRound (K := Zp 7) [2] (1 : Zp 7) id p fun _ : Unit => 0).sim.E G = G (2, 2) ∧
      (bbsInvRound (K := Zp 7) [0, 2] (1 : Zp 7) p fun _ (_ : Unit) => (1 : Zp 7)).sim.E (G ⟨·, 0⟩) = (3 * G (0, 0) + G (2, 0)) / 4 ∧
      (bbsInvRound (K := Zp 7) [2] (1 : Zp 7) p fun _ (_ : Unit) => (1 : Zp 7)).sim.E (G ⟨·, 0⟩) = G (2, 0) := by
  refine ⟨by decide +kernel, fun G => ?_⟩
  simp +decide only [ecdsaRound, bbsInvRound, E_bind, E_map, E_one, E_two, if_true, if_false]; grind

end Frm.Test
