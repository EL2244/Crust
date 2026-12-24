import Frm.TestStd
import Frm.AdCost
import Frm.AdFixSrc
/-! Tests of the forgery game with adaptive corruptions, of its costs and of the sources whose values are fixed at the start. -/
namespace Frm.Test.AdGame
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ad

/-- The scheme as an oracle, under the corrupt set of the moment. -/
noncomputable def algA (once : Bool) := Fam.dyn ⟨_, (alg.res pol once [3, 4]).init, fun c => (alg.res (Ad.pol pol.ok c) once [3, 4]).hon,
  fun c => (alg.res (Ad.pol pol.ok c) once [3, 4]).adv⟩ fun _ => True

/-- For one-time slots the parties corrupted by the end need not have approved. For reusable slots one approval from the allowed set counts,
also of a party corrupted later. -/
theorem excused : Excused pol.ok true ([(3, 8, none)], [4, 9]) 8 ∧ ¬ Excused pol.ok true ([(3, 8, none)], [4]) 8 ∧
    ¬ Excused pol.ok true ([(3, 8, none)], [4, 9]) 6 ∧ Excused pol.ok false ([(3, 8, none)], [3]) 8 ∧
    ¬ Excused pol.ok false ([(5, 8, none), (3, 6, none)], [3, 4, 9]) 8 := by
  simp [Excused, Ad.pol, mem, Test.pol, Pol.Signed, Pol.Gate, Approved]

/-- A forgery counts if the named party has the key, the verifier accepts with the same H, and the input is not excused. An approval given after
the corruption of its party does not excuse. -/
theorem forgeA_values :
    let T (i m : Nat) : GP Nat Nat Nat Nat Nat (FA Nat Nat Nat ⊕ Unit) (FC Nat Nat Nat (Nat × Nat × Nat) Nat ⊕ List Nat) (Nat × Nat × Nat × Nat × Nat) :=
      .ask (.inr (.inl (.give 3))) fun _ => .ask (.inl (.inl (.approve (3, 8, none)))) fun _ => .ask (.inl (.inl (.approve (4, 10, none)))) fun _ =>
        .ask (.inl (.inr 4)) fun _ => .ask (.inl (.inl (.approve (4, 11, none)))) fun _ => .ask (.inl (.inl (.approve (3, 12, none)))) fun _ =>
          .ask (.inl (.inr 9)) fun _ => .ask (.inr (.inl (.eval 8))) fun a => match a with | .inr (.inl (.out o)) => .ret (i, m, o) | _ => Prog.fail
    ([7, 8, 9, 10, 11, 12].map fun m => forgeA pol.ok false vf (algA false) (T 3 m)) = [0, 0, 1, 0, 1, 0] ∧
      ([7, 8, 9, 10, 11, 12].map fun m => forgeA pol.ok true vf (algA true) (T 3 m)) = [0, 0, 1, 1, 1, 0] ∧
      forgeA pol.ok false vf (algA false) (T 4 9) = 0 ∧
      forgeA pol.ok false vf (algA false) (.ask (.inr (.inl (.give 3))) fun _ => .ret (3, 2, 5, 2, 3)) = 1 / 2 := by
  unfolds [forgeA, noteA, nxt, hashA, Excused, algA, Fam.dyn, Ad.pol, mem, vf, Alg.res, alg, Test.pol, lazy, look, Pol.Signed, Pol.Gate, Approved]
  decide +kernel

/-- Calls of H cost h at either interface, an activation of a party costs a, and the other calls are free. -/
theorem costs : ([.inl (.inl (.hash 0)), .inl (.inl (.key 0)), .inl (.inr 0), .inr (.inl (.inl (0, .next 0 0))), .inr (.inl (.inr 0)),
    .inr (.inr (.inl ())), .inr (.inr (.inr 0))].map (tCost (Pt := Nat) (In := Nat) (HX := Nat) (Sl := Nat) (A' := Unit) 2 5)) = [2, 0, 0, 5, 0, 0, 2] :=
  rfl

/-- A source on a counter. A read adds a and returns the counter plus b, and a call of the adversary adds c. -/
def ticks (a b c : Nat) : Src Nat Nat Nat Unit Unit :=
  ⟨Nat, .pure 0, fun t q => .pure (if q.1 = 0 then none else some (0, t + q.2 + b), t + a), fun t _ => .pure ((), t + c)⟩

/-- Values are fixed if no read changes them, a read returns them, and no call of the adversary changes them. -/
theorem fixed_sides : Fixed (ticks 0 0 0) (fun t : Nat => (t + ·)) ∧
    ¬ Fixed (ticks 1 0 0) (fun t : Nat => (t + ·)) ∧ ¬ Fixed (ticks 0 1 0) (fun t : Nat => (t + ·)) ∧ ¬ Fixed (ticks 0 0 1) fun t : Nat => (t + ·) := by
  have s : ∀ {α : Type} (x : α), (Dist.pure x).Supp x := fun x => ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩
  refine ⟨⟨fun t q r h => ?_, fun t q r h => ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases supp_pure h; exact ⟨rfl, fun z e => by dsimp only at e; split at e <;> cases e; rfl⟩
  · cases supp_pure h; rfl
  · exact nomatch congrFun (h.hon (0 : Nat) (0, 0) _ (s _)).1 0
  · exact nomatch (h.hon (0 : Nat) (1, 0) _ (s _)).2 _ rfl
  · exact nomatch congrFun (h.adv (0 : Nat) () _ (s _)) 0

/-- The key goes to the parties named, and each of n records is named once and goes to members of its set. -/
theorem stdEarly_run : Says (stdEarly (.pure 5) Sum.inl (fun k => .pure (k + 10)) Sum.inr 2)
    [hon (3, 0) none, adv .pub (.inl (.inl 5)), adv (.give 3) (.inr true), adv (.give 4) (.inr true), hon (3, 0) (some (.inl 5, 5)), hon (5, 0) none,
     adv (.hand 1 3) (.inr false), hon (3, 2) none, adv (.new 2 [3]) (.inr false), adv (.new 1 [3, 4]) (.inr true), adv (.new 1 [5]) (.inr false),
     hon (3, 2) none, adv (.hand 1 5) (.inr false), adv (.hand 0 3) (.inr false), adv (.hand 1 3) (.inr true), hon (4, 2) none, hon (3, 1) none,
     adv (.new 0 [6]) (.inr true), adv (.hand 1 4) (.inr true), hon (3, 2) (some (.inr [3, 4], 15)), hon (4, 0) (some (.inl 5, 5)),
     hon (5, 2) none] := by
  steps [stdEarly, prodF, setAt, List.range, List.range.loop]

/-- The same with public parts, which show when the set is named. -/
theorem preEarly_run : Says (preEarly two' (fun W p => W.length + 10 * p) 2)
    [hon (3, 0) none, adv .pub (.pub 6), adv (.give 3) (.bit true), adv (.give 4) (.bit true), hon (3, 0) (some (6, 5)), hon (5, 0) none,
     adv (.hand 1 3) (.bit false), hon (3, 2) none, adv (.new 2 [3]) (.part none), adv (.hand 2 3) (.bit false), adv (.new 1 [3, 4]) (.part (some 6)), adv (.new 1 [5]) (.part none),
     hon (3, 2) none, adv (.hand 1 5) (.bit false), adv (.hand 0 3) (.bit false), adv (.hand 1 3) (.bit true), hon (4, 2) none, hon (3, 1) none,
     adv (.new 0 [6]) (.part (some 5)), adv (.hand 1 4) (.bit true), hon (3, 2) (some (62, 106)), hon (4, 0) (some (6, 5)), hon (5, 2) none] := by
  steps [preEarly, two', prodF, setAt, List.range, List.range.loop]

/-- The presignatures are drawn independently, and the table of values lists the key and then the presignatures. -/
theorem early_values (G : List Nat → Rat) :
    ((stdEarly (Pt := Nat) (unif [1, 2]) id (fun k => unif [k + 10, k + 20]) List.length 2).init.E fun s => G ([0, 1, 2].map (stdVal s))) =
      ((unif [1, 2]).E fun k => (unif [k + 10, k + 20]).E fun a => (unif [k + 10, k + 20]).E fun b => G [k, a, b]) ∧
    ((preEarly (Pt := Nat) two' (fun _ p => p) 2).init.E fun s => G ([0, 1, 2].map (preVal s))) = G [5, 105, 106] ∧
    [0, 1, 2, 3].map (sigVal (K := Int) ({ x := 5, ks := [7, 8] } : Sig.SSt Nat Int)) = [5, 7, 8, 0] := by
  refine ⟨?_, ?_, rfl⟩ <;> unfolds [stdEarly, stdVal, preEarly, preVal, two', prodF, setAt, List.range, List.range.loop]

end Frm.Test.AdGame
