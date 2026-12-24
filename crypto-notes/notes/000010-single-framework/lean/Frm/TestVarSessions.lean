import Frm.TestProg
import Frm.ArrRunSumDef
import Frm.ArrRule
import Frm.LateNet
/-! Tests of openings behind a network that delivers, of the machine that runs entire sessions, and of the networks that run them. -/
namespace Frm.Test.Sessions
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Arr

/-- A quorum has two or more members. -/
def pair (_ V : List Nat) : Prop := 2 ≤ V.length

/-- A delivery needs a quorum of the set with an honest member, requests of all honest members, and room under the cap. -/
theorem fair_delivers :
    let r := req 0 [3, 4, 5, 9] [1]
    Says ((fair par pair (some 3)).on still)
      [hon (.opn 3 r) (.bit true), hon (.opn 3 (req 1 [3, 4, 5] [1])) (.bit true), stops (.inl (r, [3, 4])), stops (.inl (r, [3])),
       stops (.inl (r, [9, 9])), stops (.inl (req 1 [3, 4, 5] [1], [3, 9])), hon (.get 3 r) (.val none), adv (.inl (r, [3, 9])) (.inl 7713),
       hon (.get 3 r) (.val (some 7713)), hon (.get 9 r) (.val none), hon (.opn 4 r) (.bit true), hon (.opn 5 r) (.bit true),
       stops (.inl (r, [3, 4, 5])), adv (.inl (r, [4, 5])) (.inl 7713), hon (.get 4 r) (.val (some 7713)), hon (.get 3 r) (.val (some 7713)),
       stops (.inl (r, [3, 9]))] := by
  steps [fair, Within, honest, pair, box, still, par, req, readAll, read1, Cache.keep, Cache.val, BSt.Asked]

/-- A call for d steps on the input m of slot a, with the set 3, 4, 9. A claimed value is the sum of the earlier ones plus 98. -/
def ses (a m : Nat) (V : List Nat) (d : Nat) : Call Nat Nat Nat Nat Nat := ⟨a, [1, a + 1], m, [3, 4, 9], V, d, (·.sum + 98)⟩

/-- A session runs once, if an honest member takes part, the rule allows it, the members hold the records with the public data
named, the values pass the rule, and d + 1 deliveries to each honest member fit under the cap. -/
theorem auto_runs : Says (sessions (prg false) (· == 9) ⟨fun q l => (3, q.m, none) ∈ l, fun _ vs => vs ≠ [10, 106], some 20⟩ 77 [7] still)
    [hon (.key 0) (.key none), hon (.key 1) (.key (some 1)), hon (.hash 2) (.y 7), hon (.approve (3, 8, none)) .unit,
     hon (.approve (3, 6, none)) .unit, hon (.approve (3, 5, none)) .unit, hon (.approve (3, 4, none)) .unit,
     adv (.inl (ses 1 8 [3, 4, 9] 2)) (.inl [10, 108]), stops (.inl (ses 1 8 [3, 4, 9] 2)), stops (.inl (ses 1 7 [3] 2)),
     stops (.inl (ses 1 5 [9] 2)), stops (.inl (ses 1 5 [1, 3] 2)), stops (.inl (ses 1 5 [3, 1] 2)),
     stops (.inl { ses 1 5 [3] 2 with p := [1, 1] }), stops (.inl (ses 1 6 [3] 2)), stops (.inl (ses 1 5 [3, 4] 7)),
     adv (.inl (ses 1 5 [3, 4] 6)) (.inl [10, 105, 125]), stops (.inl (ses 1 8 [3, 4, 9] 2)), stops (.inl (ses 1 4 [3] 0))] := by
  steps [sessions, auto, ses, loadAll, readAll, read1, Within, honest, Std.trace, Std.hbind, pubs, oracle, lazy, look, E_one, still, prg, Cache.keep,
    Cache.val, Prg.name, HP.prog]

/-- A resource that notes each call and answers it by f. -/
def noting {A C : Type} (f : List (List Nat) → A → C × List Nat) : Res Unit Unit A C :=
  ⟨List (List Nat), .pure [], fun l _ => .pure ((), l), fun l q => .pure ((f l q).1, l ++ [(f l q).2])⟩
/-- Record g has the value 10 g + 3. -/
def vals (g : Nat) : Nat := 10 * g + 3
/-- A session of d steps on slot 1, a call that returns the notes, and a call of H. -/
def calls (V : List Nat) (d : Nat) : List (Unit ⊕ Call Nat Nat Nat Nat Nat ⊕ Unit ⊕ Nat) :=
  [.inr (.inl (ses 1 8 V d)), .inr (.inr (.inl ())), .inr (.inr (.inr 5))]
instance : DecidableEq (Unit ⊕ List Nat ⊕ List (List Nat) ⊕ Nat) := inferInstance
def got (vs : List Nat) (l : List (List Nat)) : List (List (Unit ⊕ List Nat ⊕ List (List Nat) ⊕ Nat) × Rat) :=
  [([.inr (.inl vs), .inr (.inr (.inl l)), .inr (.inr (.inr 7))], 1)]

/-- The network wakes the honest members (notes 0 and 1) and delivers each value to the set (note 2), the echo first on a one-time slot. -/
theorem echo_net :
    let R := noting fun l (q : Echo.NA Nat Nat Nat Nat Nat Nat Unit) => match q with
      | .inl (i, .begin ..) => (.inl (), [0, i]) | .inl (i, .next ..) => (.inl (), [1, i])
      | .inr (.inl (.inl (r, V))) => (.inr (.inl (.inl (r.fn vals))), 2 :: r.lab.2.2 :: V)
      | .inr (.inl (.inr _)) => (.inr (.inl (.inr l)), []) | .inr (.inr x) => (.inr (.inr 7), [x])
    answers ((Echo.net (prg true) pol.cor _ _).on R).sys (calls [] 1) =
      got [10] [[0, 3], [0, 4], [2, 0, 3, 4, 9], [8], [1, 3], [1, 4], [2, 1, 3, 4, 9]] ∧
    answers ((Echo.net (prg false) pol.cor _ _).on R).sys (calls [] 5) = got [10, 74, 94]
      [[8], [0, 3], [0, 4], [2, 1, 3, 4, 9], [1, 3], [1, 4], [2, 2, 3, 4, 9], [1, 3], [1, 4], [2, 3, 3, 4, 9], [1, 3], [1, 4]] := by
  dsimp only
  decide +kernel

/-- With quorums the network wakes process 0 of the honest members of the quorum and hands each value to it (note 3). -/
theorem late_net :
    let R := noting fun l (q : Late.NA Nat Nat Nat Nat Nat Nat Unit) => match q with
      | .inl (.act i n (.begin _ W _)) => (.inl (), 0 :: i :: n :: W) | .inl (.act i n (.next ..)) => (.inl (), [1, i, n])
      | .inl _ => (.inl (), [])
      | .inr (.inl (.inl d)) => (.inr (.inl (.inl ())), 3 :: d.flatMap fun x => [x.1, x.2.1, x.2.2.lab.2.2])
      | .inr (.inl (.inr (.inl (r, V)))) => (.inr (.inl (.inr (.inl (r.fn vals)))), 2 :: r.lab.2.2 :: V ++ r.W)
      | .inr (.inl (.inr (.inr _))) => (.inr (.inl (.inr (.inr l))), []) | .inr (.inr x) => (.inr (.inr 7), [x])
    answers ((Late.net (prg true) pol.cor _ _).on R).sys (calls [3, 9] 1) =
      got [10] [[0, 3, 0, 3, 4, 9], [2, 0, 3, 9, 3, 4, 9], [3, 3, 0, 0], [8], [1, 3, 0], [2, 1, 3, 9, 3, 4, 9], [3, 3, 0, 1]] ∧
    answers ((Late.net (prg false) pol.cor _ _).on R).sys (calls [3, 9] 5) = got [10, 74, 94]
      [[8], [0, 3, 0, 3, 4, 9], [2, 1, 3, 9, 3, 4, 9], [3, 3, 0, 1], [1, 3, 0], [2, 2, 3, 9, 3, 4, 9], [3, 3, 0, 2], [1, 3, 0],
        [2, 3, 3, 9, 3, 4, 9], [3, 3, 0, 3], [1, 3, 0]] := by
  dsimp only
  decide +kernel

/-- The second step is claimed and the third opens under the claims. -/
def kind : Nat → Sum.Kind | 2 => .silent | 3 => .gated | _ => .sum

/-- The coordinator takes a sum (note 2, with the claims so far) in each step but the claimed one, and reports each value (note 1). -/
theorem sum_net :
    let R := noting fun l (q : SumA Nat Nat Nat Nat Nat Nat Unit) => match q with
      | .inl (i, .begin ..) => (.inl (), [0, i]) | .inl (i, .report _ v) => (.inl (), [1, i, v])
      | .inr (.inl (.inl x)) => (.inr (.inl (.inl (x.r.fn vals))), 2 :: x.r.lab.2.2 :: x.chk.map (·.2))
      | .inr (.inl (.inr _)) => (.inr (.inl (.inr l)), []) | .inr (.inr x) => (.inr (.inr 7), [x])
    answers ((sumNet (prg true) kind pol.cor _ _).on R).sys (calls [] 5) = got [10, 108, 128]
      [[8], [0, 3], [0, 4], [2, 1], [1, 3, 10], [1, 4, 10], [1, 3, 108], [1, 4, 108], [2, 3, 10, 108], [1, 3, 128], [1, 4, 128]] := by
  dsimp only
  decide +kernel

/-- Only the value of a claimed step is compared with what the call says on the values before it. -/
theorem said : Said kind (ses 1 8 [] 3) [10, 108, 5] ∧ Said kind (ses 1 8 [] 3) [10] ∧ ¬ Said kind (ses 1 8 [] 3) [10, 107, 5] := by
  have k : ∀ n, kind (n + 1) = .silent → n = 1 := fun n h => by unfold kind at h; split at h <;> simp_all
  refine ⟨fun n v h e => ?_, fun n v h e => ?_, fun h => absurd (h 1 107 rfl rfl) (by decide)⟩
  · cases k n e; cases h; rfl
  · cases k n e; cases h

/-- A record of masks may not serve conditional requests of two slots or of two steps. -/
theorem one_gate : OneGate (prg true) kind (·.r.lab.1) ∧ ¬ OneGate (prg true) kind (fun _ => 0) ∧
    ¬ OneGate (prg true) (fun _ => .gated) (·.r.lab.1) := by
  have k : ∀ n, decide (kind n = .gated) = true → n = 3 := fun n h => by unfold kind at h; split at h <;> simp_all
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rintro _ _ ⟨_, _, _, _, _, _, rfl, -⟩ ⟨_, _, _, _, _, _, rfl, -⟩ a b c
    exact ⟨c, (k _ a).trans (k _ b).symm⟩
  · cases (h _ _ ⟨0, [], [], 8, [((· 0), 1), ((· 0), 2)], _, rfl, .ret _⟩ ⟨1, [], [], 8, [((· 0), 1), ((· 0), 2)], _, rfl, .ret _⟩ rfl rfl rfl).1
  · cases (h _ _ ⟨0, [], [], 8, [((· 0), 1)], _, rfl, .ret _⟩ ⟨0, [], [], 8, [((· 0), 1), ((· 0), 2)], _, rfl, .ret _⟩ rfl rfl rfl).2

/-- The preparation gives the key to the members that take part, draws the slot for the holders, and hands it to the members. -/
theorem prepares (G) : ((prepare List.length 1 [3, 4, 5] [3, 4]).run (fun l q => .pure (.inl 6, q :: l)) []).E G =
    G ([6, 3], [.hand 1 4, .hand 1 3, .new 1 [3, 4, 5], .give 4, .give 3, .pub]) := by
  unfolds [prepare, askAll]

end Frm.Test.Sessions
