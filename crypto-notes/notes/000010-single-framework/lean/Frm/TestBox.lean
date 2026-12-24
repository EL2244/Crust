import Base.Tests
import Frm.Box
/-! Tests of the resource for openings on a small source. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests
variable {H B A C Q Y σ : Type}

/-- From the state s, each call gets the answer beside it with probability 1. The answer none means that the system stops. -/
def Gives (st : Step σ Q Y) : σ → List (Q × Option Y) → Prop
  | _, [] => True
  | s, (q, none) :: l => (∀ G, (st s q).E G = 0) ∧ Gives st s l
  | s, (q, some a) :: l => ∃ t, (∀ G, (st s q).E G = G (a, t)) ∧ Gives st t l
def Says (R : Res H B A C) (l : List ((H ⊕ A) × Option (B ⊕ C))) : Prop := ∃ s, (∀ G, R.init.E G = G s) ∧ Gives R.sys.step s l
abbrev hon (h : H) (b : B) : (H ⊕ A) × Option (B ⊕ C) := (.inl h, some (.inl b))
abbrev adv (a : A) (c : C) : (H ⊕ A) × Option (B ⊕ C) := (.inr a, some (.inr c))
abbrev stops (a : A) : (H ⊕ A) × Option (B ⊕ C) := (.inr a, none)

macro "unfolds" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp +decide [script, Prog.out, Prog.run, Prog.bind, Prog.map, Prog.via, Prog.wrap, inL, inR, call, put, Pr, $ds,*])
macro "steps" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  dsimp only [Says, Res.sys, Proto.on, Res.par, $ds,*]
  refine ⟨_, fun G => by unfolds [$ds,*]; rfl, ?_⟩
  repeat first
    | exact True.intro
    | refine ⟨_, fun G => by unfolds [$ds,*]; rfl, ?_⟩
    | refine And.intro (fun G => by unfolds [$ds,*]) ?_))

/-- Party i holds the records below i. The t-th read of g gives the public data g + t and the value 10 g + t. -/
def drift : Src Nat Nat Nat Unit Nat :=
  ⟨Nat, .pure 0, fun t q => .pure (if q.2 < q.1 then some (q.2 + t, 10 * q.2 + t) else none, t + 1), fun t _ => .pure (t, t)⟩
/-- Party 9 is corrupt, sets have three or more members, and requests name at most two records. -/
def par : BoxPar Nat Nat Nat := ⟨(· == 9), (3 ≤ ·.length), fun G _ => G.length ≤ 2, 77⟩
def req (l : Nat) (W G : List Nat) : Req Nat Nat Nat Nat := ⟨l, W, G, fun v => v 1 + 100 * v 2⟩

/-- A record keeps the data of its first read, and a party that does not hold it reads nothing. -/
theorem box_reads : Says ((box (L := Nat) par).on drift)
    [hon (.info 1 1) (.pub none), hon (.info 2 1) (.pub (some 2)), hon (.info 3 1) (.pub (some 2)), hon (.info 3 2) (.pub (some 5)),
     hon (.info 1 1) (.pub none), adv (.inr ()) (.inr 5)] := by
  steps [box, drift, read1, Cache.keep]

/-- Requests from a corrupt party, from outside the set, for a small set, for too many records or for a record that the party does
not hold are refused and leave no entry. -/
theorem box_refuses : Says ((box par).on drift)
    [hon (.opn 9 (req 0 [3, 4, 9] [1])) (.bit false), hon (.opn 5 (req 0 [3, 4, 9] [1])) (.bit false),
     hon (.opn 3 (req 0 [3, 4] [1])) (.bit false), hon (.opn 3 (req 0 [3, 4, 9] [0, 1, 2])) (.bit false),
     hon (.opn 2 (req 0 [2, 4, 9] [1, 2])) (.bit false), hon (.opn 2 (req 0 [2, 4, 9] [2, 1])) (.bit false),
     adv (.inl .log) (.inl (.log [])), adv (.inr ()) (.inr 3), hon (.info 3 1) (.pub (some 1))] := by
  steps [box, drift, par, req, readAll, read1, Cache.keep]

/-- The adversary sees the value at the first request. A party gets it once all honest members have asked and the adversary allows it. -/
theorem box_opens :
    let r := req 0 [3, 4, 9] [1, 2]
    let r' := req 1 [3, 4, 9] [1]
    Says ((box par).on drift)
      [hon (.opn 3 r') (.bit true), adv (.inl .log) (.inl (.log [(3, r', 7710)])), hon (.opn 4 r) (.bit true), hon (.get 4 r) (.val none),
       adv (.inl (.allow 4 r)) (.inl (.bit false)), hon (.get 4 r) (.val none), hon (.opn 3 r) (.bit true), hon (.get 3 r) (.val none),
       adv (.inl (.allow 9 r)) (.inl (.bit false)), adv (.inl (.allow 3 r)) (.inl (.bit true)), hon (.get 3 r) (.val (some 2210)),
       hon (.get 4 r) (.val none), adv (.inl (.allow 4 r)) (.inl (.bit true)), hon (.get 3 r) (.val (some 2210)), hon (.get 3 r') (.val none),
       adv (.inl .log) (.inl (.log [(3, r, 2210), (4, r, 2210), (3, r', 7710)]))] := by
  steps [box, drift, par, req, readAll, read1, Cache.keep, Cache.val, BSt.Asked]

/-- Both interfaces of the oracle share one table. -/
theorem oracle_shared (G) : ((script [.inl 0, .inr 0, .inr 1, .inl 1]).out (oracle (HX := Nat) [3, 4]).sys).E G =
    (unif [3, 4]).E fun a => (unif [3, 4]).E fun b => G [.inl a, .inr a, .inr b, .inl b] := by
  unfolds [oracle, lazy, look]

theorem reads_sides : (⟨fun _ => false, fun _ => True, fun G φ => G = [1] ∧ φ = (· 1), 0⟩ : BoxPar Nat Nat Nat).Reads ∧
    ¬ (⟨fun _ => false, fun _ => True, fun G φ => G = [1] ∧ φ = (· 2), 0⟩ : BoxPar Nat Nat Nat).Reads ∧
    Rd [1] (fun v : Nat → Nat => v 1) ∧ ¬ Rd [1] fun v : Nat → Nat => v 2 := by
  refine ⟨?_, fun h => ?_, fun a b h => h 1 (by simp), fun h => ?_⟩
  · rintro _ _ ⟨rfl, rfl⟩ a b h; exact h 1 (by simp)
  · exact absurd (h _ _ ⟨rfl, rfl⟩ id (fun _ => 1) (by simp)) (by decide)
  · exact absurd (h id (fun _ => 1) (by simp)) (by decide)

theorem lin_sides : Lin Int [1, 2] (fun v : Nat → Int => v 1 + 2 * v 2) ∧ ¬ Lin Int [1] (fun v : Nat → Int => v 1 + 2 * v 2) ∧
    ¬ Lin Int [1] (fun v : Nat → Int => v 1 + 1) ∧ ¬ Lin Int [1] fun v : Nat → Int => v 1 * v 1 := by
  refine ⟨⟨fun a b r => ?_, fun a b h => by rw [h 1 (by simp), h 2 (by simp)]⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · show a 1 + r * b 1 + 2 * (a 2 + r * b 2) = a 1 + 2 * a 2 + r * (b 1 + 2 * b 2); grind
  · exact absurd (h.reads (↑·) (fun _ => 1) (by simp)) (by decide)
  · exact absurd (h.lin (fun _ => 0) (fun _ => 0) 1) (by decide)
  · exact absurd (h.lin (fun _ => 1) (fun _ => 1) 1) (by decide)

end Frm.Test
