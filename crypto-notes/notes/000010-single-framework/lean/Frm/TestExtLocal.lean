import Frm.TestProg
import Frm.ConDef
/-! Tests of local programs: the dealer, the parties, the ideal machine, the premise on dealings and the simulator between parties and machine. -/
namespace Frm.Test.Local
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Con
open Frm.Lss (tags checkEach)

/-- The nonce is 6 with image 7, the first reply after the start needs an echo, and a message lists all that the step is given. -/
def L : LPrg Nat Nat Nat Nat Nat (List Nat) Nat Nat Nat Nat :=
  ⟨.pure 6, (· + 1), (· == 1), fun p i W m n s rs => .ask m fun h => .ret (some ([p, i, W.length, m, n, s, h] ++ rs))⟩
/-- The secret is 5. The shares of the parties 4 and 9 do not depend on it. -/
def Y : Split Nat Nat Nat Nat Nat := ⟨.pure 5, fun a x => 10 * x + a, fun a x i => a * i + if i = 4 ∨ i = 9 then 0 else x⟩
def D : Dist (Nat × (Nat → Nat)) := .pure (52, fun i => 2 * i + if i = 4 ∨ i = 9 then 0 else 5)

abbrev Line := (SH Nat Nat Nat ⊕ (Nat × LAct Nat Nat Nat) ⊕ DA Nat ⊕ TA Nat) ×
  Option (SB Nat Nat ⊕ LA Nat (List Nat) ⊕ Option (Nat ⊕ Nat) ⊕ TC Nat Nat Nat Nat)
abbrev does (i : Nat) (x : LAct Nat Nat Nat) (o : LA Nat (List Nat)) : Line := adv (.inl (i, x)) (.inl o)
abbrev deals (d : DA Nat) (o : Option (Nat ⊕ Nat) := none) : Line := adv (.inr (.inl d)) (.inr (.inl o))
abbrev likes (i m : Nat) : Line := hon (.approve (i, m, none)) .unit

def keys : List Line :=
  [hon (.key 3) (.key none), deals .pub, deals (.give 3), deals (.give 4), deals (.show 9), does 3 (.draw 0) .no, does 4 (.draw 0) .no, deals .start,
   hon (.key 3) (.key none), does 3 (.draw 0) .no, does 4 (.draw 0) .no, deals .pub (some (.inl 52)), deals (.show 9) (some (.inr 18)),
   deals (.show 3), deals .start, deals (.give 3), deals (.give 9), hon (.key 3) (.key (some 52)), hon (.key 4) (.key none),
   does 9 (.draw 0) .no, does 3 (.draw 0) (.img 7), hon (.hash 1) (.y 7), adv (.inr (.inr (.inr 1))) (.inr (.inr (.inr 7)))]
def session : List Line :=
  [deals .start, deals (.give 3), deals (.give 4), deals (.give 5), likes 4 8, does 3 (.begin 0 [3, 4, 9] 8 1) .no, does 3 (.draw 0) (.img 7),
   does 3 (.draw 0) .no, does 3 (.reply 0 1) .no, does 3 (.begin 0 [3, 4, 9] 8 1) .no, likes 3 8, likes 3 6, likes 5 8,
   does 3 (.begin 0 [3, 4] 8 1) .no, does 5 (.draw 0) (.img 7), does 5 (.begin 0 [3, 4, 9] 8 1) .no, does 3 (.draw 1) (.img 7),
   does 3 (.begin 0 [3, 4, 9] 8 1) (.msg (some [52, 3, 3, 8, 6, 11, 7, 1])), does 3 (.begin 0 [3, 4, 9] 6 1) .no, does 3 (.reply 0 2) .no,
   does 4 (.draw 0) (.img 7), does 4 (.draw 1) (.img 7), does 4 (.begin 1 [3, 4, 9] 8 5) (.msg (some [52, 4, 3, 8, 6, 8, 7, 5])),
   does 4 (.reply 1 2) .no, does 3 (.reply 0 2) .no, does 4 (.begin 0 [3, 4, 9] 8 1) (.msg (some [52, 4, 3, 8, 6, 8, 7, 1])),
   does 3 (.reply 0 2) (.msg (some [52, 3, 3, 8, 6, 11, 7, 1, 2])), does 3 (.reply 0 3) (.msg (some [52, 3, 3, 8, 6, 11, 7, 1, 2, 3])),
   does 4 (.reply 0 4) (.msg (some [52, 4, 3, 8, 6, 8, 7, 1, 4])), does 3 (.begin 1 [3, 4, 9] 6 1) (.msg (some [52, 3, 3, 6, 6, 11, 7, 1])),
   adv (.inr (.inr (.inl ()))) (.inr (.inr (.inl [(3, [3, 4, 9], 6, [1]), (4, [3, 4, 9], 8, [1, 4]), (3, [3, 4, 9], 8, [1, 2, 3]),
     (3, [3, 4, 9], 8, [1, 2]), (4, [3, 4, 9], 8, [1]), (4, [3, 4, 9], 8, [5]), (3, [3, 4, 9], 8, [1])])))]

/-- Keys exist after the start and reach the parties named after it, and only shares of corrupt parties are shown. A slot is drawn once,
serves one approved input in an allowed set, and waits for the echo where the program asks for one. -/
theorem parties_run : Says (real L pol D [7]) keys ∧ Says (real L pol D [7]) session := by
  constructor <;> steps [keys, session, real, parties, dealer, act, send, tags, checkEach, oracle, lazy, look, E_one, L, D, pol, Approved, HP.prog]

/-- The machine shows approvals, takes the first name only, and runs a party with the share that the name and the secret give. -/
theorem machine_run : Says (execC L pol Y [7])
    [hon (.approve (3, 8, none)) .unit, hon (.approve (4, 6, none)) .unit, adv (.inl .appr) (.inl (.appr [(4, 6, none), (3, 8, none)])),
     adv (.inl .pub) (.inl (.pub none)), adv (.inl (.act 3 (.draw 0))) (.inl (.out .no)), adv (.inl (.name 1)) (.inl (.pub none)),
     adv (.inl (.name 2)) (.inl (.pub none)), adv (.inl .pub) (.inl (.pub (some 51))), adv (.inl (.give 3)) (.inl (.pub none)),
     adv (.inl (.act 3 (.draw 0))) (.inl (.out (.img 7))),
     adv (.inl (.act 3 (.begin 0 [3, 4, 9] 8 1))) (.inl (.out (.msg (some [51, 3, 3, 8, 6, 8, 7, 1]))))] := by
  steps [execC, machine, act, send, tags, oracle, lazy, look, E_one, L, Y, pol, Approved, HP.prog]

/-- The simulator over the machine gives the answers of the parties. -/
theorem machine_sim : let R := (simC pol.cor (.pure 2) (· * ·)).on (execC L pol Y [7]); Says R keys ∧ Says R session := by
  constructor <;> steps [keys, session, simC, Simu.on, execC, machine, act, send, tags, checkEach, oracle, lazy, look, E_one, L, Y, pol, Approved,
    HP.prog]

/-- A dealing splits if it has the distribution of known part and secret, and the known part gives the share of each corrupt party. -/
theorem splits_sides : Splits pol.cor D Y (.pure 2) (· * ·) ∧ ¬ Splits pol.cor D Y (.pure 3) (· * ·) ∧
    ¬ Splits (fun i => i == 3 || i == 9) D Y (.pure 2) (· * ·) ∧ ¬ Splits pol.cor D Y (.pure 2) fun a j => if a = 3 then 0 else a * j := by
  refine ⟨⟨fun G => by simp [D, Y], fun a x j h => ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp_all [pol, Y]
  · exact absurd (h.law fun k => ind (k.1 == 52)) (by decide +kernel)
  · cases h.vis 2 5 3 rfl
  · cases h.vis 3 5 9 rfl

end Frm.Test.Local
