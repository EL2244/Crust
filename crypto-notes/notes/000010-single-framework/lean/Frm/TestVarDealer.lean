import Frm.TestProg
import Frm.DlStd
import Frm.DlMany
/-! Tests of the dealers and their simulators, with sharings of degree one over the integers. -/
namespace Frm.Test.Dealer
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Lss Frm.Dl Frm.Std

/-- Party i holds row i, at the point i - 8, in the committee com i. The sharing of 1 vanishes at the point of party 9 in the committees used. -/
def line (com : Nat → Nat) : Par Nat Nat Int :=
  ⟨com, fun i => [i], fun c _ => c + 1, fun _ k _ => k - 8, fun _ => 1, fun c _ => -(c + 1)⟩
/-- The rows of party i, with the value x in its own row. -/
def own (i : Nat) (x : Int) : Nat → Int := fun k => if k = i then x else 0
noncomputable abbrev src : Src Nat Nat Int (SA Nat) (Nat ⊕ Bool) := stdSrc (.pure 5) (fun _ => 6) (fun k => .pure (k + 10)) List.length 2
abbrev Line := ((Nat × Nat) ⊕ (Nat × Nat) ⊕ SA Nat) × Option (Option (Nat × (Nat → Int)) ⊕ Option (Nat → Int) ⊕ Nat ⊕ Bool)
abbrev peek (g j : Nat) (o : Option (Nat → Int)) : Line := adv (.inl (g, j)) (.inl o)
abbrev tell (a : SA Nat) (b : Bool) : Line := adv (.inr a) (.inr (.inr b))

/-- A run with the key 5 and the slot value 15. The row of the corrupt party 9 is p for the key and q for the slot. Parties 3 and 4
get h and k for the key, and party 3 gets l for the slot. -/
def later (p q h k l : Int) : List Line :=
  [hon (3, 0) none, peek 0 3 none, peek 2 9 none, adv (.inr .pub) (.inr (.inl 6)), tell (.give 3) true, peek 0 9 (some (own 9 p)),
   peek 0 3 none, hon (3, 0) (some (6, own 3 h)), tell (.give 4) true, hon (4, 0) (some (6, own 4 k)), tell (.new 2 [3]) false, peek 3 9 none,
   tell (.new 1 [3, 4]) true, tell (.new 1 [3]) false, peek 1 9 none, peek 2 9 (some (own 9 q)), peek 2 3 none, hon (3, 2) none,
   tell (.hand 1 5) false, tell (.hand 1 3) true, hon (3, 2) (some (2, own 3 l)), peek 0 9 (some (own 9 p)), tell (.new 0 [3]) true,
   peek 2 9 (some (own 9 q))]

private theorem com_line (com) : (line com).com = com := rfl
private theorem plain_line (com x ρ i) : plain (line com) x ρ i = own i (x + (i - 8) * ρ 0) := by
  funext k; by_cases h : k = i <;> simp [plain, line, own, Par.row, msum, Mod.smul, h]
private theorem plainN_line (com x ρ i) : plainN (line com) x ρ i = own i ((com i + 1) * x + (i - 8) * ρ (com i) 0) := by
  funext k; by_cases h : k = i <;> simp [plainN, line, own, Par.row, msum, Mod.smul, h]
private theorem share_line (com ρ x i) : (line com).share ρ x i = own i ((i - 8) * ρ 0 + (com i + 1) * (9 - i) * x) := by
  funext k; by_cases h : k = i <;> simp [Par.share, Par.ell, line, own, Par.row, msum, ksum, Mod.smul, h]; grind

macro "rows" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  steps [later, src, stdSrc, com_line, plain_line, plainN_line, share_line, Vis.at, Vis.fix, read1, Cache.keep, Cache.val, $ds,*])

/-- The dealer of the standard source shares the key at the first give or corrupt peek, and a slot when it is drawn. -/
theorem dealer_shares :
    let D := dealer (line fun _ => 0) (· == 9) (.pure fun _ => 2) (.pure 5) (fun _ => 6) (fun k => .pure (k + 10)) List.length 2
    Says D (later 7 17 (-5) (-3) 5) ∧ Says D [peek 0 9 (some (own 9 7)), tell (.give 3) true, hon (3, 0) (some (6, own 3 (-5)))] := by
  constructor <;> rows [dealer, ensure]

/-- The simulator sets a sharing of 0 with the same coefficient, so that the corrupt party sees 2 and honest rows carry the secret. -/
theorem dealer_simulated :
    let D := (simD (· == 9) (.pure fun _ => 2)).on ((deal (line fun _ => 0) (· == 9) 0).on src)
    Says D (later 2 2 20 17 80) ∧ Says D [tell (.new 1 [3]) true, peek 2 9 (some (own 9 2)), peek 0 9 (some (own 9 2)),
      tell (.give 3) true, hon (3, 0) (some (6, own 3 20))] := by
  constructor <;> rows [Simu.on, simD, setUp, deal]

/-- The general dealer shares record g when it is created, with the coins of g, and shows nothing before. -/
theorem general_dealer :
    let Z := stdBorn (Pt := Nat) (.pure (5 : Int)) (fun _ => 6) (fun k => .pure (k + 10)) List.length 2
    let U (g : Nat) : Dist (Nat → Int) := .pure fun _ => g + 2
    Says (dealerAt (line fun _ => 0) (· == 9) U Z) (peek 0 9 none :: later 7 19 (-5) (-3) (-5)) ∧
      Says ((simAt Nat (· == 9) U Z.born).on ((deal (line fun _ => 0) (· == 9) 0).on src)) (peek 0 9 none :: later 2 4 20 17 70) := by
  constructor <;> rows [Simu.on, dealerAt, simAt, gH, gA, gS, stdBorn, ensure, deal]

/-- With two committees (odd and even parties) each committee has its own matrix and coins. -/
theorem committees :
    let Z := stdBorn (Pt := Nat) (.pure (5 : Int)) (fun _ => 6) (fun k => .pure (k + 10)) List.length 2
    let U : Dist (Coins Int) := .pure fun c _ => c + 2
    Says (dealerN (line (· % 2)) (· == 9) U Z) (peek 0 9 none :: later 13 33 (-5) (-3) 15) ∧
      Says ((simN Nat (· == 9) 2 U Z.born).on ((deal (line (· % 2)) (· == 9) 0).on src)) (peek 0 9 none :: later 3 3 45 17 165) := by
  constructor <;> rows [Simu.on, dealerN, simN, nH, nA, nS, setAll, stdBorn, deal]

end Frm.Test.Dealer
