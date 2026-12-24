import Frm.TestBox
import Frm.DlMac
import Frm.DlStd
/-! Tests of the dealing with MACs, of the ordinary dealer of shares and MACs and of its simulator, on a line over the integers. -/
namespace Frm.Test.LayDeal
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Mac
open Frm.Lss (Par ksum msum drawStep)
open Frm.Dl (plain stdBorn)

/-- Committee 0 shares x on the line x + ρ t, and row k is its value at t = 4 − k. Party 3 holds rows 0 and 1, party 4 row 2 and party 9
row 3. Committee 1 (parties from 10 on) shares on 2 x + ρ₀ k + ρ₁. The second column of committee 0 lies outside its dimension. -/
def line : Par Nat (Fin 4) Int where
  com i := i / 10
  rows i := if i % 10 = 3 then [0, 1] else if i % 10 = 4 then [2] else if i % 10 = 9 then [3] else []
  one c _ := c + 1
  mat c k j := if c = 0 then (if j = 0 then 4 - k else 1) else if j = 0 then k else 1
  dim c := c + 1
  κ c j := if c = 0 then -1 else j + 5
private theorem facts : (line.com 3 = 0 ∧ line.com 4 = 0 ∧ line.com 9 = 0) ∧ (line.rows 3 = [0, 1] ∧ line.rows 4 = [2] ∧ line.rows 9 = [3]) ∧
    (∀ (x : Int) ρ k, line.row 0 x ρ k = x + (4 - k) * ρ 0) ∧ (∀ k, line.ell 0 k = k - 3) ∧ (∀ a b : Int, Mod.smul (self := selfMod) a b = a * b) ∧
    (3 : Fin 4).val = 3 := by
  simp +decide [Par.row, line, msum, Mod.smul, List.range_succ]
/-- Party i holds the records below its last digit. The t-th read of g gives the public data g + t and the value 10 g + t. -/
def src : Src Nat Nat Int Unit Nat :=
  ⟨Nat, .pure 0, fun t q => .pure (if q.2 < q.1 % 10 then some (q.2 + t, 10 * q.2 + t) else none, t + 1), fun t _ => .pure (t, t)⟩
/-- The resource R with its answers read through f and g. -/
@[reducible] def see {H B A C B' C' : Type} (f : B → B') (g : C → C') (R : Res H B A C) : Res H B' A C' :=
  ⟨R.σ, R.init, fun s q => (R.hon s q).map fun r => (f r.1, r.2), fun s q => (R.adv s q).map fun r => (g r.1, r.2)⟩
/-- The MAC values of prover i toward j, the keys that the adversary chooses, and the keys of honest verifiers. -/
def macv (i j : Nat) (k : Fin 4) (t : Nat) : Int := 1000 * i + 100 * j + 10 * k + t
def chosen : Keys Nat Int := fun j i t => j + 2 * i + t
def drawn : Keys Nat Int := fun j i t => 10 * j + i + 100 * t
/-- Some entries of a table, of what a party holds, and of the adversary's view. -/
def entries (m : Tri Nat (Fin 4) Int) : List Int := [m 4 0 1, m 9 1 1, m 9 2 0, m 3 2 0]
def holding : Option (Nat × Hold Nat (Fin 4) Int) ⊕ (Nat → Nat → Int) → List Int
  | .inl none => []
  | .inl (some (p, h)) => [↑p, h.1 0, h.1 1, h.1 2, h.1 3] ++ entries h.2.1 ++ [h.2.2 3 1 1, h.2.2 9 3 0]
  | .inr a => [a 3 0, a 9 1]
def sight : View Nat (Fin 4) Int Int ⊕ Nat → List Int
  | .inl none => []
  | .inl (some w) => [(w.1 (1, 0)).1 0, (w.1 (1, 0)).2 3 4 1 1, (w.1 (2, 0)).1 0, w.2 9 3 1]
  | .inr n => [n]

/-- A party holds its rows, MAC values under the chosen keys toward corrupt verifiers, and values β under its drawn keys. Choices are made once and
before the first read, and are 0 otherwise. -/
theorem dealM_run : Says (see holding sight (dealM line (· == 9) 77 (.pure drawn) (fun _ => none, none) src))
    [adv (.inl .look) [0, 0, 0, 0], adv (.inl (.set 1 0 (fun _ => 5, macv))) [], stops (.inl (.set 1 0 (fun _ => 6, macv))), hon (.inl (3, 5)) [],
     adv (.inl (.set 5 0 (fun _ => 6, macv))) [], adv (.inl (.keys chosen)) [], stops (.inl (.keys drawn)), adv (.inl .look) [5, 3411, 0, 16],
     adv (.inl (.set 2 1 (fun j => j + 1, macv))) [], hon (.inl (3, 1)) [2, -13, -7, 0, 0, 3401, 3799, 0, 0, 4242, 9135],
     hon (.inl (4, 1)) [2, 0, 0, -1, 0, 0, 0, 4903, 4320, 4412, 9185], hon (.inl (13, 2)) [5, 186, 302, 0, 0, 13401, 24783, 0, 0, -66055, -63896],
     hon (.inl (4, 2)) [5, 0, 0, -23, 0, 0, 0, -391, 0, 6578, 0], stops (.inl (.set 2 0 (fun _ => 6, macv))), adv (.inl (.set 0 0 (fun _ => 6, macv))) [],
     hon (.inr 4) [43, 149], adv (.inr ()) [5], adv (.inl .look) [5, 3411, 0, 16]] := by
  steps [see, holding, sight, entries, dealM, Mac.hold, full, src, read1, Cache.keep, Cache.val, Fix.at, Fix.keys, Fix.fix, Par.share, Par.row, Par.ell,
    msum, ksum, List.range_succ, facts, line, macv, chosen, drawn]

/-- The first read fixes the keys of corrupt verifiers, and choices given at the start count as made. -/
theorem dealM_fixes : Says (see holding sight (dealM line (· == 9) 77 (.pure drawn) (fun _ => none, none) src))
      [hon (.inl (3, 1)) [1, -30, -20, 0, 0, 0, 0, 0, 0, 2660, 0], stops (.inl (.keys chosen))] ∧
    Says (see holding sight (dealM line (· == 9) 77 (.pure drawn) (fun _ => some (fun _ => 5, macv), some chosen) src))
      [adv (.inl .look) [5, 3411, 5, 16], stops (.inl (.keys chosen)), stops (.inl (.set 1 0 (fun _ => 6, macv)))] := by
  constructor <;> steps [see, holding, sight, entries, dealM, Mac.hold, full, src, read1, Cache.keep, Cache.val, Fix.at, Fix.keys, Fix.fix, Par.share, facts, line]

/-- The key is 5 with the public data 6, and each of two slots holds 15. -/
noncomputable abbrev born := stdBorn (.pure (5 : Int)) (fun k => (k + 1).toNat) (fun k => .pure (k + 10)) (List.length (α := Nat)) 2
/-- Some entries of what the adversary sees of a corrupt party. -/
def peek : Peek Nat (Fin 4) Int Int ⊕ Nat ⊕ Bool → List Int
  | .inl o => (o.map fun x => [x.1 3 0, x.1 9 1] ++ (x.2.map fun h => [h.1 2, h.1 3, h.2.1 4 3 1, h.2.1 9 3 0, h.2.2 3 1 1]).getD []).getD []
  | .inr (.inl p) => [p]
  | .inr (.inr b) => [b.toNat]
local macro "deals" : tactic => `(tactic| steps [Simu.on, see, holding, peek, entries, dealerAt, dealer, oH, oA, held, plain, blank, wipe, wipe1, hold0, dealSimAt,
  drawStep, oS, seen, dealM, Mac.hold, full, read1, Cache.keep, Cache.val, Fix.at, Fix.keys, Fix.fix, Par.share, stdBorn, Std.stdSrc, Par.row, Par.ell, msum, ksum,
  List.range_succ, facts, line, macv, chosen, drawn])

/-- The dealer shares a record when it is created. A party holds its rows, MAC values under the verifiers' keys and values β, and the adversary sees
this for corrupt parties. -/
theorem dealer_run : Says (see holding peek (dealerAt line (· == 9) (.pure drawn) (fun g => .pure (fun _ => g + 5, macv)) born))
    [hon (.inl (3, 0)) [], adv (.inl (0, 9)) [93, 199], adv (.inr .pub) [6], adv (.inr (.give 3)) [1], adv (.inl (0, 4)) [],
     hon (.inl (3, 0)) [6, 25, 20, 0, 0, 6976, 7771, 0, 0, 3311, 9330], adv (.inl (0, 9)) [93, 199, 0, 10, 10921, 10920, 3911],
     adv (.inr (.new 0 [3, 4])) [1], adv (.inl (1, 9)) [93, 199, 0, 21, 12560, 12009, 3911], hon (.inl (4, 1)) [], adv (.inr (.hand 0 4)) [1],
     hon (.inl (4, 1)) [2, 0, 0, 27, 0, 0, 0, 7458, 5238, 3411, 9430], hon (.inr 4) [43, 149], adv (.inl (2, 9)) [93, 199]] := by
  deals

/-- The coins of a record are drawn once, and those of different records independently. -/
theorem dealer_once (G) : ((script [.inr (.inr (.give 3)), .inr (.inl (0, 9)), .inr (.inr (.give 4)), .inr (.inr (.new 0 [3])), .inr (.inl (0, 9)),
      .inr (.inl (1, 9))]).out (see holding (fun o => (peek o).getD 3 0) (dealer line (· == 9) (.pure drawn)
        ((unif [1, 2]).map fun c => (fun _ => c, macv)) born)).sys).E G =
    (unif [1, 2]).E fun a => (unif [1, 2]).E fun b => G [.inr 0, .inr (5 + a), .inr 0, .inr 0, .inr (5 + a), .inr (15 + b)] := by
  unfolds [see, peek, dealerAt, dealer, oA, held, plain, stdBorn, Std.stdSrc, Par.row, msum, List.range_succ, facts, line]

/-- With blanks, the honest interface gives only public data and zero keys for a corrupt party. -/
theorem blank_run : Says (see holding peek (blank (· == 9) (dealer line (· == 9) (.pure drawn) (.pure (fun _ => 5, macv)) born)))
    [hon (.inl (9, 0)) [], adv (.inr (.give 9)) [1], adv (.inr (.give 3)) [1], hon (.inl (9, 0)) [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], hon (.inr 9) [0, 0],
     hon (.inl (3, 0)) [6, 25, 20, 0, 0, 6976, 7771, 0, 0, 3311, 9330], hon (.inr 4) [43, 149]] := by
  deals

/-- The simulator sets its choices once for each new record and its keys at the first, and shows corrupt parties the shares of 0. -/
theorem dealSim_run : Says (see holding peek ((dealSimAt line (· == 9) (.pure chosen) (fun g => .pure (fun _ => (g + 5 : Int), macv)) born.born).on
      (dealM line (· == 9) 77 (.pure drawn) (fun _ => none, none) (Std.stdSrc (.pure 5) (fun k => (k + 1).toNat) (fun k => .pure (k + 10)) List.length 2))))
    [adv (.inl (0, 9)) [15, 28], adv (.inr .pub) [6], adv (.inr (.give 3)) [1], adv (.inl (0, 4)) [], adv (.inl (0, 9)) [15, 28, 0, 5, 9431, 10065, 3911],
     adv (.inr (.give 4)) [1], adv (.inr (.new 0 [3, 4])) [1], adv (.inr (.new 1 [3, 4])) [1], adv (.inr (.new 2 [3, 4])) [0],
     hon (.inl (3, 0)) [6, 5, 5, 0, 0, 3401, 3991, 0, 0, 2646, 9135], adv (.inl (1, 9)) [15, 28, 0, 6, 9431, 10092, 3911], adv (.inl (3, 9)) [15, 28]] := by
  deals

/-- The dealer that draws all choices at the start shows them to the adversary and passes calls of the source. -/
theorem dealt_run : Says (see holding sight (dealt line (· == 9) 77 (.pure drawn) (.pure (fun _ => some (fun _ => 5, macv), some chosen)) src))
    [adv (.inl ()) [5, 3411, 5, 16], hon (.inl (3, 5)) [], hon (.inl (3, 1)) [2, -13, -7, 0, 0, 3401, 3799, 0, 0, 4242, 9135], adv (.inr ()) [2]] := by
  steps [see, holding, sight, entries, dealt, dealM, Mac.hold, full, src, read1, Cache.keep, Cache.val, Fix.at, Fix.keys, Fix.fix, Par.share, Par.row, Par.ell,
    msum, ksum, List.range_succ, facts, line, macv, chosen, drawn]

end Frm.Test.LayDeal
