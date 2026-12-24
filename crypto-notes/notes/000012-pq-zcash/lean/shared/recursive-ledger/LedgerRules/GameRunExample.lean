import LedgerRules.ExampleData
import LedgerRules.TwoCallListGames
/-! Non-vacuity of the design's game conditions, of the graft game and of the integrity games: a run of the game machine on the recursive design, with clean calls (game_oneWord, game_twoWord);
    on weakened hashes the games are won and the finder fires (games_lost). -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
abbrev kG := kitN mix
abbrev cK (two : Bool) : Core Nat := design P0 two 4 Nat kG.o
def EH (H : Nat → List Nat → Nat) (s : Nat) : Env Nat :=
  { seed := fun p => p + s, coin := fun t i => (t + 1) * 2 ^ 40 + i, memo := fun m i => mix 901 [m, i], nseed := fun j => mix 902 [j]
    accts := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)], roles := [.pool], knows := fun _ _ => true, lt := Nat.blt
    pub := fun x => H 0 [x] }
abbrev EK := EH mix 1
theorem EH_ok (H s) : EnvOk (kitN H).o (EH H s) where
  num := (kitN H).num
  ord := ⟨kG.ord.irr, kG.ord.tr, fun a b => (Decidable.em (a = b)).imp_right (kG.ord.tot a b)⟩
  lt := rfl
  pub := rfl
  seed _ _ _ _ e := Nat.add_right_cancel e
  coin _ _ _ _ _ e := Nat.add_left_cancel e
/-- the coalition (seed 9) deposits 5 to account (1, 2) in a block of its own and delivers the note -/
def gift (two : Bool) : List (Move (cK two)) := Option.getD (do
  let (p, _) ← Scn.plan kG {} 9 (pay kG [] [((key kG 2 2).pk kG.o P0, 5)] (-5) 0 77 4)
  let r ← ChainCircuits.prove kG.o P0 (hGap P0 two 4) (arch kG.o P0 (hGap P0 two 4) []) (nks kG 9) p [] 0 0
  pure [.forge 1 [r.1] r.2, .deliver (1, 2) (← p.dr.outs[0]?) 2, .credit (1, 2) (.got 0) 0 2]) []
/-- A deposit, credits, a hostile block, a payment two epochs on in two versions, a lift, a fork; the replay is refused. -/
def mvs (two : Bool) : List (Move (cK two)) :=
  [.plan 0 0 0 { ins := [], outs := [(.acct (0, 1), 60, 0), (.acct (0, 2), 30, 0)], pub := -100, cap := 10, chg := .acct (0, 0)
                 len := 1, ext := { coin := 1 } } 0,
   .join 0 [] [], .press 0 [], .prove 0 0 0 3 0 [], .mine 0 [0], .credit (0, 1) (.out 0 0) 0 1, .credit (0, 0) (.chg 0 3) 0 1] ++
  gift two ++ [.mine 2 [], .mine 3 [], .mine 4 [],
   .plan 0 0 5 { ins := [((0, 1), .out 0 0), ((0, 0), .chg 0 3)], pub := 0, cap := 5, chg := .acct (0, 0)
                 outs := [(.acct (1, 1), 30, 0), (.acct (1, 2), 20, 0), (.acct (0, 0), 12, 0)] } 0,
   .join 1 [] [] [2, 3, 0, 1, 4], .press 1 [], .prove 1 0 5 2 0 [], .mine 5 [], .prove 1 0 6 1 0 [], .agg 0 6 (.lift 0) [1],
   .mine 6 [3], .mine 6 [2], .mine 7 [2], .credit (1, 1) (.out 1 0) 0 7]
/-- nine nodes; on both tips two notes credited in epoch 0 are spent in epoch 3 -/
def seen (two : Bool) (w : World (cK two)) : Bool := w.nodes.length == 9 && w.credits.length == 4 && w.presses.length == 2 &&
  (w.nodes.drop 7).all fun n => (fresh n).any fun x => x.epoch == 3 && x.mv.ins.length == 2 &&
    x.mv.ins.all fun m => w.credits.any fun y => y.2.1 == m && y.2.2 == 1
def Played (two : Bool) : Prop := ∃ w, run EK (World.start (cK two)) (mvs two) = some w ∧ seen two w = true ∧
  NC kG.o.H (kG.o.num 0) (callsG P0 two 4 Nat kG.o EK (mvs two)) ∧ ∀ mde, ∀ g ∈ .graft :: integrity, win mde EK w g = false
theorem played {two} {t : BT Nat} (r : (run EK (World.start (cK two)) (mvs two)).any (seen two) = true)
    (n : t.ok kG (callsG P0 two 4 Nat kG.o EK (mvs two)) = true) : Played two :=
  let ⟨w, r, s⟩ := (Option.any_eq_true ..).1 r
  ⟨w, r, s, BT.nc n, fun mde => forall_mem_cons.2 ⟨meets_graft P0_ok rfl (fun _ => rfl) 4 mde Nat kG.o EK (EH_ok ..) _ w r (BT.nc n), fun g m =>
    meets_K P0_ok rfl (fun _ => rfl) 4 mde g m Nat kG.o EK (EH_ok ..) _ w r ((BT.nc n).mono (subset_append_right ..))⟩⟩
def gW : BT Nat := eval% BT.of kG (callsG P0 false 4 Nat kG.o EK (mvs false))
def gI : BT Nat := eval% BT.of kG (callsG P0 true 4 Nat kG.o EK (mvs true))
theorem game_oneWord : Played false := played (t := gW) (by decide +kernel) (by decide +kernel)
theorem game_twoWord : Played true := played (t := gI) (by decide +kernel) (by decide +kernel)
/-- for the integrity games: both lists are clean (game_lists) -/
def N2 := Slot.plain (hGap_sound kG.o true P0_ok 4 kG.ord kG.num fun _ => rfl) rfl
def twoWorld (w : World (cK true)) := ((w.nodes.flatMap fun n => N2.fileC (views kG.o P0 n.chain)) ++ (wits w).flatMap (slotC N2.sc),
  runB N2.sc.core EK w (ghost EK (mvs true)) ++ (wits w).flatMap (witC N2.sc.core))
theorem game_lists : ∃ w, run EK (World.start (cK true)) (mvs true) = some w ∧ NC mix 0 (twoWorld w).1 ∧ NC mix 0 (twoWorld w).2 ∧ (twoWorld w).1 ≠ [] ∧
    ∀ mde, ∀ g ∈ integrity, win mde EK w g = false :=
  let ⟨w, r, s⟩ := (Option.any_eq_true ..).1 (by decide +kernel : (run EK (World.start (cK true)) (mvs true)).any
    (fun w => gI.ok kG (twoWorld w).1 ∧ gI.ok kG (twoWorld w).2 ∧ (twoWorld w).1 ≠ []) = true)
  let ⟨a, b, c⟩ := of_decide_eq_true s
  ⟨w, r, BT.nc a, BT.nc b, c, ((integrity_lists P0_ok (EH_ok ..) N2 r).of_nc (BT.nc a)).of_nc (BT.nc b)⟩

/-- the thefts built by theft, forged block by block -/
def forged (H : Nat → List Nat → Nat) (two : Bool) (how : Nat) : List (Move (design P0 two 4 Nat (kitN H).o)) :=
  let s := (theft (kitN H) (hGap P0 two 4) how).getD {}
  .offer s.ch.flatten.flatten (s.X.map fun y => .own y.1 y.2) :: s.ch.reverse.zipIdx.map fun (b, i) => .forge i b []
/-- supply and oneSpend are won, and the finder fires on the run's list -/
def Lost (H : Nat → List Nat → Nat) (two : Bool) (how : Nat) : Prop := (∃ w, run (EH H 50) (World.start _) (forged H two how) = some w ∧
  win .fresh (EH H 50) w .supply = true ∧ win .fresh (EH H 50) w .oneSpend = true) ∧ find H 0 (callsK P0 two 4 Nat (kitN H).o (EH H 50) (forged H two how)) ≠ none
theorem lost {H two how} (r : (run (EH H 50) (World.start _) (forged H two how)).any
    (fun w => win .fresh (EH H 50) w .supply && win .fresh (EH H 50) w .oneSpend) = true) : Lost H two how :=
  let ⟨w, r, s⟩ := (Option.any_eq_true ..).1 r; let s := Bool.and_eq_true_iff.1 s
  ⟨⟨w, r, s⟩, fun e => Bool.false_ne_true ((meets_K P0_ok rfl (fun _ => rfl) 4 .fresh .supply (by decide) Nat (kitN H).o _ (EH_ok ..) _ w r
    (find_none.1 e)).symm.trans s.1)⟩
theorem games_lost : Lost (weak DomainTagNumber.cm 2) true 0 ∧ Lost (weak DomainTagNumber.nk 0) true 1 ∧ Lost (weak DomainTagNumber.gap 0) false 2 :=
  ⟨lost (by decide +kernel), lost (by decide +kernel), lost (by decide +kernel)⟩
-- moves, calls listed, calls distinct
#eval [false, true].map fun two => let c := callsG P0 two 4 Nat kG.o EK (mvs two); ((mvs two).length, c.length, c.eraseDups.length)
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.game_oneWord
#print axioms LedgerRules.Safe.Demo.game_twoWord
#print axioms LedgerRules.Safe.Demo.game_lists
#print axioms LedgerRules.Safe.Demo.games_lost
