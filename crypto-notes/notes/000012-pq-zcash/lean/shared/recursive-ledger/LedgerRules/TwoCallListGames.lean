import LedgerRules.SafeSplit
import LedgerRules.RecursiveGames
/-! The games with two call lists. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
/-- GAMES, two lists. -/
theorem integrity_lists {low E} {w : World (core o P Hs low)} (hP : P.Ok) (ev : EnvOk o E) (N : Slot o P Hs) {ms}
    (r : run E (World.start (core o P Hs low)) ms = some w) :
    OrBad o.H (zero o) (w.nodes.flatMap fun n => N.fileC (views o P n.chain)) (wits w) (slotC N.sc)
      (OrBad o.H (zero o) (runB N.sc.core E w (ghost E ms)) (wits w) (witC N.sc.core) (∀ mde, ∀ g ∈ integrity, win mde E w g = false)) :=
  orBad fun nc2 => orBad fun nc => (integrity_K hP ev (N.split _ nc2) r).of_nc (by
    have a : (wits w).flatMap (witC (N.split _ nc2).sc) = (wits w).flatMap (witC N.sc.core) :=
      flatMap_congr fun y m => witC_split fun _ q => mem_append_right _ (mem_flatMap.2 ⟨y, m, q⟩)
    have b : (w.nodes.flatMap fun n => chainC (N.split _ nc2).sc n.chain) = w.nodes.flatMap fun n => chainC N.sc.core n.chain :=
      flatMap_congr fun n m => congrArg (· ++ _) (congrArg (_ ++ ·) (file_split (nc2 := nc2) fun _ q => mem_append_left _ (mem_flatMap.2 ⟨n, m, q⟩)))
    exact nc.mono fun _ m => (congr (congrArg HAppend.hAppend (congrArg (· ++ _ ++ _) b)) a :) ▸ m)
end LedgerRules.Safe
#print axioms LedgerRules.Safe.integrity_lists
