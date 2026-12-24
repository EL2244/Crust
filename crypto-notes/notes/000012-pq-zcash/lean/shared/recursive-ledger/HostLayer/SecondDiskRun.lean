import HostLayer.NodeWithoutParts
import LedgerRules.SortingFormGames
import LedgerRules.EndedSlotLaws
/-! Hosts with a disk at the 16 settings: a run writes a second disk. N1, V1: chain, archive, notes, flags, plan files; N2, V2: public words and pointers.
    N: the node with parts (any cap); V: without parts. Stolen disks are in every play unless MeetsOn says otherwise. -/
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Criterion LedgerRules.Criterion.TwoOrders LedgerRules.SortingForm List
abbrev S1 (s : Sw) := hGap s.par s.two s.rows
abbrev Sb (s : Sw) (cv := false) := hQuad s.par s.two cv 13 8 16384
/-- the four hosts on a slot -/
def hosts (P : Par) (Hs : Hist) (em : Bool) (cap : Option Nat) : List Design := [(N1 P Hs em cap).design, (N2 P Hs em cap).design, (V1 P Hs em).design, (V2 P Hs em).design]
def diskRun {c : Core Term} : List (Move c) :=
  [.mine 0 [], .ask (0, 0) (.got 0) 0 1 { lo := 0, hi := 0 } [], .serve 0 0 1]
def wrote (D : Design) : Bool := (run (symEnv [(0, 0)] []) (World.start (D Term symOps)) diskRun).any fun w => decide ((diskIds w 0).length > 1)
theorem hasDisk_of {D} (h : wrote D = true) : HasDisk D := let ⟨w, a, b⟩ := (Option.any_eq_true ..).1 h; ⟨_, _, _, w, 0, a, of_decide_eq_true b⟩
local macro "dials" s:ident : tactic => `(tactic| obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := $s)
/-- closes a = b by Eq.refl; the kernel checks it -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, _, b) := (← Lean.instantiateMVars (← g.getType)).eq? | failure
  g.assign (← Lean.Meta.mkEqRefl b)
variable (s : Sw) (em : Bool) (cap : Option Nat)
theorem has_disk (cv) : ∀ D ∈ hosts s.par (S1 s) em cap ++ hosts s.par (Sb s cv) em cap ++ hosts s.par (Sb s cv).ended em cap, HasDisk D := fun D m => hasDisk_of <| by
  refine all_eq_true.1 ?_ D m
  clear m; dials s <;> cases em <;> cases cv <;> kernel_rfl
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.has_disk
