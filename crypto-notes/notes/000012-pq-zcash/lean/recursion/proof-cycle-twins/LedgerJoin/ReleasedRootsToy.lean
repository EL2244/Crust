import LedgerJoin.ReleasedRoots
import LedgerJoin.TokenStepsToy
/-! StepsSim is not empty: it holds for the toy light twin of the pruned ledger model with any branch and any box. -/
open Classical PrunedLedger PrunedLedger.M PrunedLedger.LedgerResults
namespace LazyTwins.StampToy
open Stamp Sys
variable {K : Type} [Field K] {Tb : Table} {H : Hash Nat} {Sc : Scheme Nat} {bx : Bx} {dc : Nat} {r : M.Row} {a : ℕ}
theorem stepsSim {br} : StepsSim Tb H Sc dc r id stp tc ((S K Tb H Sc bx.G dc r a).withBr br) br (fun _ _ _ => True) bx :=
    fun B rl l x _ _ k c n m => by
  have e : run B ((S K Tb H Sc bx.G dc r a).app n.id n.W (((S K Tb H Sc bx.G dc r a).frame n.id n.W).kids.map (·.root))) =
      some n.root := by
    clear c
    induction l with
    | nil => cases m
    | cons y l ih => exact (List.mem_cons.1 m).elim (· ▸ (congrArg _ (if_neg k.2.1)).symm.trans k.1.2.2.2.2) (ih trivial k.2.2.2)
  replace c := c.mono fun _ i => List.mem_flatMap.2 ⟨n, m, i⟩
  obtain ⟨_, a, b⟩ := run_bind_some.1 e
  replace a := run_test.1 a
  replace b := Option.some.inj b
  change out H dc (n.W.getD ⟨cp 0, 0, 0, []⟩).s = n.root at b
  change ok Tb H Sc bx.G dc r (n.W.getD ⟨cp 0, 0, 0, []⟩).s _ at a
  unfold stp
  simp only [List.map_id]
  generalize (n.W.getD ⟨cp 0, 0, 0, []⟩).s = s at a b c
  rcases s with _ | _ | ⟨w, x, y⟩
  · exact ⟨a, b⟩
  · exact (show _ = n.root from b) ▸ a
  · cases c.1 _ List.mem_cons_self _ (.tail _ List.mem_cons_self) a.2
    exact (show _ = n.root from b) ▸ .tail _ a.1
end LazyTwins.StampToy
#print axioms LazyTwins.StampToy.stepsSim
