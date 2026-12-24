import LedgerJoin.ReleasedRoots
import PrunedLedger.ListedNullifiers
/-! The lists of ChosenKeys.lean, for the steps with tokens for each cell. -/
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {dc : Nat} {r : Row}
theorem no_slot {a} {s : Slot} : (Tag.nf, a) ∈ s.calls H ↔ False := by simp [Slot.calls, no_climb]
theorem no_au {a j} {u : Au} : (Tag.nf, a) ∈ u.calls H r j ↔ False := by
  simp [Au.calls, Au.calls1, Au.callsW, Au.callsP, Pol.calls, rkCalls, no_slot]
theorem no_take {a} {t : Take} : (Tag.nf, a) ∈ t.calls H r ↔ False := by
  have j : ∀ b, Tag.nf = jt b ↔ False := fun b => by cases b <;> simp [jt]
  cases t <;> simp [Take.calls, Tok.calls, Au.callsL, Au.callsP, Pol.calls, rkCalls, no_slot, no_au, j]
theorem no_chain {a} : ∀ {l W}, (Tag.nf, a) ∈ chainCalls H W l ↔ False
  | [], _ => by simp [chainCalls]
  | _ :: _, _ => by simp [chainCalls, no_chain]
theorem keyed_step (s : Step) : Keyed H (s.calls T H dc r) := by
  cases s with
  | pay x w sp c => exact .cons nofun (.cons nofun (.cons nofun ((Keyed.tail (t := .an) nofun (keyed_wit _ x w)).append
      (.of_none (by simp [no_child, no_lift])))))
  | node => exact .of_none (by simp [Step.calls, Step.call, no_lift, no_take])
  | cache s => exact .cons nofun (.of_none s.no_nf)
theorem keyed_der (ds : List Step) : Keyed H (derCalls T H dc r ds) := .flat fun s _ => keyed_step s
/-- **the list of a derived chain has nullifiers only under the keys of listed notes** -/
theorem keyed_all (d : DChain) : Keyed H (d.all T H dc) := by
  refine ((keyed_an _).append (.flat fun s _ => (Keyed.of_none fun a => ?_).append (keyed_der _))).append (keyed_calls _)
  simp only [wordCalls, itemCalls, drCalls, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, no_chain]
  split_ifs <;> simp [no_tree]
end PrunedLedger.M
namespace LazyTwins.Stamp
open PrunedLedger PrunedLedger.M
/-- the list of splice_ledger adds no other nullifier to those of the tables and of the box -/
theorem keyed_finder {T : Ty} {Ξ : Type} {Tb H dc r stp tc} {γ : Files T} {b : Bx} {l} {x : Ξ} (h : Keyed H (tc l x)) (h' : Keyed H b.L) :
    Keyed H (callsFinder Tb H dc r stp tc γ b l x) := by
  refine ((((h.append h').append (keyed_an _)).append (.of_none fun a => ?_)).append (.of_none (by simp))).append (keyed_der _)
  simp only [rootCalls, rootCall, wordCalls, itemCalls, drCalls, List.cons_append, List.mem_cons, List.mem_append,
    List.mem_flatMap, no_chain]
  split_ifs <;> simp [no_tree]
end LazyTwins.Stamp
#print axioms PrunedLedger.M.keyed_all
#print axioms LazyTwins.Stamp.keyed_finder
