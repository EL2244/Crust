import LedgerJoin.LightTwinLedger
import LedgerJoin.FreeAnchorToy
import PrunedLedger.ListedNullifiers
import Ledger.KernelNonVacuity
/-! The finder's lists and the split nullifier. A cache may name any key χ, and the last block φ(χ, f) under a chosen χ
repeats other hashes. The lists hold no such block, and a chain with one passes on a clean list. -/
namespace PrunedLedger.M
section
variable {T : Table} {H : Hash Nat} {dc : Nat} {r : Row}
theorem no_slot {a} {s : Slot} : (Tag.nf, a) ∈ s.calls H ↔ False := by simp [Slot.calls, no_climb]
theorem no_au {a j} {u : Au} : (Tag.nf, a) ∈ u.calls H r j ↔ False := by
  simp [Au.calls, Au.calls1, Au.callsW, Au.callsP, Pol.calls, rkCalls, no_slot]
theorem no_take {a} {t : Take} : (Tag.nf, a) ∈ t.calls H r ↔ False := by
  have j : ∀ b, Tag.nf = jt b ↔ False := fun b => by cases b <;> simp [jt]
  cases t <;> simp [Take.calls, LinkedMode.Lk.calls, Au.calls1, Pol.calls, rkCalls, no_slot, no_au, j]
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
  split_ifs <;> simp [no_tree, LinkedMode.sCalls]
end
namespace ToyDerivedChain
open PrunedLedger.ToySizeRuns hiding addr
set_option maxRecDepth 100000
/-- the toy hash, which chains word by word, with the nullifier split as in the design: mk gives the chaining value
after the note's key, and nf runs the last step from any value -/
def Hs : Hash Nat := fun t a => if t = .mk then mix (mix Tag.nf.ctorIdx 2) (H .mk a) else
  if t = .nf then mix (a.tail.foldl mix (a.headD 0)) 17 else H t a
theorem H_eq (t a) : H t a = mix (a.foldl mix (mix t.ctorIdx a.length)) 17 := by rw [H]
theorem Hs_nf (k f) : Hs .nf [k, f] = mix (mix k f) 17 := by
  rw [Hs, if_neg nofun, if_pos rfl, List.tail_cons, List.headD_cons, List.foldl_cons, List.foldl_nil]
theorem nf_whole (N : Full Nat) (f) : N.nf Hs f = N.nf H f := by
  rw [Full.nf, Hs_nf, Full.mk', Hs, if_pos rfl, Full.nf, Full.mk', H_eq .nf, List.foldl_cons, List.foldl_cons, List.foldl_nil,
    List.length_cons, List.length_singleton]
/-- the chaining value after the tag pub, taken as a key -/
def junk : Nat := mix Tag.pub.ctorIdx 1
theorem junk_repeats (f) : Hs .nf [junk, f] = Hs .pub [f] := by
  rw [Hs_nf, junk, Hs, if_neg nofun, if_neg nofun, H_eq, List.foldl_cons, List.foldl_nil, List.length_singleton]
def port : CStep := .read (a Hs 4) 1 (rt P Hs ((c0 Hs).take 4)) (hist P Hs ((c0 Hs).take 4)) (sp Hs 4) []
  [(.un 0 1 junk, 0, (readOf P Hs ((c0 Hs).take 4) (Hs .nf [junk, 0]) 0).toList.map (Hs .nf [junk, 0], ·))]
/-- the example chain under the split hash, with one more cache, for the key junk -/
def ds : DChain := let x := d Hs 7 2 0 [up Hs]; { x with st := x.st.map fun s => { s with ds := s.ds ++ [.cache port] } }
/-- it passes on a clean list, which would have a collision if it held the swept values -/
theorem chosen_key : ds.Ok T Hs S G 1 ∧ Clean Hs (ds.all T Hs 1) ∧ ¬ Clean Hs (ds.all T Hs 1 ++ port.swept) :=
  ⟨by decide +kernel, clean_of (by decide +kernel), fun c => nomatch c.1 (.nf, [junk, 0]) (List.mem_append_right _ (.head _))
    (.pub, [0]) (List.mem_append_left _ (by decide +kernel)) (junk_repeats 0)⟩
end ToyDerivedChain
end PrunedLedger.M
#print axioms PrunedLedger.M.keyed_all
#print axioms PrunedLedger.M.ToyDerivedChain.chosen_key
