import Refine.SeedEngine.Proof.Run.Places
/-! # A run: the chain reads the entries of the places -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof

theorem chainsEntries_holds : ChainsEntries := by
  intro x h hm hd reply l
  have lt : ∀ p ∈ l, p < x.plan.steps.val.length := fun p hp => ((h.mem_places (by omega) hd).1 hp).1
  have key : ∀ n ≤ l.length, rebuild ((l.take n).flatMap fun p => portions (step x.plan p) x.me) reply x.lists =
      (List.range n).flatMap fun i => if IsLoose (step x.plan l[i]!) then [] else x.entry reply i := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨u1, u2⟩ := Places.used_places h hm (l := l.take n) fun p hp => lt p (List.mem_of_mem_take hp)
      rw [List.take_add_one, List.getElem?_eq_getElem hn, List.flatMap_append, Places.rebuild_append, ih (by omega), u1, u2,
        List.range_succ, List.flatMap_append]
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, Party.entry, ← getElem!_pos l n hn]
      congr 1
      split <;> rename_i c
      · obtain ⟨t, e⟩ := c
        rw [portions, e]; rfl
      · rfl
  simpa [rebuilt, l] using key _ le_rfl

end Refine.SeedEngine.Batch.Proof
