import Shamir.Spec.Party
import Faest.Proof.AvgEnum
/-! No stream is listed twice. -/
namespace Faest.Shamir
open List (finRange range)

theorem Committee.ids_nodup {n : Nat} (G : Committee n) : G.ids.Nodup := by
  unfold Committee.ids
  refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
  · refine nodup_flatMap_of (List.nodup_finRange n) (fun i => ?_) ?_
    · refine List.nodup_cons.2 ⟨by simp, nodup_flatMap_of (List.nodup_finRange n) (fun j => by split <;> simp) ?_⟩
      grind
    · simp only [List.mem_cons, List.mem_flatMap]; grind
  · split
    · refine nodup_map_of_inj (List.Pairwise.filter _ (List.pairwise_map.2 ?_)) fun _ _ => StreamId.group.inj
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb h e => h ?_) (List.nodup_range (n := 2 ^ n))
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (List.mem_range.1 ha), Nat.mod_eq_of_lt (List.mem_range.1 hb)] at this
    · exact List.nodup_nil
  · intro a ha b hb e
    subst e
    split at hb
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hb
      simp only [List.mem_flatMap, List.mem_cons] at ha
      grind
    · cases hb

end Faest.Shamir
