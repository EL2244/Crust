import Refine.SeedEngine.Proof.Relay.Parts
/-! # One chain with parts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Rust seed_engine Classical Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)

theorem oneChainParts_holds : OneChainParts := by
  intro P h hq r g m h1 h2 hp v hv l j Z rest all
  obtain ⟨A, hA, e⟩ := answers_of_passes hp
  have el : l = (List.range (places P r).length).map A := e
  have ea : all = (List.range (places P r).length).map fun i => step P (places P r)[i]! := by
    conv_lhs => rw [show all = (places P r).map (step P) from rfl, range_places (places P r), List.map_map]
    rfl
  have e1 : seenTo P l v = (List.range (places P r).length).flatMap fun i => seenTo P [A i] v := by
    rw [el, seenTo, List.flatMap_map]; simp only [seenTo, List.flatMap_singleton]
  have facts (i : ℕ) (hi : i ∈ List.range (places P r).length) : (A i).place = step P (places P r)[i]! ∧
      (seenTo P [A i] v).length = seenBytes (step P (places P r)[i]!) j ∧ ((step P (places P r)[i]!).unseen.val ≠ 0 →
        (step P (places P r)[i]!).kind = .Kept ∧ (A i).lists = [] ∧
        Z[(step P (places P r)[i]!).part.val]! = (step P (places P r)[i]!).unseen.val) := by
    have hi := List.mem_range.1 hi
    refine ⟨(answer_length h h1 h2 hp.1 hi (hA i hi) hv).1, seen_length h h1 h2 hp.1 hi (hA i hi) hv, fun d => ?_⟩
    have k := (hq _ (place_lt h h1 h2 hi) d).1
    have mem : (places P r)[i]! ∈ places P r := by rw [getElem!_pos (places P r) i hi]; exact List.getElem_mem hi
    exact ⟨k, lists_none h h1 h2 hi (hA i hi) fun _ c => Kind.noConfusion (k.symm.trans c),
      by rw [List.getElem!_eq_getElem?_getD, unseen_at h hq h1 h2 mem d]; rfl⟩
  refine ⟨?_, fun i hz => ?_, fun i hi hz one => ?_⟩
  · have e2 : chainedApart l = (List.range (places P r).length).flatMap fun i => chainedApart [A i] := by
      rw [el, chainedApart, List.flatMap_map]; simp only [chainedApart, List.flatMap_singleton]
    have := Splits.flatMap (L := List.range (places P r).length)
      (f := fun i => if (step P (places P r)[i]!).unseen.val ≠ 0 then [(false, seenBytes (step P (places P r)[i]!) j, false)]
        else portions (step P (places P r)[i]!) j) (g := fun i => seenTo P [A i] v) (o := ownAt P r j m[v]!) (e := fun i => chainedApart [A i])
      (fun i hi => by
        obtain ⟨f1, f2, f3⟩ := facts i hi
        split
        · rename_i d
          obtain ⟨k, f4, -⟩ := f3 d
          have o : ownAt P r j m[v]! i = [] := by simp only [ownAt, k, ite_self, piece_zero]
          have c : chainedApart [A i] = [] := by rw [chainedApart, List.flatMap_singleton, f4, f1, if_pos (.inl d)]; rfl
          rw [o, c]
          exact Splits.reply (c := false) f2
        · rename_i d
          have d : (A i).place.unseen.val = 0 := by rw [f1]; simpa using d
          have := place_splits h h1 h2 hp.1 (List.mem_range.1 hi) (hA i (List.mem_range.1 hi)) hv
          rwa [show replyTo P [A i] v = seenTo P [A i] v by simp [replyTo, seenTo, Hides, d],
            show chained [A i] = chainedApart [A i] by simp [chained, chainedApart, d]] at this) [] rest []
    simp only [List.append_nil, rebuild] at this
    rw [e1, e2, ← this, ea, List.flatMap_map]
    rfl
  · have e2 : partBytes l i = (List.range (places P r).length).flatMap fun k => partBytes [A k] i := by
      rw [el, partBytes, List.flatMap_map]; simp only [partBytes, List.flatMap_singleton]
    have := Splits.flatMap (L := List.range (places P r).length)
      (f := fun k => [(false, seenBytes (step P (places P r)[k]!) j,
        decide ((step P (places P r)[k]!).unseen.val ≠ 0 ∧ (step P (places P r)[k]!).part.val = i))])
      (g := fun k => seenTo P [A k] v) (o := fun _ => []) (e := fun k => partBytes [A k] i)
      (fun k hk => by
        obtain ⟨f1, f2, f3⟩ := facts k hk
        have := Splits.reply (c := decide ((step P (places P r)[k]!).unseen.val ≠ 0 ∧ (step P (places P r)[k]!).part.val = i)) f2
        convert this using 1
        rw [partBytes, List.flatMap_singleton, f1]
        by_cases d : (step P (places P r)[k]!).unseen.val ≠ 0 ∧ (step P (places P r)[k]!).part.val = i
        · obtain ⟨q, f4, f5⟩ := f3 d.1
          rw [d.2] at f5
          have s : ¬ Hides (step P (places P r)[k]!) (holder P v) := fun c => hz (f5 ▸ c.2)
          rw [if_pos d, if_pos (decide_eq_true d), seenTo, List.flatMap_singleton, f4, f1, if_pos ⟨by rw [Gets, q]; trivial, s⟩]
          rfl
        · rw [if_neg d, if_neg (by simpa using d)]) [] rest []
    simp only [List.append_nil, rebuild] at this
    rw [e1, e2, ← this, ea, List.map_map, List.flatMap_eq_nil_iff.2 fun _ _ => rfl, ← List.map_eq_flatMap]
    rfl
  · have : hashesTo P r g l v = partHash r g i (partBytes l i) := by
      rw [hashesTo, List.flatMap_congr (g := fun k => if k = i then partHash r g k (partBytes l k) else []) fun k hk => ?_,
        flatMap_single List.nodup_range, if_pos (List.mem_range.2 hi)]
      by_cases c : k = i
      · subst c; rw [if_pos hz, if_pos rfl]
      · rw [if_neg fun q => c (one k (List.mem_range.1 hk) q), if_neg c]
    exact (congrArg (List.take 64 <| · ++ _) this).trans (List.take_left' (by simp [partHash, digest]))

end Refine.SeedEngine.Batch.Proof
