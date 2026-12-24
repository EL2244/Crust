import Refine.SeedEngine.Statement.PadsWide
import Refine.SeedEngine.Proof.Honest.WidePadsMath
import Refine.SeedEngine.Proof.Honest.Pads
import Refine.SeedEngine.Proof.Bundle.Rings
/-! # The pads of a round cancel in all rings -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Wide
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Pads

theorem written_length {P : Plan} (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) {v : Vec}
    (hv : Told (deg P) (step P p).ring (step P p).count.val v) : (Party.written P (step P p) v).length = size (step P p) := by
  have has := hv.has h.degree
  unfold Party.written size
  split
  · rename_i c hk
    have ok := (h.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    simp only [hk] at ok
    rw [ok.1] at has
    simp [voids, cells, has.2, hk]
  · rename_i hk
    rw [has.encode_length hv.ok]
    split
    · exact absurd ‹_› (hk _)
    · rfl

theorem padsWide_holds : PadsWide := by
  intro P setup seed k r g x y m h ag h1 hr hx M
  have hm := h.degree
  have message {j} (hj : j ∈ allTargets P) :
      m j = bundles (k j) P (x j).mem r g ++ ringBundleBytes (k j) P (x j).mem r g ++ (places P r).flatMap (bytesOf P k r g x j) ∧
      ∀ p ∈ mineOf P r j, Told (deg P) (step P p).ring (step P p).count.val ((x j).part p) ∧ ∀ l ∈ (listed (preparers P)).erase j,
        Sends (step P p) l → Told (deg P) (step P p).ring (step P p).count.val (padOf P k r g j l p) := by
    obtain ⟨e1, e4, e2, e3, e, can⟩ := hx j hj
    have mi : (x j).mine = mineOf P r j := by rw [Party.mine, e1, e2, e4, mineOf]
    unfold Party.round at e
    obtain ⟨-, e⟩ := need_bind.1 e
    split at e
    · simp [halts_pure] at e
    obtain ⟨parts, hp, e⟩ := draws_bind.1 e
    split at e
    swap
    · cases e
    simp only [halts_pure, Prod.mk.injEq, Except.ok.injEq] at e
    obtain ⟨e, -⟩ := e
    rw [mi, e1, e2, e3, e4] at hp
    rw [mi, e1, e2, e3] at e
    have nd : (mineOf P r j).Nodup := ((h.places_sorted h1 hr).imp ne_of_lt).filter _
    obtain ⟨rfl, hq⟩ := fold_at (T := fun l => padTape (k j) l "seed-engine/pad" (le 2 r ++ g)) nd hp
    refine ⟨?_, fun p hp => ?_⟩
    · rw [← e, List.zipWith_map, List.zipWith_self]
      exact congrArg _ (flatten_filter (fun p => Sends (step P p) j ∧ (step P p).packed = none)
        (fun p => Party.written P (step P p) (final P k r g x j p)) (places P r))
    · have ok := (h.sized ((h.mem_places h1 hr).1 (List.mem_filter.1 hp).1).1).ring
      refine ⟨.of_decode ok (can p (mi ▸ hp)), fun l hl s => ?_⟩
      obtain ⟨_, _, e⟩ := hq l hl p hp s
      exact .of_nextVec ok e
  have fin {j p} (hj : j ∈ allTargets P) (hp : p ∈ mineOf P r j) := moved_lanes (P := P) (me := j) (a := padOf P k r g j) hm
    ((message hj).2 p hp).1 ((message hj).2 p hp).2
  have len {j p} (hj : j ∈ allTargets P) (hp : p ∈ places P r) :
      (bytesOf P k r g x j p).length = if Sends (step P p) j then sent (step P p) else 0 := by
    unfold bytesOf sent
    split
    · rename_i c
      rw [final, written_length h ((h.mem_places h1 hr).1 hp).1 (fin hj (List.mem_filter.2 ⟨hp, decide_eq_true c⟩)).1]
      simp [c.1, c.2]
    · rename_i c
      by_cases s : Sends (step P p) j
      · have : (step P p).packed.isSome := Option.isSome_iff_ne_none.2 fun e => c ⟨s, e⟩
        simp [this]
      · simp [s]
  have head {j} (hj : j ∈ allTargets P) : (bundles (k j) P (x j).mem r g ++ ringBundleBytes (k j) P (x j).mem r g).length =
      if (preparers P).testBit j then bundled P r else 0 := by
    rw [List.length_append, (bundles_fit _ _ _ _ _ []).1, RingBundle.bytes_length]
    split
    · rfl
    · rename_i c
      have one : P.terms.slots.val = 1 := by
        by_contra n
        have := h.parties.2.2.2 (by have := h.slots_bounds; omega) h.kind.1
        rw [this, Nat.testBit_two_pow_sub_one] at c
        exact c (decide_eq_true (h.target_lt hj))
      simp [bundledFirst, ringBundles, ringBundled, h.bundle_one h1 hr one, ringBytes]
  have sent' {j} (hj : j ∈ allTargets P) {L : List ℕ} (hL : ∀ p ∈ L, p ∈ places P r) : sentBy P r j L =
      (bundles (k j) P (x j).mem r g ++ ringBundleBytes (k j) P (x j).mem r g).length + (L.map fun p => (bytesOf P k r g x j p).length).sum := by
    rw [sentBy, head hj, List.map_congr_left fun p hp => len hj (hL p hp)]
  refine ⟨fun v hv => ?_, fun j hj => ⟨_, _, (bundles_fit _ _ _ _ _ []).1, (message hj).1⟩, ?_⟩
  · have hj := Relay.holder_mem hv
    rw [at_rank hv, sent' hj fun _ a => a, (message hj).1, List.length_append, List.length_flatMap]
  intro i hi s hp hk
  have lt := Relay.place_lt h h1 hr hi
  have mem : (places P r)[i]! ∈ places P r := by rw [getElem!_pos (places P r) i hi]; exact List.getElem_mem hi
  have hin (v) (hv : v ∈ sendersOf P (step P (places P r)[i]!)) : (places P r)[i]! ∈ mineOf P r (holder P v) ∧ partIn P r M i v =
      Party.written P (step P (places P r)[i]!) (final P k r g x (holder P v) (places P r)[i]!) := by
    obtain ⟨a, s⟩ := Relay.mem_senders.1 hv
    have hj := Relay.holder_mem a
    refine ⟨List.mem_filter.2 ⟨mem, decide_eq_true ⟨s, hp⟩⟩, ?_⟩
    have l := len hj mem
    rw [if_pos s] at l
    rw [partIn, piece, at_rank a, sent' hj fun _ c => List.mem_of_mem_take c, (message hj).1, ← l, piece_flatMap _ _ _ _ hi, bytesOf, if_pos ⟨s, hp⟩]
  simp only [s] at hk ⊢
  clear mem hp s
  generalize (places P r)[i]! = p at *
  have hs := Relay.senders_holders h lt
  have each (j) (hj : j ∈ listed (step P p).senders.val) : j ∈ allTargets P ∧ p ∈ mineOf P r j := by
    rw [← hs] at hj
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hj
    exact ⟨Relay.holder_mem (Relay.mem_senders.1 hv).1, (hin v hv).1⟩
  have dec : ((sendersOf P (step P p)).map (partIn P r M i)).mapM (decode (step P p).ring (step P p).count.val) =
      some ((listed (step P p).senders.val).map fun j => final P k r g x j p) := by
    rw [Codes.mapM_some, ← hs, List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun v hv => ?_
    simp only [Function.comp]
    rw [(hin v hv).2, written_whole hk]
    exact (fin (Relay.holder_mem (Relay.mem_senders.1 hv).1) (hin v hv).1).1.reads hm
  rw [sumOf, dec, Option.map_some, List.foldl_map, partSum]
  have z := Told.zero (m := deg P) (c := (step P p).count.val) (h.sized lt).ring
  obtain ⟨a1, a2⟩ := fold_add hm (f := fun j => final P k r g x j p) z fun j hj => (fin (each j hj).1 (each j hj).2).1
  obtain ⟨b1, b2⟩ := fold_add hm z fun j hj => ((message (each j hj).1).2 p (each j hj).2).1
  refine congrArg some (a1.ext hm b1 fun n => ?_)
  rw [a2, b2]
  unfold final
  rw [List.map_congr_left fun j hj => (fin (each j hj).1 (each j hj).2).2 n, List.sum_map_add]
  have lt' (j) (hj : j ∈ members (step P p).senders.val) : j < P.terms.n.val :=
    h.target_lt (each j (List.mem_toFinset.1 (listed_toFinset _ ▸ hj))).1
  have zero := cancel (members (step P p).senders.val) (fun j l => lanes (step P p).ring (padOf P k r g j l p) n) fun j hj l hl ne => by
    rw [pad_symm ag r g (lt' j hj) (lt' l hl) ne]
  have inner {A : Type} [AddCommMonoid A] (j : ℕ) (f : ℕ → A) :
      (((listed (preparers P)).erase j).map fun l => if Sends (step P p) l then f l else 0).sum =
        ∑ l ∈ (members (step P p).senders.val).erase j, f l := by
    rw [← List.sum_toFinset _ ((listed_nodup _).erase j), ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, List.mem_toFinset, (listed_nodup _).mem_erase_iff, mem_listed, Finset.mem_erase, members, Finset.mem_range]
    exact ⟨fun a => ⟨a.1.1, a.1.2.1, a.2⟩, fun a => ⟨⟨a.1, a.2.1, h.sender_prepares lt a.2.2⟩, a.2.2⟩⟩
  simp only [inner]
  rw [← List.sum_toFinset (fun j => ∑ l ∈ (members (step P p).senders.val).erase j, _) (listed_nodup _), listed_toFinset, zero, add_zero]

end Refine.SeedEngine.Batch.Proof.Wide
