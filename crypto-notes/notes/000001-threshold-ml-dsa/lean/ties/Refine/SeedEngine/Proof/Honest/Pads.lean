import Refine.SeedEngine.Proof.Honest.PadsMath
import Refine.SeedEngine.Proof.Honest.PadsParts
/-! # The pads of a round cancel -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Pads
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The places of round r for which j sends a part. -/
def mineOf (P : Plan) (r j : ℕ) : List ℕ := (places P r).filter fun p => Sends (step P p) j ∧ (step P p).packed = none
/-- The pad of place p between j and l, as j draws it. -/
def padOf (P : Plan) (k : ℕ → keys.Keys) (r : ℕ) (g : Bytes) (j l : ℕ) : ℕ → Vec :=
  pads P (padTape (k j) l "seed-engine/pad" (le 2 r ++ g)) ((mineOf P r j).filter fun a => Sends (step P a) l) 0
/-- The padded part of j. -/
def final (P : Plan) (k : ℕ → keys.Keys) (r : ℕ) (g : Bytes) (x : ℕ → Party) (j p : ℕ) : Vec :=
  moved P j (padOf P k r g j) ((listed (preparers P)).erase j) p ((x j).part p)
/-- The bytes of j for place p. -/
def bytesOf (P : Plan) (k : ℕ → keys.Keys) (r : ℕ) (g : Bytes) (x : ℕ → Party) (j p : ℕ) : Bytes :=
  if Sends (step P p) j ∧ (step P p).packed = none then Party.written P (step P p) (final P k r g x j p) else []

theorem flatten_filter {α : Type} (c : ℕ → Prop) [DecidablePred c] (f : ℕ → List α) (L : List ℕ) :
    ((L.filter fun p => c p).map f).flatten = L.flatMap fun p => if c p then f p else [] := by
  induction L with
  | nil => rfl
  | cons a L ih => by_cases e : c a <;> simp [e, ih]

theorem pad_symm {P : Plan} {setup seed k} (a : Agree P.terms setup seed k) (r : ℕ) (g : Bytes) {j l : ℕ} (hj : j < P.terms.n.val)
    (hl : l < P.terms.n.val) (ne : j ≠ l) : padOf P k r g j l = padOf P k r g l j := by
  unfold padOf
  congr 1
  · exact a.padTape hj hl ne.symm ..
  · simp only [mineOf, List.filter_filter]
    exact List.filter_congr fun p _ => by by_cases c : Sends (step P p) j <;> by_cases d : Sends (step P p) l <;> simp [c, d]

variable {aes P k r g x x' m} (h : Sending aes P k r g x x' m) (hr : r ≤ rounds P)
include h hr

theorem message {j : ℕ} (hj : j ∈ allTargets P) : 1 ≤ r ∧
    m j = bundles (k j) P (x j).mem r g ++ (places P r).flatMap (bytesOf P k r g x j) ∧ ∀ p ∈ mineOf P r j,
      ((x j).part p).Fills (deg P) 1 (step P p).ring (step P p).count.val ∧ ∀ l ∈ (listed (preparers P)).erase j, Sends (step P p) l →
        (padOf P k r g j l p).Fills (deg P) 1 (step P p).ring (step P p).count.val := by
  obtain ⟨y, e, -⟩ := h.round hj hr
  obtain ⟨e1, e2, e3, -, T⟩ := h.state j hj
  have e4 := h.me hj
  have h1 : 1 ≤ r := by omega
  obtain ⟨need, ow, -, parts, hp, hm, -⟩ := Party.round_ok (e1 ▸ h.plain) (by rw [e1]; omega) e
  have mi : (x j).mine = mineOf P r j := by rw [Party.mine, e1, e2, e4, mineOf]
  rw [mi, e1, e2, e3, e4] at hp
  rw [mi, e1, e2, e3] at hm
  rw [e1, e2, e4] at need
  rw [e1, e2] at ow
  have nd : (mineOf P r j).Nodup := ((h.plain.places_sorted h1 hr).imp ne_of_lt).filter _
  obtain ⟨rfl, hq⟩ := fold_at (T := fun l => padTape (k j) l "seed-engine/pad" (le 2 r ++ g)) nd hp
  refine ⟨h1, ?_, fun p hp => ?_⟩
  · rw [hm, List.zipWith_map, List.zipWith_self]
    exact congrArg _ (flatten_filter (fun p => Sends (step P p) j ∧ (step P p).packed = none)
      (fun p => Party.written P (step P p) (final P k r g x j p)) (places P r))
  · obtain ⟨a, b⟩ := List.mem_filter.1 hp
    have b := of_decide_eq_true b
    have lt := ((h.plain.mem_places h1 hr).1 a).1
    refine ⟨part_fills h.plain e1 T lt (mi ▸ hp) (ow p a) (need p a b.1), fun l hl s => ?_⟩
    obtain ⟨_, _, e⟩ := hq l hl p hp s
    exact Vec.Fills.of_nextVec _ (h.plain.stepsF p lt).1 e

theorem final_fills {j p : ℕ} (hj : j ∈ allTargets P) (hp : p ∈ mineOf P r j) :
    (final P k r g x j p).Fills (deg P) 1 (step P p).ring (step P p).count.val ∧ ∀ i, lane (final P k r g x j p) i =
      lane ((x j).part p) i + (((listed (preparers P)).erase j).map fun l =>
        if Sends (step P p) l then (if j < l then lane (padOf P k r g j l p) i else -lane (padOf P k r g j l p) i) else 0).sum :=
  moved_lanes h.plain.degree ((message h hr hj).2.2 p hp).1 ((message h hr hj).2.2 p hp).2

theorem bytes_length {j p : ℕ} (hj : j ∈ allTargets P) (hp : p ∈ places P r) :
    (bytesOf P k r g x j p).length = if Sends (step P p) j then sent (step P p) else 0 := by
  have lt := ((h.plain.mem_places (message h hr hj).1 hr).1 hp).1
  unfold bytesOf sent
  split
  · rename_i c
    rw [written_length h.plain lt (final_fills h hr hj (List.mem_filter.2 ⟨hp, decide_eq_true c⟩)).1]
    simp [c.1, c.2]
  · rename_i c
    by_cases s : Sends (step P p) j
    · have : (step P p).packed.isSome := by
        rw [Option.isSome_iff_ne_none]
        exact fun e => c ⟨s, e⟩
      simp [this]
    · simp [s]

theorem head_length {j : ℕ} (hj : j ∈ allTargets P) :
    (bundles (k j) P (x j).mem r g).length = if (preparers P).testBit j then bundled P r else 0 := by
  rw [(bundles_fit _ _ _ _ _ []).1]
  split
  · exact (h.plain.bundled (message h hr hj).1 hr).symm
  · rename_i c
    have h1 := (message h hr hj).1
    have one : P.terms.slots.val = 1 := by
      by_contra n
      have := h.plain.parties.2.2.2 (by have := h.plain.slots_bounds; omega) h.plain.kind.1
      rw [this, Nat.testBit_two_pow_sub_one] at c
      exact c (decide_eq_true (h.plain.target_lt hj))
    simp [bundledFirst, h.plain.bundle_one h1 hr one, ringBytes]

theorem sentBy_eq {j : ℕ} (hj : j ∈ allTargets P) {L : List ℕ} (hL : ∀ p ∈ L, p ∈ places P r) :
    sentBy P r j L = (bundles (k j) P (x j).mem r g).length + (L.map fun p => (bytesOf P k r g x j p).length).sum := by
  rw [sentBy, head_length h hr hj, List.map_congr_left fun p hp => bytes_length h hr hj (hL p hp)]

omit h hr in
theorem at_rank {v : ℕ} (hv : v ∈ ranks P) : ((allTargets P).map m)[v]! = m (holder P v) := by
  have := Relay.mem_ranks.1 hv
  simp [holder, this]

theorem fits : Fits P r ((allTargets P).map m) := fun v hv => by
  have hj := Relay.holder_mem hv
  rw [at_rank hv, h.plain.sentIn_batch h.plain.simple.batch, sentBy_eq h hr hj fun _ a => a, (message h hr hj).2.1]
  exact ⟨by simp [List.length_flatMap], (bundles_fit ..).2, by simp [RingsFit, h.plain.ringBundles (message h hr hj).1 hr],
    by rw [Relay.shortPoints_none (h.plain.no_short (message h hr hj).1 hr)]; rfl⟩

/-- The part of a sender in its message. -/
theorem part_in {i v : ℕ} (hi : i < (places P r).length) (hv : v ∈ sendersOf P (step P (places P r)[i]!))
    (hp : (step P (places P r)[i]!).packed = none) : (places P r)[i]! ∈ mineOf P r (holder P v) ∧ partIn P r ((allTargets P).map m) i v =
      Party.written P (step P (places P r)[i]!) (final P k r g x (holder P v) (places P r)[i]!) := by
  obtain ⟨a, s⟩ := Relay.mem_senders.1 hv
  have hj := Relay.holder_mem a
  have mem : (places P r)[i]! ∈ places P r := by rw [getElem!_pos (places P r) i hi]; exact List.getElem_mem hi
  refine ⟨List.mem_filter.2 ⟨mem, decide_eq_true ⟨s, hp⟩⟩, ?_⟩
  have len := bytes_length h hr hj mem
  rw [if_pos s] at len
  rw [partIn, piece, at_rank a, sentBy_eq h hr hj fun _ c => List.mem_of_mem_take c, (message h hr hj).2.1, ← len,
    piece_flatMap _ _ _ _ hi, bytesOf, if_pos ⟨s, hp⟩]

theorem sums {i : ℕ} (hi : i < (places P r).length) (hp : (step P (places P r)[i]!).packed = none)
    (hk : ∀ c, (step P (places P r)[i]!).kind ≠ .Cut c) : sumOf (step P (places P r)[i]!).ring (step P (places P r)[i]!).count.val
      ((sendersOf P (step P (places P r)[i]!)).map (partIn P r ((allTargets P).map m) i)) = some (partSum P x (places P r)[i]!) := by
  have h1 : 1 ≤ r := by
    have := h.plain.preparers_card
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < (members (preparers P)).card by omega)
    refine (message h hr (j := j) ?_).1
    rw [← listed_toFinset, List.mem_toFinset, mem_listed] at hj
    exact mem_listed.2 ⟨hj.1, by simp [hj.2]⟩
  have lt := Relay.place_lt h.plain h1 hr hi
  have hin := fun v hv => part_in h hr (v := v) hi hv hp
  generalize (places P r)[i]! = p at *
  have hs := Relay.senders_holders h.plain lt
  have each (j) (hj : j ∈ listed (step P p).senders.val) : j ∈ allTargets P ∧ p ∈ mineOf P r j := by
    rw [← hs] at hj
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hj
    exact ⟨Relay.holder_mem (Relay.mem_senders.1 hv).1, (hin v hv).1⟩
  have dec : ((sendersOf P (step P p)).map (partIn P r ((allTargets P).map m) i)).mapM (decode (step P p).ring (step P p).count.val) =
      some ((listed (step P p).senders.val).map fun j => final P k r g x j p) := by
    rw [Codes.mapM_some, ← hs, List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun v hv => ?_
    simp only [Function.comp]
    rw [(hin v hv).2, written_whole hk]
    exact (final_fills h hr (Relay.holder_mem (Relay.mem_senders.1 hv).1) (hin v hv).1).1.decode_encode h.plain.degree
  rw [sumOf, dec, Option.map_some, List.foldl_map, partSum]
  have z := Vec.Fills.zero (deg P) 1 (h.plain.stepsF p lt).1 (step P p).count.val
  obtain ⟨a1, a2⟩ := fold_add h.plain.degree z fun j hj => (final_fills h hr (each j hj).1 (each j hj).2).1
  obtain ⟨b1, b2⟩ := fold_add h.plain.degree z fun j hj => ((message h hr (each j hj).1).2.2 p (each j hj).2).1
  refine congrArg some (lane_ext a1 b1 fun n => ?_)
  rw [a2, b2, List.map_congr_left fun j hj => (final_fills h hr (each j hj).1 (each j hj).2).2 n, List.sum_map_add]
  obtain ⟨setup, seed, ag⟩ := h.keys
  have lt' (j) (hj : j ∈ members (step P p).senders.val) : j < P.terms.n.val :=
    h.plain.target_lt (each j (List.mem_toFinset.1 (listed_toFinset _ ▸ hj))).1
  have zero := cancel (members (step P p).senders.val) (fun j l => lane (padOf P k r g j l p) n) fun j hj l hl ne => by
    rw [pad_symm ag r g (lt' j hj) (lt' l hl) ne]
  have inner (j : ℕ) (f : ℕ → K × F × Fq) : (((listed (preparers P)).erase j).map fun l => if Sends (step P p) l then f l else 0).sum =
      ∑ l ∈ (members (step P p).senders.val).erase j, f l := by
    rw [← List.sum_toFinset _ ((listed_nodup _).erase j), ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, List.mem_toFinset, (listed_nodup _).mem_erase_iff, mem_listed, Finset.mem_erase, members, Finset.mem_range]
    exact ⟨fun a => ⟨a.1.1, a.1.2.1, a.2⟩, fun a => ⟨⟨a.1, a.2.1, h.plain.sender_prepares lt a.2.2⟩, a.2.2⟩⟩
  simp only [inner]
  rw [← List.sum_toFinset (fun j => ∑ l ∈ (members (step P p).senders.val).erase j, _) (listed_nodup _), listed_toFinset, zero, add_zero]

theorem passes : Passes P r ((allTargets P).map m) := by
  refine ⟨fits h hr, fun i hi => ?_, fun v _ => by rw [Relay.verdictTo_batch h.plain h.plain.simple.batch]; rfl⟩
  unfold answer
  dsimp only
  split
  · rename_i c hk
    have h1 : 1 ≤ r := by
      by_contra n
      have := h.plain.preparers_card
      obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < (members (preparers P)).card by omega)
      refine n (message h hr (j := j) ?_).1
      rw [← listed_toFinset, List.mem_toFinset, mem_listed] at hj
      exact mem_listed.2 ⟨hj.1, by simp [hj.2]⟩
    have lt := Relay.place_lt h.plain h1 hr hi
    have hp := Relay.unpacked_of_kind h.plain lt (by rw [hk]; nofun) (by rw [hk]; nofun)
    rw [cutAnswer, Option.isSome_map, Option.isSome_iff_exists]
    refine ⟨(sendersOf P (step P (places P r)[i]!)).map fun v =>
      (cellsOf (step P (places P r)[i]!) c (partIn P r ((allTargets P).map m) i v)).getD default, ?_⟩
    rw [Codes.mapM_some, List.map_map, List.map_map]
    refine List.map_congr_left fun v hv => ?_
    obtain ⟨a, b⟩ := part_in h hr hi hv hp
    have := (written_cut h.plain lt hk (final_fills h hr (Relay.holder_mem (Relay.mem_senders.1 hv).1) a).1).2
    rw [← b] at this
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 this
    simp only [Function.comp, e, Option.getD_some]
  · rename_i hk
    rw [Option.isSome_map]
    split
    · rfl
    · rename_i c
      rw [sums h hr hi (by simpa using c) fun c e => hk c e]
      rfl

end Refine.SeedEngine.Batch.Proof.Pads

namespace Refine.SeedEngine.Batch.Proof
theorem padsCancel_holds : PadsCancel := fun _ _ _ _ _ _ _ _ h hr => ⟨Pads.passes h hr, fun _ hi hp hk => Pads.sums h hr hi hp hk⟩
end Refine.SeedEngine.Batch.Proof
