import Refine.MoulinHelped.Proof.Task.Places
open Common MoulinHelped
/-! # Values that meet the premises of the claims on a party

A setup with committees of five and of three parties, with threshold 3 and one corrupt party at most, a scheme with the lengths of ML-KEM-1024 (and no security), both committees
as values of the code, a share, and tasks of each kind. -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (X : Tables)
open Result
namespace Witness

abbrev parties : Setup := ⟨8, 1, 1, 1, 1, 256, ∅, fun j => if j.val < 5 then 0 else 1, fun j => if j.val < 5 then j.val + 1 else j.val - 4,
  fun _ => 3, fun _ => .c32, fun _ => 1⟩
theorem on_zero : parties.members 0 = ({0, 1, 2, 3, 4} : Finset (Fin 8)) := by decide
theorem on_one : parties.members 1 = ({5, 6, 7} : Finset (Fin 8)) := by decide
theorem on_more (ρ : ℕ) : parties.members (ρ + 2) = ∅ := filter_eq_empty_iff.2 fun j _ => by
  show ¬ (if j.val < 5 then 0 else 1) = ρ + 2
  split <;> omega
theorem laid : Laid parties := by
  refine ⟨⟨by decide, fun ρ => ?_⟩, fun ρ => ?_⟩
  · refine ⟨fun i hi j hj h => ?_, by rw [show parties.corrupt = ∅ from rfl, inter_empty]; exact Nat.zero_le _, ?_⟩
    · have e : parties.committee i = parties.committee j := (mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm
      exact (by decide : ∀ i j : Fin 8, i < j → parties.committee i = parties.committee j → parties.point i < parties.point j) i j h e
    · match ρ with
      | 0 => rw [on_zero]; exact .inr ⟨by decide, by decide, rfl⟩
      | 1 => rw [on_one]; exact .inr ⟨by decide, by decide, rfl⟩
      | ρ + 2 => exact .inl (on_more ρ)
  · match ρ with
    | 0 => rw [on_zero]; decide
    | 1 => rw [on_one]; decide
    | ρ + 2 => rw [on_more]; simp
def scheme : Kem := ⟨fun d => (List.replicate 1568 (d 0), []), fun _ r => (List.replicate 1568 0, r), fun _ _ => 0, (·.length = 1568), (·.length = 1568)⟩
theorem sized : Sized scheme := ⟨fun _ => List.length_replicate, fun _ _ _ => List.length_replicate, fun _ => Iff.rfl⟩
/-- Tables whose hash repeats the last byte of its input. -/
def tables : Tables := ⟨fun | .hash y => fun _ => y.getLastD 0 | .g .. => 0 | .prf .. => 0, fun z => z.law.support_nonempty.some, scheme, 0,
  fun _ => Classical.arbitrary _, 0, 0⟩
/-- A committee of n parties, whose context ends with the byte b. -/
def committeeBytes (n : ℕ) (b : Fin 256) : Bytes :=
  ([3, n, 72, 1].map (.ofNat 256) ++ (List.range n).flatMap (fun p => List.replicate 1568 (.ofNat 256 p)) ++ List.replicate 95 0) ++ [b]
theorem committee_key {n p : ℕ} (b) (hp : p < n) : ((committeeBytes n b).drop (4 + 1568 * p)).take 1568 = List.replicate 1568 (.ofNat 256 p) := by
  have e := blockAt_flat (w := 1568) (f := fun p => List.replicate 1568 (Fin.ofNat 256 p)) (l := List.range n) (fun _ _ => List.length_replicate) p
    (by simpa using hp)
  have l : ((List.range n).flatMap fun p => List.replicate 1568 (Fin.ofNat 256 p)).length = 1568 * n := by
    rw [List.length_flatMap]; simp only [List.length_replicate, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]; omega
  rw [committeeBytes, List.append_assoc, List.append_assoc, ← List.drop_drop, List.drop_left' (i := 4) rfl, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega), ← blockAt_eq, e, List.getElem_range]
theorem committee_formed {n : ℕ} (b) (hn : n ≤ 128) : Formed 3 n 1 (committeeBytes n b) := by
  refine ⟨rfl, ?_, (List.nodup_map_iff_inj_on List.nodup_range).2 fun i hi j hj e => ?_⟩
  · simp only [committeeBytes, List.length_append, List.length_flatMap, List.length_replicate, List.map_const', List.length_range, List.sum_replicate,
      smul_eq_mul, List.length_map, List.length_cons, List.length_nil]; omega
  · have hi := List.mem_range.1 hi; have hj := List.mem_range.1 hj
    rw [committee_key b hi, committee_key b hj] at e
    have := congrArg Fin.val ((List.replicate_right_inj (by omega)).1 e)
    simp only [Fin.val_ofNat] at this; omega
theorem committee_hash (n b) : tables.hashOf "cohort" [committeeBytes n b] = fun _ => b := by
  funext i
  show (encode [label "cohort", committeeBytes n b]).getLastD 0 = b
  simp only [encode_form, committeeBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, ← List.cons_append, List.getLastD_concat]
theorem committee (ρ n : ℕ) (b) (hn : #(parties.members ρ) = n) (h3 : 3 ≤ n) (h : n ≤ 128) : ∃ c, CommitteeIs (G := parties) c ρ (committeeBytes n b) := by
  have f := committee_formed b h
  have := usize_big
  obtain ⟨r, -, hr⟩ := spec_imp_exists (committee_read (Slice.from (unbytes (committeeBytes n b)) (by rw [unbytes_length, f.2.1]; omega)))
  obtain ⟨a, c, -, d⟩ := f.head (by omega) (by omega) (by omega)
  simp only [Slice.from_val, bytes_unbytes, a, c, d] at hr
  rw [if_pos ⟨le_rfl, by omega, h3, h3, h, f⟩] at hr
  obtain ⟨c, -, h1, h2⟩ := hr
  exact ⟨c, h1, hn ▸ f, card_pos.1 (by omega), h2, rfl⟩
def key : KeyInfo := ⟨0, 0, 0, 0, 0⟩
def stored : Stored := ⟨List.replicate 64 0, 0, 0, 0, fun _ => List.replicate 64 0⟩
theorem share (c) (hc : CommitteeIs (G := parties) c 0 (committeeBytes 5 0)) : ∃ s, ShareIs (G := parties) tables s (0 : Fin 8) key (committeeBytes 5 0) stored := by
  have := usize_big
  obtain ⟨m, -, hm⟩ := spec_imp_exists (Fips.expand_spec (X := tables.core) (arr 32#usize 0) (tables.expands _))
  obtain ⟨k, -, hk⟩ := spec_imp_exists (Fips.new_spec (T := 0) hm (t := .from (List.replicate 1536 0#u32) (by simp only [List.length_replicate]; omega))
    (by simp only [Rust.Below, alloc.vec.Vec.from_val, nats, List.map_replicate, Pi.zero_apply, ZMod.val_zero, List.ofFn_const]; rfl))
  rw [show Rust.fixed 32 (arr 32#usize 0).val = 0 from fixed_arr 32#usize 0] at hk
  refine ⟨⟨⟨arr 64#usize 0, c, k⟩, 1#u8, alloc.vec.Vec.from (List.replicate 5912 0#u64) (by simp only [List.length_replicate]; omega),
    alloc.vec.Vec.from (List.replicate 2608 0#u32) (by simp only [List.length_replicate]; omega),
    alloc.vec.Vec.from (List.replicate 320 0#u8) (by simp only [List.length_replicate]; omega)⟩,
    ⟨(bytes_arr64 0).trans (List.ofFn_const ..), hc, hk⟩, ⟨rfl, rfl⟩, rfl, rfl, ?_, ?_, funext fun i => by simp [MoulinMajority.cut, stored]; rfl, ?_,
    fun _ => List.length_replicate⟩
  · simp only [HoldsP, alloc.vec.Vec.from_val, nats, List.map_replicate, stored, Pi.zero_apply, Prod.fst_zero, ZMod.val_zero, List.map_const',
      List.length_range]; rfl
  · simp only [HoldsQ, alloc.vec.Vec.from_val, nats, List.map_replicate, stored, Pi.zero_apply, Prod.snd_zero, ZMod.val_zero, List.map_const',
      List.length_range]; rfl
  · show bytes (alloc.vec.Vec.from _ _).val = (List.range #(parties.members 0)).flatMap fun _ => List.replicate 64 0
    rw [alloc.vec.Vec.from_val, on_zero]; decide +kernel
end Witness
open Refine.Helped.Witness
/-- The premises of the claims hold together: two committees with distinct hashes, a party of each whose key comes from a seed and
whose partners' keys are valid, a share, tasks of each kind that pass their tests, with signers and helpers, and a caller's side for each call. -/
def PartyMet : Prop := ∃ (G : Setup) (X : Tables) (c c' : committee.Committee) (y y' : Bytes) (kem : Array U8 64#usize) (j j' : Party G)
    (s : committee.Share) (key : KeyInfo) (x : Stored), Laid G ∧ Sized X.K ∧ CommitteeIs (G := G) c key.committee y ∧ CommitteeIs (G := G) c' 1 y' ∧ key.committee ≠ 1 ∧
  X.hashOf "cohort" [y] ≠ X.hashOf "cohort" [y'] ∧ j ∈ G.members key.committee ∧ j' ∈ G.members 1 ∧ keyIn y j = ownKey X kem ∧ keyIn y' j' = ownKey X kem ∧
  (∀ i ∈ G.members key.committee, X.K.key (keyIn y i)) ∧ (∀ i ∈ G.members 1, X.K.key (keyIn y' i)) ∧ ShareIs X s j key y x ∧
  (∃ T, #T < #(G.members key.committee) ∧ (Task.batch (G.members key.committee) key ⟨4, 0, 0, T⟩ : MoulinHelped.Task G).Ok ∧ (Task.batch (G.members key.committee) key ⟨4, 2, 4, T⟩ : MoulinHelped.Task G).Ok) ∧
  (Task.reshare (G.members key.committee) key 1 : MoulinHelped.Task G).Ok ∧ ∀ seed first seeds, ∃ l, Given seed first seeds l
theorem partyMet : PartyMet := by
  obtain ⟨c, hc⟩ := committee 0 5 0 (by rw [on_zero]; rfl) (by omega) (by omega)
  obtain ⟨c', hc'⟩ := committee 1 3 1 (by rw [on_one]; rfl) (by omega) (by omega)
  obtain ⟨s, hs⟩ := share c hc
  have own : ownKey tables (arr 64#usize 0) = List.replicate 1568 (.ofNat 256 0) := by
    rw [ownKey, show Rust.fixed 64 (arr 64#usize 0).val = 0 from fixed_arr 64#usize 0]; rfl
  have card : #(parties.members 0) = 5 := by rw [on_zero]; rfl
  have ne : (parties.members 0).Nonempty := hc.2.2.1
  have enough : parties.minBatch 0 ≤ #(parties.members 0) ∧ #({1, 2, 3} : Finset ℕ) = parties.threshold 0 ∧ {1, 2, 3} ⊆ (parties.members 0).image parties.point := by
    rw [on_zero]; decide
  refine ⟨parties, tables, c, c', _, _, arr 64#usize 0, (0 : Fin 8), (5 : Fin 8), s, key, stored, laid, sized, hc, hc', by decide, ?_, by decide, by decide,
    (committee_key 0 (p := 0) (by omega)).trans own.symm, (committee_key 1 (p := 0) (by omega)).trans own.symm, fun i hi => ?_, fun i hi => ?_, hs,
    ⟨{1, 2, 3}, card.ge.trans_lt' (by decide), ⟨subset_rfl, ne, enough, by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩,
      ⟨subset_rfl, ne, enough, by decide, by decide, by decide, .inr ⟨le_rfl, card.ge, by decide, card.ge.trans' (by decide)⟩⟩⟩,
    ⟨subset_rfl, ne, card.ge.trans' (by decide), by decide, rfl, hc'.2.2.1⟩, fun seed first seeds => ?_⟩
  · rw [committee_hash, committee_hash]; exact fun e => absurd (congrFun e 0) (by decide)
  · have := laid.point_le hi
    rw [show #(parties.members key.committee) = 5 from card] at this
    rw [keyIn, committee_key 0 (by omega)]; exact List.length_replicate
  · have := laid.point_le hi
    rw [show #(parties.members 1) = 3 by rw [on_one]; rfl] at this
    rw [keyIn, committee_key 1 (by omega)]; exact List.length_replicate
  · exact ⟨{ host := ⟨seed.getD 0, first, fun n => (seeds[n]?.map fun s => Rust.fixed 64 s.val).getD 0⟩ }, rfl, rfl,
      fun s h => by rw [show seed = some s from h]; rfl, rfl, fun n h => by simp [List.getElem?_eq_getElem h]⟩
end Refine.Helped
