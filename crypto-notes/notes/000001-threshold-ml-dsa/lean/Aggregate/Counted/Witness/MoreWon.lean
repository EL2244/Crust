import Aggregate.High.Statement.Inner
import Aggregate.RingForm.Statement.Circuit
import Aggregate.Counted.Witness.LayersWon
import Aggregate.Counted.Witness.MoreLayers
import Aggregate.Counted.Witness.FlatDigest
import Aggregate.High.Witness.Accepts
/-! # The games of the ring form and of the form near category 3 can be won on the wire -/
noncomputable section
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Aggregate.High
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Outer
open Aggregate.Flat3 hiding shapes mem_of_lookup known run verify core systems Accepts
open Aggregate.Flat3.Live
open Aggregate.Iop.Fields (K E4)
open Aggregate.Reader (Nw cut)
open Aggregate.High.Zeros in
theorem acceptsAny : ∃ n, ∀ z, Outer.Ends (fun c => some (Live.hash 0 c.2)) ((engine ⟨fun _ _ _ => 0, 0, 0⟩).verify
    { High.Zeros.claim 61 1 (2236 + n) with com := z }) True := by
  obtain ⟨s, hs, hb⟩ : ∃ s ∈ systems, s.1 = 61 := ⟨_, List.mem_cons_self, rfl⟩
  have h1 : 1 ≤ 1 := le_rfl
  have h2 : 1 ≤ 1024 := by decide
  have hy : systems.lookup s.1 = some s.2 ∧ s.2.1 = places 1 := by
    simp only [systems, More.highs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | (exact absurd hb (by decide))
  obtain ⟨hy, e1⟩ := hy
  let F : Fixed := ⟨fun _ _ _ => 0, 0, 0⟩
  obtain ⟨n, h⟩ := High.Zeros.run_accepts hs ((High.Zeros.claim 61 1 2236).system F s.2.2) rfl
  let x := High.Zeros.claim 61 1 (2236 + n)
  have hc : x.cls.val = s.1 := by rw [hb]; rfl
  obtain ⟨t', h⟩ := h ⟨⟨x.cls, none, 0, known F s.2.2 x 0⟩, x.proof, fun _ _ => none, fun _ => none⟩
    (by simp [x, Claim.proof, High.Zeros.words h1 h2]) rfl
  refine ⟨n, fun z => ⟨(0 : Val), rfl, (0 : Val), rfl, ends_keyed _ _ ?_⟩⟩
  change Outer.Ends _ (verify F x 0) True
  refine ⟨(0 : Val), rfl, ?_⟩
  simp only [hc, hy, Option.elim_some]
  rw [if_pos]
  · rw [system_eq h1 h2]
    exact ends_bind'.2 ⟨_, h, by simp [Ends]⟩
  refine ⟨trivial, ?_, ?_⟩
  · simp only [Claim.Fits, x, listSize_claim h2, signers h1 h2, High.Zeros.words h1 h2]
    exact ⟨h1, h2, e1, singleton_nonempty _, singleton_subset_iff.2 (mem_range.2 h1), Nat.zero_le _, by simp⟩
  · have a : ∀ l : Fin 4, (x.acc s.2.2).getD (4 * (s.2.2.MU + s.2.2.M + 6) + l) 0 = 0 := fun l => by
      rw [Claim.acc, List.getD_append_right]
      · simp only [x, High.Zeros.words h1 h2, zeros_getD, List.map_const']
      · rw [Flat.flat_len (c := 4)]
        · simp
        · intro k _; split <;> simp
    simp only [Claim.AccTrue, a]
    exact (by simp [Sys.tab, Claim.system, More.Pinned.system, More.System.sys, F] : _ = (0 : E4)).trans Reader.Wit.e4_zero.symm
open Aggregate.Planted.Witness in
theorem quiet (F x id) : _root_.Common.NoDraw (verify F x id) := fun u => by
  dsimp only
  cases systems.lookup x.cls.val with
  | none => trivial
  | some s =>
    simp only [Option.elim_some]
    split_ifs
    · exact Forgers.Witness.noDraw_map _ (Quiet.bind (Quiet.recv _) (fun _ => Quiet.bind (Quiet.playOn _ (fun _ _ => Quiet.pure _) _ _ _ _) fun _ =>
        Quiet.bind (fun t => Quiet.playOn _ (fun _ _ => Quiet.pure _) _ _ _ _ _) fun _ t => Quiet.need _ t) _)
    · trivial
end Aggregate.High
namespace Aggregate.Planted.More.Witness
open Classical Common Cost Form Forgers Forgers.Witness Fips204 Layers Layers.Witness
open Aggregate.Iop (Word)
open Aggregate.Iop.CompileOuter (Words)
open Cost.Data (code)
/-- At zero matrices, with the model's extractor and the bounds of the priced claims, a player that registers one list wins. -/
def CanBeWon : Prop := (∃ i : Ringed, i.Good ∧ i.b = priced ∧ i.v = 1024 ∧ Won (ringLayer i)) ∧
  ∃ i : Raised, i.Good ∧ i.b = priced ∧ i.v = 1024 ∧ Won (highLayer i)
/-- The built fields, with the model's extractor and the same bounds, are members of the two families. -/
def Members : Prop := (∀ F₀ file P, ∃ i : Ringed, i.fixed = RingForm.fixed F₀ file P Outer.koetter ∧ i.Good ∧
    i.b = priced ∧ i.v = 1024 ∧ i.form = RingForm.form i.fixed i.b Built.onRequest) ∧
  ∀ F₀ file, ∃ i : Raised, i.F = High.fixed F₀ file ∧ i.Good ∧ i.b = priced ∧ i.v = 1024 ∧ i.form = High.scheme i.F i.b
theorem members : Members :=
  ⟨fun _ _ _ => ⟨⟨_, _, priced, 1024⟩, rfl, ⟨fun _ _ _ _ _ => rfl, fun R D x _ => ring_ends _ R D x⟩, rfl, rfl, rfl⟩,
    fun _ _ => ⟨⟨_, _, priced, 1024⟩, rfl, ⟨fun _ _ _ _ _ => rfl, fun R D x _ => high_ends _ R D x⟩, rfl, rfl, rfl⟩⟩
theorem ring_won : ∃ i : Ringed, i.Good ∧ i.b = priced ∧ i.v = 1024 ∧ Won (ringLayer i) := by
  obtain ⟨pk, sk, hk, he⟩ := honest
  replace he : Expands 1024 16320 [(pk, 1)] := ⟨by simp, he.2⟩
  let i : Ringed := ⟨Reader.Wit.F0, (RingForm.Outer.core (RingForm.closed Reader.Wit.F0 Outer.koetter)).extract, priced, 1024⟩
  refine ⟨i, ⟨fun _ _ _ _ _ => rfl, fun R D x _ => ring_ends _ R D x⟩, rfl, rfl, ?_⟩
  have said (s) : (ringLayer i).said ([(pk, 1)], s, Reader.Wit.com0, .inr [], Reader.Wit.o0.bytes) =
      ((⟨[(pk, 1)], s, Reader.Wit.com0, .one [], Reader.Wit.o0.bytes⟩ : RingForm.Sub), ()) := by
    dsimp only [ringLayer]; rw [if_pos he, if_pos he]; rfl
  refine And.left (b := Hoped (ringLayer i)) <| won (X := ringLayer i) hk (.inl [(pk, 1)]) nofun (fun s => ([(pk, 1)], s, Reader.Wit.com0, .inr [], Reader.Wit.o0.bytes)) _
    (fun s => size_salted _ _ s) (fun _ => (0 : Digest.Family.Draws 8600)) (0 : Iop.KeyLists.Salt) (fun _ => some Reader.Wit.u0) [] ?_ ?_ ?_ ?_
    (key_short he) <;> rw [said]
  · exact fun _ _ => noDraw_via _ (noDraw_map _ (noDraw_prog _))
  · refine (congrArg (fun x => Outer.Ends _ ((ringLayer i).F.proof.verify x ()) True) (if_pos trivial)).mpr ⟨Reader.Wit.u0, rfl, Reader.Wit.u0, rfl, ?_⟩
    have h : (Reader.parse (RingForm.closed Reader.Wit.F0 Outer.koetter) Reader.Wit.u0 ⟨Reader.Wit.com0, .one [], Reader.Wit.o0.bytes⟩).on Reader.Wit.g0 ≠ none :=
      Option.isSome_iff_ne_none.1 Reader.Wit.accepts
    rw [← eq_true h]
    exact Outer.ends_const _ (· ≠ none) _ _
  · refine ⟨.inl List.mem_cons_self, ?_, fun k h => ?_⟩
    · simp [Iop.KeyLists.Refuses, (parts he).1]
    · obtain rfl : k = pk := List.mem_singleton.1 h
      exact ⟨zero_read 4096, (parts he).2⟩
  · refine List.mem_map.2 ⟨(0, []), List.mem_map.2 ⟨0, (Finset.mem_sort _).2 (Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 Nat.one_pos, ?_⟩), rfl⟩, rfl⟩
    have hn : Iop.KeyLists.listSize Reader.Wit.com0 = 1 := by decide +kernel
    have e : RingForm.Sub.entry ⟨[(pk, 1)], 0, Reader.Wit.com0, .one [], Reader.Wit.o0.bytes⟩ 0 = Reader.entryOf [0, 1] := by
      unfold RingForm.Sub.entry; dsimp only; rw [hn]; rfl
    rw [e]
    simp only [RingForm.Sub.shape, hn]
    exact Finset.mem_image.2 ⟨0, by decide, rfl⟩
theorem high_won : ∃ i : Raised, i.Good ∧ i.b = priced ∧ i.v = 1024 ∧ Won (highLayer i) := by
  obtain ⟨pk, sk, hk, he⟩ := honest
  replace he : Expands 1024 1024 [(pk, 1)] := ⟨by simp, he.2⟩
  obtain ⟨n, acc⟩ := High.acceptsAny
  let F : High.Fixed := ⟨fun _ _ _ => 0, 0, 0⟩
  let x := High.Zeros.claim 61 1 (2236 + n)
  let i : Raised := ⟨F, (High.core F).extract, priced, 1024⟩
  refine ⟨i, ⟨fun _ _ _ _ _ => rfl, fun R D x _ => high_ends _ R D x⟩, rfl, rfl, ?_⟩
  have said (s) : (highLayer i).said ([(pk, 1)], s, x.shown, [], x.bytes) = ((⟨[(pk, 1)], s, x.shown, [], x.bytes⟩ : High.Sub), ()) := by
    dsimp only [highLayer]; rw [if_pos he, if_pos he]; rfl
  refine And.left (b := Hoped (highLayer i)) <| won (X := highLayer i) hk ([(pk, 1)] : Iop.KeyLists.Lst) (fun h => h) (fun s => ([(pk, 1)], s, x.shown, [], x.bytes)) _
    (fun s => size_salted _ _ s) (fun _ => (0 : Digest.Family.Draws 8600)) (0 : Iop.KeyLists.Salt)
    (fun c => some (Flat3.Live.hash 0 c.2)) [] ?_ ?_ ?_ ?_
    (key_short he) <;> rw [said]
  · exact fun _ _ => noDraw_via _ (High.quiet _ _ _)
  · exact acc _
  · refine ⟨List.mem_cons_self, ?_, by simp, fun k h => ?_⟩
    · simp [Iop.KeyLists.Refuses, (parts he).1]
    · obtain rfl : k = pk := List.mem_singleton.1 h
      exact ⟨zero_read 1024, (parts he).2⟩
  · refine List.mem_map.2 ⟨0, (Finset.mem_sort _).2 ?_, rfl⟩
    change 0 ∈ High.Claim.signers x
    rw [High.Zeros.signers le_rfl (by decide)]; exact Finset.mem_singleton_self 0
theorem canBeWon : CanBeWon := ⟨ring_won, high_won⟩
end Aggregate.Planted.More.Witness
