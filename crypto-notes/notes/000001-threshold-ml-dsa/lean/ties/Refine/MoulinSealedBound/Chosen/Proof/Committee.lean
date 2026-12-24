import MoulinMajority.Sealed.OnBytes.Chosen.Tables.Strings
import Refine.MoulinSealedBound.Chosen.Proof.Plan
import Refine.MoulinSealedBound.Proof.Bounds
import Refine.MoulinSealedBound.Proof.WrapperBase
import Refine.MoulinSealedBound.Proof.FormatsSize
/-! # The bytes of a committee: their form, their keys, and the labels -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Aeneas.Std.WP
variable {G : Setup} {α : Type}
namespace Machine
variable {M : Machine G}
variable {y : Bytes}
/-- The members in a row. -/
abbrev all (M : Machine G) : List (Party G) := (G.members M.T.home).sort (· ≤ ·)
theorem place_point (hS : Suits M.T G M.X.K) {p} (hp : p < M.all.length) : G.point M.all[p] = p + 1 := by
  have := congrArg (·[p]?) (hS.laid.all_points M.T.home)
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem (by simpa using hp)] at this
  simpa [Nat.add_comm] using this
theorem point_in (hS : Suits M.T G M.X.K) {j} (hj : j ∈ G.members M.T.home) : 1 ≤ G.point j ∧ G.point j ≤ #(G.members M.T.home) :=
  mem_Icc.1 (hS.laid.dense M.T.home ▸ mem_image_of_mem G.point hj)
theorem key_length (hS : Suits M.T G M.X.K) (l : y.length = 3 + 1568 * #(G.members M.T.home) + 96) {j} (hj : j ∈ G.members M.T.home) : (Making.keyAt y j).length = 1568 := by
  have := point_in hS hj
  rw [Making.keyAt, List.length_take, List.length_drop, l]; omega
theorem formed_iff (hS : Suits M.T G M.X.K) : Formed (G.threshold M.T.home) #(G.members M.T.home) y ↔
    y.take 3 = M.T.header G ∧ y.length = 3 + 1568 * #(G.members M.T.home) + 96 ∧ Set.InjOn (Making.keyAt (G := G) y) (G.members M.T.home) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i hi j hj e => ?_, fun h => List.Nodup.map_on (fun p hp q hq e => ?_) List.nodup_range⟩
  · have a := point_in hS hi; have c := point_in hS hj
    have := List.inj_on_of_nodup_map h (List.mem_range.2 (show G.point i - 1 < _ by omega)) (List.mem_range.2 (show G.point j - 1 < _ by omega)) e
    exact (hS.laid.ok.2 M.T.home).1.injOn hi hj (by omega)
  · have at' {p} (hp : p ∈ List.range #(G.members M.T.home)) : ∃ j ∈ G.members M.T.home, G.point j = p + 1 :=
      mem_image.1 (hS.laid.dense M.T.home ▸ mem_Icc.2 ⟨by omega, List.mem_range.1 hp⟩)
    obtain ⟨a, ha, ea⟩ := at' hp; obtain ⟨c, hc, ec⟩ := at' hq
    have := h ha hc (by simp only [Making.keyAt, ea, ec, Nat.add_sub_cancel]; exact e)
    rw [this] at ea; omega
/-- Where such bytes exist, the labels of the game are sound. -/
theorem Lists.labels (hS : Suits M.T G M.X.K) (h : M.Lists y) : M.T.Labelled M.pk :=
  labelled hS.laid.ok (hS.laid.dense _) (fun _ _ => hS.sized.key _) fun a u b v e =>
    ((formed_iff hS).1 h.formed).2.2 (mem_sdiff.1 u).1 (mem_sdiff.1 v).1 ((h.keys a u).trans (e.trans (h.keys b v).symm))
theorem Lists.own (hS : Suits M.T G M.X.K) (h : M.Lists y) : (M.T.setting M.pk).key M.i = M.pk M.i := (h.labels hS).2 _ h.member
theorem takes_iff (hS : Suits M.T G M.X.K) (hi : M.i ∈ G.members M.T.home \ G.corrupt) :
    M.T.Takes M.pk M.X.K M.i y ↔ M.Lists y ∧ ∀ j ∈ (G.members M.T.home).erase M.i, M.X.K.key (Making.keyAt y j) :=
  ⟨fun ⟨a, b, _, c, d, e⟩ => ⟨⟨(formed_iff hS).2 ⟨b, by omega, c⟩, d, hi⟩, e⟩, fun ⟨h, e⟩ => let f := (formed_iff hS).1 h.formed; ⟨by have := f.2.1; omega, f.1, fun _ => key_length hS f.2.1, f.2.2, h.keys, e⟩⟩
theorem Lists.approved (h : M.Lists y) : Approved M.T M.pk y := ⟨by rw [← show y.take 3 = M.T.header G from h.formed.1, List.take_take]; rfl, h.keys⟩
theorem sizes (h : Suits M.T G M.X.K) {i} (hi : i ∈ G.members M.T.home) :
    3 ≤ G.threshold M.T.home ∧ G.threshold M.T.home ≤ #(G.members M.T.home) ∧ #(G.members M.T.home) ≤ 128 ∧ G.params M.T.home = .c32 := by
  obtain ⟨a, b, c⟩ := (h.laid.ok.2 M.T.home).2.2.resolve_left (ne_empty_of_mem hi)
  exact ⟨a, b, h.laid.card_le _, c⟩
/-- At a member the code reads approved bytes exactly if they have the form of a committee. -/
theorem read_committee (h : Suits M.T G M.X.K) {i} (hi : i ∈ G.members M.T.home) (ap : Approved M.T M.pk y) (hy : y.length < 2 ^ 60) : letI := M.X.ext
    ∃ r, committee.Committee.read (slice y) = .ok r ∧
      (r = none ∧ ¬ Formed (G.threshold M.T.home) #(G.members M.T.home) y ∨ ∃ c, r = some c ∧ Refine.Moulin.CommitteeIs (G := G) c M.T.home y) := by
  obtain ⟨s1, s2, s3, s4⟩ := sizes h hi
  have hb : bytes (slice y).val = y := slice_bytes hy h.wide
  obtain ⟨r, er, hr⟩ := spec_imp_exists (Refine.Moulin.committee_read (slice y))
  refine ⟨r, er, ?_⟩
  have t (n) (hn : n < 2) : y.getD n 0 = (M.T.header G).getD n 0 := by
    have := congrArg (·[n]?) ap.1
    simp only [List.getElem?_take, if_pos hn] at this
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, this]
  have a : (y.getD 0 0).val = G.threshold M.T.home := by rw [t 0 (by decide)]; exact Nat.mod_eq_of_lt (by omega)
  have c : (y.getD 1 0).val = #(G.members M.T.home) := by rw [t 1 (by decide)]; exact Nat.mod_eq_of_lt (by omega)
  simp only [hb, a, c] at hr
  split at hr
  · next u => obtain ⟨c, rfl, h1, h2⟩ := hr; exact .inr ⟨c, rfl, h1, u.2.2.2, ⟨_, hi⟩, h2, s4⟩
  · next u => exact .inl ⟨hr, fun f => u ⟨s1, s2, s3, f⟩⟩
end Machine
end Refine.MoulinSealedBound.Chosen
