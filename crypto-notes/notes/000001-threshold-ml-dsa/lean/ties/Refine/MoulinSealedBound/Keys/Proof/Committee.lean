import Refine.MoulinSealedBound.Keys.Proof.Plan
import Refine.MoulinSealedBound.Proof.Bounds
import Refine.MoulinSealedBound.Proof.WrapperBase
import Refine.MoulinSealedBound.Proof.FormatsSize
/-! # The code reads the committee exactly where its keys differ -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Bid Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making
open MoulinMajority.Sealed.OnBytes.Keys.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Aeneas.Std.WP
variable {G : Setup} {α : Type}
namespace Machine
variable {M : Machine G}
theorem bytes_length (h : Suits M.T G M.X.K) : (M.T.bytes M.pk).length = 3 + 1568 * #(G.members M.T.home) + 96 := by
  rw [Site.bytes, List.length_append, List.length_append, length_flat _ M.pk 1568 fun j _ => h.sized.key _, length_sort, h.context]; rfl
theorem formed_of (h : Suits M.T G M.X.K) (ap : (M.T.setting M.pk).Apart) : Formed (G.threshold M.T.home) #(G.members M.T.home) (M.T.bytes M.pk) := by
  refine ⟨by rw [Site.bytes, List.append_assoc]; exact List.take_left' rfl, bytes_length h, List.Nodup.map_on (fun p hp q hq e => ?_) List.nodup_range⟩
  have at' {p} (hp : p ∈ List.range #(G.members M.T.home)) : ∃ j ∈ G.members M.T.home, G.point j = p + 1 :=
    mem_image.1 (h.laid.dense M.T.home ▸ mem_Icc.2 ⟨by omega, List.mem_range.1 hp⟩)
  obtain ⟨a, ha, ea⟩ := at' hp; obtain ⟨c, hc, ec⟩ := at' hq
  have := ap a ha c hc (by simp only [Setting.key, ea, ec, Nat.add_sub_cancel]; exact e)
  rw [this] at ea; omega
theorem apart_of (h : Suits M.T G M.X.K) (f : Formed (G.threshold M.T.home) #(G.members M.T.home) (M.T.bytes M.pk)) : (M.T.setting M.pk).Apart :=
  MoulinSealedBound.Suits.apart (N := { M.T.setting M.pk with «name» := fun _ => List.replicate 64 0 }) ⟨h.laid, f, fun _ => List.length_replicate, h.wide⟩
theorem sizes (h : Suits M.T G M.X.K) {i} (hi : i ∈ G.members M.T.home) :
    3 ≤ G.threshold M.T.home ∧ G.threshold M.T.home ≤ #(G.members M.T.home) ∧ #(G.members M.T.home) ≤ 128 ∧ G.params M.T.home = .c32 := by
  obtain ⟨a, b, c⟩ := (h.laid.ok.2 M.T.home).2.2.resolve_left (ne_empty_of_mem hi)
  exact ⟨a, b, h.laid.card_le _, c⟩
/-- At a member the code reads the committee, or two keys are equal. -/
theorem read_committee (h : Suits M.T G M.X.K) {i} (hi : i ∈ G.members M.T.home) : letI := M.X.ext
    ∃ r, committee.Committee.read (slice (M.T.bytes M.pk)) = .ok r ∧
      (r = none ∧ ¬ (M.T.setting M.pk).Apart ∨ ∃ c, r = some c ∧ Refine.Moulin.CommitteeIs (G := G) c M.T.home (M.T.bytes M.pk)) := by
  obtain ⟨s1, s2, s3, s4⟩ := sizes h hi
  have hb : bytes (slice (M.T.bytes M.pk)).val = M.T.bytes M.pk := slice_bytes (by rw [bytes_length h]; omega) h.wide
  obtain ⟨r, er, hr⟩ := spec_imp_exists (Refine.Moulin.committee_read (slice (M.T.bytes M.pk)))
  refine ⟨r, er, ?_⟩
  have a : ((M.T.bytes M.pk).getD 0 0).val = G.threshold M.T.home := Nat.mod_eq_of_lt (by omega)
  have c : ((M.T.bytes M.pk).getD 1 0).val = #(G.members M.T.home) := Nat.mod_eq_of_lt (by omega)
  simp only [hb, a, c] at hr
  split at hr
  · next u => obtain ⟨c, rfl, h1, h2⟩ := hr; exact .inr ⟨c, rfl, h1, u.2.2.2, ⟨_, hi⟩, h2, s4⟩
  · next u => exact .inl ⟨hr, fun ap => u ⟨s1, s2, s3, formed_of h ap⟩⟩
end Machine
end Refine.MoulinSealedBound.Keys
