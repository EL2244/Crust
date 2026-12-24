import Refine.MoulinMajorityFull.Proof.MixerPal
import Refine.MoulinMajorityFull.Proof.PackedGivenCoordinator
import Refine.MoulinMajorityFull.Proof.PackedShapeLayout
import Refine.MoulinMajorityFull.Proof.PackedShapeRoots
open Common _root_.Rust MoulinMajority MoulinMajority.Packed
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset MoulinMajority Refine.MoulinMajorityFull
variable [X : Rust.Ext] {G : Setup} {t : _root_.MoulinMajority.Task G}

def partBytes (t : _root_.MoulinMajority.Task G) (j : ℕ) (W K : List Moulin.Fp) : Bytes :=
  pack [(false, (givenWide t j W).length)] (ofP fun i => (givenWide t j W).getD i 0) ++
    pack [(false, (givenKept t j K).length)] (ofP fun i => (givenKept t j K).getD i 0)

omit [X : Rust.Ext] in
theorem gave_parts1_spec (ht : Ok t) (s : packed.shape.Shape) (sr : packed.slots.SlotReader field.Fp)
    (gt gt1 : packed.given.GivenTable field.Fp)
    (hg : GivesIs { shape := s, reader := sr, to_parties := gt, to_signers := gt1 } t)
    (sides : Std.Array (alloc.vec.Vec field.Fp) 3#usize)
    (g0 : Goods fpLaws sides.val[0]!.val) (g1 : Goods fpLaws sides.val[1]!.val)
    (h0 : sides.val[0]!.val.length % t.slots = 0) (hs0 : sides.val[0]!.val.length ≤ 2 ^ 24)
    (hs1 : sides.val[1]!.val.length ≤ 2 ^ 24) (m : Usize) (hm : m.val = #t.parties)
    (priv : alloc.vec.Vec (alloc.vec.Vec U8)) (hp : priv.val = []) :
    packed.given.gave_loop1 ⟨0#usize, m⟩ s sr gt gt1 sides priv ⦃ r => r.val.length = #t.parties ∧
      ∀ j (hj : j < r.val.length), bytes (r.val[j]).val =
        partBytes t j (sides.val[0]!.val.map fpLaws.val) (sides.val[1]!.val.map fpLaws.val) ⦄ := by
  unfold packed.given.gave_loop1
  refine Turns.span_loop _ (fun p (r : alloc.vec.Vec (alloc.vec.Vec U8)) => r.val.length = p ∧
    ∀ j (hj : j < r.val.length), bytes (r.val[j]).val =
      partBytes t j (sides.val[0]!.val.map fpLaws.val) (sides.val[1]!.val.map fpLaws.val)) _ _ _ _ (by simp)
    ⟨by simp [hp], by simp [hp]⟩ ?_ ?_
  · intro j it it' r hj en ⟨I1, I2⟩
    have hjm : j.val < #t.parties := by rw [← hm]; exact hj
    simp only [packed.given.gave_loop1.body, en, bind_tc_ok]
    step with given_part_spec ht hg sides j hjm g0 g1 h0 hs0 hs1 as ⟨v, hv⟩
    have hrl : r.val.length < Usize.max := by
      have := seat_counts ht; rw [I1]; scalar_tac
    step as ⟨r', er'⟩
    refine ⟨_, rfl, by rw [er']; simp [I1], ?_⟩
    intro q hq
    rw [List.getElem_of_eq er' hq]
    rw [er'] at hq
    by_cases hqr : q < r.val.length
    · rw [List.getElem_append_left hqr]; exact I2 q hqr
    · have hq' : q = r.val.length := by simp at hq; omega
      subst hq'
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [hv, I1]; rfl
  · intro it it' r en I
    simp only [packed.given.gave_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [I.1, hm], I.2⟩
omit [X : Rust.Ext] in
theorem gave_parts2_spec (ht : Ok t) (s : packed.shape.Shape) (sr : packed.slots.SlotReader field.Fp)
    (gt gt1 : packed.given.GivenTable field.Fp)
    (hg : GivesIs { shape := s, reader := sr, to_parties := gt, to_signers := gt1 } t)
    (sides : Std.Array (alloc.vec.Vec field.Fp) 3#usize)
    (g0 : Goods fpLaws sides.val[0]!.val) (g1 : Goods fpLaws sides.val[1]!.val)
    (h0 : sides.val[0]!.val.length % t.slots = 0) (hs0 : sides.val[0]!.val.length ≤ 2 ^ 24)
    (hs1 : sides.val[1]!.val.length ≤ 2 ^ 24) (m : Usize) (hm : m.val = #t.parties)
    (priv : alloc.vec.Vec (alloc.vec.Vec U8)) (hp : priv.val = []) :
    packed.given.gave_loop2 ⟨0#usize, m⟩ s sr gt gt1 sides priv ⦃ r => r.val.length = #t.parties ∧
      ∀ j (hj : j < r.val.length), bytes (r.val[j]).val =
        partBytes t j (sides.val[0]!.val.map fpLaws.val) (sides.val[1]!.val.map fpLaws.val) ⦄ := by
  unfold packed.given.gave_loop2
  refine Turns.span_loop _ (fun p (r : alloc.vec.Vec (alloc.vec.Vec U8)) => r.val.length = p ∧
    ∀ j (hj : j < r.val.length), bytes (r.val[j]).val =
      partBytes t j (sides.val[0]!.val.map fpLaws.val) (sides.val[1]!.val.map fpLaws.val)) _ _ _ _ (by simp)
    ⟨by simp [hp], by simp [hp]⟩ ?_ ?_
  · intro j it it' r hj en ⟨I1, I2⟩
    have hjm : j.val < #t.parties := by rw [← hm]; exact hj
    simp only [packed.given.gave_loop2.body, en, bind_tc_ok]
    step with given_part_spec ht hg sides j hjm g0 g1 h0 hs0 hs1 as ⟨v, hv⟩
    have hrl : r.val.length < Usize.max := by
      have := seat_counts ht; rw [I1]; scalar_tac
    step as ⟨r', er'⟩
    refine ⟨_, rfl, by rw [er']; simp [I1], ?_⟩
    intro q hq
    rw [List.getElem_of_eq er' hq]
    rw [er'] at hq
    by_cases hqr : q < r.val.length
    · rw [List.getElem_append_left hqr]; exact I2 q hqr
    · have hq' : q = r.val.length := by simp at hq; omega
      subst hq'
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [hv, I1]; rfl
  · intro it it' r en I
    simp only [packed.given.gave_loop2.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [I.1, hm], I.2⟩
end Refine.MoulinMajorityFull.Packed
