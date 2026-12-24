import Seed.Proof.PhasePoly
import Refine.Seed.Proof.Batch.ReplayState

/-! # The replay's slices and results -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

open _root_.Seed.Phase (dealing parts sharing checked trueShare trueSlices trueRead recorded result slices maskedOf)

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}

variable (H st γ m) in
/-- Member j gets its points of all true dealings. -/
def Whole (sd : F → Option Key) (j : F) : Prop :=
  ∀ i ∈ activeOf st m, (trueShare (planOf H st γ m) (tables H st) m sd j i).isSome
variable (H st γ m) in
/-- The true slices of member j, as bytes, and their digest. -/
noncomputable def slicesOf (sd : F → Option Key) (j : F) : List (List ℕ) :=
  (parties st).map fun r => sliceBytes (width st) (trueSlices (planOf H st γ m) (tables H st) m sd j r)
variable (H st γ m) in
noncomputable def spreadOf (sd : F → Option Key) (j : F) : Dig := spreadId H st (recorded (planOf H st γ m) m) j
  fun r => (planOf H st γ m).slice (trueSlices (planOf H st γ m) (tables H st) m sd j r)

theorem result_congr {τ : _root_.Seed.Phase.Types} {A : Finset F} {Y Z : F → Option (_root_.Seed.Phase.Slice F τ)}
    (h : ∀ j ∈ A, Y j = Z j) : result A Y = result A Z := _root_.Seed.Phase.result_same h

variable [varve_keys.Ext]

omit [varve_keys.Ext] in
theorem copied_spec (s : Slice (zeroize.Zeroizing (alloc.vec.Vec U16))) :
    varve_keys.blame.copied s ⦃ v => sharesV v = s.val.map (words ·.val) ⦄ := by
  have big := usize_big
  unfold varve_keys.blame.copied varve_keys.blame.copied_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16))) => v.val.length = k ∧
    sharesV v = (s.val.take k).map (words ·.val)) _ _ _ _ (by simp) (by simp [sharesV]) ?_ ?_
  · rintro j it it' v hj e ⟨a1, a2⟩
    have hj : j.val < s.val.length := by simpa using hj
    unfold varve_keys.blame.copied_loop.body
    simp only [e, wraps, bind_tc_ok]
    step as ⟨p, hp⟩
    refine spec_bind (to_vec16 _) fun u hu => ?_
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, by simp [hv1, a1], ?_⟩
    rw [sharesV, hv1, take_succ _ hj, List.map_append, List.map_append, ← sharesV, a2, ← hp]
    simp [Session.words, hu]
  · rintro it it' v e ⟨-, a2⟩
    unfold varve_keys.blame.copied_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a2⟩

section
variable (hH : CallsAre H) (hr : Ready H st) {fr : deal.Frame} (h : Framed H st γ m fr)
  {sd : F → Option Key} {sk : F → Key} (hsd : ∀ i ∈ activeOf st m, sd i = some (sk i))
  {dealt : Slice varve_keys.blame.True} (hd : Dealings H st γ m fr sk dealt.val)
include hH hr h hsd hd

/-- The slices that a member had to post. -/
theorem spread_spec (a : Usize) (ha : a.val < fr.members.val.length) (seed : source.Source)
    (hs : sourceOf seed = (sk (pt fr.members.val[a.val]), fr.members.val[a.val].val, nameOf (planOf H st γ m) m)) :
    varve_keys.blame.spread st fr a seed dealt ⦃ v => if Whole H st γ m sd (pt fr.members.val[a.val]) then
      v.val.map octets = slicesOf H st γ m sd (pt fr.members.val[a.val]) else v.val = [] ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.many.sizes hr.2.1
  have big := usize_big
  have hm : nats fr.members.val = numbers (activeOf st m) := h.members
  have lm : fr.members.val.length = #(activeOf st m) := by rw [← numbers_length, ← hm, Rust.nats_length]
  have inA : ∀ k (hk : k < fr.members.val.length), fr.members.val[k].val ∈ numbers (activeOf st m) := fun k hk =>
    hm ▸ List.mem_map_of_mem (List.getElem_mem hk)
  generalize hj : fr.members.val[a.val] = j at hs
  have jN : j.val ∈ numbers (activeOf st m) := hj ▸ inA _ ha
  obtain ⟨jA, jv, j1, j2⟩ := party_of h.many a3 jN
  let g (i : F) := (trueShare (planOf H st γ m) (tables H st) m sd (pt j) i).map (sharesList st #(activeOf st m))
  unfold varve_keys.blame.spread
  simp only [wraps, bind_tc_ok]
  refine dk_spec hH seed hs (by omega) _ _ fun dk hdk => ?_
  refine spec_bind (Pₘ := fun o => o.1 = fr ∧ o.2.val.map sharesV = (rising (activeOf st m)).filterMap g) ?_ ?_
  · unfold varve_keys.blame.spread_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16)))) =>
      v.val.map sharesV = ((rising (activeOf st m)).take k).filterMap g) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' v hk e b1
      have k3 : k.val < dealt.val.length := by simpa using hk
      have k2 : k.val < fr.members.val.length := hd.1 ▸ k3
      obtain ⟨k1, ek, -⟩ := members_at hm k2
      have iA := pt_mem (inA _ k2)
      have lv : v.val.length ≤ k.val := by
        rw [← List.length_map (f := sharesV), b1]; exact (List.length_filterMap_le ..).trans (List.length_take_le ..)
      have eg := congrArg (Option.map (sharesList st #(activeOf st m)))
        (share_eq hsd (planOf H st γ m) (tables H st) iA jA)
      unfold varve_keys.blame.spread_loop.body
      simp only [e, wraps, bind_tc_ok, uncurry_apply_pair]
      rw [take_succ _ k1, List.filterMap_append, ← b1, ek, show [pt fr.members.val[k.val]].filterMap g =
        (g (pt fr.members.val[k.val])).toList by cases e : g (pt fr.members.val[k.val]) <;> simp [e]]
      split
      · rename_i c1
        have ej : fr.members.val[k.val] = j := by subst c1; exact hj
        step as ⟨tr, htr⟩
        refine spec_bind (copied_spec _) fun u hu => ?_
        step as ⟨v1, hv1⟩
        refine ⟨_, rfl, ?_⟩
        rw [if_pos (by rw [ej])] at eg
        rw [show g _ = _ from eg, hv1, List.map_append, List.map_singleton, hu, htr]
        exact congrArg (_ ++ [·]) (hd.2 k.val k3 k2).own
      · rename_i c1
        have ne : fr.members.val[k.val] ≠ j := fun e => c1 (UScalar.eq_of_val_eq (by
          obtain ⟨-, -, x1⟩ := members_at hm k2
          obtain ⟨-, -, x2⟩ := members_at hm ha
          rw [← x1, ← x2, e, hj]))
        step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        step as ⟨tr, htr⟩
        rw [hi1, hj]
        refine spec_bind (receive_true hH hr h i j (hi ▸ inA _ k2) jN (hi ▸ ne) (sk (pt i)) (sk (pt j)) tr
          (by rw [htr, hi]; exact hd.2 k.val k3 k2) dk.val.slice hdk) fun o ho => ?_
        rw [if_neg fun e => ne (pt_inj (numbers_small (inA _ k2)) (numbers_small jN) e), ← hi, ← ho] at eg
        rw [← hi, show g _ = _ from eg]
        cases o with
        | none => exact ret ⟨_, rfl, by simp⟩
        | some u =>
          step as ⟨v1, hv1⟩
          exact ⟨_, rfl, by simp [hv1]⟩
    · intro it it' v e b1
      unfold varve_keys.blame.spread_loop.body
      simp only [e, bind_tc_ok]
      exact ret ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp [rising_length, hd.1, lm])] at b1⟩
  rintro ⟨fr', v⟩ ⟨rfl, b1⟩
  have lv := congrArg List.length b1
  rw [List.length_map] at lv
  have all : Whole H st γ m sd (pt j) ↔ ∀ i ∈ rising (activeOf st m), (g i).isSome := by simp [Whole, g, mem_rising]
  simp only [uncurry_apply_pair]
  split
  · rename_i c1
    refine ret ?_
    rw [if_neg fun w => ?_]
    · rfl
    · have := List.filterMap_length_eq_length.2 (all.1 w)
      rw [rising_length] at this
      have := hd.1
      scalar_tac
  · rename_i c1
    have w : Whole H st γ m sd (pt j) := all.2 (List.filterMap_length_eq_length.1 (by
      have := List.length_filterMap_le g (rising (activeOf st m))
      have := hd.1
      rw [rising_length] at *
      scalar_tac))
    refine spec_bind (squares_model hr h v.slice (trueShare (planOf H st γ m) (tables H st) m sd (pt j)) ?_) ?_
    · rw [slice_val, b1, ← List.filterMap_eq_map]
      refine List.filterMap_congr fun i hi => ?_
      obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (w i (mem_rising.1 hi))
      simp [g, e]
    · rintro ⟨⟨u, ps⟩, z⟩ ⟨-, b2, -⟩
      refine ret ?_
      rw [if_pos w, slicesOf]
      simp only [trueSlices, active_planOf]
      exact b2
end

omit [varve_keys.Ext] in
theorem slice_eq (hI : Inv H st γ π c m t) (hl : m.last = some .reveal) (z) :
    (planOf H st γ m).slice z = .inl (H.S.part (sliceBytes (width st) z)) := by
  have w := hI.went
  rw [last_some hl] at w
  show Sum.inl (H.S.part (sliceBytes (if m.went then _ else _) z)) = _
  rw [w]; rfl

end Refine.Seed.Batch.Proof
