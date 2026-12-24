import Refine.MoulinMajorityFull.Proof.PackedProgLandLaterBase
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandLat
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandOk
open MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
open MoulinMajority.Check (le_per_mul)
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt}
  {γ : ℕ → Broadcast G} {n : ℕ}

def landFold (c : packed.program.Packed) (to_s clear : List field.Fp) (reads : List (List field.Fp)) (j : ℕ) : LSt :=
  lfold c.layout.k.val to_s clear reads (c.clear.val.map (fun e => (e.1.val, e.2.val)), c.reads.val.map (fun e => (e.1.val, e.2.val)),
    0, 0, 0, 0, [], []) (sendOf c.in_transit.val) j

variable {c : packed.program.Packed} {to_s clear : Slice field.Fp} {reads : Slice (alloc.vec.Vec field.Fp)}
  {later : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}

theorem later_len_ent (hkk0 : c.layout.k.val = t.slots)
    (hlat : later.val.map (fun e => (e.1, e.2.1.val, e.2.2.1.val, e.2.2.2.val)) =
      (landFold c to_s.val clear.val (reads.val.map (·.val)) c.in_transit.val.length).2.2.2.2.2.2.2) :
    (laterOf later).length = c.in_transit.val.length ∧ ∀ j (hj : j < c.in_transit.val.length), (laterOf later).getD j (.Receives, 0, 0, 0) =
      latEntry t.slots (landFold c to_s.val clear.val (reads.val.map (·.val)) j) j
        ((c.in_transit.val[j]).1.val, (c.in_transit.val[j]).2.1.covers.val.length, (c.in_transit.val[j]).2.2) := by
  set F := c.in_transit.val with hFd
  have hlen : (laterOf later).length = F.length := by
    have := congrArg List.length hlat
    simp only [List.length_map] at this
    rw [laterOf, List.length_map, this, landFold, (lfold_lens _ _ _ _ _ _ _ _).2]
  have hent : ∀ j (hj : j < F.length), (laterOf later).getD j (.Receives, 0, 0, 0) =
      latEntry t.slots (landFold c to_s.val clear.val (reads.val.map (·.val)) j) j ((F[j]).1.val, (F[j]).2.1.covers.val.length, (F[j]).2.2) := by
    intro j hj
    have h1 := lfold_lat c.layout.k.val to_s.val clear.val (reads.val.map (·.val)) (c.clear.val.map (fun e => (e.1.val, e.2.val)))
      (c.reads.val.map (fun e => (e.1.val, e.2.val))) (sendOf F) F.length (by simp [sendOf]) j hj
    have hF : (sendOf F).getD j (0, 0, .Receives) = ((F[j]).1.val, (F[j]).2.1.covers.val.length, (F[j]).2.2) := by
      simp [sendOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [hF, hkk0] at h1
    rw [List.getD_eq_getElem?_getD, laterOf, hlat]
    unfold landFold
    rw [hkk0] at *
    rw [h1]; rfl
  exact ⟨hlen, hent⟩

theorem landFold_step (ht : Ok t) (h3 : 3 ≤ n) (hn : n ≤ 11) (hkk0 : c.layout.k.val = t.slots)
    (hflat : flat (c.in_transit.val.map (·.2.1)) = opensIn t (γ 3) n) (hE : ∀ x ∈ c.in_transit.val, EndsOk x.2.1.kind x.2.2) :
    ∀ j (hj : j < c.in_transit.val.length),
      (landFold c to_s.val clear.val (reads.val.map (·.val)) j).2.2.1 +
        (if sideOf (c.in_transit.val[j]).2.1.kind = 0 then replyOf t.slots (c.in_transit.val[j]).2.1.kind * (c.in_transit.val[j]).2.1.covers.val.length else 0) ≤
        sideSum t.slots 0 (opensIn t (γ 3) n) ∧
      (landFold c to_s.val clear.val (reads.val.map (·.val)) j).2.2.2.1 +
        (if sideOf (c.in_transit.val[j]).2.1.kind = 1 then replyOf t.slots (c.in_transit.val[j]).2.1.kind * (c.in_transit.val[j]).2.1.covers.val.length else 0) ≤
        sideSum t.slots 1 (opensIn t (γ 3) n) ∧
      (landFold c to_s.val clear.val (reads.val.map (·.val)) j).2.2.2.2.1 +
        (if sideOf (c.in_transit.val[j]).2.1.kind = 2 then replyOf t.slots (c.in_transit.val[j]).2.1.kind * (c.in_transit.val[j]).2.1.covers.val.length else 0) ≤
        sideSum t.slots 2 (opensIn t (γ 3) n) := by
  set F := c.in_transit.val with hFd
  have hsides := sides_round ht (γ 3) h3 hn
  intro j hj
  have c0' := lfold_counts t.slots to_s.val clear.val (reads.val.map (·.val)) (c.clear.val.map (fun e => (e.1.val, e.2.val)))
    (c.reads.val.map (fun e => (e.1.val, e.2.val))) F hE j (by omega)
  have hft := flat_take_succ (F.map (·.2.1)) (j := j) (by simpa using hj)
  simp only [List.getElem_map] at hft
  have hpre : flat ((F.map (·.2.1)).take (j + 1)) = (opensIn t (γ 3) n).take (flat ((F.map (·.2.1)).take (j + 1))).length := by
    conv_lhs => rw [flat_take_prefix]
    rw [hflat]
  have hle : ∀ d, sideSum t.slots d (flat ((F.map (·.2.1)).take (j + 1))) ≤ sideSum t.slots d (opensIn t (γ 3) n) := fun d => by
    rw [hpre]; exact sideSum_take_le _ _ _ _
  have l0 := hle 0; have l1 := hle 1; have l2 := hle 2
  rw [hft, sideSum_append] at l0 l1 l2
  unfold landFold
  rw [hkk0, c0'.1, c0'.2.1, c0'.2.2.1]
  exact ⟨l0, l1, l2⟩

theorem land_lens {seat keeps : Bool} {V' : Dealt} {γ : ℕ → Broadcast G} {to_s to_w clear : Slice field.Fp}
    (hs : to_s.val.map fpOf = if seat then (List.range (gives t false n)).map (fun g => V' false (place t false n + g)) else [])
    (hk : to_w.val.map fpOf = if keeps then (List.range (gives t true n)).map (fun g => V' true (place t true n + g)) else [])
    (hc : clear.val.map fpOf = if n = 11 then (List.range (t.slots * openedIn t 11)).map (fun x => ((γ 11).word x).1) else []) :
    (seat = true → to_s.val.length = gives t false n) ∧ (to_w.val ≠ [] → to_w.val.length = gives t true n) ∧
      clear.val.length = if n = 11 then t.slots * openedIn t 11 else 0 := by
  have hsL : seat = true → to_s.val.length = gives t false n := fun e => by
    have := congrArg List.length hs; rw [if_pos e] at this; simpa using this
  have hkL : to_w.val ≠ [] → to_w.val.length = gives t true n := fun e => by
    cases keeps
    · rw [if_neg (by simp)] at hk; exact absurd (by simpa using hk) e
    · have := congrArg List.length hk; rw [if_pos rfl] at this; simpa using this
  have hcL : clear.val.length = if n = 11 then t.slots * openedIn t 11 else 0 := by
    have := congrArg List.length hc; split_ifs at this ⊢ <;> simpa using this
  exact ⟨hsL, hkL, hcL⟩

theorem sides_three (ht : Ok t) (r : Broadcast G) (h3 : 3 ≤ n) (hn : n ≤ 11) :
    sideSum t.slots 0 (opensIn t r n) = gives t false n ∧ sideSum t.slots 1 (opensIn t r n) = gives t true n ∧
      sideSum t.slots 2 (opensIn t r n) = if n = 11 then t.slots * openedIn t 11 else 0 := by
  have hsides := sides_round ht r h3 hn
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (·[0]?) hsides.1; simpa using this
  · have := congrArg (·[1]?) hsides.1; simpa using this
  · have := congrArg (·[2]?) hsides.1; simpa using this

theorem ends_kind {κ : packed.reveal.Kind} {e : packed.program.Ends} (h : EndsOk κ e) :
    (e = .Roots → κ = .Square) ∧ (e = .Receives → κ = .Masked) ∧ (e = .Bits → κ = .Good) ∧ (∀ m, e = .Mixed m → κ = .Mixed) ∧
      (∀ q, e = .Kept q → κ = .Nx) ∧ (∀ q, e = .Clear q → κ = .Tie) := by
  rcases h with hf | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases κ <;> cases e <;> simp [EndsFit] at hf ⊢
  · simp
  · simp
end Refine.MoulinMajorityFull.Packed
