import Refine.SeedEngineFirm.Proof.Honest.Track.Shapes
/-! # The entries cancel -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Track
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Slots (Claims head TestOk LineOk)
open Finset hiding fold
variable {R T : Type} [CommRing R] {C : Field R T} {pt slot : ℕ → R} {P : Plan} {t : Test}
open Slots (blocks lastsIn Multiplies rowsAt blinded)
variable {x : ℕ → Mem} {v : Mem} {σ : ℕ → Claims R} {τ : Claims R} {s : ℕ}

theorem elim_slot {a : Claims R} (h : s < a.length) (now : ℕ → Vec) (g : Check.Parts R → R) :
    (a[s]?.elim 0 fun p => g (p now)) = g (inSlot a s now) := by simp [inSlot, h]
/-- Blinded parts add up to the blind times the sum of their values. -/
theorem blinded_sum (L : Sited C pt slot P) (ht : TestOk C P t) {blinds : List (Option Wire)} {β : R} {d : ℕ} {part : ℕ → ℕ → R} {Δ : ℕ → R}
    (hd : P.terms.f.val + d < (members (preparers P)).card)
    (h : ∀ s a, blinds[s]? = some (some a) → On pt slot P s P.terms.f.val (fun j => head C (x j) a) β ∧ On pt slot P s d (part · s) (Δ s)) :
    ∑ j ∈ members (preparers P), blinded C P (x j) j blinds (part j) =
      β * ∑ s ∈ range blinds.length with ∃ a, blinds[s]? = some (some a), Δ s := by
  simp only [Slots.blinded, sum_mapIdx]
  rw [sum_comm, mul_sum, sum_filter]
  refine sum_congr rfl fun s hs => ?_
  rw [List.getElem?_eq_getElem (mem_range.1 hs)]
  cases e : blinds[s]'(mem_range.1 hs) with
  | none => simp
  | some a =>
    obtain ⟨a1, a2⟩ := h s a (by rw [List.getElem?_eq_getElem (mem_range.1 hs), e])
    rw [if_pos ⟨a, rfl⟩]
    exact interp L ht (a1.mul a2) hd

theorem end_in {c} (hP : FirmOk P) (L : Sited C pt slot P) (ht : TestOk C P t) (hc : TestIn P c t) : EndIn C pt slot P t := fun x v σ τ T => by
  have len := Levelled.length T.levelled
  have sh := T.shared (fun j => (x j).points) fun ⟨h0, k⟩ => by
    rcases k with k | ⟨k, sp⟩
    · exact absurd (List.eq_nil_of_length_eq_zero k) h0
    · have := (ht.counts.2.2.2 sp).2.1; omega
  have parts (h0 : t.lasts.val ≠ []) (s) : PartsOn pt slot (preparers P) s P.terms.f.val (fun j => inSlot (σ j) s (x j).points) (inSlot τ s v.points) := by
    have := sh s
    rwa [degree_levels fun e => h0 (ht.lasts.2.1 e)] at this
  have left : ∀ a ∈ t.lasts.val, On pt slot P a.slot.val P.terms.f.val (fun j => Slots.left C (σ j) (x j) a.slot.val) (Slots.left C τ v a.slot.val) :=
    fun a ha => have lt := (ht.lasts.2.2.2 a ha).1
      (on_X (C := C.toChecks) (parts (List.ne_nil_of_mem ha) _) 1 0).congr
        (fun j hj => (elim_slot (T.slots j hj ▸ lt) _ fun p => (p.laid C.toChecks 1).X () 0).symm)
        (elim_slot (len ▸ lt) _ fun p => (p.laid C.toChecks 1).X () 0).symm
  refine ⟨left, fun gap word op hr ⟨b1, b2⟩ ⟨Δ, g1, g2⟩ hw hd => ?_⟩
  have wide : P.terms.f.val + P.terms.f.val < (members (preparers P)).card := two_mul P.terms.f.val ▸ hP.parties.2.2.1
  have rows (s) (hs : s < P.terms.slots.val) :
      On pt slot P s (degreeZ P t) (fun j => rowsAt C P t (σ j) (x j) s) ((inSlot τ s v.points).error C.toChecks) := by
    obtain ⟨s1, s2, s3, s4, s5⟩ := sh s
    have dv := Levelled.dvd T.levelled hs
    have dv' (j) (hj : j ∈ members (preparers P)) : C.pack ∣ (inSlot (σ j) s (x j).points).xs.length := s1.1 j hj ▸ dv
    have lt (j) (hj : j ∈ members (preparers P)) : s < (σ j).length := T.slots j hj ▸ hs
    have plain (hm : ∀ i ∈ Slots.order t, (line P i).slot.elim 0 (·.val) = s → ¬ Multiplies (line P i)) (hl : lastsIn t s = []) :
        On pt slot P s (degreeZ P t) (fun j => -(inSlot (σ j) s (x j).points).z) ((inSlot τ s v.points).error C.toChecks) ∧
        ∀ j ∈ members (preparers P), (inSlot (σ j) s (x j).points).error C.toChecks = -(inSlot (σ j) s (x j).points).z := by
      obtain ⟨e1, e2⟩ := bare L ht T.levelled hs hm hl
      refine ⟨s5.neg.congr (fun _ _ => rfl) (by simp [error_eq _ dv, e1, e2, dot]), fun j hj => ?_⟩
      have k1 := s1.1 j hj
      have k3 := s3.1 j hj
      simp only [e1, e2, List.length_nil, List.length_eq_zero_iff] at k1 k3
      simp [error_eq _ (dv' j hj), k1, k3, dot]
    unfold Slots.rowsAt
    split
    · next l0 =>
      refine OnCurve.congr (y := fun j => (inSlot (σ j) s (x j).points).error C.toChecks) ?_
        (fun j hj => (elim_slot (lt j hj) _ (·.error C.toChecks)).symm) rfl
      by_cases m : ∃ i ∈ Slots.order t, Multiplies (line P i)
      · have h0 : t.blocks.val = [] := by
          by_contra h0
          obtain ⟨i, mi, m⟩ := m
          exact ht.lasts.2.2.1 h0 i mi m (by simp [Slots.lastsIn, l0])
        rw [show degreeZ P t = 2 * P.terms.f.val from if_pos ⟨h0, m⟩] at s5 ⊢
        exact (((on_dot s1 s2).add (on_dot s3 s4)).sub s5).congr (fun j hj => (error_eq _ (dv' j hj)).symm) (error_eq _ dv).symm
      · obtain ⟨p1, p2⟩ := plain (fun i mi _ k => m ⟨i, mi, k⟩) (by simp [Slots.lastsIn, l0])
        exact p1.congr (fun j hj => (p2 j hj).symm) rfl
    · next l0 =>
      have h0 : t.blocks.val ≠ [] := fun e => l0 (ht.lasts.2.1 e)
      by_cases hl : lastsIn t s = []
      · refine (plain (fun i mi e m => ht.lasts.2.2.1 h0 i mi m (e ▸ hl)) hl).1.congr (fun j hj => ?_) rfl
        simp only [hl, List.map_nil, List.sum_nil, zero_sub, Slots.claimed, elim_slot (lt j hj) _ (·.z)]
      obtain ⟨a, ma⟩ := List.exists_mem_of_ne_nil _ hl
      obtain ⟨ha, e⟩ := List.mem_filter.1 ma
      obtain rfl : a.slot.val = s := of_decide_eq_true e
      obtain ⟨e1, e2⟩ := ends_one L ht T.levelled T.stars ha
      have e1 : (inSlot τ a.slot.val v.points).xs = [] := List.eq_nil_of_length_eq_zero e1
      rw [degree_levels h0] at s5 ⊢
      refine (((on_Y (C := C.toChecks) (parts l0 _) 1 0).mul_left (Slots.left C τ v a.slot.val)).sub s5).congr (fun j hj => ?_) ?_
      · simp only [lasts_one ht ha, List.map_singleton, List.sum_singleton, op a ha j hj, Slots.right, Slots.claimed, elim_slot (lt j hj) _ (·.z),
          elim_slot (lt j hj) _ fun p => (p.laid C.toChecks 1).Y () 0]
      · rw [Slots.left, elim_slot (len ▸ hs) _ fun p => (p.laid C.toChecks 1).X () 0, (first_entry _ e1).1, (first_entry _ e1).2, error_eq _ dv, e1,
          dot_getD (inSlot τ a.slot.val v.points).xw _ (n := 1) (by rw [e2]; exact min_le_left ..)]
        simp [dot]
  simp only [Spread.totalIn, Slots.terms, List.sum_append, sum_add_distrib, hw, zero_add]
  rw [Later.sum_lists, List.sum_eq_zero fun y hy => ?_, zero_add]
  refine add_eq_zero_iff_eq_neg.2 (Eq.trans ?_ (neg_eq_zero.2 ?_).symm)
  swap
  · split
    · simp
    next g0 =>
    obtain ⟨β, k⟩ := b2 t.gap.val (by simp)
    have lg := (ht.blinds t.gap.val (by simp)).1.resolve_left g0
    simp only [List.sum_singleton]
    rw [blinded_sum L ht (part := fun j s => (C.values (gap j)).getD s 0) wide fun s a e => ⟨k s a e, g2 s (mem_filter.2
      ⟨mem_range.2 (lg ▸ (List.getElem?_eq_some_iff.1 e).1), a, e⟩)⟩, lg, g1, mul_zero]
  · split
    · simp
    next r0 =>
    obtain ⟨β, k⟩ := b2 t.rows.val (by simp)
    have lr := (ht.blinds t.rows.val (by simp)).1.resolve_left r0
    have z := T.zero
    rw [sum_claims τ v.points (·.error C.toChecks), len] at z
    simp only [List.sum_singleton]
    rw [blinded_sum L ht hd fun s a e => ⟨k s a e, rows s (lr ▸ (List.getElem?_eq_some_iff.1 e).1)⟩, lr, sum_filter_of_ne fun s hs ne => ?_, z, mul_zero]
    have hs := mem_range.1 hs
    have part := (hc.blinds.1.2 s (lr ▸ hs)).1
    by_contra n
    have no : ¬ ∃ i ∈ Slots.order t, PartIn P (line P i) s ∨ s = 0 ∧ t.blocks.val ≠ [] := fun p => by
      obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (part.2 p)
      exact n ⟨a, by rw [List.getElem?_eq_getElem (lr ▸ hs), e]⟩
    refine ne (empty L ht T.levelled hr hs (fun i mi p => no ⟨i, mi, .inl p⟩) fun s0 => ?_)
    by_contra h0
    obtain ⟨i, mi⟩ := List.exists_mem_of_ne_nil _ (hc.order.2 h0)
    exact no ⟨i, mi, .inr ⟨s0, h0⟩⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    obtain ⟨β, k⟩ := b1 a ha
    exact (interp L ht ((k.mul ((left a ha).sub (OnCurve.const _ _ _ _ (Slots.left C τ v a.slot.val)))).congr
      (fun j hj => by rw [op a ha j hj]) rfl) wide).trans (by rw [sub_self, mul_zero])

end Refine.SeedEngineFirm.Honest.Track
