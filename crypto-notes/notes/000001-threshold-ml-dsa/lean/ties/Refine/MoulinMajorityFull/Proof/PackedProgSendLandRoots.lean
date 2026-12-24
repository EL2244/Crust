import Refine.MoulinMajorityFull.Proof.PackedProgSendLandCtx
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed}
  {to_s to_w clear : Slice field.Fp} {reads : Slice (alloc.vec.Vec field.Fp)}
  {c0 : packed.program.Packed} {ms0 : Prog} {r : packed.program.Packed} {p : program.Program}
  {vals : List field.Fp} {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem LandCtx.kk0 (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    c.layout.k.val = t.slots := by have := H.hcs; rw [this]; exact H.hI0.layout.k

theorem LandCtx.root_three (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {j : ℕ} (hj : j < c.in_transit.val.length) (hR : (c.in_transit.val[j]).2.2 = .Roots) : n = 3 := by
  have I := H.hI0
  have hk := (ends_kind (H.hE _ (List.getElem_mem hj))).1 hR
  have hpos := H.hpos _ (List.getElem_mem hj)
  have hjl : j < (c.in_transit.val.map (·.2.1)).length := by simpa using hj
  have hky := kind_of_show (l := c.in_transit.val.map (·.2.1)) H.hflat hjl (y := 0) (by simpa using hpos)
  simp only [List.getElem_map, hk, Nat.add_zero] at hky
  have hPL : (flat ((c.in_transit.val.map (·.2.1)).take j)).length < openedIn t n := by
    have := flat_take_le (c.in_transit.val.map (·.2.1)) (j + 1)
    rw [flat_take_succ _ hjl, H.hflat, (sides_round I.okT (γ 3) I.round.1 H.hn).2] at this
    simp at this; omega
  rw [kindAt_eq I.okT (γ 3) I.round.1 H.hn hPL] at hky
  exact kindOf_square hky

theorem LandCtx.rootsN (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    n ≠ 3 → ∀ j < (laterOf latV).length, ((laterOf latV).getD j (.Receives, 0, 0, 0)).1 ≠ .Roots := by
  intro h3 j hj hR
  obtain ⟨hlen, hent⟩ := later_len_ent H.kk0 H.lat
  rw [hlen] at hj
  rw [hent j hj] at hR
  unfold latEntry at hR
  have : (c.in_transit.val[j]).2.2 = .Roots := by
    revert hR; cases (c.in_transit.val[j]).2.2 <;> simp
  exact h3 (H.root_three hj this)

theorem LandCtx.roots3 (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    n = 3 → ∃ j < (laterOf latV).length, ((laterOf latV).getD j (.Receives, 0, 0, 0)).1 = .Roots ∧
      ((laterOf latV).getD j (.Receives, 0, 0, 0)).2.2.1 = roots t ∧
      (if seat then (partW to_s.val ((laterOf latV).getD j (.Receives, 0, 0, 0)).2.1 (roots t)).map fpOf else []) =
        (if seat then (List.range (roots t)).map (fun i => V' false (place t false 3 + roots t + i)) else []) ∧
      ∀ j' < (laterOf latV).length, j' ≠ j → ((laterOf latV).getD j' (.Receives, 0, 0, 0)).1 ≠ .Roots := by
  intro h3
  subst h3
  have I := H.hI0
  have ht := I.okT
  obtain ⟨hlen, hent⟩ := later_len_ent H.kk0 H.lat
  have hr0 : 0 < roots t := by
    have hsq := I.squares.1
    cases hN : c0.named.val with
    | nil => rw [hN] at hsq; simp at hsq
    | cons e l =>
      rw [hN] at hsq; simp at hsq
      have := (I.inWide e (by rw [hN]; exact List.mem_cons_self)).1
      rw [← hsq.2.2]; exact this
  have hs3 : openedIn t 3 = roots t := by simp [openedIn, Packed.ahead, zeroed]
  have hsum := sum_lens (l := c.in_transit.val.map (·.2.1)) ht (le_refl 3) (by omega) H.hflat
  simp only [List.map_map, Function.comp_def] at hsum
  have hsq : ∀ i (hi : i < c.in_transit.val.length), (c.in_transit.val[i]).2.1.kind = .Square := by
    intro i hi
    have hpos := H.hpos _ (List.getElem_mem hi)
    have hil : i < (c.in_transit.val.map (·.2.1)).length := by simpa using hi
    have hky := kind_of_show (l := c.in_transit.val.map (·.2.1)) H.hflat hil (y := 0) (by simpa using hpos)
    simp only [List.getElem_map, Nat.add_zero] at hky
    rw [← hky]; simp [kindAt]
  have hne : 0 < c.in_transit.val.length := by
    apply List.length_pos_of_ne_nil
    intro e
    have h0 : (c.in_transit.val.map (fun x => x.2.1.covers.val.length)).sum = 0 := by rw [e]; rfl
    omega
  have h1 : c.in_transit.val.length = 1 := by
    by_contra h
    have := square_once H.hcons I.squares.2 (j := 0) (j' := 1) hne (by omega) (hsq 0 hne) (hsq 1 (by omega))
    omega
  have hlen0 : (c.in_transit.val[0]).2.1.covers.val.length = roots t := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h1
    rw [← hs3, ← hsum]
    simp [ha]
  have hR0 : (c.in_transit.val[0]).2.2 = .Roots := by
    have hE := H.hE _ (List.getElem_mem hne)
    rw [hsq 0 hne] at hE
    rcases hE with hf | ⟨hh, _⟩ | ⟨hh, _⟩
    · revert hf; cases (c.in_transit.val[0]).2.2 <;> simp [EndsFit]
    · cases hh
    · cases hh
  have he0 := hent 0 hne
  simp only [latEntry, hR0] at he0
  have hs0 : (landFold c to_s.val clear.val (reads.val.map (·.val)) 0).2.2.1 = 0 := by simp [landFold, lfold]
  rw [hs0, Nat.zero_add, hlen0] at he0
  refine ⟨0, by rw [hlen]; exact hne, by rw [he0], by rw [he0], ?_, ?_⟩
  · rw [he0]
    cases seat
    · rfl
    · simp only [if_true]
      have hs := H.hs; rw [if_pos rfl] at hs
      have hg3 : gives t false 3 = 2 * roots t := by simp [gives]
      rw [partW_words to_s.val hs (by omega) hr0]
  · intro j' hj' hne'
    rw [hlen] at hj'
    omega
end Refine.MoulinMajorityFull.Packed
