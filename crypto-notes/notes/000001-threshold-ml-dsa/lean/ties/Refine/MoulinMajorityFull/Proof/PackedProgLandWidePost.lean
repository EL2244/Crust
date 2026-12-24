import Refine.MoulinMajorityFull.Proof.PackedProgLandHas
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandCtx
open Common Moulin MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem laterModels_wide_from (seat : Bool) (toS toW clr : List field.Fp) (cov : ℕ → List ℕ) (L : List LEntry)
    (mw ms : Prog) (j : ℕ) (h : ∀ j' ≥ j, (L.getD j' (.Receives, 0, 0, 0)).1 ≠ .Roots) :
    ∀ J ≥ j, (laterModels t seat toS toW clr cov L mw ms J).1 = (laterModels t seat toS toW clr cov L mw ms j).1 := by
  intro J hJ
  induction J with
  | zero => have : j = 0 := by omega
            subst this; rfl
  | succ J ih =>
    rcases Nat.lt_or_ge J j with hl | hl
    · have : j = J + 1 := by omega
      subst this; rfl
    · rw [laterModels_succ]
      have hn := h J hl
      split
      · rename_i e; exact absurd e hn
      · exact ih hl
      · exact ih hl
      · exact ih hl

theorem laterModels_wide_landW {seat : Bool} {toS toW clr : List field.Fp} {cov : ℕ → List ℕ} {L : List LEntry}
    {mw ms : Prog} {n : ℕ} {V : Dealt} {r : Broadcast G} {vals : List Fp}
    (hv : vals = (List.range (openedIn t n)).map (landedAt t V r n))
    (hR3 : n = 3 → ∃ j < L.length, (L.getD j (.Receives, 0, 0, 0)).1 = .Roots ∧
      (L.getD j (.Receives, 0, 0, 0)).2.2.1 = roots t ∧
      (if seat then (partW toS (L.getD j (.Receives, 0, 0, 0)).2.1 (roots t)).map fpOf else []) =
        (if seat then (List.range (roots t)).map (fun i => V false (place t false 3 + roots t + i)) else []) ∧
      ∀ j' < L.length, j' ≠ j → (L.getD j' (.Receives, 0, 0, 0)).1 ≠ .Roots)
    (hRn : n ≠ 3 → ∀ j < L.length, (L.getD j (.Receives, 0, 0, 0)).1 ≠ .Roots) :
    (laterModels t seat toS toW clr cov L (mw.land vals) ms L.length).1 = landW t seat V r n mw := by
  have hout : ∀ j ≥ L.length, (L.getD j (.Receives, 0, 0, 0)).1 ≠ .Roots := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
  unfold landW
  by_cases h3 : n = 3
  · obtain ⟨j, hj, hR, hc, hp, honce⟩ := hR3 h3
    rw [if_pos h3, ← hv]
    have hafter : ∀ j' ≥ j + 1, (L.getD j' (.Receives, 0, 0, 0)).1 ≠ .Roots := fun j' hj' =>
      if hl : j' < L.length then honce j' hl (by omega) else hout j' (by omega)
    rw [laterModels_wide_from (t := t) seat toS toW clr cov L (mw.land vals) ms (j + 1) hafter L.length (by omega)]
    rw [laterModels_succ, hR]
    have hbefore : ∀ j' < j, (L.getD j' (.Receives, 0, 0, 0)).1 ≠ .Roots := fun j' hj' => honce j' (by omega) (by omega)
    rw [laterModels_noRoots hbefore]
    simp only [rootsStep, hc, hp]
  · rw [if_neg h3, ← hv]
    rw [laterModels_wide_from (t := t) seat toS toW clr cov L (mw.land vals) ms 0
      (fun j' _ => if hl : j' < L.length then hRn h3 j' hl else hout j' (by omega)) L.length (by omega)]
    rfl
theorem Has.land {m : Prog} {v : Wv} {k : ℕ} {f : (ℕ → Fp) → ℕ → Fp} (h : m.Has v k f) (s : List Fp) :
    (m.land s).Has v k f := ⟨h.len, h.listed, fun i hi => ⟨(h.val i hi).1, (h.val i hi).2⟩⟩

theorem LandCtx.deltaPost {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
    {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
    {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
    {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
    {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
    {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
    {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
    {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    (hR3 : n = 3 → ∃ j < (laterOf latV).length, ((laterOf latV).getD j (.Receives, 0, 0, 0)).1 = .Roots ∧
      ((laterOf latV).getD j (.Receives, 0, 0, 0)).2.2.1 = roots t ∧
      (if seat then (partW to_s.val ((laterOf latV).getD j (.Receives, 0, 0, 0)).2.1 (roots t)).map fpOf else []) =
        (if seat then (List.range (roots t)).map (fun i => V' false (place t false 3 + roots t + i)) else []) ∧
      ∀ j' < (laterOf latV).length, j' ≠ j → ((laterOf latV).getD j' (.Receives, 0, 0, 0)).1 ≠ .Roots)
    (hRn : n ≠ 3 → ∀ j < (laterOf latV).length, ((laterOf latV).getD j (.Receives, 0, 0, 0)).1 ≠ .Roots) :
    (landW t seat V' (γ 3) n mw).Has (wv r.delta) (roots t)
      fun _ j => V' false (place t false 3 + roots t + j) := by
  set L := laterOf latV with hLd
  have hv : vals.map fpOf = (List.range (openedIn t n)).map (landedAt t V' (γ 3) n) := ctx.vals_eq
  have hwide := laterModels_wide_landW (t := t) (seat := seat) (toS := to_s.val) (toW := to_w.val) (clr := clear.val)
    (cov := covOf c.in_transit) (L := L) (mw := mw) (ms := ms) (n := n) (V := V') (r := γ 3) hv hR3 hRn
  have hout : ∀ j ≥ L.length, (L.getD j (.Receives, 0, 0, 0)).1 ≠ .Roots := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
  by_cases h3 : n = 3
  · obtain ⟨j, hj, hR, hc, hp, honce⟩ := hR3 h3
    have hW := ctx.later.delta.2 j hj hR
    have hvd : wv r.delta = (rootsStep seat (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) L
        (mw.land (vals.map fpOf)) ms j).1 (L.getD j (.Receives, 0, 0, 0)).2.1 (L.getD j (.Receives, 0, 0, 0)).2.2.1 to_s.val).1 :=
      hW.1.symm
    have hh := rootsStep_has seat (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) L
        (mw.land (vals.map fpOf)) ms j).1 (L.getD j (.Receives, 0, 0, 0)).2.1 (L.getD j (.Receives, 0, 0, 0)).2.2.1 to_s.val
    have hafter : ∀ j' ≥ j + 1, (L.getD j' (.Receives, 0, 0, 0)).1 ≠ .Roots := fun j' hj' =>
      if hl : j' < L.length then honce j' hl (by omega) else hout j' (by omega)
    have hfin := laterModels_wide_from (t := t) seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms
      (j + 1) hafter L.length (by omega)
    rw [laterModels_succ, hR] at hfin
    simp only [] at hfin
    rw [← hwide, hfin, hvd]
    rw [hc] at hh ⊢
    refine hh.congr fun ys i hi => ?_
    rw [hp]
    cases seat
    · simp only [Bool.false_eq_true, if_false, List.getD_nil]
      rw [ctx.hz rfl]; rfl
    · simp [List.getD_eq_getElem?_getD, hi]
  · have hnR : ∀ j < L.length, (L.getD j (.Receives, 0, 0, 0)).1 ≠ .Roots := hRn h3
    have hd := ctx.later.delta.1 hnR
    have hcd : c.delta = c0.delta := by rw [ctx.hcs]
    rw [hd]
    show (landW t seat V' (γ 3) n mw).Has (wv c.delta) _ _
    rw [hcd]
    have h0 := ctx.hI0.delta
    rw [if_neg h3] at h0
    unfold landW
    rw [if_neg h3]
    refine (Has.land h0 _).congr fun ys j hj => ?_
    have h4 : 4 ≤ n := by have := ctx.hI0.round.1; omega
    have hpl : place t false 3 + roots t + j < place t false n := by
      have e4 : place t false 4 = place t false 3 + 2 * roots t := by
        rw [MoulinMajority.Packed.place_succ]; simp [gives]
      have := place_mono t false h4
      omega
    exact (ctx.hV false _ hpl).symm
end Refine.MoulinMajorityFull.Packed
