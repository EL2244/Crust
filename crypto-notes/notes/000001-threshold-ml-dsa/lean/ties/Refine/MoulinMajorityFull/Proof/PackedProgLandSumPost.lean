import Refine.MoulinMajorityFull.Proof.PackedProgLandSummed
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandCtx
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog}

theorem keptCount_le_of {L : List LEntry} {k : ℕ} {cl : ℕ → ℕ}
    (h : ∀ j < L.length, kc1 (L.getD j (.Receives, 0, 0, 0)) ≤ k * cl j) :
    keptCount L ≤ k * ((List.range L.length).map cl).sum := by
  rw [keptCount_eq]
  have e : L.map kc1 = (List.range L.length).map fun j => kc1 (L.getD j (.Receives, 0, 0, 0)) :=
    List.ext_getElem (by simp) fun j h1 h2 => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < L.length by simpa using h1)]
  rw [e, ← List.sum_map_mul_left]
  exact List.sum_le_sum fun j hj => h j (List.mem_range.1 hj)

theorem LandCtx.summedPost {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
    {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
    {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
    {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
    {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
    {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
    {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    (hF' : ms.Fine (ptsS t V')) (hkk0 : c.layout.k.val = t.slots)
    (hshown : (c.in_transit.val.map fun e => e.2.1.covers.val.length).sum ≤ openedIn t n) :
    Prog.Is r.summed (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV)
        (mw.land (vals.map fpOf)) ms (laterOf latV).length).2 ∧
      (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV)
        (mw.land (vals.map fpOf)) ms (laterOf latV).length).2.Fine (ptsS t V') ∧
      ms.Grows (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV)
        (mw.land (vals.map fpOf)) ms (laterOf latV).length).2 (2 * t.slots * openedIn t n) ∧
      ms.Quiet (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV)
        (mw.land (vals.map fpOf)) ms (laterOf latV).length).2 ∧
      ((∀ w, ms.wait w = false) → ∀ w, (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV)
        (mw.land (vals.map fpOf)) ms (laterOf latV).length).2.wait w = false) ∧
      (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV)
        (mw.land (vals.map fpOf)) ms (laterOf latV).length).2.kept.length ≤ ms.kept.length + 2 * t.slots * openedIn t n := by
  obtain ⟨hlen, hent⟩ := later_len_ent (c := c) (to_s := to_s) (clear := clear) (reads := reads) (later := latV) hkk0 ctx.lat
  set L := laterOf latV with hLd
  have hcnt : ∀ j < L.length, ∀ q, qOf (L.getD j (.Receives, 0, 0, 0)).1 = some q →
      t.slots * (covOf c.in_transit (L.getD j (.Receives, 0, 0, 0)).2.2.2).length = (L.getD j (.Receives, 0, 0, 0)).2.2.1 := by
    intro j hj q hq
    rw [hlen] at hj
    rw [hent j hj] at hq ⊢
    have hcl : (covOf c.in_transit j).length = (c.in_transit.val[j]).2.1.covers.val.length := by
      simp only [covOf, List.length_map]; rw [List.getD_eq_getElem _ _ hj]
    unfold latEntry at hq ⊢
    split at hq <;> simp_all [qOf]
  have hkc : keptCount L ≤ t.slots * openedIn t n := by
    have := keptCount_le_of (L := L) (k := t.slots) (cl := fun j => (c.in_transit.val.getD j (0#usize, ⟨.Good, alloc.vec.Vec.new U32⟩, .Receives)).2.1.covers.val.length) (by
      intro j hj
      rw [hlen] at hj
      rw [hent j hj]
      rw [List.getD_eq_getElem _ _ hj]
      unfold latEntry kc1
      rcases he : (c.in_transit.val[j]).2.2 <;> simp)
    refine this.trans (Nat.mul_le_mul_left _ (le_trans (le_of_eq ?_) hshown))
    rw [hlen]
    refine congrArg List.sum (List.ext_getElem (by simp) fun j h1 h2 => ?_)
    have hj' : j < c.in_transit.val.length := by simpa using h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  obtain ⟨f1, g1, -, -, k1⟩ := laterModels_summed (t := t) seat to_s.val to_w.val clear.val (covOf c.in_transit) L
    (mw.land (vals.map fpOf)) ms hF' hcnt L.length le_rfl
  rw [List.take_length] at g1 k1
  refine ⟨ctx.later.summed, f1, g1.mono (by nlinarith), laterModels_quiet (t := t) _ _ _ _ _ _ _ _ _,
    fun hw => laterModels_nowait (t := t) _ _ _ _ _ _ _ _ hw _, by nlinarith⟩
end Refine.MoulinMajorityFull.Packed
