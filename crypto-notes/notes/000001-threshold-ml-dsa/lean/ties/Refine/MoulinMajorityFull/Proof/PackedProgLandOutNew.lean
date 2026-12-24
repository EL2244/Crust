import Refine.MoulinMajorityFull.Proof.PackedProgSendLandRoots
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
  {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
  {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
  {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem LandCtx.hcnt
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    ∀ j < (laterOf latV).length, ∀ q, qOf ((laterOf latV).getD j (.Receives, 0, 0, 0)).1 = some q →
      t.slots * (covOf c.in_transit ((laterOf latV).getD j (.Receives, 0, 0, 0)).2.2.2).length =
        ((laterOf latV).getD j (.Receives, 0, 0, 0)).2.2.1 := by
  obtain ⟨hlen, hent⟩ := later_len_ent ctx.kk0 ctx.lat
  intro j hj q hq
  rw [hlen] at hj
  rw [hent j hj] at hq ⊢
  have hcl : (covOf c.in_transit j).length = (c.in_transit.val[j]).2.1.covers.val.length := by
    simp only [covOf, List.length_map]; rw [List.getD_eq_getElem _ _ hj]
  unfold latEntry at hq ⊢
  split at hq <;> simp_all [qOf]

theorem LandCtx.modelsAt
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    (j : ℕ) (hj : j ≤ (laterOf latV).length) :
    (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV) (mw.land (vals.map fpOf)) ms j).2.Fine
        (ptsS t V') ∧
      (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV) (mw.land (vals.map fpOf)) ms j).2.dealt =
        ms.dealt ∧
      (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV) (mw.land (vals.map fpOf)) ms j).2.follows =
        ms.follows := by
  have I := ctx.hI0
  have hdl : ms.dealt = ms0.dealt := ctx.hKp.2.1
  have hF' : ms.Fine (ptsS t V') := fineS_agree ctx.hsF ctx.hV I.round.1 (by rw [hdl]; exact I.dealt.2.2.2)
    (by simp only [count, if_true]; omega)
  obtain ⟨f1, g1, -⟩ := laterModels_summed (t := t) seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV)
    (mw.land (vals.map fpOf)) ms hF' ctx.hcnt j hj
  exact ⟨f1, g1.same.2.2.1, g1.same.1⟩
theorem LandCtx.covAt
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {i : ℕ} (hi : i < c.in_transit.val.length) {z : ℕ} (hz : z < (c.in_transit.val[i]).2.1.covers.val.length) :
    (covOf c.in_transit i).getD z 0 = coverOf t (γ 3) n ((flat ((c.in_transit.val.map (·.2.1)).take i)).length + z) ∧
      kindAt t (γ 3) n ((flat ((c.in_transit.val.map (·.2.1)).take i)).length + z) = (c.in_transit.val[i]).2.1.kind := by
  have hil : i < (c.in_transit.val.map (·.2.1)).length := by simpa using hi
  have h1 := cover_of_show (l := c.in_transit.val.map (·.2.1)) ctx.hflat hil (y := z) (by simpa using hz)
  have h2 := kind_of_show (l := c.in_transit.val.map (·.2.1)) ctx.hflat hil (y := z) (by simpa using hz)
  simp only [List.getElem_map] at h1 h2
  refine ⟨?_, h2⟩
  simp only [covOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem?_map,
    List.getElem?_eq_getElem hz, Option.map_some]
  exact h1

theorem LandCtx.tiedCovers
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {i : ℕ} (hi : i < c.in_transit.val.length)
    (hk : (c.in_transit.val[i]).2.1.kind = .Nx ∨ (c.in_transit.val[i]).2.1.kind = .Tie) :
    (∀ z ∈ covOf c.in_transit i, Packed.width t * mixing t ≤ z ∧ z < Packed.width t * (mixing t + tied t)) ∧
      (flat ((c.in_transit.val.map (·.2.1)).take i)).length + (c.in_transit.val[i]).2.1.covers.val.length ≤ openedIn t n := by
  have I := ctx.hI0
  have ht := I.okT
  have hil : i < (c.in_transit.val.map (·.2.1)).length := by simpa using hi
  have hw : (flat ((c.in_transit.val.map (·.2.1)).take i)).length + (c.in_transit.val[i]).2.1.covers.val.length ≤ openedIn t n := by
    have := flat_take_le (c.in_transit.val.map (·.2.1)) (i + 1)
    rw [flat_take_succ _ hil, ctx.hflat, (sides_round ht (γ 3) I.round.1 ctx.hn).2] at this
    simpa using this
  refine ⟨fun z hz => ?_, hw⟩
  have hz' : z ∈ (c.in_transit.val[i]).2.1.covers.val.map (·.val) := by
    simpa [covOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hz
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz'
  obtain ⟨w, hw', rfl⟩ := List.getElem_of_mem hu
  obtain ⟨e1, e2⟩ := ctx.covAt hi hw'
  simp only [covOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem?_map,
    List.getElem?_eq_getElem hw', Option.map_some] at e1
  rw [e1]
  refine cover_tied ht (γ 3) ⟨I.round.1, ctx.hn⟩ (by omega) ?_
  rw [← kindAt_eq ht (γ 3) I.round.1 ctx.hn (by omega), e2]
  exact hk
end Refine.MoulinMajorityFull.Packed
