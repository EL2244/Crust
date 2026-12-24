import Refine.MoulinMajorityFull.Proof.PackedProgLandOutAt
import Refine.MoulinMajorityFull.Proof.PackedProgLandOutClear
open Common Moulin
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
  {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
  {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
  {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem range_getD (l : List Fp) {N : ℕ} (h : l.length = N) : (List.range N).map (fun y => l.getD y 0) = l := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem LandCtx.followsAt
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    (j : ℕ) (hj : j ≤ (laterOf latV).length) :
    (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV) (mw.land (vals.map fpOf)) ms j).2.follows =
      !keeps := by
  rw [(ctx.modelsAt j hj).2.2, ctx.hKp.1, ctx.hI0.summed.2.2]

theorem LandCtx.wordsKept
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {j : ℕ} (hj : j < c.in_transit.val.length) {q : Usize} (hK : (c.in_transit.val[j]).2.2 = .Kept q) :
    wordsP (r.outputs.val.getD (c0.reveals.val.length + j) default) =
      if seat = false ∨ (keeps = false ∧ ((c.in_transit.val[j]).2.1.kind = .Nx ∨ (c.in_transit.val[j]).2.1.kind = .Tie)) then []
      else outsOf t V' γ (c.in_transit.val[j]).2.1.kind n (flat ((c.in_transit.val.map (·.2.1)).take j)).length
        (c.in_transit.val[j]).2.1.covers.val.length := by
  have I := ctx.hI0
  obtain ⟨hlen, -⟩ := later_len_ent ctx.kk0 ctx.lat
  obtain ⟨hO, he, hcl, -⟩ := ctx.outAt hj
  have hkind : (c.in_transit.val[j]).2.1.kind = .Nx := (ends_kind (ctx.hE _ (List.getElem_mem hj))).2.2.2.2.1 q hK
  have hw := (ctx.counter hj).1 hkind
  unfold OutAt at hO
  rw [he] at hO
  simp only [latEntry, hK, hw] at hO
  rw [hcl] at hO
  have hfo := ctx.followsAt (j + 1) (by rw [hlen]; omega)
  rw [hkind]
  unfold wordsP
  rw [hO (fun _ => 0)]
  cases keeps
  · rw [pointsAt_follows (by rw [hfo]; rfl)]
    simp
  · have hs : seat = true := I.indexed rfl
    rw [if_neg (by simp [hs])]
    obtain ⟨hH, hR⟩ := ctx.keptAt hj hK
    rw [pointsAt_has (by rw [hfo]; rfl) hH hR]
    exact range_getD _ (by simp [outsOf])

theorem LandCtx.wordsClear
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {j : ℕ} (hj : j < c.in_transit.val.length) {q : Usize} (hC : (c.in_transit.val[j]).2.2 = .Clear q) :
    wordsP (r.outputs.val.getD (c0.reveals.val.length + j) default) =
      if seat = false ∨ (keeps = false ∧ ((c.in_transit.val[j]).2.1.kind = .Nx ∨ (c.in_transit.val[j]).2.1.kind = .Tie)) then []
      else outsOf t V' γ (c.in_transit.val[j]).2.1.kind n (flat ((c.in_transit.val.map (·.2.1)).take j)).length
        (c.in_transit.val[j]).2.1.covers.val.length := by
  have I := ctx.hI0
  obtain ⟨hlen, -⟩ := later_len_ent ctx.kk0 ctx.lat
  obtain ⟨hO, he, hcl, -⟩ := ctx.outAt hj
  have hkind : (c.in_transit.val[j]).2.1.kind = .Tie := (ends_kind (ctx.hE _ (List.getElem_mem hj))).2.2.2.2.2 q hC
  have hw := (ctx.counter hj).2 hkind
  unfold OutAt at hO
  rw [he] at hO
  simp only [latEntry, hC, hw] at hO
  rw [hcl] at hO
  have hfo := ctx.followsAt (j + 1) (by rw [hlen]; omega)
  rw [hkind]
  unfold wordsP
  rw [hO (fun _ => 0)]
  cases keeps
  · rw [pointsAt_follows (by rw [hfo]; rfl)]
    simp
  · have hs : seat = true := I.indexed rfl
    rw [if_neg (by simp [hs])]
    obtain ⟨hH, hR⟩ := ctx.clearAt hj hC
    rw [pointsAt_has (by rw [hfo]; rfl) (hH rfl) hR]
    exact range_getD _ (by simp [outsOf])
end Refine.MoulinMajorityFull.Packed
