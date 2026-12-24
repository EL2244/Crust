import Refine.MoulinMajorityFull.Proof.PackedProgLandOutAgree
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandRoots
open Common MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem sideSum_round_take (r : Broadcast G) {n j0 d : ℕ} (hj0 : j0 ≤ openedIn t n)
    (hall : ∀ j < j0, sideOf (kindAt t r n j) = d ∧ replyOf t.slots (kindAt t r n j) = t.slots) :
    sideSum t.slots d ((opensIn t r n).take j0) = t.slots * j0 := by
  have e : (opensIn t r n).take j0 = (List.range j0).map fun j => (kindAt t r n j, coverOf t r n j) := by
    rw [opensIn, ← List.map_take, List.take_range, min_eq_left hj0]
  rw [e, sideSum, List.filter_eq_self.2]
  · rw [List.map_map]
    have : ((List.range j0).map ((fun x : Kind × ℕ => replyOf t.slots x.1) ∘
        fun j => (kindAt t r n j, coverOf t r n j))) = List.replicate j0 t.slots := by
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_replicate]
      exact (hall j (by simpa using h1)).2
    rw [this, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  · intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp [(hall j hj).1]
variable {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
  {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
  {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
  {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem LandCtx.counter
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {i : ℕ} (hi : i < c.in_transit.val.length) :
    ((c.in_transit.val[i]).2.1.kind = .Nx → (landFold c to_s.val clear.val (reads.val.map (·.val)) i).2.2.2.1 =
      t.slots * (flat ((c.in_transit.val.map (·.2.1)).take i)).length) ∧
    ((c.in_transit.val[i]).2.1.kind = .Tie → (landFold c to_s.val clear.val (reads.val.map (·.val)) i).2.2.2.2.1 =
      t.slots * (flat ((c.in_transit.val.map (·.2.1)).take i)).length) := by
  have I := ctx.hI0
  have ht := I.okT
  have h3 := I.round.1
  set l := c.in_transit.val.map (·.2.1) with hl
  set j0 := (flat (l.take i)).length with hj0
  have hcnt := lfold_counts t.slots to_s.val clear.val (reads.val.map (·.val)) (c.clear.val.map (fun e => (e.1.val, e.2.val)))
    (c.reads.val.map (fun e => (e.1.val, e.2.val))) c.in_transit.val ctx.hE i (by omega)
  have hlf : landFold c to_s.val clear.val (reads.val.map (·.val)) i = lfold t.slots to_s.val clear.val (reads.val.map (·.val))
      (c.clear.val.map (fun e => (e.1.val, e.2.val)), c.reads.val.map (fun e => (e.1.val, e.2.val)), 0, 0, 0, 0, [], [])
      (sendOf c.in_transit.val) i := by unfold landFold; rw [ctx.kk0]
  have hpre : flat (l.take i) = (opensIn t (γ 3) n).take j0 := by rw [← ctx.hflat]; exact flat_take_prefix l i
  have hil : i < l.length := by simpa [hl] using hi
  have hpos := ctx.hpos _ (List.getElem_mem hi)
  have hk0 := kind_of_show (l := l) ctx.hflat hil (y := 0) (by simpa [hl] using hpos)
  simp only [hl, List.getElem_map, Nat.add_zero] at hk0
  have hj0s : j0 ≤ openedIn t n := by
    have := flat_take_le l i
    rw [ctx.hflat, (sides_round ht (γ 3) h3 ctx.hn).2] at this; exact this
  refine ⟨fun hN => ?_, fun hT => ?_⟩
  · rw [hN] at hk0
    obtain ⟨rfl, hB⟩ := kindAt_nx hk0
    rw [hlf, hcnt.2.1, hpre]
    refine sideSum_round_take (γ 3) hj0s fun j hj => ?_
    have hB' : j0 < polysPerVector t := by simpa [hj0, hl] using hB
    have : kindAt t (γ 3) 6 j = .Nx := by unfold kindAt; simp; omega
    simp [this, sideOf, replyOf]
  · rw [hT] at hk0
    have h11 := kindAt_tie hk0
    subst h11
    rw [hlf, hcnt.2.2.1, hpre]
    refine sideSum_round_take (γ 3) hj0s fun j hj => ?_
    rw [kindAt_eq ht (γ 3) (by omega) (le_refl 11) (by omega)]
    have hko : kindOf t 11 j = if 2 * attemptGroups t ≤ j then .Tie else .Good := by simp [kindOf]
    rw [hko]
    split_ifs <;> simp [sideOf, replyOf]
end Refine.MoulinMajorityFull.Packed
