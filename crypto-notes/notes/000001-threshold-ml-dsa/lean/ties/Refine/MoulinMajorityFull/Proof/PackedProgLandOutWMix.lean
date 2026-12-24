import Refine.MoulinMajorityFull.Proof.PackedProgLandOutWLB
import Refine.MoulinMajorityFull.Proof.PackedProgLandWidePost
open Common MoulinMajority MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
  {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
  {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
  {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem LandCtx.wordsMixed
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {j : ℕ} (hj : j < c.in_transit.val.length) {m : program.Wires} (hM : (c.in_transit.val[j]).2.2 = .Mixed m) :
    wordsP (r.outputs.val.getD (c0.reveals.val.length + j) default) =
      if seat = false ∨ (keeps = false ∧ ((c.in_transit.val[j]).2.1.kind = .Nx ∨ (c.in_transit.val[j]).2.1.kind = .Tie)) then []
      else outsOf t V' γ (c.in_transit.val[j]).2.1.kind n (flat ((c.in_transit.val.map (·.2.1)).take j)).length
        (c.in_transit.val[j]).2.1.covers.val.length := by
  have I := ctx.hI0
  have ht := I.okT
  have hz := sized ht
  obtain ⟨hlen, -⟩ := later_len_ent ctx.kk0 ctx.lat
  obtain ⟨hO, he, hcl, hdef⟩ := ctx.outAt hj
  have hkind : (c.in_transit.val[j]).2.1.kind = .Mixed := (ends_kind (ctx.hE _ (List.getElem_mem hj))).2.2.2.1 m hM
  set len := (c.in_transit.val[j]).2.1.covers.val.length with hlend
  set j0 := (flat ((c.in_transit.val.map (·.2.1)).take j)).length with hj0d
  have hpos : 0 < len := ctx.hpos _ (List.getElem_mem hj)
  obtain ⟨-, hk0⟩ := ctx.covAt hj (z := 0) hpos
  rw [Nat.add_zero, hkind] at hk0
  obtain ⟨hn5, -⟩ := kindAt_mixed hk0
  subst hn5
  have hB : ∀ z < len, j0 + z < polysPerVector t := fun z hz' => by
    have := (ctx.covAt hj hz').2
    rw [hkind] at this
    exact (kindAt_mixed this).2
  have hs := (ctx.countersAt hj).1
  rw [sideSum_plain ht (γ 3) (by omega) (by omega) j0 (by have := hB (len - 1) (by omega); simp [openedIn, Packed.ahead]; omega)] at hs
  simp only [show (5 : ℕ) ≠ 6 by decide, if_false, Nat.sub_zero] at hs
  unfold OutAt at hO
  rw [he] at hO
  simp only [latEntry, hM, hs] at hO
  rw [hcl] at hO hdef
  rw [hkind]
  have hnoR : ∀ j' < j, ((laterOf latV).getD j' (.Receives, 0, 0, 0)).1 ≠ .Roots :=
    fun j' hj' => ctx.rootsN (by decide) j' (by omega)
  rw [laterModels_noRoots hnoR] at hO
  unfold wordsP
  rw [hO (fun _ => 0)]
  cases seat
  · have hfo : (mw.land (vals.map fpOf)).follows = true := by simp [Prog.land, I.wide.2.2]
    rw [pointsAt_follows hfo]; simp
  · simp only [if_true, Bool.true_eq_false, reduceCtorEq, or_self, and_false, if_false]
    have hmem : c.in_transit.val[j] ∈ c0.named.val := by
      have hm : c.in_transit.val[j] ∈ (c0.named.val.take c.next.val).drop c0.next.val := by
        rw [ctx.hcons]; exact List.mem_filter.2 ⟨List.getElem_mem hj, by simp [hkind]⟩
      exact List.mem_of_mem_take (List.mem_of_mem_drop hm)
    obtain ⟨-, hHas, hlow⟩ := I.masks _ hmem m hM
    have hH := Has.land hHas (vals.map fpOf)
    have hfo : (mw.land (vals.map fpOf)).follows = false := by simp [Prog.land, I.wide.2.2]
    have hnw : ¬ (mw.land (vals.map fpOf)).Waits (wv m) := fun ⟨i, _, e⟩ => by simp [Prog.land] at e
    rw [pointsAt_has hfo hH hnw]
    have hgv := ctx.hs
    rw [if_pos rfl] at hgv
    have hg5 : gives t false 5 = zeroed t 5 + polysPerVector t := by simp [gives]
    have hlts : to_s.val.length = zeroed t 5 + polysPerVector t := by rw [← hg5]; simpa using congrArg List.length hgv
    have hjl : j0 + len ≤ polysPerVector t := by have := hB (len - 1) (by omega); omega
    refine List.ext_getElem (by simp [outsOf, List.length_zipWith]; omega) fun y h1 h2 => ?_
    simp only [outsOf, List.length_map, List.length_range] at h2
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, List.getElem_drop, outsOf]
    have hw := List.getElem_of_eq hgv (by simp; omega : j0 + y < (to_s.val.map fpOf).length)
    simp only [List.getElem_map, List.getElem_range] at hw
    rw [hw]
    obtain ⟨e1, -⟩ := ctx.covAt hj (z := y) h2
    have hcov : coverOf t (γ 3) 5 (j0 + y) = mixAt t (j0 + y) := by
      unfold coverOf; rw [if_pos ⟨rfl, hB y h2⟩]
    have hcg : (c.in_transit.val[j].2.1.covers.val.getD y 0#u32).val = mixAt t (j0 + y) := by
      rw [← hcov, ← e1]
      simp [covOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem h2]
    rw [hcg]
    have hml := Prog.Solve.mixAt_lt hz (hB y h2)
    have hcnt : rest t false ≤ (count t false).1 := by simp only [count, Bool.false_eq_true, if_false]; omega
    have hp3 := place_false_three ht
    have hm5 := place_mono t false (show 3 ≤ 5 by omega)
    simp only [MoulinMajority.read, mixed, Packed.given, MoulinMajority.cell, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval]
    rw [ctx.hV false (mixAt t (j0 + y)) (by omega)]
end Refine.MoulinMajorityFull.Packed
