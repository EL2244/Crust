import Refine.MoulinMajorityFull.Proof.PackedProgLandOutKept
open Common MoulinMajority MoulinMajority.Packed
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

theorem LandCtx.clearAt
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {i : ℕ} (hi : i < c.in_transit.val.length) {q : Usize} (hC : (c.in_transit.val[i]).2.2 = .Clear q) :
    (keeps = true → (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV) (mw.land (vals.map fpOf)) ms (i + 1)).2.Has
      (clearStep t (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV) (mw.land (vals.map fpOf)) ms i).2
        (t.slots * (flat ((c.in_transit.val.map (·.2.1)).take i)).length) (t.slots * (c.in_transit.val[i]).2.1.covers.val.length)
        (covOf c.in_transit i) clear.val).1
      (t.slots * (c.in_transit.val[i]).2.1.covers.val.length) fun _ y =>
        (outsOf t V' γ .Tie n (flat ((c.in_transit.val.map (·.2.1)).take i)).length
          (c.in_transit.val[i]).2.1.covers.val.length).getD y 0) ∧
    ¬ (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV) (mw.land (vals.map fpOf)) ms (i + 1)).2.Waits
      (clearStep t (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV) (mw.land (vals.map fpOf)) ms i).2
        (t.slots * (flat ((c.in_transit.val.map (·.2.1)).take i)).length) (t.slots * (c.in_transit.val[i]).2.1.covers.val.length)
        (covOf c.in_transit i) clear.val).1 := by
  have I := ctx.hI0
  have ht := I.okT
  have hk0 : 0 < t.slots := Nat.pos_of_ne_zero ht.packed
  obtain ⟨hlen, hent⟩ := later_len_ent ctx.kk0 ctx.lat
  set L := laterOf latV with hLd
  set len := (c.in_transit.val[i]).2.1.covers.val.length with hlend
  set j0 := (flat ((c.in_transit.val.map (·.2.1)).take i)).length with hj0d
  have hiL : i < L.length := by rw [hlen]; exact hi
  have hkind : (c.in_transit.val[i]).2.1.kind = .Tie := (ends_kind (ctx.hE _ (List.getElem_mem hi))).2.2.2.2.2 q hC
  have hw := (ctx.counter hi).2 hkind
  have he := hent i hi
  simp only [latEntry, hC] at he
  rw [hw] at he
  have hpos := ctx.hpos _ (List.getElem_mem hi)
  obtain ⟨-, hk00⟩ := ctx.covAt hi (z := 0) hpos
  rw [Nat.add_zero, hkind] at hk00
  have hn11 := kindAt_tie hk00
  subst hn11
  obtain ⟨htied, hwithin⟩ := ctx.tiedCovers hi (.inr hkind)
  have hW := ctx.later.outsClear i hiL q (by rw [he])
  rw [he] at hW
  simp only at hW
  obtain ⟨hF, hD, hFo⟩ := ctx.modelsAt i (le_of_lt (by rw [← hLd]; exact hiL))
  have hdl : ms.dealt = ms0.dealt := ctx.hKp.2.1
  have hD' : (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i).2.dealt false = 0 ∧
      (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i).2.dealt true =
        (count t true).1 := by rw [hD, hdl]; exact ⟨I.dealt.2.2.1, I.dealt.2.2.2⟩
  have hcl : (covOf c.in_transit i).length = len := by
    simp only [covOf, List.length_map]; rw [List.getD_eq_getElem _ _ hi]
  have hl : (hiddenWires t (covOf c.in_transit i)).length = t.slots * len := by rw [hiddenWires_length, hcl]
  have hh := fun y (hy : y < t.slots * len) => hiddenVal ht hF hD' htied y (by rw [hcl]; exact hy)
  have hhas := clearStep_has hF (t.slots * j0) clear.val hl hh
  have hsucc := laterModels_succ (t := t) seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i
  rw [he] at hsucc
  simp only at hsucc
  have hsnd := congrArg Prod.snd hsucc
  simp only at hsnd
  rw [← hsnd] at hhas
  refine ⟨fun hkp => hhas.congr fun ys y hy => ?_, ?_⟩
  swap
  · rw [hsnd]
    have hone : (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i).2.one =
        (count t true).1 := by simp [Prog.one, hD'.1, hD'.2]
    exact clearStep_ready hF _ _ _ (hidden_le_one ht hone htied)
  clear hhas hsnd hsucc hW he hent hh
  have hyk : y / t.slots < len := by rw [Nat.div_lt_iff_lt_mul hk0]; rwa [Nat.mul_comm] at hy
  have hs : y % t.slots < t.slots := Nat.mod_lt _ hk0
  have hdm : t.slots * (j0 + y / t.slots) + y % t.slots = t.slots * j0 + y := by
    have := Nat.div_add_mod y t.slots; rw [Nat.mul_add]; omega
  obtain ⟨e1, e2⟩ := ctx.covAt hi (z := y / t.slots) hyk
  rw [hkind] at e2
  have h2T : 2 * attemptGroups t ≤ j0 + y / t.slots := by
    rw [kindAt_eq ht (γ 3) (by omega) le_rfl (by omega)] at e2
    have hko : kindOf t 11 (j0 + y / t.slots) = if 2 * attemptGroups t ≤ j0 + y / t.slots then .Tie else .Good := by simp [kindOf]
    rw [hko] at e2
    by_contra hc
    rw [if_neg hc] at e2
    cases e2
  have hcov : coverOf t (γ 3) 11 (j0 + y / t.slots) = Packed.width t * mixing t + tiedOf t (γ 3) 11 (j0 + y / t.slots) := by
    unfold coverOf
    rw [if_neg (by omega), if_pos (.inr ⟨rfl, h2T⟩)]
  rw [e1, hcov, Nat.add_sub_cancel_left]
  have hout : (outsOf t V' γ .Tie 11 j0 len).getD y 0 = V' true (tieAt t (tiedOf t (γ 3) 11 (j0 + y / t.slots)) (y % t.slots)) +
      ((γ 11).word (t.slots * j0 + y)).1 := by
    unfold outsOf
    rw [List.getD_eq_getElem _ _ (by simp; exact hy)]
    simp only [List.getElem_map, List.getElem_range, MoulinMajority.read, got, if_neg (show ¬ (j0 + y / t.slots < 2 * attemptGroups t) by omega),
      MoulinMajority.cell, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_proj, Function.eval, AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hdm]
    have h1 : (1 : Affine) V' = 1 := rfl
    simp [h1]
  rw [hout]
  congr 1
  have hfo : (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i).2.follows = false := by
    rw [hFo, ctx.hKp.1, I.summed.2.2, hkp]; rfl
  rw [hfo, if_neg (by simp)]
  have hcw := ctx.hc
  rw [if_pos rfl] at hcw
  have hlt : t.slots * j0 + y < t.slots * openedIn t 11 := by
    have : t.slots * (j0 + len) ≤ t.slots * openedIn t 11 := Nat.mul_le_mul_left _ hwithin
    rw [Nat.mul_add] at this; omega
  have hlc : clear.val.length = t.slots * openedIn t 11 := by simpa using congrArg List.length hcw
  simp only [clearPts]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
  have := List.getElem_of_eq hcw (by simp; omega : t.slots * j0 + y < (clear.val.map fpOf).length)
  simp only [List.getElem_map, List.getElem_range] at this
  exact this

theorem LandCtx.clearOut
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {i : ℕ} (hi : i < c.in_transit.val.length) {q : Usize} (hC : (c.in_transit.val[i]).2.2 = .Clear q) :
    (∃ f, (msAfter t seat to_s to_w clear c latV mw ms vals).Has (wv (outW r q.val))
      (t.slots * (c.in_transit.val[i]).2.1.covers.val.length) f) ∧
    (keeps = true → (msAfter t seat to_s to_w clear c latV mw ms vals).Has (wv (outW r q.val))
      (t.slots * (c.in_transit.val[i]).2.1.covers.val.length) fun _ y =>
        (outsOf t V' γ .Tie n (flat ((c.in_transit.val.map (·.2.1)).take i)).length
          (c.in_transit.val[i]).2.1.covers.val.length).getD y 0) := by
  have I := ctx.hI0
  have ht := I.okT
  have hk0 : 0 < t.slots := Nat.pos_of_ne_zero ht.packed
  obtain ⟨hlen, hent⟩ := later_len_ent ctx.kk0 ctx.lat
  set L := laterOf latV with hLd
  set len := (c.in_transit.val[i]).2.1.covers.val.length with hlend
  set j0 := (flat ((c.in_transit.val.map (·.2.1)).take i)).length with hj0d
  have hiL : i < L.length := by rw [hlen]; exact hi
  have hkind : (c.in_transit.val[i]).2.1.kind = .Tie := (ends_kind (ctx.hE _ (List.getElem_mem hi))).2.2.2.2.2 q hC
  have hw := (ctx.counter hi).2 hkind
  have he := hent i hi
  simp only [latEntry, hC] at he
  rw [hw] at he
  have hpos := ctx.hpos _ (List.getElem_mem hi)
  obtain ⟨-, hk00⟩ := ctx.covAt hi (z := 0) hpos
  rw [Nat.add_zero, hkind] at hk00
  have hn11 := kindAt_tie hk00
  subst hn11
  obtain ⟨htied, hwithin⟩ := ctx.tiedCovers hi (.inr hkind)
  have hW := ctx.later.outsClear i hiL q (by rw [he])
  rw [he] at hW
  simp only at hW
  obtain ⟨hF, hD, hFo⟩ := ctx.modelsAt i (le_of_lt (by rw [← hLd]; exact hiL))
  have hdl : ms.dealt = ms0.dealt := ctx.hKp.2.1
  have hD' : (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i).2.dealt false = 0 ∧
      (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i).2.dealt true =
        (count t true).1 := by rw [hD, hdl]; exact ⟨I.dealt.2.2.1, I.dealt.2.2.2⟩
  have hcl : (covOf c.in_transit i).length = len := by
    simp only [covOf, List.length_map]; rw [List.getD_eq_getElem _ _ hi]
  have hl : (hiddenWires t (covOf c.in_transit i)).length = t.slots * len := by rw [hiddenWires_length, hcl]
  have hh := fun y (hy : y < t.slots * len) => hiddenVal ht hF hD' htied y (by rw [hcl]; exact hy)
  have hhas := clearStep_has hF (t.slots * j0) clear.val hl hh
  have hsucc := laterModels_succ (t := t) seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i
  rw [he] at hsucc
  simp only at hsucc
  have hsnd := congrArg Prod.snd hsucc
  simp only at hsnd
  rw [← hsnd] at hhas
  have hfin := ctx.stepHas hiL hhas
  rw [show wv (outW r q.val) = _ from hW.1.symm]
  refine ⟨⟨_, hfin⟩, fun hkp => hfin.congr fun ys y hy => ?_⟩
  clear hfin hhas hsnd hsucc hW he hent hh
  have hyk : y / t.slots < len := by rw [Nat.div_lt_iff_lt_mul hk0]; rwa [Nat.mul_comm] at hy
  have hs : y % t.slots < t.slots := Nat.mod_lt _ hk0
  have hdm : t.slots * (j0 + y / t.slots) + y % t.slots = t.slots * j0 + y := by
    have := Nat.div_add_mod y t.slots; rw [Nat.mul_add]; omega
  obtain ⟨e1, e2⟩ := ctx.covAt hi (z := y / t.slots) hyk
  rw [hkind] at e2
  have h2T : 2 * attemptGroups t ≤ j0 + y / t.slots := by
    rw [kindAt_eq ht (γ 3) (by omega) le_rfl (by omega)] at e2
    have hko : kindOf t 11 (j0 + y / t.slots) = if 2 * attemptGroups t ≤ j0 + y / t.slots then .Tie else .Good := by simp [kindOf]
    rw [hko] at e2
    by_contra hc
    rw [if_neg hc] at e2
    cases e2
  have hcov : coverOf t (γ 3) 11 (j0 + y / t.slots) = Packed.width t * mixing t + tiedOf t (γ 3) 11 (j0 + y / t.slots) := by
    unfold coverOf
    rw [if_neg (by omega), if_pos (.inr ⟨rfl, h2T⟩)]
  rw [e1, hcov, Nat.add_sub_cancel_left]
  have hout : (outsOf t V' γ .Tie 11 j0 len).getD y 0 = V' true (tieAt t (tiedOf t (γ 3) 11 (j0 + y / t.slots)) (y % t.slots)) +
      ((γ 11).word (t.slots * j0 + y)).1 := by
    unfold outsOf
    rw [List.getD_eq_getElem _ _ (by simp; exact hy)]
    simp only [List.getElem_map, List.getElem_range, MoulinMajority.read, got, if_neg (show ¬ (j0 + y / t.slots < 2 * attemptGroups t) by omega),
      MoulinMajority.cell, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_proj, Function.eval, AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hdm]
    have h1 : (1 : Affine) V' = 1 := rfl
    simp [h1]
  rw [hout]
  congr 1
  have hfo : (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i).2.follows = false := by
    rw [hFo, ctx.hKp.1, I.summed.2.2, hkp]; rfl
  rw [hfo, if_neg (by simp)]
  have hcw := ctx.hc
  rw [if_pos rfl] at hcw
  have hlt : t.slots * j0 + y < t.slots * openedIn t 11 := by
    have : t.slots * (j0 + len) ≤ t.slots * openedIn t 11 := Nat.mul_le_mul_left _ hwithin
    rw [Nat.mul_add] at this; omega
  have hlc : clear.val.length = t.slots * openedIn t 11 := by simpa using congrArg List.length hcw
  simp only [clearPts]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
  have := List.getElem_of_eq hcw (by simp; omega : t.slots * j0 + y < (clear.val.map fpOf).length)
  simp only [List.getElem_map, List.getElem_range] at this
  exact this
end Refine.MoulinMajorityFull.Packed
