import Refine.MoulinMajorityFull.Proof.PackedProgLandHas
import Refine.MoulinMajorityFull.Proof.PackedProgLandOut
import Refine.MoulinMajorityFull.Proof.PackedProgLandOutBase
import Refine.MoulinMajorityFull.Proof.PackedProgLandOutCount
import Refine.MoulinMajorityFull.Proof.PackedProgLandOutNew
open Common Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
  {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
  {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
  {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem hidden_le_one (ht : Ok t) {m : Prog} (hone : m.one = (count t true).1) {covers : List ℕ}
    (hc : ∀ x ∈ covers, Packed.width t * mixing t ≤ x ∧ x < Packed.width t * (mixing t + tied t)) :
    ∀ w ∈ hiddenWires t covers, w ≤ m.one := by
  have hk0 : 0 < t.slots := Nat.pos_of_ne_zero ht.packed
  intro w hw
  simp only [hiddenWires, List.mem_map, List.mem_range] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have hq : y / t.slots < covers.length := by rw [Nat.div_lt_iff_lt_mul hk0]; rwa [Nat.mul_comm] at hy
  obtain ⟨hx, hx'⟩ := hc _ (List.getElem_mem hq)
  obtain ⟨-, hhi, -⟩ := hiddenAt_lt ht hx hx' (Nat.mod_lt y hk0)
  rw [hone, List.getD_eq_getElem _ _ hq]
  unfold hiddenAt at hhi
  omega

theorem keptStep_ready {pts : Bool → ℕ → Fp} {m : Prog} (hf : m.Fine pts) (at' cnt : ℕ) {covers : List ℕ}
    (toW : List field.Fp) (hh : ∀ w ∈ hiddenWires t covers, w ≤ m.one) :
    ¬ (keptStep t m at' cnt covers toW).2.Waits (keptStep t m at' cnt covers toW).1 := by
  simp only [keptStep, Prog.given]
  have a1 := Prog.node_adds hf cnt (fun _ j => (keptPts toW at' cnt).getD j 0) false
  have a2 := Prog.list_adds a1.fine (hiddenWires t covers)
  apply Prog.combine_ready
  · apply Prog.list_ready
    intro w hw
    have hwm : w < m.wires := lt_of_le_of_lt (hh w hw) hf.one
    rw [(a1.grows.old w hwm).1]
    exact (hf.dealt w (hh w hw)).1
  · exact (Prog.node_has m cnt _ false).ready a2.grows (Prog.node_ready m cnt _ rfl)

theorem clearStep_ready {pts : Bool → ℕ → Fp} {m : Prog} (hf : m.Fine pts) (at' cnt : ℕ) {covers : List ℕ}
    (clr : List field.Fp) (hh : ∀ w ∈ hiddenWires t covers, w ≤ m.one) :
    ¬ (clearStep t m at' cnt covers clr).2.Waits (clearStep t m at' cnt covers clr).1 := by
  simp only [clearStep]
  have a1 := Prog.keep_adds hf (clearPts clr at' cnt)
  have a2 := Prog.list_adds a1.fine (hiddenWires t covers)
  have hone : ((m.keep (clearPts clr at' cnt)).2.list (hiddenWires t covers)).2.one = m.one := by
    simp only [Prog.list, Prog.keep]; split_ifs <;> rfl
  apply Prog.lanes_ready
  intro z hz
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · refine ⟨fun _ => rfl, ?_⟩
    apply Prog.list_ready
    intro w hw
    have hwm : w < m.wires := lt_of_le_of_lt (hh w hw) hf.one
    rw [(a1.grows.old w hwm).1]
    exact (hf.dealt w (hh w hw)).1
  · refine ⟨fun _ => rfl, fun ⟨i, hi, e⟩ => ?_⟩
    simp only [Wv.get, Wv.rep, hone, if_true, ite_true, Nat.zero_mul, Nat.add_zero] at e
    have h1 : (m.keep (clearPts clr at' cnt)).2.wait m.one = m.wait m.one := (a1.grows.old _ hf.one).1
    have h2 : ((m.keep (clearPts clr at' cnt)).2.list (hiddenWires t covers)).2.wait m.one =
      (m.keep (clearPts clr at' cnt)).2.wait m.one := rfl
    rw [h2, h1, (hf.dealt _ le_rfl).1] at e
    exact Bool.false_ne_true e

theorem LandCtx.stepHas
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {i : ℕ} (hi : i < (laterOf latV).length) {v : Wv} {k : ℕ} {f : (ℕ → Fp) → ℕ → Fp}
    (h : (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV) (mw.land (vals.map fpOf)) ms
      (i + 1)).2.Has v k f) : (msAfter t seat to_s to_w clear c latV mw ms vals).Has v k f := by
  have I := ctx.hI0
  have hdl : ms.dealt = ms0.dealt := ctx.hKp.2.1
  have hF' : ms.Fine (ptsS t V') := fineS_agree ctx.hsF ctx.hV I.round.1 (by rw [hdl]; exact I.dealt.2.2.2)
    (by simp only [count, if_true]; omega)
  obtain ⟨m, g⟩ := laterModels_grows_from (t := t) seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV)
    (mw.land (vals.map fpOf)) ms hF' ctx.hcnt (i + 1) (laterOf latV).length (by omega) le_rfl
  exact h.grows g
theorem LandCtx.keptAt
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {i : ℕ} (hi : i < c.in_transit.val.length) {q : Usize} (hK : (c.in_transit.val[i]).2.2 = .Kept q) :
    (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV) (mw.land (vals.map fpOf)) ms (i + 1)).2.Has
      (keptStep t (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV) (mw.land (vals.map fpOf)) ms i).2
        (t.slots * (flat ((c.in_transit.val.map (·.2.1)).take i)).length) (t.slots * (c.in_transit.val[i]).2.1.covers.val.length)
        (covOf c.in_transit i) to_w.val).1
      (t.slots * (c.in_transit.val[i]).2.1.covers.val.length) (fun _ y =>
        (outsOf t V' γ .Nx n (flat ((c.in_transit.val.map (·.2.1)).take i)).length
          (c.in_transit.val[i]).2.1.covers.val.length).getD y 0) ∧
    ¬ (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV) (mw.land (vals.map fpOf)) ms (i + 1)).2.Waits
      (keptStep t (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV) (mw.land (vals.map fpOf)) ms i).2
        (t.slots * (flat ((c.in_transit.val.map (·.2.1)).take i)).length) (t.slots * (c.in_transit.val[i]).2.1.covers.val.length)
        (covOf c.in_transit i) to_w.val).1 := by
  have I := ctx.hI0
  have ht := I.okT
  have hk0 : 0 < t.slots := Nat.pos_of_ne_zero ht.packed
  obtain ⟨hlen, hent⟩ := later_len_ent ctx.kk0 ctx.lat
  set L := laterOf latV with hLd
  set len := (c.in_transit.val[i]).2.1.covers.val.length with hlend
  set j0 := (flat ((c.in_transit.val.map (·.2.1)).take i)).length with hj0d
  have hiL : i < L.length := by rw [hlen]; exact hi
  have hkind : (c.in_transit.val[i]).2.1.kind = .Nx := (ends_kind (ctx.hE _ (List.getElem_mem hi))).2.2.2.2.1 q hK
  have hw := (ctx.counter hi).1 hkind
  have he := hent i hi
  simp only [latEntry, hK] at he
  rw [hw] at he
  have hpos := ctx.hpos _ (List.getElem_mem hi)
  obtain ⟨-, hk00⟩ := ctx.covAt hi (z := 0) hpos
  rw [Nat.add_zero, hkind] at hk00
  obtain ⟨hn6, hB0⟩ := kindAt_nx hk00
  subst hn6
  obtain ⟨htied, hwithin⟩ := ctx.tiedCovers hi (.inl hkind)
  have hB : j0 + len ≤ polysPerVector t := by
    by_contra hc
    have := (ctx.covAt hi (z := polysPerVector t - j0) (by omega)).2
    rw [hkind, show j0 + (polysPerVector t - j0) = polysPerVector t by omega] at this
    exact absurd (kindAt_nx this).2 (lt_irrefl _)
  have hW := ctx.later.outs.2.2 i hiL q (by rw [he])
  rw [he] at hW
  simp only at hW
  obtain ⟨hF, hD, -⟩ := ctx.modelsAt i (le_of_lt (by rw [← hLd]; exact hiL))
  have hdl : ms.dealt = ms0.dealt := ctx.hKp.2.1
  have hD' : (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i).2.dealt false = 0 ∧
      (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i).2.dealt true =
        (count t true).1 := by rw [hD, hdl]; exact ⟨I.dealt.2.2.1, I.dealt.2.2.2⟩
  have hcl : (covOf c.in_transit i).length = len := by
    simp only [covOf, List.length_map]; rw [List.getD_eq_getElem _ _ hi]
  have hl : (hiddenWires t (covOf c.in_transit i)).length = t.slots * len := by rw [hiddenWires_length, hcl]
  have hh := fun y (hy : y < t.slots * len) => hiddenVal ht hF hD' htied y (by rw [hcl]; exact hy)
  have hhas := keptStep_has hF (t.slots * j0) to_w.val hl hh
  have hsucc := laterModels_succ (t := t) seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i
  rw [he] at hsucc
  simp only at hsucc
  have hsnd := congrArg Prod.snd hsucc
  simp only at hsnd
  rw [← hsnd] at hhas
  refine ⟨hhas.congr fun ys y hy => ?_, ?_⟩
  swap
  · rw [hsnd]
    have hone : (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i).2.one =
        (count t true).1 := by simp [Prog.one, hD'.1, hD'.2]
    exact keptStep_ready hF _ _ _ (hidden_le_one ht hone htied)
  clear hhas hsnd hsucc hW he hent hh
  have hyk : y / t.slots < len := by rw [Nat.div_lt_iff_lt_mul hk0]; rwa [Nat.mul_comm] at hy
  have hs : y % t.slots < t.slots := Nat.mod_lt _ hk0
  have hdm : t.slots * (j0 + y / t.slots) + y % t.slots = t.slots * j0 + y := by
    have := Nat.div_add_mod y t.slots; rw [Nat.mul_add]; omega
  obtain ⟨e1, -⟩ := ctx.covAt hi (z := y / t.slots) hyk
  have hcov : coverOf t (γ 3) 6 (j0 + y / t.slots) = Packed.width t * mixing t + tiedOf t (γ 3) 6 (j0 + y / t.slots) := by
    unfold coverOf
    rw [if_neg (by omega), if_pos (.inl (by simp [Packed.ahead]; omega))]
  rw [e1, hcov, Nat.add_sub_cancel_left]
  have hout : (outsOf t V' γ .Nx 6 j0 len).getD y 0 = V' true (tieAt t (tiedOf t (γ 3) 6 (j0 + y / t.slots)) (y % t.slots)) +
      V' true (place t true 6 + (t.slots * j0 + y)) := by
    unfold outsOf
    rw [List.getD_eq_getElem _ _ (by simp; exact hy)]
    simp only [List.getElem_map, List.getElem_range, MoulinMajority.read, nonceSlot, Packed.given, MoulinMajority.cell, AffineMap.coe_add, Pi.add_apply,
      LinearMap.coe_toAffineMap, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval]
    rw [hdm]
  rw [hout]
  congr 1
  have hkw := ctx.hk
  cases keeps
  · rw [if_neg (by simp)] at hkw
    have h0 : to_w.val = [] := by simpa using hkw
    rw [h0, ctx.hz' rfl]
    simp [keptPts]
  · rw [if_pos rfl] at hkw
    have hg6 : gives t true 6 = t.slots * polysPerVector t := by simp [gives]
    have hlw : to_w.val.length = t.slots * polysPerVector t := by rw [← hg6]; simpa using congrArg List.length hkw
    have hlt : t.slots * j0 + y < t.slots * polysPerVector t := by
      have : t.slots * (j0 + len) ≤ t.slots * polysPerVector t := Nat.mul_le_mul_left _ hB
      rw [Nat.mul_add] at this; omega
    have hne : to_w.val ≠ [] := by intro e; rw [e] at hlw; simp at hlw; omega
    simp only [keptPts, if_neg hne]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
    have := List.getElem_of_eq hkw (by simp; omega : t.slots * j0 + y < (to_w.val.map fpOf).length)
    simp only [List.getElem_map, List.getElem_range] at this
    exact this

theorem LandCtx.keptOut
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {i : ℕ} (hi : i < c.in_transit.val.length) {q : Usize} (hK : (c.in_transit.val[i]).2.2 = .Kept q) :
    (msAfter t seat to_s to_w clear c latV mw ms vals).Has (wv (outW r q.val))
      (t.slots * (c.in_transit.val[i]).2.1.covers.val.length) fun _ y =>
        (outsOf t V' γ .Nx n (flat ((c.in_transit.val.map (·.2.1)).take i)).length
          (c.in_transit.val[i]).2.1.covers.val.length).getD y 0 := by
  have I := ctx.hI0
  have ht := I.okT
  have hk0 : 0 < t.slots := Nat.pos_of_ne_zero ht.packed
  obtain ⟨hlen, hent⟩ := later_len_ent ctx.kk0 ctx.lat
  set L := laterOf latV with hLd
  set len := (c.in_transit.val[i]).2.1.covers.val.length with hlend
  set j0 := (flat ((c.in_transit.val.map (·.2.1)).take i)).length with hj0d
  have hiL : i < L.length := by rw [hlen]; exact hi
  have hkind : (c.in_transit.val[i]).2.1.kind = .Nx := (ends_kind (ctx.hE _ (List.getElem_mem hi))).2.2.2.2.1 q hK
  have hw := (ctx.counter hi).1 hkind
  have he := hent i hi
  simp only [latEntry, hK] at he
  rw [hw] at he
  have hpos := ctx.hpos _ (List.getElem_mem hi)
  obtain ⟨-, hk00⟩ := ctx.covAt hi (z := 0) hpos
  rw [Nat.add_zero, hkind] at hk00
  obtain ⟨hn6, hB0⟩ := kindAt_nx hk00
  subst hn6
  obtain ⟨htied, hwithin⟩ := ctx.tiedCovers hi (.inl hkind)
  have hB : j0 + len ≤ polysPerVector t := by
    by_contra hc
    have := (ctx.covAt hi (z := polysPerVector t - j0) (by omega)).2
    rw [hkind, show j0 + (polysPerVector t - j0) = polysPerVector t by omega] at this
    exact absurd (kindAt_nx this).2 (lt_irrefl _)
  have hW := ctx.later.outs.2.2 i hiL q (by rw [he])
  rw [he] at hW
  simp only at hW
  obtain ⟨hF, hD, -⟩ := ctx.modelsAt i (le_of_lt (by rw [← hLd]; exact hiL))
  have hdl : ms.dealt = ms0.dealt := ctx.hKp.2.1
  have hD' : (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i).2.dealt false = 0 ∧
      (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i).2.dealt true =
        (count t true).1 := by rw [hD, hdl]; exact ⟨I.dealt.2.2.1, I.dealt.2.2.2⟩
  have hcl : (covOf c.in_transit i).length = len := by
    simp only [covOf, List.length_map]; rw [List.getD_eq_getElem _ _ hi]
  have hl : (hiddenWires t (covOf c.in_transit i)).length = t.slots * len := by rw [hiddenWires_length, hcl]
  have hh := fun y (hy : y < t.slots * len) => hiddenVal ht hF hD' htied y (by rw [hcl]; exact hy)
  have hhas := keptStep_has hF (t.slots * j0) to_w.val hl hh
  have hsucc := laterModels_succ (t := t) seat to_s.val to_w.val clear.val (covOf c.in_transit) L (mw.land (vals.map fpOf)) ms i
  rw [he] at hsucc
  simp only at hsucc
  have hsnd := congrArg Prod.snd hsucc
  simp only at hsnd
  rw [← hsnd] at hhas
  have hfin := ctx.stepHas hiL hhas
  rw [show wv (outW r q.val) = _ from hW.1.symm]
  refine hfin.congr fun ys y hy => ?_
  clear hfin hhas hsnd hsucc hW he hent hh
  have hyk : y / t.slots < len := by rw [Nat.div_lt_iff_lt_mul hk0]; rwa [Nat.mul_comm] at hy
  have hs : y % t.slots < t.slots := Nat.mod_lt _ hk0
  have hdm : t.slots * (j0 + y / t.slots) + y % t.slots = t.slots * j0 + y := by
    have := Nat.div_add_mod y t.slots; rw [Nat.mul_add]; omega
  obtain ⟨e1, -⟩ := ctx.covAt hi (z := y / t.slots) hyk
  have hcov : coverOf t (γ 3) 6 (j0 + y / t.slots) = Packed.width t * mixing t + tiedOf t (γ 3) 6 (j0 + y / t.slots) := by
    unfold coverOf
    rw [if_neg (by omega), if_pos (.inl (by simp [Packed.ahead]; omega))]
  rw [e1, hcov, Nat.add_sub_cancel_left]
  have hout : (outsOf t V' γ .Nx 6 j0 len).getD y 0 = V' true (tieAt t (tiedOf t (γ 3) 6 (j0 + y / t.slots)) (y % t.slots)) +
      V' true (place t true 6 + (t.slots * j0 + y)) := by
    unfold outsOf
    rw [List.getD_eq_getElem _ _ (by simp; exact hy)]
    simp only [List.getElem_map, List.getElem_range, MoulinMajority.read, nonceSlot, Packed.given, MoulinMajority.cell, AffineMap.coe_add, Pi.add_apply,
      LinearMap.coe_toAffineMap, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval]
    rw [hdm]
  rw [hout]
  congr 1
  have hkw := ctx.hk
  cases keeps
  · rw [if_neg (by simp)] at hkw
    have h0 : to_w.val = [] := by simpa using hkw
    rw [h0, ctx.hz' rfl]
    simp [keptPts]
  · rw [if_pos rfl] at hkw
    have hg6 : gives t true 6 = t.slots * polysPerVector t := by simp [gives]
    have hlw : to_w.val.length = t.slots * polysPerVector t := by rw [← hg6]; simpa using congrArg List.length hkw
    have hlt : t.slots * j0 + y < t.slots * polysPerVector t := by
      have : t.slots * (j0 + len) ≤ t.slots * polysPerVector t := Nat.mul_le_mul_left _ hB
      rw [Nat.mul_add] at this; omega
    have hne : to_w.val ≠ [] := by intro e; rw [e] at hlw; simp at hlw; omega
    simp only [keptPts, if_neg hne]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
    have := List.getElem_of_eq hkw (by simp; omega : t.slots * j0 + y < (to_w.val.map fpOf).length)
    simp only [List.getElem_map, List.getElem_range] at this
    exact this
end Refine.MoulinMajorityFull.Packed
