import Refine.StatelessKeygen.Proof.PartyB1
import Refine.StatelessKeygen.Proof.EngineBase
import Refine.StatelessKeygen.Proof.EngineProof
/-! # Commit and Prove -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives try_err branch_ok branch_err)

theorem values_num : keygen.key.VALUES = 5635#usize := by unfold keygen.key.VALUES; rfl
variable {E : Setting} {x : keygen.Party} {p : Party}
theorem Holds.setMark (h : Holds E x p) (m : Option keygen.disk.Marked)
    (g : ∀ y ∈ m, (toList y.list).Fits ∧ GoodHeld y.bytes ∧ (toCertificate y.certificate).Fits) :
    Holds E { x with disk := { x.disk with marked := m } }
      { p with disk.mark := m.map fun y => (toList y.list, toHeld y.bytes, toCertificate y.certificate) } :=
  { h with
    disk := ⟨by rw [← h.disk.1]; rfl, { h.disk.2 with mark := g }⟩
    view := h.view.imp fun _ _ a => a.carry rfl rfl rfl a.bound
    final := h.final.imp fun _ _ a => a.frame rfl rfl rfl }

variable [Outside] (law : Laws E.toCalls)
include law
/-- Round 1 is formed anew on another o₁. -/
theorem move_spec (h : Holds E x p) {r v} (hv : IsView E p r v) (o : alloc.vec.Vec U32) (go : GoodVector o)
    (lo : o.val.length = 5635) : (do
      let a ← keygen.key.next_view r.v0 o.deref
      let y ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice engine.Product) r.products 0#usize
      let cubes ← keygen.key.cubes r.seeds x.me a y o.deref
      let w ← alloc.vec.Vec.truncate Global r.products 1#usize
      let w1 ← alloc.vec.Vec.push w cubes
      keygen.forget_check { r with products := w1, o1 := o, v1 := a }) ⦃ r' =>
        IsView E p r' { v.forget with o₁ := some (vals o.val) } ⦄ := by
  have big := usize_big
  have ln : 0 < r.products.val.length := by rw [hv.length]; split <;> omega
  have r0 := hv.round 0 ln
  refine spec_bind (next_view_spec law r.v0 o.deref (by simpa using go.1) (by simpa using go.2)) fun a ea => ?_
  step as ⟨y, ey⟩
  rw [vec_deref, hv.views.1] at ea
  refine spec_bind (cubes_spec law r.seeds x.me a y o.deref (k := E.seeds v) (U := E.U₀ v) h.me_lt (h.me ▸ hv.keys.1)
    (by rw [ey, h.me]; exact r0) (by simpa using ea) (by simpa using go.1) (by simpa using lo)) fun c ec => ?_
  step as ⟨w, ew⟩
  step as ⟨w1, ew1⟩
  have hf := hv.forget
  refine (spec_ok _).2 { hf with
    views := ⟨hf.views.1, ea, hf.views.2.2⟩
    rounds := ?_
    o₁ := by rintro _ ⟨⟩; exact ⟨rfl, go.1, by simpa using lo⟩
    proved := by simp [View.forget]
    cubed := by simp [View.forget]
    keyed := by simp [View.forget]
    bound := by simp [View.forget] }
  have : r.products.val.take 1 = [r.products.val[0]] := by
    match r.products.val, ln with | _ :: _, _ => rfl
  show List.Forall₂ IsRound w1.val _
  rw [ew1, ew]
  rw [this, if_neg (by simp)]
  rw [vec_deref, h.me] at ec
  exact .cons r0 (.cons ec .nil)

theorem party_commit_spec (h : Holds E x p) (c o) (w : Slice engine.Window) (gc : ∀ y ∈ c, (toCertificate y).Fits)
    (go : GoodVector o) (gw : GoodWindows w.val) : keygen.Party.commit x c o w ⦃ r x' =>
      Did E (E.onCommit p (c.map toCertificate) (vals o.val) (w.val.map toWindow)) r x' ⦄ := by
  unfold keygen.Party.commit Setting.onCommit
  rcases run_cases law h with ⟨r, v, back, er, ev, hv, on, e, -, -⟩ | ⟨back, on, e, -, -⟩
  swap
  · simp only [e, on, bind_tc_ok, branch_err, try_err]; exact (spec_ok _).2 (Did.refuse h _)
  simp only [e, on, bind_tc_ok, branch_ok]
  have named : strings x.disk.named.val = p.disk.named := by rw [← h.disk.1]; rfl
  refine spec_bind (Pₘ := fun y => y.1 = x ∧ (y.2 = true ↔ ¬ ∃ z ∈ c.map toCertificate,
    ¬ E.Certifies p.disk.named (E.lambda v.list) z)) ?_ ?_
  · cases c with
    | none => simp
    | some z =>
      refine spec_bind (certificate_valid_spec law z x.ids x.purpose x.disk.named.deref r.lambda h.purpose.1 h.purpose.2.1
        (gc z rfl)) fun b eb => (spec_ok _).2 ⟨rfl, ?_⟩
      simpa [named, hv.names.1] using eb
  rintro ⟨x', holds⟩ ⟨ex, eh⟩
  obtain rfl : x = x' := ex.symm
  simp only [Std.uncurry_apply_pair] at eh ⊢
  refine spec_bind (banned_spec h) fun b eb => ?_
  by_cases c1 : p.Banned
  · rw [if_pos (eb.2 c1), if_pos (.inl c1)]; exact (spec_ok _).2 (Did.refuse h _)
  rw [if_neg (mt eb.1 c1)]
  by_cases c2 : holds = true
  swap
  · rw [if_neg c2, if_pos (.inr (not_not.1 (mt eh.2 c2)))]; exact (spec_ok _).2 (Did.refuse h _)
  rw [if_pos c2, if_neg (not_or.2 ⟨c1, eh.1 c2⟩)]
  by_cases c3 : o.val.length = 5635
  swap
  · rw [if_pos (show (o.len != keygen.key.VALUES) = true by simpa [values_num, UScalar.eq_equiv] using c3),
      if_pos (.inl (show (vals o.val).length ≠ 5635 by simpa using c3))]
    exact (spec_ok _).2 (Did.refuse h _)
  rw [if_neg (show ¬ (o.len != keygen.key.VALUES) = true by simpa [values_num, UScalar.eq_equiv] using c3)]
  step as ⟨b1, eb1⟩
  by_cases c4 : b1 = true
  swap
  · rw [if_neg c4, if_pos (.inr (mt eb1.2 c4))]; exact (spec_ok _).2 (Did.refuse h _)
  have fit : Fit 1 (w.val.map toWindow) := eb1.1 c4
  rw [if_pos c4, if_neg (show ¬ ((vals o.val).length ≠ 5635 ∨ ¬ Fit 1 (w.val.map toWindow)) by simp [c3, fit])]
  refine spec_bind (Pₘ := fun m => m = true ↔ v.o₁ ≠ some (vals o.val)) ?_ fun moved em => ?_
  · have := hv.length
    cases eo : v.o₁ with
    | none => rw [if_pos (show r.products.len < 2#usize by simp [eo] at this; scalar_tac)]; simp
    | some z =>
      obtain ⟨a1, a2, -⟩ := hv.o₁ z eo
      rw [if_neg (show ¬ r.products.len < 2#usize by simp [eo] at this; scalar_tac), words_ne _ _ a2 go.1]
      simp [a1]
  refine spec_bind (Pₘ := fun y => y.me = x.me ∧ y.run = some r ∧ Holds E y
    { p with disk.mark := p.disk.mark.or ((c.map toCertificate).map (v.list, v.bytes, ·)) }) ?_ fun y ⟨em', er', hy⟩ => ?_
  · have mk : p.disk.mark = x.disk.marked.map fun y => (toList y.list, toHeld y.bytes, toCertificate y.certificate) := by
      rw [← h.disk.1]; rfl
    cases c with
    | none => exact (spec_ok _).2 ⟨rfl, er, by simpa using h⟩
    | some z =>
      cases ed : x.disk.marked with
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, if_true, vec_copy, bytes_copy, bind_tc_ok]
        refine (spec_ok _).2 ⟨rfl, er, ?_⟩
        have := h.setMark (some ⟨r.list, r.held.bytes, z⟩) (by
          rintro _ ⟨⟩; exact ⟨hv.list.1 ▸ hv.list.2.1, hv.list.2.2.2, gc z rfl⟩)
        simpa [mk, ed, hv.list.1, hv.list.2.2.1] using this
      | some m =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, bind_tc_ok]
        refine (spec_ok _).2 ⟨rfl, er, ?_⟩
        simpa [mk, ed] using h.setMark (some m) (ed ▸ h.disk.2.mark)
  generalize p.disk.mark.or ((c.map toCertificate).map (v.list, v.bytes, ·)) = mark at hy ⊢
  rcases run_cases law hy with ⟨r2, v2, back, er2, ev2, hv2, -, -, e2, eb⟩ | ⟨_, on2, -⟩
  swap
  · have a := congrArg Prod.fst (on fun _ => (.error .Key, p))
    have b := congrArg Prod.fst (on2 fun _ => (.error .Key, p))
    simp only [Setting.onView, ev] at a b
    by_cases z : E.Elsewhere p (E.lambda v.list)
    · rw [if_pos z] at a; cases a
    · rw [if_neg (by exact z)] at b; cases b
  obtain rfl : r2 = r := by simpa [er'] using er2.symm
  obtain rfl : v2 = v := by simpa [ev] using ev2.symm
  simp only [e2, bind_tc_ok, Std.uncurry_apply_pair, eb]
  refine spec_bind (Pₘ := fun r' => IsView E { p with disk.mark := mark } r'
    (if v2.o₁ = some (vals o.val) then v2 else { v2.forget with o₁ := some (vals o.val) })) ?_ fun r1 h1 => ?_
  · by_cases c5 : moved = true
    · rw [if_pos c5, if_neg (em.1 c5)]; exact move_spec law hy hv2 o go c3
    · rw [if_neg c5, if_pos (not_not.1 (mt em.2 c5))]; exact (spec_ok _).2 hv2
  have el : (if v2.o₁ = some (vals o.val) then v2 else { v2.forget with o₁ := some (vals o.val) }).list = v2.list := by
    split <;> rfl
  have n1 : (if v2.o₁ = some (vals o.val) then v2 else { v2.forget with o₁ := some (vals o.val) }).o₁ ≠ none := by
    split <;> simp [*]
  generalize (if v2.o₁ = some (vals o.val) then v2 else { v2.forget with o₁ := some (vals o.val) }) = v1 at h1 n1 el ⊢
  have l2 : r1.products.val.length = 2 := by rw [h1.length, if_neg n1]
  have h3 := hy.setView h1
  step as ⟨z, ez⟩
  refine spec_bind (window_points_spec z _ y.me w 1#usize (ez ▸ h1.round 1 (by omega)) hy.me_lt fit gw.1) ?_
  rintro _ ⟨pts, rfl, ep, gp⟩
  obtain ⟨mb, emb, hm⟩ := party_mark law h3
  simp only [branch_ok, bind_tc_ok, emb, views_eq, hm, Option.map_some, hv.names.1]
  have same : mark.map (E.lambda ·.1) = some (E.lambda v2.list) ↔ ∃ m ∈ mark, E.lambda m.1 = E.lambda v2.list := by simp
  rw [hy.me] at ep
  by_cases c6 : ∃ m ∈ mark, E.lambda m.1 = E.lambda v2.list
  · rw [if_pos (decide_eq_true (same.2 c6)), if_pos c6]
    step as ⟨s1, es1⟩
    step as ⟨s2, es2⟩
    refine spec_bind (sign_spec law y.sk.deref y.ids y.purpose y.me s1 s2 hy.purpose.1 hy.purpose.2.1 hy.me_lt (by simp [es1]) (by simp [es2])) fun g eg => ?_
    have := eg "commit" (by rw [es1]; rfl)
    simp only [vec_deref, es2, to_slice_val, hv.names.1, hy.own.2, hy.me] at this
    rcases this.cases with ⟨a, b, rfl, eb, ab⟩ | ⟨a, rfl, eb⟩
    · simp only [branch_ok, bind_tc_ok, eb]
      exact (spec_ok _).2 ⟨⟨by rw [← ab.1, ← ep]; rfl, by simpa using ab.2, gp⟩, h3⟩
    · simp only [branch_err, try_err, bind_tc_ok, eb]
      exact (spec_ok _).2 ⟨rfl, h3⟩
  · rw [if_neg (mt (same.1 <| of_decide_eq_true ·) c6), if_neg c6]
    exact (spec_ok _).2 ⟨⟨by rw [← ep]; rfl, by simp, gp⟩, h3⟩

theorem party_prove_spec (h : Holds E x p) (o) (w : alloc.vec.Vec engine.Window) (go : GoodVector o) (gw : GoodWindows w.val) :
    keygen.Party.prove x o w ⦃ r x' => Did E (E.onProve p (vals o.val) (w.val.map toWindow)) r x' ⦄ := by
  have stop (c : (vals o.val).length ≠ 5635 ∨ ¬ Cover (w.val.map toWindow)) :
      Did E (E.onProve p (vals o.val) (w.val.map toWindow)) (.Err .Order) x := by
    unfold Setting.onProve
    rcases run_cases law h with ⟨r, v, -, -, -, -, on, -⟩ | ⟨-, on, -⟩
    · rw [on, if_pos (by tauto)]; exact Did.refuse h _
    · rw [on]; exact Did.refuse h _
  unfold keygen.Party.prove
  by_cases c1 : o.val.length = 5635
  swap
  · rw [if_pos (show (o.len != keygen.key.VALUES) = true by simpa [values_num, UScalar.eq_equiv] using c1)]
    exact (spec_ok _).2 (stop (.inl (by simpa using c1)))
  rw [if_neg (show ¬ (o.len != keygen.key.VALUES) = true by simpa [values_num, UScalar.eq_equiv] using c1)]
  step as ⟨s, es⟩
  refine spec_bind (covers_spec w.deref s (by rw [es, values_num]; rfl)) fun b eb => ?_
  rw [vec_deref] at eb
  by_cases c2 : b = true
  swap
  · rw [if_neg c2]; exact (spec_ok _).2 (stop (.inr (mt eb.2 c2)))
  have cover := eb.1 c2
  rw [if_pos c2]
  unfold Setting.onProve
  rcases run_cases law h with ⟨r, v, back, er, ev, hv, on, -, e, eb⟩ | ⟨back, on, -, e, eb⟩
  swap
  · simp only [e, on, bind_tc_ok, Std.uncurry_apply_pair, eb]; exact (spec_ok _).2 (Did.refuse h _)
  simp only [e, on, bind_tc_ok, Std.uncurry_apply_pair, eb]
  have ln := hv.length
  by_cases c3 : v.o₁ = none
  · rw [if_pos (show r.products.len < 2#usize by simp [c3] at ln; scalar_tac), if_pos (.inr (.inr c3)), ← er]
    exact (spec_ok _).2 (Did.refuse h _)
  rw [if_neg (show ¬ r.products.len < 2#usize by simp [c3] at ln; scalar_tac),
    if_neg (show ¬ ((vals o.val).length ≠ 5635 ∨ ¬ Cover (w.val.map toWindow) ∨ v.o₁ = none) by simp [c1, cover, c3]),
    words_ne _ _ hv.good.1.1 go.1, bind_tc_ok, hv.vals.1]
  refine spec_bind (Pₘ := fun r' => IsView E p r' (if v.o₂ = vals o.val then v else v.forget)) ?_ fun r1 h1 => ?_
  · by_cases c4 : v.o₂ = vals o.val
    · rw [if_neg (by simp [c4]), if_pos c4]; exact (spec_ok _).2 hv
    · rw [if_pos (by simp [c4]), if_neg c4]; exact (spec_ok _).2 hv.forget
  have same : ∀ u, u = (if v.o₂ = vals o.val then v else v.forget) → u.list = v.list ∧ u.bytes = v.bytes ∧ u.o₁ = v.o₁ ∧
      (u.cubes ≠ [] ∨ u.t ≠ [] → u = v) := by
    rintro _ rfl; split <;> simp [View.forget]
  generalize (if v.o₂ = vals o.val then v else v.forget) = u at h1 same ⊢
  obtain ⟨s1, s2, s3, s4⟩ := same u rfl
  have k1 : E.seeds u = E.seeds v := by rw [Setting.seeds, s1, s2]; rfl
  have k2 : E.U₀ u = E.U₀ v := by rw [Setting.U₀, s1]; rfl
  have k3 : E.U₁ u = E.U₁ v := by rw [Setting.U₁, s3, k2]; rfl
  have k4 : E.rounds p.disk.me u = E.rounds p.disk.me v := by funext i; rw [Setting.rounds, k1, k2, s3]; rfl
  have k5 : E.pair p u = E.pair p v := by rw [Setting.pair, s1]; rfl
  refine spec_bind (next_view_spec law r1.v1 o.deref (by simpa using go.1) (by simpa using go.2)) fun a ea => ?_
  rw [vec_deref, h1.views.2.1, k3] at ea
  refine spec_bind (gamma_spec law a w.deref (by have := gw.1; simp; omega)) ?_
  rintro ⟨ctx, γ⟩ ⟨ec, lg, eg⟩
  simp only [Std.uncurry_apply_pair, vec_deref, ea] at ec lg eg ⊢
  refine spec_bind (prove_spec law r1.seeds x.me ctx γ w.deref r1.products.deref (k := E.seeds v) (R := E.rounds p.disk.me v)
    h.me_lt (by rw [h.me, ← k1]; exact h1.keys.1) eg lg (by simpa using gw) (by simpa using cover)
    (by rw [vec_deref, ← k4]; exact h1.two (s3 ▸ c3))) fun π ⟨eπ, gπ⟩ => ?_
  rw [vec_deref, h.me, ec] at eπ
  refine spec_bind (proof_bytes_spec π gπ) fun y ⟨ey, ly⟩ => ?_
  refine spec_bind (tags_loop x.me r1.pair (fun k j => keygen.proof_tag k ctx x.me j y.deref)
    (fun key i => E.proofMac key (bytes ctx.val) x.me.val i (toProof π)) fun k j hj =>
      spec_mono (proof_tag_spec law k ctx x.me j y.deref h.me_lt hj (by simp; omega)) fun _ z => z _ (by simpa using ey)) fun t et => ?_
  rw [proof_copy, bind_tc_ok]
  refine spec_bind (provers_of_spec w.deref fun z hz i hi => (gw.2 z (by simpa using hz)).1.2.2 i.val
    (List.mem_map_of_mem hi)) fun pv epv => (spec_ok _).2 ⟨⟨?_, gπ⟩, h.setView ?_⟩
  · rw [toReply, et, h1.keys.2, k5, h.me, ec, eπ]
  · have g1 := h1.good; have e1 := h1.vals
    have empty : GoodVector (alloc.vec.Vec.new U32) := by simp [GoodVector, Low]
    exact { h1 with
      views := ⟨h1.views.1, h1.views.2.1, ea, ec, h1.views.2.2.2.2⟩
      values := values_of ⟨rfl, rfl, e1.2.2⟩ ⟨go, empty, g1.2.2⟩
      windows := ⟨rfl, gw⟩
      proofs := ⟨congrArg some eπ, rfl, by simpa using gπ⟩
      proved := fun _ => ⟨by simpa using epv, by rw [eg, ec], lg, cover, s3 ▸ c3, by simpa using c1⟩
      ended := fun z => absurd rfl z
      cubed := fun z => ⟨(h1.cubed z).1, s3 ▸ c3, by simpa using c1⟩
      keyed := fun z => ⟨(h1.keyed z).1, (h1.keyed z).2.1, (h1.keyed z).2.2.1, s3 ▸ c3, by simpa using c1⟩ }

end Refine.StatelessKeygen
