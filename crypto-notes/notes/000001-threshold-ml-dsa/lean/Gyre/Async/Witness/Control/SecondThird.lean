import Gyre.Async.Witness.Control.SecondBase

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def ctx3 : Ctx Z Z ℕ :=
  { ctx with
    mulForms := fun _ _ _ _ j pf => prodForms
      ⟨(LinearMap.proj (Wire.a 1 1 1) : (Wire → Z) →ₗ[Z] Z) - LinearMap.proj (Wire.a 2 j 0) -
        LinearMap.proj (Wire.a 2 j 1) - (j : Z) • LinearMap.proj (Wire.a 3 0 0), pf.ts.getD 0 0 + pf.ts.getD 1 0⟩
    circ := { circ with
      rows := fun s prev => match prev with
        | [_, _] => 1
        | prev => circ.rows s prev
      zero := fun _ _ _ _ _ _ => .a 3 0 0 } }

theorem readsM_three {s : Sd} {ys : List Shape} (h : ctx3.readsM s ys = true) : ∃ y0 y1 y2, ys = [y0, y1, y2] := by
  have h := of_decide_eq_true h
  match ys, h with
  | [], h => rcases hk : s.hd.kind <;> simp [ctx3, circ, hk] at h
  | [_], h => simp [ctx3, circ] at h
  | [_, _], h => simp [ctx3] at h
  | [y0, y1, y2], _ => exact ⟨y0, y1, y2, rfl⟩
  | _ :: _ :: _ :: _ :: _, h => simp [ctx3] at h

theorem useIn_three {s : Sd} {ys : List Shape} {vals : List (Step × List Z)} {u : MulUse} (h : ctx3.UseIn s ys vals u) :
    (∃ b, Ctx.UseFrom u b ∧ ctx3.InRows s ys b (ctx3.useWire s ys u)) ∧
      (u = .zero 0 0 1 1 ∨ (∃ j g, u = .mu 0 j g) ∨ u = .nu 0 1) := by
  cases u with
  | zero k col g i =>
    obtain ⟨h0, hm, hc, hg1, hg2, hi1, hi2⟩ := h
    obtain ⟨rfl, -, -, hf, -, -, hy⟩ := mulOn_ctx (vals := vals) h0
    obtain ⟨y0, y1, y2, rfl⟩ := readsM_three hm
    have := hy y2 (by simp)
    obtain rfl : col = 0 := by simp only [ctx3, circ, List.length_singleton, hf] at hc; omega
    obtain rfl : g = 1 := by omega
    obtain rfl : i = 1 := by omega
    exact ⟨⟨3, by simp [Ctx.UseFrom], 0, 0, y2, rfl, by omega, rfl, by simp [ctx3], by omega⟩, .inl rfl⟩
  | mu k j g =>
    obtain ⟨h0, hm, hj, hg⟩ := h
    obtain ⟨rfl, -, hn, hf, -, -, hy⟩ := mulOn_ctx (vals := vals) h0
    obtain ⟨y0, y1, y2, rfl⟩ := readsM_three hm
    have := hy y1 (by simp)
    have := mem_members hn hj
    refine ⟨⟨2, by simp [Ctx.UseFrom], j, g, y1, rfl, by omega, rfl, ?_, by omega⟩, .inr (.inl ⟨j, g, rfl⟩)⟩
    show j < 5
    omega
  | nu k i =>
    obtain ⟨h0, hi1, hi2⟩ := h
    obtain ⟨rfl, hg, -, hf, -, hne, hy⟩ := mulOn_ctx (vals := vals) h0
    obtain ⟨y0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have := hy y0 (by simp)
    obtain rfl : i = 1 := by omega
    exact ⟨⟨1, rfl, 3, 0, y0, rfl, le_rfl, rfl, by simp [ctx3, circ, hg], by omega⟩, .inr (.inr rfl)⟩

theorem good3 : ctx3.Good :=
  { good with
    forms_dealt := fun s i prev N roots ms k x y h => good.forms_dealt s i prev N roots ms k x y fun v hv => h v (by
      match prev, hv with
      | [], hv | [_], hv | _ :: _ :: _ :: _, hv => exact hv
      | [_, _], hv =>
        simp [Ctx.layout, ctx, circ] at hv
        simp [Ctx.layout, ctx3, ctx, hv])
    mulComplete := by
      intro s ys pub k j x salts h
      have hf := f_of_mul (η := .first ys) (k := k) h
      simp [Ctx.endsMeet, Ctx.endVals, Ctx.mkProof, Ctx.mulCols, Ctx.mulMasks, Ctx.preVals, colsOf, weighted, onFirst,
        ctx3, ctx, circ, hf, prodForms, one, Form.ev, List.range_succ]
      ring
    coefFresh := Ctx.coefFresh_of_wires good_coefFresh
    mulFresh := Ctx.mulFresh_of_wires fun s ys _ _ u u' hu hu' => ⟨(useIn_three hu).1, fun he => by
      rcases (useIn_three hu).2 with rfl | ⟨j, g, rfl⟩ | rfl <;>
        rcases (useIn_three hu').2 with rfl | ⟨j', g', rfl⟩ | rfl <;>
        simp_all [Ctx.useWire, ctx3, circ]⟩ }

theorem noThird_run : playK ctx3 (Faults.only .mulDealsShort) (upToTwo ++ sendAll) State.init (fun σ =>
    noLuckIn ctx3 σ && (offTest ctx3 (isFrame 12 1 4) σ && readsTop ctx3 σ (seenHead σ 12))) = true := by
  decide +kernel

theorem pointsTrue_needs_dealThree : ctx3.Fails (Faults.only .mulDealsShort) (ctx3.PointsTrue Faults.none) :=
  fails_of_run good3 preFree noThird_run fun _ h => (off_fails (c := ctx3) preFree (Bool.and_eq_true_iff.1 h).1).1

theorem keyHidden_needs_dealThree : ctx3.Fails (Faults.only .mulDealsShort) (ctx3.KeyHidden Faults.none) :=
  fails_of_run good3 preFree noThird_run fun _ h => (off_fails (c := ctx3) preFree (Bool.and_eq_true_iff.1 h).1).2

end Fallback

end Gyre.Async
