import Gyre.Async.Witness.Model.Test

namespace Gyre.Async

namespace Control

namespace Kings

open Gyre.Async.Wit

def circL : Circ Z Z ℕ :=
  { circ with
    prods := fun _ _ _ _ => [(one (.a 1 0 1), one (.a 1 0 0), one (.a 1 1 1)), (one (.a 1 0 1), one (.a 1 1 1), ⟨0, 0⟩),
      (one (.a 1 0 1), one (.a 1 0 1), ⟨0, 0⟩), (one (.a 1 0 1), one (.a 1 0 0), ⟨0, 0⟩)]
    zero := fun _ _ _ col _ _ => .a 2 0 col }

def weights (xs : List Z) (v : ℕ) : Z :=
  let h := weighted (fun k => ((k + 1 : ℕ) : Z)) xs
  (if v % 2 = 1 then h + 2 else 1) * if 2 ≤ v then h * h + 3 else 1

def endsL (j : ℕ) (pf : Proof ℕ Z) : ℕ → Form Z Z Wire
  | 0 => one (.a 1 0 1)
  | 1 =>
    let w := weights ((pf.dg.map (·.sums)).getD [])
    ⟨(w 0 + w 3) • LinearMap.proj (Wire.a 1 0 0) + w 1 • LinearMap.proj (Wire.a 1 1 1) +
      w 2 • LinearMap.proj (Wire.a 1 0 1), 0⟩
  | _ => ⟨(LinearMap.proj (Wire.a 1 1 1) : (Wire → Z) →ₗ[Z] Z) - (j : Z) • LinearMap.proj (Wire.a 1 3 0), pf.ts.headD 0⟩

def ctxL : Ctx Z Z ℕ :=
  { ctx with
    digestW := fun dg => weights dg.sums
    chkForms := fun _ _ _ _ j pf => endsL j pf
    mulForms := fun _ _ _ _ _ _ _ => ⟨0, 0⟩
    circ := circL }

theorem zero_use {s : Sd} {ys : List Shape} {v : List (Step × List Z)} {k col g i : ℕ}
    (h : ctxL.UseIn s ys v (.zero k col g i)) :
    k = 0 ∧ col < 2 ∧ g = 1 ∧ i = 1 ∧ ctx.UseIn s ys v (.zero k 0 g i) := by
  obtain ⟨h0, hm, hc, h1, h2, h3, h4⟩ := h
  obtain ⟨hk, -, -, hf, -⟩ := mulOn_ctx (s := s) (vals := v) h0
  have hc' : col < (4 + s.f) / (s.f + 1) := hc
  rw [hf] at hc' h2 h4
  refine ⟨hk, hc', by omega, by omega, h0, hm, ?_, h1, hf ▸ h2, h3, hf ▸ h4⟩
  show 0 < (1 + s.f) / (s.f + 1)
  rw [hf]
  decide

theorem goodL_mulFresh : ∀ s ys vals vals' u u', ctxL.UseIn s ys vals u → ctxL.UseIn s ys vals' u' →
    (∃ b, Ctx.UseFrom u b ∧ ctxL.InRows s ys b (ctxL.useWire s ys u)) ∧
      (ctxL.useWire s ys u = ctxL.useWire s ys u' → u = u') := by
  intro s ys vals vals' u u' hu hu'
  have row : ∀ {v k j g}, ctxL.UseIn s ys v (.mu k j g) → j ≠ 0 := fun {v _ _ _} h => by
    have := mem_members (mulOn_ctx (s := s) (vals := v) h.1).2.2.1 h.2.2.1
    omega
  cases u with
  | zero k col g i =>
    obtain ⟨rfl, hc, rfl, rfl, h0⟩ := zero_use hu
    refine ⟨?_, fun he => ?_⟩
    · obtain ⟨b, hb, r, g', y, e, h1, h2, h3, -⟩ := (good_mulFresh s ys vals vals _ _ h0 h0).1
      cases e
      have := (mulOn_ctx h0.1).2.2.2.2.2.2 y (List.mem_of_getElem? h2)
      exact ⟨2, hb, 0, col, y, rfl, h1, h2, h3, by omega⟩
    · cases u' with
      | zero k' col' g' i' =>
        obtain ⟨rfl, -, rfl, rfl, -⟩ := zero_use hu'
        cases he
        rfl
      | mu k' j' g' => exact absurd (Wire.a.inj he).2.1.symm (row hu')
      | nu k' i' => cases he
  | mu k j g =>
    refine ⟨(good_mulFresh s ys vals vals (.mu k j g) (.mu k j g) hu hu).1, fun he => ?_⟩
    cases u' with
    | zero k' col' g' i' => exact absurd (Wire.a.inj he).2.1 (row hu)
    | mu k' j' g' => exact (good_mulFresh s ys vals vals' (.mu k j g) (.mu k' j' g') hu hu').2 he
    | nu k' i' => cases he
  | nu k i =>
    refine ⟨(good_mulFresh s ys vals vals (.nu k i) (.nu k i) hu hu).1, fun he => ?_⟩
    cases u' with
    | zero k' col' g' i' => cases he
    | mu k' j' g' => cases he
    | nu k' i' => exact (good_mulFresh s ys vals vals' (.nu k i) (.nu k' i') hu hu').2 he

theorem goodL_oneUse : ∀ s η V, ∃ role, ctxL.OneUse s η V role := by
  intro s η V
  obtain ⟨role, h1, h2, h3⟩ := good_oneUse s η V
  refine ⟨role, h1, fun k hk hr => ?_, h3⟩
  have h := h2 k hk hr
  by_cases hm : ctx.circ.mode s η k = .mul
  · rw [if_pos hm] at h
    rw [if_pos (show ctxL.circ.mode s η k = .mul from hm)]
    obtain ⟨ρ, hρ, hx, hy, hl⟩ := h.2 _ (List.mem_singleton_self _)
    have h0 : (⟨0, 0⟩ : Form Z Z Wire).Serves role ρ := fun _ _ _ _ => rfl
    exact ⟨h.1, List.forall_mem_cons.2 ⟨⟨ρ, hρ, hy, hx, hl⟩, List.forall_mem_cons.2 ⟨⟨ρ, hρ, hy, hl, h0⟩,
      List.forall_mem_cons.2 ⟨⟨ρ, hρ, hy, hy, h0⟩, List.forall_mem_singleton.2 ⟨ρ, hρ, hy, hx, h0⟩⟩⟩⟩⟩
  · rw [if_neg hm] at h
    rw [if_neg (show ¬ ctxL.circ.mode s η k = .mul from hm)]
    exact h

theorem goodL : ctxL.Good :=
  { good with
    chkComplete := by
      intro s η pub k j dg x h _
      have hf : s.f = 1 := f_of_mul (η := η) (k := k) h
      simp [Ctx.endsMeet, Ctx.chkEnds, Ctx.mkCheck, Ctx.chkPoint, Ctx.preVals, weighted, onFirst, ctxL, circL, ctx, circ,
        hf, endsL, one, Form.ev, List.range_succ, weights]
      ring
    mulComplete := by
      intro s ys pub k j x salts _
      simp [Ctx.endsMeet, Ctx.endVals, ctxL, Form.ev]
    mulFresh := Ctx.mulFresh_of_wires goodL_mulFresh
    oneUse := goodL_oneUse }

theorem preFreeL : PreFree ctxL := preFree

end Kings

end Control

end Gyre.Async
