import Refine.RimeSeeded.Proof.SessionBase
/-! # session.rs: cells, pads and opened sums -/
noncomputable section
namespace Rime.Tie.Seeded.Signing
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps Req Session Flagged Link Values)
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ}

/-! ## Loops that replace each entry by a function of it -/
def polyTurn (F : I32 → Result I32) (it : Span) (p : Poly) : Result (ControlFlow (Span × Poly) Poly) := do
  let (o, it1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
  match o with
  | none => ok (done p)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← F i1
    let a ← Array.update p i i2
    ok (cont (it1, a))
theorem map_poly (F : I32 → Result I32) (f : ℤ → ℤ) (p : Poly) (h : ∀ k < 256, F p.val[k]! ⦃ y => y.val = f (co1 p k) ⦄) :
    loop (fun (it, x) => polyTurn F it x) (⟨0#usize, 256#usize⟩, p) ⦃ r => ∀ k < 256, co1 r k = f (co1 p k) ⦄ := by
  refine spec_mono (fill_loop _ (fun j (u : I32) => u.val = f (co1 p j)) _ _ p (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ h2
    have hi' : i.val < 256 := by simpa using hi
    simp only [polyTurn, e, bind_tc_ok]
    refine spec_bind (array_index x i (by simpa using hi')) fun a ha => ?_
    rw [ha, h2 _ (.inr le_rfl)]
    refine spec_bind (h _ hi') fun y hy => ?_
    step as ⟨z, hz⟩
    exact ⟨y, hy, by rw [hz]⟩
  · intro it it' x e
    simp [polyTurn, e]
  · exact fun r h k hk => h.1 k (by simp) (by simpa using hk)
def polysTurn (F : Poly → Result Poly) (it : Span) (x : Slice Poly) : Result (ControlFlow (Span × Slice Poly) (Slice Poly)) := do
  let (o, it1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
  match o with
  | none => ok (done x)
  | some l =>
    let (a, back) ← Slice.index_mut_usize x l
    let a1 ← F a
    let s := back a1
    ok (cont (it1, s))
theorem map_polys (F : Poly → Result Poly) (f : ℤ → ℤ) (v : Slice Poly)
    (h : ∀ p ∈ v.val, F p ⦃ r => ∀ k < 256, co1 r k = f (co1 p k) ⦄) :
    loop (fun (it, x) => polysTurn F it x) (⟨0#usize, v.len⟩, v) ⦃ r => r.val.length = v.val.length ∧
      ∀ i < 256 * v.val.length, coef r.val i = f (coef v.val i) ⦄ := by
  refine spec_mono (fill_list (·.val) _ (fun l (u : Poly) => ∀ k < 256, co1 u k = f (co1 v.val[l]! k)) _ _ v (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e hl _ h2
    have hi' : i.val < v.val.length := by simpa using hi
    simp only [polysTurn, e, bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    have ea : a = v.val[i.val]! := by rw [← h2 _ (.inr le_rfl), ha, getElem!_pos]
    refine spec_bind (h a (ea ▸ get_mem hi')) fun y hy => (spec_ok _).2 ⟨_, y, ea ▸ hy, by rw [hb]; simp, rfl⟩
  · intro it it' x e
    simp [polysTurn, e]
  · exact fun r ⟨hl, h1, _⟩ => ⟨hl, fun i hi => h1 (i / 256) (by simp) (by simp; omega) _ (Nat.mod_lt _ (by norm_num))⟩
theorem In.coef {lo hi : ℤ} {v : List Poly} (h : In lo hi v) {i : ℕ} (hi' : i < 256 * v.length) : lo ≤ coef v i ∧ coef v i < hi :=
  h _ (get_mem (by omega)) _ (Nat.mod_lt _ (by norm_num))
theorem in_of {lo hi : ℤ} {v : List Poly} (h : ∀ i < 256 * v.length, lo ≤ coef v i ∧ coef v i < hi) : In lo hi v := fun a ha k hk => by
  obtain ⟨l, hl, rfl⟩ := mem_get ha
  have := h (256 * l + k) (by omega)
  rwa [coef, show (256 * l + k) / 256 = l by omega, show (256 * l + k) % 256 = k by omega] at this
theorem vq_val {n : ℕ} {v : List Poly} {x : Vec n Fq} (h : IsVq n v x) (i : Fin (n * 256)) : coef v i = (x i).val := by
  have b := In.coef h.2.1 (i := i) (by have := i.isLt; rw [h.1]; omega)
  rw [← h.2.2, vq, ZMod.val_intCast]
  exact (Int.emod_eq_of_lt b.1 b.2).symm
theorem coef_append (u v : List Poly) (i : ℕ) : coef (u ++ v) i = if i < 256 * u.length then coef u i else coef v (i - 256 * u.length) := by
  unfold coef
  split_ifs with h
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD]
    rw [show (i - 256 * u.length) / 256 = i / 256 - u.length by omega, show (i - 256 * u.length) % 256 = i % 256 by omega]

/-! ## Cells -/
variable {row : params.Row} (hr : IsRow row ρ)
include hr
theorem high_spec (w : I32) (h : 0 ≤ w.val ∧ w.val < q) : session.high row w ⦃ r => r.val = (w.val + w.val / 2 ^ 10) / 2 ^ 13 ⦄ := by
  have : (q : ℤ) = 8380417 := rfl
  unfold session.high
  simp only [form_at hr, masked_open, bind_tc_ok, Bool.false_eq_true, if_false]
  step as ⟨a, ha⟩
  rw [Int.shiftRight_eq_div_pow] at ha
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  rw [hc, hb, ha, Int.shiftRight_eq_div_pow]; rfl
theorem high_all_spec (w : Slice Poly) (h : Red w.val) : session.high_all row w ⦃ r => r.val.length = w.val.length ∧
    ∀ i < 256 * w.val.length, coef r.val i = (coef w.val i + coef w.val i / 2 ^ 10) / 2 ^ 13 ⦄ :=
  map_polys (session.high_poly row) (fun x => (x + x / 2 ^ 10) / 2 ^ 13) w fun p hp =>
    map_poly (session.high row) (fun x => (x + x / 2 ^ 10) / 2 ^ 13) p fun k hk => high_spec hr _ (h p hp k hk)
theorem open_value_spec (x : I32) (h : 0 ≤ x.val ∧ x.val < 2 ^ 10) :
    session.open_value row x ⦃ r => r.val = ((2 * x.val + ρ.t) * q / 2 ^ 11) % q ⦄ := by
  have hq : (q : ℤ) = 8380417 := rfl
  have ht := hr.t; have := sizes ρ hr.mem
  have e1 : (IScalar.hcast .U32 x).val = x.val := by scalar_tac
  have e2 : (IScalar.hcast .U64 fips.Q).val = 8380417 := by unfold fips.Q; rfl
  unfold session.open_value
  simp only [form_at hr, masked_open, bind_tc_ok, Bool.false_eq_true, if_false, lift]
  have f1 : (core.convert.num.FromU64U32.from (IScalar.hcast .U32 x)).val = (IScalar.hcast .U32 x).val := by scalar_tac
  have f2 : (core.convert.num.FromU64U16.from row.t).val = ρ.t := by scalar_tac
  generalize core.convert.num.FromU64U32.from (IScalar.hcast .U32 x) = u at f1 ⊢
  generalize core.convert.num.FromU64U16.from row.t = t at f2 ⊢
  generalize IScalar.hcast .U64 fips.Q = Q at e2 ⊢
  have hu : u.val < 1024 := by omega
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  have : e.val < 8380417 := by rw [he, e2]; exact Nat.mod_lt _ (by norm_num)
  have e3 : (UScalar.hcast .I32 e).val = e.val := by
    rw [UScalar.hcast_val_eq]; show Int.bmod _ (2 ^ 32) = _; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [e3, he, hd, hc, hb, ha, e2, Nat.shiftRight_eq_div_pow, hq, f1, f2]
  push_cast; rw [e1]
theorem open_all_spec (x : Slice Poly) (h : In 0 (2 ^ 10) x.val) : session.open_all row x ⦃ r => r.val.length = x.val.length ∧
    ∀ i < 256 * x.val.length, coef r.val i = ((2 * coef x.val i + ρ.t) * q / 2 ^ 11) % q ⦄ :=
  map_polys (session.open_poly row) (fun x => ((2 * x + ρ.t) * q / 2 ^ 11) % q) x fun p hp =>
    map_poly (session.open_value row) (fun x => ((2 * x + ρ.t) * q / 2 ^ 11) % q) p fun k hk => open_value_spec hr _ (h p hp k hk)
end Rime.Tie.Seeded.Signing
