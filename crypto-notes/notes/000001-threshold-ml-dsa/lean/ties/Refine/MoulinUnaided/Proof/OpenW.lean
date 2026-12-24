import Refine.MoulinUnaided.Proof.Extension
import Refine.MoulinUnaided.Proof.CoreFips
/-! # src/online.rs: rounds 1 and 3 -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

theorem digit_rows : placement.DIGIT_ROWS.val = 256 := by unfold placement.DIGIT_ROWS; rfl
theorem cells_val : moulin_core.dist.CELLS.val = 120 := by unfold moulin_core.dist.CELLS; rfl
/-- A check reads the shares of the key and of the products alone. -/
theorem held_check {n w} (S : RowsOf n w) (first : Bool) (r : Fin n) (c : Claim (Fin w)) :
    (S.held first r).check c = c.check (S.share r) := rfl
theorem check_inst {κ : Type} (i j : Fintype κ) (c : Claim κ) (S : RowShare κ) :
    @Claim.check κ i c S = @Claim.check κ j c S := by rw [Subsingleton.elim i j]
/-- The sum over the rows of an attempt. -/
theorem sum_rows (f : AttemptRow → F) : ∑ ρ, f ρ = ∑ g, f (.digit g) + f .test + f .cell := by
  let e : Fin 256 ⊕ Unit ⊕ Unit ≃ AttemptRow :=
    ⟨Sum.elim .digit fun x => x.elim (fun _ => .test) fun _ => .cell,
      fun | .digit g => .inl g | .test => .inr (.inl ()) | .cell => .inr (.inr ()),
      fun x => by rcases x with _ | _ | _ <;> rfl, fun x => by cases x <;> rfl⟩
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  simp [e]
theorem sum_basis {m} (x : Fin m → Fp) (g : ℕ) (h : ∀ k : Fin 3, 3 * g + k.val < m) :
    ∑ k, basis k * el (x ⟨3 * g + k.val, h k⟩) = group x g := by
  refine coords.injective (funext fun a => ?_)
  simp only [map_sum, Finset.sum_apply, el, coords_mul_algebraMap, coords_basis, coords_group x a (h a), ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, if_true]

variable [X : Ext]
theorem openW : OpenW := by
  intro c t ht
  obtain ⟨S, hS, hD⟩ := ht.digits
  unfold online.open_w online.open_w_loop
  refine spec_bind (push_loop_with Elt (fun p : alloc.vec.Vec _ => p.val) (fun g : Fin 256 => group c.dw g) t _
    digit_rows rfl (fun i it it' p lt e hp => ?_) fun it it' s e => ?_) ?_
  · simp only [online.open_w_loop.body, e, bind_tc_ok]
    refine spec_bind (element_spec (x := c.dw) (by rw [deref_val]; exact ht.dw) (by omega)) fun f hf => ?_
    exact spec_bind (alloc.vec.Vec.push_spec p f (by scalar_tac)) fun p' hp' => (spec_ok _).2 ⟨p', f, rfl, hp', hf⟩
  · simp only [online.open_w_loop.body, e, bind_tc_ok]; rfl
  · rintro ⟨_, k⟩ ⟨rfl, hk⟩
    refine spec_bind (elements_spec hS (c := alloc.vec.Vec.deref k) (by rw [deref_val]; exact hk.elts) le_rfl) fun o ho => ?_
    refine spec_bind (shares_spec ho (by scalar_tac)) fun s hs => (spec_ok _).2 ⟨⟨⟨S, ho, hD⟩, ht.test, ht.cells, ht.last⟩, ?_⟩
    refine Below.congr hs (funext fun i => ?_)
    obtain ⟨g, a, rfl⟩ : ∃ (g : Fin 256) (a : Fin 3), i = ⟨3 * g.val + a.val, by omega⟩ :=
      ⟨⟨i / 3, by omega⟩, ⟨i % 3, by omega⟩, Fin.ext (by simp only; omega)⟩
    rw [ungroup_at _ g.isLt a]
    have mw : (S.held c.first g).opening ⟨fun k => basis (k.castLE le_rfl), 0⟩ = group c.a.mw g := by
      simp only [Held.opening, (hD g).2]
      exact sum_basis c.a.mw g fun k => by omega
    have cg (x : Fin 768 → Fp) := coords_group x a (show 3 * g.val + a.val < 768 by omega)
    simp only [Fin.eta, mw, map_add, Pi.add_apply, Attempt.openW, cg]
    cases c.first <;> simp [cg]

omit X in
theorem admitted_factors {k : Size} {a : Array Bool 120#usize} {x : Fp}
    (ha : ∀ j < 120, (a.val[j]! = true ↔ Admitted k.row x j)) (s : alloc.vec.Vec moulin_core.field.F3) (hs : s.val = []) :
    online.open_check_loop ⟨0#usize, moulin_core.dist.CELLS⟩ a s ⦃ f =>
      Elts f.val fun j : Fin 120 => open Classical in if Admitted k.row x j.val then 1 else 0 ⦄ := by
  unfold online.open_check_loop
  refine spec_mono (push_loop Elt (fun p : alloc.vec.Vec _ => p.val) _ _ cells_val hs
    (fun i it it' p lt e hp => ?_) fun it it' s e => ?_) fun _ h => h.elts
  · simp only [online.open_check_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    have iff := ha i lt
    rw [getElem!_pos a.val i.val (by simpa using lt), ← hb] at iff
    split
    · refine spec_bind f3_one fun f hf => ?_
      exact spec_bind (alloc.vec.Vec.push_spec p f (by scalar_tac)) fun p' hp' =>
        (spec_ok _).2 ⟨p', f, rfl, hp', hf.congr (if_pos (iff.1 ‹_›)).symm⟩
    · exact spec_bind (alloc.vec.Vec.push_spec p _ (by scalar_tac)) fun p' hp' =>
        (spec_ok _).2 ⟨p', _, rfl, hp', f3_zero.congr (if_neg fun c => ‹¬ _› (iff.2 c)).symm⟩
  · simp only [online.open_check_loop.body, e, bind_tc_ok]; rfl

set_option maxRecDepth 8000 in
theorem group_coords (y : F) : group (coords y) 0 = y :=
  coords.injective (funext fun a => (coords_group _ a (by omega)).trans (congrArg _ (Fin.ext (Nat.zero_add _))))
theorem openCheck : OpenCheck := by
  intro c H mu W' p s params v v' hs hp hv
  obtain ⟨C, hC, cell⟩ := hs.cells
  obtain ⟨T, f, hT, key, dual⟩ := hs.v
  obtain ⟨S, hS, -, phi⟩ := hs.last.cover
  unfold online.open_check
  refine spec_bind (admitted_spec hp hv) fun a ha => ?_
  refine spec_bind (admitted_factors ha _ rfl) fun fs hfs => ?_
  refine spec_bind f3_one fun one h1 => ?_
  refine spec_bind (f3_neg h1) fun neg hn => ?_
  simp only [Std.lift, bind_tc_ok, secret_deref, secret_new]
  refine spec_bind (combine_spec hC (y₀ := fun _ => -1)
    (a := fun _ j => open Classical in if Admitted c.k.row v' j.val then 1 else 0) (c := (Array.make 1#usize [neg]).to_slice)
    (by rw [Array.val_to_slice]; exact List.Forall₂.cons hn .nil) (hfs.congr (funext fun j =>
      congrArg (fun k : Fin 120 => open Classical in if Admitted c.k.row v' k.val then (1 : F) else 0)
        (Fin.ext (Nat.mod_eq_of_lt j.isLt).symm : j = Fin.modNat (m := 1) j)))) fun acc hacc => ?_
  refine spec_bind (element_spec (l := s.w_check.deref) (i := 0#usize) (by rw [deref_val]; exact hs.w) (by decide)) fun d1 h1 => ?_
  replace h1 := h1.congr (group_coords _)
  refine spec_bind (check_spec hT (x := ![v', 0, 0]) (by
    have := Elt.of_words hv fp_zero fp_zero
    rwa [Elt, LinearEquiv.apply_symm_apply, ← Array.val_to_slice] at this)) fun d2 h2 => ?_
  refine spec_bind (f3_add h1 h2) fun d3 h3 => ?_
  refine spec_bind (check_zero_spec hacc) fun d4 h4 => ?_
  refine spec_bind (f3_add h3 h4) fun δ hδ => ?_
  refine spec_bind (rows_mask hS (r := 0#usize) (k := 0#usize) (by simp) (by simp)) fun m0 g0 => ?_
  refine spec_bind (rows_mask hS (r := 1#usize) (k := 0#usize) (by simp) (by simp)) fun m1 g1 => ?_
  refine spec_bind (rows_mask hS (r := 2#usize) (k := 0#usize) (by simp) (by simp)) fun m2 g2 => ?_
  have hφ : Elt (Array.make 3#usize [m0, m1, m2]) c.a.rows.2.1 :=
    Elt.make (g0.congr (phi 0).symm) (g1.congr (phi 1).symm) (g2.congr (phi 2).symm)
  refine spec_bind (f3_sub hδ hφ) fun r hr => (spec_ok _).2 ⟨⟨hs.pick, hs.last⟩, hr.congr ?_⟩
  unfold Attempt.openCheck Shares.masked
  rw [sum_rows]
  refine congrArg (· - c.a.rows.2.1) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_)
  · have g : group (m := 3 * 1) ![v', 0, 0] (0 : Fin 1) = el v' := by
      refine coords.injective (funext fun a => ?_)
      rw [coords_group _ a (by omega), el, coords_algebraMap]; exact congrArg _ (Fin.ext (by simp))
    rw [Fin.sum_univ_one, held_check, g]
    simp only [Claim.check, attemptClaims, dual, ← key, el, map_sub]
    rfl
  · rw [Fin.sum_univ_one, held_check, cell, neg_neg]; exact check_inst _ _ _ _
end Refine.MoulinUnaided
