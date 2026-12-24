-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.OpeningBind
import Refine.FlatRegistered.Proof.Same.OpeningSums
/-! # The steps on a group of claims -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result ControlFlow Finset Rust Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_registered
open Aggregate.Flat (cat)
variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop} {y : Flat203.Layout} {ly : pins.Layout}

omit X in
theorem LayoutIs.sizes (h : LayoutIs ly y) : y.rows ≤ 33 ∧ y.columns ≤ 12 := by
  have := h.fits
  unfold Flat203.Layout.rows
  omega
omit X in
theorem joined_pt {n n' : ℕ} {p q : ℕ → L} (u v : Slice e.E) (hu : Pt IsL u.val n p) (hv : Pt IsL v.val n' q) (h : n + n' ≤ 2 ^ 20) :
    joined e.E.Insts.CoreMarkerCopy u v ⦃ r => Pt IsL r.val (n + n') (cat n p q) ⦄ := by
  have h1 := hu.1
  have h2 := hv.1
  have := usize_big
  refine WP.spec_mono (joined_spec _ (fun _ => rfl) u v (by simp only [Slice.length]; omega)) fun r hr => ?_
  rw [hr]; exact hu.append hv
/-- The point on rows and columns, and the slices. -/
abbrev SlicesIs (y : Flat203.Layout) (v : alloc.vec.Vec e.E × alloc.vec.Vec e.E) (z : (ℕ → L) × (ℕ → L)) : Prop :=
  Pt IsL v.1.val (y.rows + y.columns) z.1 ∧ Pt IsL v.2.val 64 z.2

theorem single_spec (h : Rep c a k tr s m) (hy : LayoutIs ly y) {x : claims.Claim} {cl : Flat203.Claim L}
    (hx : OpenClaimIs y x cl) {sp : alloc.vec.Vec e.E × alloc.vec.Vec e.E} (hs : SplitIs y sp cl) :
    opening.single tr x sp ⦃ o => Agrees (Rep c a cap) m (SlicesIs y) o.1 o.2 (Flat203.single (tape c) y cl s) ⦄ := by
  unfold opening.single Flat203.single
  have := hy.sizes
  refine WP.spec_bind (read_list_spec h 64#usize (by decide) (by decide)) ?_
  rintro ⟨r, tr1⟩ hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.stop hr
  | Ok v =>
    obtain ⟨sl, s1, m1, e1, h1, h2⟩ := Agrees.ok.1 hr
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step with bits_table_spec hx as ⟨t, ht⟩
    step with dot_spec (n := 64) (m := 64) (p := cl.bits) (q := sl) as ⟨d, hd⟩
    · rwa [deref_val]
    · rwa [deref_val]
    step as ⟨b, hb⟩
    rw [hd, hx.2.2.1, min_self] at hb
    rw [need_eq, bind_tc_ok]
    by_cases hc : b = true
    · obtain ⟨u, w⟩ := sp
      simp only [hc, if_true, branch_ok, bind_tc_ok, uncurry_apply_pair]
      step with joined_pt (n := y.rows) (n' := y.columns) (p := y.rowOf cl) (q := y.columnOf cl) as ⟨j, hj⟩
      · rw [deref_val]; exact hs.1
      · rw [deref_val]; exact hs.2
      exact Agrees.after e1 (passed (hb.1 hc) (Agrees.pure ⟨hj, h1⟩ h2))
    · simp only [hc, if_false, branch_err, bind_tc_ok, residual_err, WP.spec_ok, Bool.false_eq_true]
      exact Agrees.after e1 (failed fun e => hc (hb.2 e))

theorem aligned_spec (h : Rep c a k tr s m) (hk : k + wE ≤ cap) (hy : LayoutIs ly y) (cl : Slice claims.Claim)
    {cs : ℕ → Flat203.Claim L} (hc : ∀ t (ht : t < cl.val.length), OpenClaimIs y cl.val[t] (cs t))
    (sp : Slice (alloc.vec.Vec e.E × alloc.vec.Vec e.E))
    (hs : sp.length = cl.length ∧ ∀ t (ht : t < sp.val.length), SplitIs y sp.val[t] (cs t)) (u : e.E) :
    opening.aligned tr ly cl sp u ⦃ o => Agrees (Rep c a cap) m (SlicesIs y) o.1 o.2
      (Flat203.aligned (tape c) y cl.length cs (toL u) s) ⦄ := by
  unfold opening.aligned Flat203.aligned
  have := hy.sizes
  have := usize_big
  step with values_spec cl hc as ⟨v, hv⟩
  step with risen_spec (n := cl.length) (p := fun t => (cs t).value) as ⟨h0, hh⟩
  · rwa [deref_val]
  step with log_columns_spec hy as ⟨i, hi⟩
  step as ⟨top, htop⟩
  step with log_rows_spec hy as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have e2 : i2.val = 6 + y.columns + y.rows := by omega
  refine WP.spec_bind (bind_spec h hk i2 h0 hh) ?_
  rintro ⟨r, tr1, h1⟩ hr
  rw [e2] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.stop hr
  | Ok pt =>
  obtain ⟨o, s1, m1, e1, ⟨hp, hcl⟩, hR⟩ := Agrees.ok.1 hr
  dsimp only at hp hcl hR
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (read_list_spec hR 64#usize (by decide) (by decide)) ?_
  rintro ⟨r, tr2⟩ hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.after e1 (Agrees.stop hr)
  | Ok sl =>
  obtain ⟨z, s2, m2, e3, hz, hR⟩ := Agrees.ok.1 hr
  have hl := hp.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, alloc.vec.Vec.index_slice_index]
  step as ⟨bit, hbit⟩
  step as ⟨column, hcolumn⟩
  step as ⟨row, hrow⟩
  have pb : Pt IsL bit.val 6 o.2 := hbit ▸ (pt_part (i := 0) (j := 6) (n := 6) hp rfl (by omega)).congr fun _ _ => congrArg o.2 (Nat.zero_add _)
  have pc : Pt IsL column.val y.columns (drop 6 o.2) := hcolumn ▸ pt_part hp (by omega) (by omega)
  have pr : Pt IsL row.val y.rows (drop (6 + y.columns) o.2) := by
    have := hp.drop (6 + y.columns)
    rwa [Nat.add_sub_cancel_left, ← hi, ← htop, ← hrow, htop, hi] at this
  step with weights_at_spec cl sp row column bit hc hs pr pc pb as ⟨w, hw⟩
  step with risen_spec (n := cl.length) (p := _) _ _ (by rw [deref_val]; exact hw) as ⟨weight, hweight⟩
  step with mle_spec (m := 64) (q := z) (n := 6) (p := o.2) _ _ (by rw [deref_val]; exact hz) pb (by decide) (by decide) as ⟨e1', he1⟩
  step as ⟨e2', he2⟩
  step as ⟨b, hb⟩
  rw [he2, hweight, he1, hcl] at hb
  rw [need_eq, bind_tc_ok]
  by_cases hc : b = true
  · simp only [hc, if_true, branch_ok, bind_tc_ok]
    step with joined_pt row column pr pc (by omega) as ⟨j, hj⟩
    exact Agrees.after e1 (Agrees.after e3 (passed (hb.1 hc) (Agrees.pure ⟨hj, hz⟩ hR)))
  · simp only [hc, if_false, branch_err, bind_tc_ok, residual_err, WP.spec_ok, Bool.false_eq_true]
    exact Agrees.after e1 (Agrees.after e3 (failed fun e => hc (hb.2 e)))

/-- The first steps of a group. -/
def slicesOf {σ : Type} (T : Tape σ L) (y : Flat203.Layout) (n : ℕ) (cs : ℕ → Flat203.Claim L) : Soft σ ((ℕ → L) × (ℕ → L)) := do
  let u ← T.drawE
  if n = 1 then Flat203.single T y (cs 0) else Flat203.aligned T y n cs u

theorem slices_spec (h : Rep c a wE tr s m) (hy : LayoutIs ly y) (cl : Slice claims.Claim) {cs : ℕ → Flat203.Claim L}
    (hc : ∀ t (ht : t < cl.val.length), OpenClaimIs y cl.val[t] (cs t)) :
    opening.slices tr ly cl ⦃ o => Agrees (Rep c a cap) m (SlicesIs y) o.1 o.2 (slicesOf (tape c) y cl.length cs s) ⦄ := by
  unfold opening.slices slicesOf
  refine WP.spec_bind (splits_spec hy cl hc) ?_
  rintro _ ⟨v, rfl, hl, hv⟩
  simp only [branch_ok, bind_tc_ok]
  refine WP.spec_bind (draw_e_spec (k := 0) (by simpa using h)) ?_
  rintro ⟨u, tr1⟩ ⟨x, s1, m1, e1, rfl, hR⟩
  simp only [uncurry_apply_pair]
  split
  · have h1 : cl.length = 1 := by scalar_tac
    simp only [alloc.vec.Vec.index_slice_index]
    step as ⟨x, hx⟩
    step as ⟨p, hp⟩
    refine WP.spec_mono (single_spec hR hy (cl := cs 0) (hx ▸ hc 0 _) (hp ▸ hv 0 _)) fun o ho => Agrees.after e1 ?_
    rwa [if_pos h1]
  · have h1 : cl.length ≠ 1 := by scalar_tac
    refine WP.spec_mono (aligned_spec hR (by decide) hy cl hc _ ⟨by simpa using hl, by simpa using hv⟩ u) fun o ho =>
      Agrees.after e1 ?_
    rwa [if_neg h1]

theorem group_spec (h : Rep c a wE tr s m) (hy : LayoutIs ly y) (cl : Slice claims.Claim) {cs : ℕ → Flat203.Claim L}
    (hc : ∀ t (ht : t < cl.val.length), OpenClaimIs y cl.val[t] (cs t)) :
    opening.Group.read tr ly cl ⦃ o => Agrees (Rep c a wE) m (GroupIs y) o.1 o.2 (Flat203.group (tape c) y cl.length cs s) ⦄ := by
  have eg : Flat203.group (tape c) y cl.length cs = slicesOf (tape c) y cl.length cs >>= fun x => (do
      let a ← (tape c).drawE
      let b ← (tape c).drawE
      let o ← Flat203.bindAt (tape c) 0 y.columns (Inner.Open.ringClaim Fields.β (a, b) fun z => x.2 z, 0)
      pure ⟨x.1, o.2, (a, b), o.1⟩) := by
    simp only [Flat203.group, slicesOf, bind_assoc]
    refine congrArg _ (funext fun u => ?_)
    split <;> rfl
  unfold opening.Group.read
  rw [eg]
  refine WP.spec_bind (slices_spec h hy cl hc) ?_
  rintro ⟨r, tr1⟩ hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.stop hr
  | Ok v =>
  obtain ⟨rho, sl⟩ := v
  obtain ⟨x, s1, m1, e1, ⟨h1, h2⟩, hR⟩ := Agrees.ok.1 hr
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (draw_e_spec (k := wE + wE) (hR.mono le_rfl (by decide))) ?_
  rintro ⟨u, tr2⟩ ⟨_, s2, m2, e2, rfl, hR⟩
  simp only [uncurry_apply_pair]
  refine WP.spec_bind (draw_e_spec (k := wE) hR) ?_
  rintro ⟨w, tr3⟩ ⟨_, s3, m3, e3, rfl, hR⟩
  simp only [uncurry_apply_pair]
  step with switch_claim_spec (p := x.2) _ _ (by rw [deref_val]; exact h2) as ⟨claim, hclaim⟩
  step with log_columns_spec hy as ⟨i, hi⟩
  refine WP.spec_bind (bind_spec hR (by decide) i claim hclaim) ?_
  rintro ⟨r, tr4, claim1⟩ hr
  rw [hi] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.stop hr)))
  | Ok col =>
    obtain ⟨o, s4, m4, e4, ⟨h3, h4⟩, hR⟩ := Agrees.ok.1 hr
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, WP.spec_ok]
    exact Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.after e4 (Agrees.pure ⟨h1, h3, rfl, rfl, h4⟩ hR))))

end Refine.FlatRegistered.Code
