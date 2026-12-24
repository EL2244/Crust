-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Diagram
import Refine.Flat.Proof.Folds
import Refine.FlatRegistered.Proof.Own.Packs
import Rust.FlatVerifyRegistered.Funs.Boolean
/-! # The rounds of the zerocheck over slots, row slots and lanes -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result ControlFlow Finset Rust Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_registered
open Aggregate.Iop.Fields (K)

/-- The top i entries of v are those of p, and the others of p are still those of p₀. -/
def Top (v : List e.E) (n i : ℕ) (p₀ p : ℕ → L) : Prop :=
  v.length = n ∧ (∀ j, n - i ≤ j → j < n → toL v[j]! = p j) ∧ ∀ j < n - i, p j = p₀ j
theorem Top.start {v : List e.E} {n : ℕ} (h : v.length = n) (p : ℕ → L) : Top v n 0 p p :=
  ⟨h, fun _ _ _ => by omega, fun _ _ => rfl⟩
theorem Top.next {v : List e.E} {n i : ℕ} {p₀ p : ℕ → L} (h : Top v n i p₀ p) (hi : i < n) (x : e.E) :
    Top (v.set (n - 1 - i) x) n (i + 1) p₀ (Function.update p (n - 1 - i) (toL x)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using h1, fun j a b => ?_, fun j a => by rw [Function.update_of_ne (by omega), h3 j (by omega)]⟩
  rw [getElem!_pos _ j (by simpa [h1] using b), List.getElem_set]
  split
  · subst j; simp
  · rw [Function.update_of_ne (by omega), ← h2 j (by omega) b, getElem!_pos v j (by omega)]
theorem Top.all {v : List e.E} {n : ℕ} {p₀ p : ℕ → L} (h : Top v n n p₀ p) : Pt IsL v n p :=
  ⟨h.1, fun j hj => h.2.1 j (by omega) hj⟩
theorem middle_get {N : Usize} {n : ℕ} {p : ℕ → L} {v : Array e.E N} (h : Pt IsL v.val n p) (i : Usize) (hi : i.val < n) :
    v.index_usize i ⦃ x => toL x = p i.val ⦄ := by
  have hl : i.val < v.val.length := h.1.symm ▸ hi
  step as ⟨x, hx⟩
  exact hx ▸ h.get hl
theorem vec_clone_E (v : alloc.vec.Vec e.E) : alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone v = ok v := by
  obtain ⟨s', e, h⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := e.E.Insts.CoreCloneClone.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem middle_zeros (n : Usize) : alloc.vec.from_elem e.E.Insts.CoreCloneClone e.E.ZERO n ⦃ r => r.val.length = n.val ⦄ :=
  WP.spec_mono (alloc.vec.from_elem_spec e.E.Insts.CoreCloneClone e.E.ZERO n rfl) fun _ h => by simpa using h.2

variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop} {n : ℕ} {p p₀ : ℕ → L}

/-- Reads and draws, with the result as one value. -/
theorem es_read (h : Rep c a k tr s m) (N : Usize) (hn : N.val = n) (h1 : 1 ≤ n) (h2 : n ≤ 64) :
    tr.read_es N ⦃ o => Agrees (Rep c a cap) m (fun x y => Pt IsL x.val n y) o.1 o.2 ((tape c).readEs n s) ⦄ :=
  hn ▸ WP.spec_mono (read_es_spec h N (hn ▸ h1) (hn ▸ h2)) fun ⟨_, _⟩ h => h
@[inherit_doc es_read]
theorem es_draw (N : Usize) (hn : N.val = n) (h : Rep c a (k + wE * n) tr s m) :
    tr.draw_es N ⦃ o => Returns (Rep c a k) m (fun x y => Pt IsL x.val n y) o.1 o.2 (many (tape c).drawE n s) ⦄ :=
  hn ▸ WP.spec_mono (draw_es_spec N (hn ▸ h)) fun ⟨_, _⟩ h => h

theorem middle_slot_rounds_spec (h : Rep c a k tr s m) (ro : Slice e.E) (hro : Pt IsL ro.val n p) (cl sm : e.E) :
    boolean.slot_rounds tr ro cl sm ⦃ o => Agrees (Rep c a 0) m
      (fun v z => Pt IsL v.val n z.2 ∧ IsL o.2.2.1 z.1.1 ∧ IsL o.2.2.2 z.1.2) o.1 o.2.1
      ((tape c).slotRounds p (List.range n).reverse ((toL cl, toL sm), p₀) s) ⦄ := by
  unfold boolean.slot_rounds boolean.slot_rounds_loop
  have hl : ro.len.val = n := by simpa using hro.1
  step with middle_zeros as ⟨zo, hz⟩
  rw [slotRounds_down, ← hl]
  refine inTurn_loop (Rep := Rep c a 0) (β := _ × Reader × e.E × e.E) pack4 span4 (fun _ _ => rfl) _ Prod.fst Prod.fst
    (fun y => y.2.1) _ (fun i (w : Reader × e.E × e.E × alloc.vec.Vec e.E) (x : (L × L) × (ℕ → L)) =>
      IsL w.2.1 x.1.1 ∧ IsL w.2.2.1 x.1.2 ∧ Top w.2.2.2.val ro.len.val i p₀ x.2) _ _ (tr, cl, sm, zo) ((toL cl, toL sm), p₀)
    ⟨rfl, rfl, .start hz _⟩ (h.mono le_rfl (Nat.zero_le _)) ?_ ?_
  · rintro i it it' ⟨tr, cl, sm, zo⟩ x s m hi e ⟨h1, h2, h3⟩ h
    simp only [boolean.slot_rounds_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨j, hj⟩
    have hj' : j.val = ro.len.val - 1 - i.val := by omega
    refine WP.spec_bind (read_es_spec h 4#usize (by simp) (by simp)) ?_
    rintro ⟨r | r, tr1⟩ h4
    · obtain ⟨y, s1, m1, q1, hy, h4⟩ := Agrees.ok.1 h4
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step with middle_get hy as ⟨d0, h0⟩
      step with middle_get hy as ⟨d1, h1'⟩
      step with middle_get hy as ⟨d2, h2'⟩
      step with middle_get hy as ⟨d3, h3'⟩
      refine WP.spec_bind (draw_e_spec (k := 0) (h4.mono le_rfl (by decide))) ?_
      rintro ⟨z, tr2⟩ ⟨y2, s2, m2, q2, hz, h5⟩
      step with slice_get hro as ⟨r0, hr0⟩
      have := h3.1
      step*
      refine .inl ⟨(_, _, _, _), rfl, Returns.after q1 (Returns.after q2 (Returns.pure ⟨?_, ?_, ?_⟩ h5))⟩
      · simp only [IsL] at *; simp only [*, add_assoc]
      · simp only [IsL] at *; simp only [*]
      · have := h3.next hi z
        rw [hz] at this
        simpa [*] using this
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
      exact .inr ⟨_, r, rfl, rfl, Soft.bind_none (Agrees.err.1 h4) _⟩
  · rintro it it' ⟨tr, cl, sm, zo⟩ x e ⟨h1, h2, h3⟩
    simp only [boolean.slot_rounds_loop.body, e, bind_tc_ok]
    exact ⟨_, _, rfl, rfl, ⟨h3.all, h1, h2⟩, rfl⟩

theorem read_each_spec (h : Rep c a k tr s m) (N : Usize) :
    boolean.read_each tr N ⦃ o => Agrees (Rep c a 0) m (fun v z => Pt IsL v.val N.val z ∧ ∀ j, N.val ≤ j → z j = 0) o.1 o.2
      (many (tape c).readE N.val s) ⦄ := by
  unfold boolean.read_each boolean.read_each_loop
  rw [many_inTurn]
  refine inTurn_loop (Rep := Rep c a 0) pack2 span2 (fun _ _ => rfl) _ Prod.fst Prod.fst Prod.snd _
    (fun i (w : Reader × alloc.vec.Vec e.E) x => Pt IsL w.2.val i x ∧ ∀ j, i ≤ j → x j = 0) _ _
    (tr, alloc.vec.Vec.with_capacity e.E N) 0 ⟨Pt.nil, fun _ _ => rfl⟩ (h.mono le_rfl (Nat.zero_le _)) ?_ ?_
  · rintro i it it' ⟨tr, out⟩ x s m hi e h1 h
    simp only [boolean.read_each_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (read_e_spec h) ?_
    rintro ⟨r | r, tr1⟩ h4
    · obtain ⟨y, s1, m1, q1, hy, h4⟩ := Agrees.ok.1 h4
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      have := h1.1.1
      step as ⟨out1, ho⟩
      exact .inl ⟨(tr1, out1), rfl, Returns.after q1 (Returns.pure ⟨ho ▸ h1.1.push hy, fun j hj => by
        rw [Function.update_of_ne (by omega), h1.2 j (by omega)]⟩ (h4.mono le_rfl (Nat.zero_le _)))⟩
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
      exact .inr ⟨_, r, rfl, rfl, Soft.bind_none (Agrees.err.1 h4) _⟩
  · rintro it it' ⟨tr, out⟩ x e h1
    simp only [boolean.read_each_loop.body, e, bind_tc_ok]
    exact ⟨_, _, rfl, rfl, h1, rfl⟩

theorem row_rounds_spec (h : Rep c a k tr s m) (rt : Slice e.E) (hrt : Pt IsL rt.val 8 p) (cl : e.E) :
    boolean.row_rounds tr rt cl ⦃ o => Agrees (Rep c a 0) m (fun v z => Pt IsL v.val 8 z.2 ∧ IsL o.2.2 z.1) o.1 o.2.1
      (along (tape c).eqDiff (List.range 8).reverse (toL cl, p) s) ⦄ := by
  unfold boolean.row_rounds boolean.row_rounds_loop
  have hl : boolean.fixed.LOG_ROW_SLOTS.val = 8 := by simp [global_simps]
  step with middle_zeros as ⟨zt, hz⟩
  rw [along_down, ← hl]
  refine inTurn_loop (Rep := Rep c a 0) (β := _ × Reader × e.E) pack3 span3 (fun _ _ => rfl) _ Prod.fst Prod.fst
    (fun y => y.2.1) _ (fun i (w : Reader × e.E × alloc.vec.Vec e.E) (x : L × (ℕ → L)) =>
      IsL w.2.1 x.1 ∧ Top w.2.2.val boolean.fixed.LOG_ROW_SLOTS.val i p x.2) _ _ (tr, cl, zt) (toL cl, p)
    ⟨rfl, .start hz _⟩ (h.mono le_rfl (Nat.zero_le _)) ?_ ?_
  · rintro i it it' ⟨tr, cl, zt⟩ x s m hi e ⟨h1, h3⟩ h
    simp only [boolean.row_rounds_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨j, hj⟩
    have hj' : j.val = boolean.fixed.LOG_ROW_SLOTS.val - 1 - i.val := by omega
    step with slice_get hrt as ⟨r0, hr0⟩
    refine WP.spec_bind (eq_diff_spec (k' := 0) h (p := x.2 (boolean.fixed.LOG_ROW_SLOTS.val - 1 - i.val))
      (by rw [IsL, hr0, hj', h3.2.2 _ (by omega)]) h1 (by decide)) ?_
    rintro ⟨r | r, tr1, cl1⟩ h4
    · obtain ⟨y, s1, m1, q1, hy, h4⟩ := Agrees.ok.1 h4
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      have := h3.1
      step*
      refine .inl ⟨(_, _, _), rfl, Returns.after q1 (Returns.pure ⟨hy.2, ?_⟩ h4)⟩
      have := h3.next hi r
      rw [hy.1] at this
      simpa [*] using this
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
      exact .inr ⟨_, r, rfl, rfl, Soft.bind_none (Agrees.err.1 h4) _⟩
  · rintro it it' ⟨tr, cl, zt⟩ x e ⟨h1, h3⟩
    simp only [boolean.row_rounds_loop.body, e, bind_tc_ok]
    exact ⟨_, _, rfl, rfl, ⟨h3.all, h1⟩, rfl⟩

theorem lane_rounds_spec (h : Rep c a k tr s m) (cl : e.E) :
    boolean.lane_rounds tr cl ⦃ o => Agrees (Rep c a 0) m (fun v z => Pt IsL v.val 5 z.2 ∧ IsL o.2.2 z.1) o.1 o.2.1
      (along (fun _ => (tape c).cubic) (List.range 5).reverse (toL cl, 0) s) ⦄ := by
  unfold boolean.lane_rounds boolean.lane_rounds_loop
  step with middle_zeros as ⟨zy, hz⟩
  rw [along_down]
  refine inTurn_loop (Rep := Rep c a 0) (β := _ × Reader × e.E) pack3 span3 (fun _ _ => rfl) _ Prod.fst Prod.fst
    (fun y => y.2.1) _ (fun i (w : Reader × e.E × alloc.vec.Vec e.E) (x : L × (ℕ → L)) =>
      IsL w.2.1 x.1 ∧ Top w.2.2.val 5 i 0 x.2) _ 5#usize (tr, cl, zy) (toL cl, 0)
    ⟨rfl, .start hz _⟩ (h.mono le_rfl (Nat.zero_le _)) ?_ ?_
  · rintro i it it' ⟨tr, cl, zy⟩ x s m hi e ⟨h1, h3⟩ h
    simp only [boolean.lane_rounds_loop.body, e, bind_tc_ok]
    have hi' : i.val < 5 := hi
    refine WP.spec_bind (cubic_spec (k' := 0) h h1 (by decide)) ?_
    rintro ⟨r | r, tr1, cl1⟩ h4
    · obtain ⟨y, s1, m1, q1, hy, h4⟩ := Agrees.ok.1 h4
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      have := h3.1
      step as ⟨j, hj⟩
      step*
      refine .inl ⟨(_, _, _), rfl, Returns.after q1 (Returns.pure ⟨hy.2, ?_⟩ h4)⟩
      have := h3.next hi' r
      rw [hy.1] at this
      simpa [*] using this
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
      exact .inr ⟨_, r, rfl, rfl, Soft.bind_none (Agrees.err.1 h4) _⟩
  · rintro it it' ⟨tr, cl, zy⟩ x e ⟨h1, h3⟩
    simp only [boolean.lane_rounds_loop.body, e, bind_tc_ok]
    exact ⟨_, _, rfl, rfl, ⟨h3.all, h1⟩, rfl⟩

/-! ## The carried claims -/

/-- The list holds the cnt claims with these slot points and values. -/
def ListIs (l : List boolean.Carried) (n cnt : ℕ) (pl : ℕ → ℕ → L) (val : ℕ → L) : Prop :=
  l.length = cnt ∧ ∀ i (hi : i < l.length), Pt IsL l[i].slot.val n (pl i) ∧ IsL l[i].value (val i)
variable {cnt : ℕ} {pl : ℕ → ℕ → L} {val u mv : ℕ → L}

omit X in
theorem carried_sum_spec (l : Slice boolean.Carried) (ub : Slice e.E) (hl : ListIs l.val n cnt pl val) (hu : Pt IsL ub.val cnt u) :
    boolean.carried_sum l ub ⦃ r => toL r = ∑ i ∈ range cnt, u i * val i ⦄ := by
  unfold boolean.carried_sum boolean.carried_sum_loop
  have h1 := hl.1
  refine range_loop _ cnt (fun i x => toL x = ∑ j ∈ range i, u j * val j) _ _ _ (by simpa) (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' x hi e hx
    simp only [boolean.carried_sum_loop.body, e, bind_tc_ok]
    step with slice_get hu as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step*
    refine ⟨_, rfl, ?_⟩
    rw [sum_range_succ, ← hx, ← hy, ← (hl.2 i (by omega)).2, ← hz]
    simp only [*]
  · intro it x e hx
    simp only [boolean.carried_sum_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hx⟩
omit X in
theorem moved_sum_spec (l : Slice boolean.Carried) (ub zo moved : Slice e.E) (hl : ListIs l.val n cnt pl val)
    (hu : Pt IsL ub.val cnt u) (hz : Pt IsL zo.val n p) (hm : Pt IsL moved.val cnt mv) :
    boolean.moved_sum l ub zo moved ⦃ r => toL r = ∑ i ∈ range cnt, u i * eqPt n (pl i) p * mv i ⦄ := by
  unfold boolean.moved_sum boolean.moved_sum_loop
  have h1 := hl.1
  refine range_loop _ cnt (fun i x => toL x = ∑ j ∈ range i, u j * eqPt n (pl j) p * mv j) _ _ _ (by simpa) (by simp)
    (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' x hi e hx
    simp only [boolean.moved_sum_loop.body, e, bind_tc_ok]
    step with slice_get hu as ⟨y, hy⟩
    step as ⟨z, hz'⟩
    have hp : Pt IsL (alloc.vec.Vec.deref z.slot).val n (pl i) := by rw [deref_val, hz']; exact (hl.2 i (by omega)).1
    step with eq_eval_spec _ _ hp hz as ⟨w, hw⟩
    step as ⟨t, ht⟩
    step with slice_get hm as ⟨v, hv⟩
    step*
    refine ⟨_, rfl, ?_⟩
    rw [sum_range_succ]
    simp only [*]
  · intro it x e hx
    simp only [boolean.moved_sum_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hx⟩

/-- What the zerocheck leaves, with cnt carried claims. -/
structure MiddleIs (n cnt : ℕ) (z : L) (rt : ℕ → L) (x : boolean.Middle) (M : Middle L) : Prop where
  z : M.z = z
  rt : M.rt = rt
  zo : Pt IsL x.zo.val n M.zo
  zt : Pt IsL x.zt.val 8 M.zt
  lanes : Pt IsL x.lanes.val 32 (eqv 5 M.zy)
  ends : Pt IsL x.ends.val 4 M.f
  cb : IsL x.cb M.cb
  moved : Pt IsL x.moved.val cnt M.moved
  past : ∀ j, cnt ≤ j → M.moved j = 0

theorem middle_spec {B : Bool8 K L} {C : Carry L} (hB : Fixed B) (h : Rep c a k tr s m) (ro rt : Slice e.E) (skip : e.E)
    (l : Slice boolean.Carried) (ub : Slice e.E) {q : ℕ → L} (z : L) (hro : Pt IsL ro.val n p) (hrt : Pt IsL rt.val 8 q)
    (hl : ListIs l.val n C.count C.pl C.val) (hu : Pt IsL ub.val C.count u) :
    boolean.middle tr ro rt skip l ub ⦃ o => Agrees (Rep c a cap) m (MiddleIs n C.count z q) o.1 o.2
      (middleCore (tape c) B n C z p q (toL skip) u s) ⦄ := by
  unfold boolean.middle middleCore
  have hc : l.len.val = C.count := by simpa using hl.1
  step with carried_sum_spec _ _ hl hu as ⟨sm, hsm⟩
  rw [← hsm]
  refine Agrees.seq (middle_slot_rounds_spec h ro hro skip sm) ?_ (by rintro ⟨_, _, _, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr1, cl1, sm1⟩ zo s₁ s m rfl ⟨hzo, hcl, hsm1⟩ h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (R := fun _ => IsL) (read_e_spec h) ?_ (by rintro ⟨_, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr2⟩ cb cb' s m rfl hcb h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨cl2, hcl2⟩
  rw [← hc]
  refine Agrees.seq (read_each_spec h l.len) ?_ (by rintro ⟨_, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr3⟩ mv mv' s m rfl ⟨hmv, hz⟩ h
  rw [hc] at hmv hz ⊢
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with moved_sum_spec l ub _ _ hl hu (deref_val zo ▸ hzo) (deref_val mv ▸ hmv) as ⟨t, ht⟩
  refine Agrees.tested (by rw [ht, hsm1]) (need_equal_spec _ _ _) (fun _ => ?_) (by simp [branch_err, residual_err])
  simp only [branch_ok, bind_tc_ok]
  rw [← hcl, ← hcb, ← hcl2]
  refine Agrees.seq (row_rounds_spec h rt hrt cl2) ?_ (by rintro ⟨_, _, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr4, cl3⟩ zt s₂ s m rfl ⟨hzt, hcl3⟩ h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [← hcl3]
  refine Agrees.seq (lane_rounds_spec h cl3) ?_ (by rintro ⟨_, _, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr5, cl4⟩ zy s₃ s m rfl ⟨hzy, hcl4⟩ h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with eq_table_spec _ (deref_val zy ▸ hzy) (by norm_num) as ⟨lanes, hlanes⟩
  refine Agrees.seq (es_read h 4#usize rfl (by norm_num) (by norm_num)) ?_
    (by rintro ⟨_, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr6⟩ f f' s m rfl hf h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with zk_at_spec hB _ (deref_val lanes ▸ hlanes) as ⟨zk, hzk⟩
  step with middle_get hf as ⟨f0, h0⟩
  step with middle_get hf as ⟨f1, h1⟩
  step as ⟨g1, hg1⟩
  step with middle_get hf as ⟨f2, h2⟩
  step with middle_get hf as ⟨f3, h3⟩
  step as ⟨g2, hg2⟩
  step as ⟨g3, hg3⟩
  step as ⟨g4, hg4⟩
  refine Agrees.tested (by rw [hg4, hg3, hg2, hg1, h0, h1, h2, h3, hzk, hcl4]) (need_equal_spec _ _ _) (fun _ => ?_)
    (by simp [branch_err, residual_err])
  simp only [branch_ok, bind_tc_ok, WP.spec_ok]
  exact Agrees.pure ⟨rfl, rfl, hzo, hzt, hlanes, hf, rfl, hmv, hz⟩ h

end Refine.FlatRegistered.Code
