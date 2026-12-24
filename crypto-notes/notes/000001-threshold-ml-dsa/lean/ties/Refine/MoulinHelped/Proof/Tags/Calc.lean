import Refine.MoulinHelped.Proof.Tags.Base
open Refine.Moulin
/-! # tags.rs: sums of elements, products by coefficient, and the triples -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Tags
open Polynomial Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority moulin_helped Finset
open Refine.Helped (Laws ElemLaws)
open Refine.Helped.Ext (ExtIs Names)
open Rust (index_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] {L : Laws I m} {N : Usize} {a : ZMod m} [NeZero N.val]

theorem sum_reflect (ρ : Extension.Root a N.val) (e : ℕ → Extension.Root a N.val) (k : ℕ) :
    ∑ j ∈ range k, ρ ^ (k - j) * e (k - 1 - j) = ∑ b ∈ range k, ρ ^ (b + 1) * e b := by
  rw [← sum_range_reflect]
  exact sum_congr rfl fun j hj => by have := mem_range.1 hj; congr 2 <;> omega
/-- The sum of r^(b + 1) times element b of the values. -/
theorem weighed_spec (hn : Names a) (hN : N.val * N.val < 2 ^ 32) {r : extension.Ext F N} {ρ} (hr : ExtIs L a r ρ)
    {values : Slice F} {k : ℕ} {y : ℕ → ZMod m} (hv : Holds L values.val (N.val * k) y) :
    tags.weighed I r values ⦃ e => ExtIs L a e (weigh a ρ k fun b => elt a y (N.val * b)) ⦄ := by
  unfold tags.weighed tags.weighed_loop
  have hNp := NeZero.pos N.val
  have l := hv.length
  step as ⟨n, en⟩
  have hk : n.val = k := by rw [en]; simp [l]; exact Nat.mul_div_cancel_left _ hNp
  refine spec_bind (Ext.zero_spec L a) fun z hz => ?_
  refine index_loop _ (fun p (s : extension.Ext F N) => ExtIs L a s (∑ j ∈ range p, ρ ^ (p - j) * elt a y (N.val * (k - 1 - j))))
    _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro p it it' s hp e J
    rw [hk] at hp
    simp only [tags.weighed_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    have hb0 : N.val * i1.val + N.val ≤ N.val * k := by
      rw [ei1, ei, hk, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    refine spec_bind (ext_elt (a := a) hv i1 hb0) fun b hb => ?_
    refine spec_bind (Ext.add_spec L a J hb) fun c hc => spec_bind (Ext.mul_spec L a hn hN hr hc) fun d hd => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    convert hd using 1
    rw [ei1, ei, hk, sum_range_succ, mul_add, mul_sum, show p.val + 1 - p.val = 1 by omega, pow_one, show k - 1 - p.val = k - 1 - p.val from rfl]
    congr 1
    exact sum_congr rfl fun j hj => by have := mem_range.1 hj; rw [← mul_assoc, ← pow_succ']; congr 2; omega
  · intro it it' s e J
    simp only [tags.weighed_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hk] at J
    unfold weigh
    rw [← sum_reflect]; exact J

/-- Each element of the values times x, listed by coefficient. -/
theorem times_each_spec {W K : Type} [_root_.Field K] [Algebra (ZMod m) K] {E : field.Element W F} {d : ℕ} (A : ElemLaws L E K d)
    (hd : 0 < d) (hw : Usize.max = 2 ^ 64 - 1) {values : Slice F} {k : ℕ} {y : ℕ → ZMod m} (hv : Holds L values.val (d * k) y) (hk : d * k ≤ 2 ^ 30)
    (x : W) (hx : A.good x) : tags.times_each I E values x ⦃ r => Holds L (show alloc.vec.Vec F from r).val (d * k) fun i =>
      if h : i / k < d then A.coords (A.coords.symm (fun c => y (d * (i % k) + c.val)) * A.val x) ⟨i / k, h⟩ else 0 ⦄ := by
  unfold tags.times_each tags.times_each_loop0
  have l := hv.length
  set target : ℕ → ZMod m := fun i => if h : i / k < d then A.coords (A.coords.symm (fun c => y (d * (i % k) + c.val)) * A.val x) ⟨i / k, h⟩ else 0
  refine spec_bind A.degree fun dg edg => ?_
  step as ⟨n, en⟩
  have hn : n.val = k := by rw [en, edg]; simp [l]; exact Nat.mul_div_cancel_left _ hd
  refine spec_bind L.zero fun z ⟨hz, _⟩ => ?_
  step with alloc.vec.from_elem_spec I.coremarkerCopyInst.cloneInst z values.len (L.clone z) as ⟨v, ev, lv⟩
  erw [secret_new, bind_tc_ok]
  let Good (p : ℕ) (out : alloc.vec.Vec F) : Prop := out.val.length = d * k ∧ ∀ i (h : i < out.val.length), i % k < p → L.good out.val[i] ∧ L.val out.val[i] = target i
  refine index_loop _ Good _ _ _ _ (by simp) ⟨by rw [ev]; simp [l], fun i _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro p it it' out hp e ⟨J1, J2⟩
    rw [hn] at hp
    simp only [tags.times_each_loop0.body, e, bind_tc_ok]
    refine spec_bind (A.read values p (by rw [l]; nlinarith) hv.goods) fun t ⟨gt, vt⟩ => spec_bind (A.mul t x gt hx) fun pr ⟨gp, vp⟩ => ?_
    refine spec_bind A.degree fun dg' edg' => ?_
    unfold tags.times_each_loop0_loop0
    refine spec_bind (index_loop _ (fun q (out : alloc.vec.Vec F) => out.val.length = d * k ∧ ∀ i (h : i < out.val.length),
      (i % k < p.val ∨ i % k = p.val ∧ i / k < q) → L.good out.val[i] ∧ L.val out.val[i] = target i) (fun out => Good (p.val + 1) out)
      _ _ _ (by simp) ⟨J1, fun i h c => J2 i h (c.resolve_right fun c => absurd c.2 (by simp))⟩ ?_ ?_) fun o ho => (spec_ok _).2 ⟨_, rfl, ho⟩
    · rintro q it2 it2' out hq e2 ⟨K1, K2⟩
      rw [edg'] at hq
      simp only [tags.times_each_loop0_loop0.body, e2, bind_tc_ok]
      refine spec_bind (A.value pr q hq gp) fun tv ⟨gtv, vtv⟩ => ?_
      erw [secret_deref_mut, bind_tc_ok]
      have b1 : n.val * q.val + p.val < d * k := by rw [hn]; nlinarith
      step as ⟨i0, ei0⟩
      step as ⟨i1, ei1⟩
      step as ⟨_, back, _, eb⟩
      have lb : (back tv).val.length = out.val.length := by rw [eb]; simp
      refine ⟨_, rfl, by rw [lb, K1], fun i h c => ?_⟩
      rw [lb] at h
      simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set]
      split
      · rename_i hi
        have : i = k * q.val + p.val := by rw [← hi, ei1, ei0, hn]
        subst this
        have h1 : (k * q.val + p.val) % k = p.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
        have h2 : (k * q.val + p.val) / k = q.val := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp, Nat.add_zero]
        have et : A.val t = A.coords.symm fun c => y (d * p.val + c.val) := by
          rw [LinearEquiv.eq_symm_apply]; funext c
          have hc := c.isLt
          rw [vt c]; exact (hv.get (i := d * p.val + c.val) (by nlinarith)).2
        refine ⟨gtv, vtv.trans ?_⟩
        simp only [target, h1, h2, dif_pos hq, vp, et]
      · rename_i hi
        refine K2 i h (c.imp_right fun c => ⟨c.1, ?_⟩)
        by_contra hc
        have : i / k = q.val := by omega
        exact hi (by rw [ei1, ei0, hn, ← c.1, ← this]; exact Nat.div_add_mod i k)
    · rintro it2 it2' out e2 ⟨K1, K2⟩
      simp only [tags.times_each_loop0_loop0.body, e2, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, K1, fun i h c => K2 i h ?_⟩
      rw [edg']
      rcases Nat.lt_succ_iff_lt_or_eq.1 c with c | c
      · exact .inl c
      · exact .inr ⟨c, (Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [K1] at h)⟩
  · rintro it it' out e ⟨J1, J2⟩
    simp only [tags.times_each_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ⟨J1, fun i hi => J2 i (J1 ▸ hi) (by rw [hn]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun c => by simp [c] at hi))⟩⟩
end Refine.Helped.Tags
