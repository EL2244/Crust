import Refine.MoulinHelped.Proof.Tags.Entries
open Refine.Moulin
/-! # tags.rs: the products of key generation and the shift -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Tags
open Polynomial Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority moulin_helped Finset
open Refine.Helped.Ext (ExtIs Names)
open Rust (index_loop nextOf extend_spec' to_slice_val)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] {L : Laws I m} {N : Usize} {a : ZMod m} [NeZero N.val]
variable [Fact (Irreducible (X ^ N.val - C a : (ZMod m)[X]))] (hn : Names a) (hw : Usize.max = 2 ^ 64 - 1) (hN : N.val ≤ 32)
include hn hw hN

theorem times_ext {values : Slice F} {k : ℕ} {y : ℕ → ZMod m} (hv : Holds L values.val (N.val * k) y) (hk : N.val * k ≤ 2 ^ 30)
    {x : extension.Ext F N} {ξ} (hx : ExtIs L a x ξ) : tags.times_each I (extension.Ext.Insts.Moulin_coreFieldElement N I) values x ⦃ r =>
      Holds L (show alloc.vec.Vec F from r).val (N.val * k) (byCoef a k fun b => elt a y (N.val * b) * ξ) ⦄ := by
  have sq : N.val * N.val < 2 ^ 32 := by nlinarith
  obtain ⟨g, rfl⟩ := (Ext.extIs_iff L a).1 hx
  refine spec_mono (times_each_spec (Ext.laws L a hn sq) (NeZero.pos _) hw hv hk x g) fun r hr => hr.congr fun i hi => ?_
  have : i / k < N.val := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  simp only [dif_pos this, byCoef, Nat.mod_eq_of_lt this]
  rfl
omit hn hw hN in
theorem byCoef_tags {n : ℕ} {x : ℕ → ZMod m} {y : ℕ → Extension.Root a N.val} {i : ℕ} (hi : i < N.val * (n / N.val + 1)) :
    byCoef a (n / N.val + 1) (fun b => y b - tagAt a n x b) i = byCoef a (n / N.val + 1) y i - x (n + 2 * N.val + i) := by
  have : i / (n / N.val + 1) < N.val := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  simp only [byCoef, map_sub, Pi.sub_apply, tagAt, LinearEquiv.apply_symm_apply, Nat.mod_eq_of_lt this, Nat.add_assoc, Nat.div_add_mod]
variable (C : Copies I) {held : Slice F} {n : ℕ} {x : ℕ → ZMod m} (hh : Holds L held.val (2 * n + 3 * N.val) x) (hs : n ≤ 2 ^ 20) (hd : N.val ∣ n)
include C hh hs hd
theorem tag_products_spec {test : Slice F} {k : ℕ} {t : ℕ → ZMod m} (ht : Holds L test.val (N.val * k) t) (hk : 6 ≤ k) :
    tags.tag_products N I held test ⦃ r => Holds L (show alloc.vec.Vec F from r).val (n + N.val + 2 * N.val) fun i =>
      if i < n + N.val then byCoef (N := N) a (n / N.val + 1) (fun b => vAt a n x b * tkOf a n x - tagAt a n x b) i
      else byElem (N := N) a (fun j => elt a t (N.val * (3 * j)) * elt a t (N.val * (3 * j + 1)) - elt a t (N.val * (3 * j + 2))) (i - (n + N.val)) ⦄ := by
  have l := hh.1
  unfold tags.tag_products
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (elements_spec hw hh hs hN C) fun el hel => spec_bind (tag_key_spec (a := a) hw hh hs hN) fun tk htk => ?_
  rw [← count_eq hd] at hel
  refine spec_bind (times_ext hn hw hN hel.deref (by rw [count_eq hd]; omega) htk) fun out ho => spec_bind (key_part_spec hw hh hs hN) fun i ei => ?_
  simp only [vAt_elements hd] at ho
  step as ⟨i1, e1⟩
  step as ⟨fst, ef⟩
  set g := byCoef (N := N) a (n / N.val + 1) fun b => vAt a n x b * tkOf a n x
  have lp : tags.tag_products_loop I ⟨0#usize, alloc.vec.Vec.len out⟩ held out fst ⦃ r =>
      Holds L (show alloc.vec.Vec F from r).val (n + N.val) fun i => g i - x (n + 2 * N.val + i) ⦄ := by
    rw [count_eq hd] at ho
    have lo := ho.1
    unfold tags.tag_products_loop
    refine index_loop _ (fun p (o : alloc.vec.Vec F) => Holds L o.val (n + N.val) fun i => if i < p then g i - x (n + 2 * N.val + i) else g i)
      _ _ _ _ (by simp) (ho.congr (by simp)) ?_ ?_
    · intro p it it' o hp e J
      have hp : p.val < n + N.val := by scalar_tac
      have := J.1
      simp only [tags.tag_products_loop.body, e, bind_tc_ok, secret_deref]
      step as ⟨u, eu⟩
      step as ⟨j, ej⟩
      step as ⟨v, ev⟩
      have a1 := J.get hp; have a2 := hh.get (i := j.val) (by omega)
      refine spec_bind (L.sub u v (eu ▸ a1.1) (ev ▸ a2.1)) fun w hw' => ?_
      erw [secret_deref_mut, bind_tc_ok]
      step as ⟨_, back, _, eb⟩
      refine ⟨_, rfl, ?_⟩
      rw [eb, alloc.vec.Vec.set_val_eq]
      refine J.set ⟨hw'.1, ?_⟩ fun i _ c => by simp only [show i < p.val + 1 ↔ i < p.val by omega]
      rw [hw'.2, eu, ev, a1.2, a2.2, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), ej, ef, ei, e1]
    · intro it it' o e J
      simp only [tags.tag_products_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, J.congr fun i hi => if_pos (by scalar_tac)⟩
  refine spec_bind lp fun o1 h1 => spec_bind (triples_spec hn (by nlinarith) hw C ht hk) fun tr h2 =>
    spec_mono (extend_spec C o1 _ (by rw [h1.1, h2.deref.1]; omega)) fun r er => ?_
  rw [er]
  refine (h1.congr fun i hi => ?_).append (h2.deref.congr fun i _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left])
  rw [if_pos hi, byCoef_tags (by rwa [count_eq hd])]
omit C in
theorem shift_spec {by' : Slice F} {y : ℕ → ZMod m} (hy : Holds L by'.val n y) : tags.shift N I held by' ⦃ r => Holds L r.val (2 * n + 3 * N.val) fun i =>
    x i + (if i < n then y i else 0) + if n + 2 * N.val ≤ i then
      byCoef (N := N) a (n / N.val + 1) (fun b => (if b = 0 then 0 else elt a y (N.val * (b - 1))) * tkOf a n x) (i - (n + 2 * N.val)) else 0 ⦄ := by
  have l := hh.1; have ly := hy.1
  unfold tags.shift
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind L.zero fun z hz => ?_
  step with alloc.vec.from_elem_spec I.coremarkerCopyInst.cloneInst z N (L.clone z) as ⟨row, er, lr⟩
  refine spec_bind (extend_spec' _ L.clone row by' (by scalar_tac)) fun row1 er1 => spec_bind (tag_key_spec (a := a) hw hh hs hN) fun tk htk => ?_
  have h0 : Holds L row.val N.val fun i => if i < N.val then 0 else y (i - N.val) :=
    ⟨lr, fun i hi => by simp only [er, List.getElem_replicate, if_pos hi]; exact hz⟩
  have h1 := h0.append (hy.congr (x' := fun i => if N.val + i < N.val then 0 else y (N.val + i - N.val)) fun i _ => by simp)
  rw [← er1, Nat.add_comm, ← count_eq hd] at h1
  refine spec_bind (times_ext hn hw hN h1.deref (by rw [count_eq hd]; omega) htk) fun gain hg => ?_
  have ee (b : ℕ) : elt (N := N) a (fun i => if i < N.val then 0 else y (i - N.val)) (N.val * b) = if b = 0 then 0 else elt a y (N.val * (b - 1)) := by
    split
    · subst_vars; unfold elt; rw [LinearEquiv.symm_apply_eq, map_zero]; funext c; simp
    · have : N.val * b = N.val * (b - 1) + N.val := by rw [← Nat.mul_succ]; congr 1; omega
      exact elt_congr fun c _ => by rw [if_neg (by omega)]; congr 1; omega
  simp only [ee, count_eq hd] at hg
  generalize byCoef (N := N) a (n / N.val + 1) _ = g at hg ⊢
  step as ⟨i1, e1⟩
  step as ⟨fst, ef⟩
  have ef : fst.val = n + 2 * N.val := by scalar_tac
  have lg := hg.1
  have lp : tags.shift_loop0 I ⟨0#usize, by'.len⟩ held by' ⦃ r => Holds L r.val (2 * n + 3 * N.val) fun i => x i + if i < n then y i else 0 ⦄ := by
    unfold tags.shift_loop0
    refine index_loop _ (fun p (o : Slice F) => Holds L o.val (2 * n + 3 * N.val) fun i => x i + if i < p then y i else 0)
      _ _ _ _ (by simp) (hh.congr (by simp)) ?_ ?_
    · intro p it it' o hp e J
      have hp : p.val < n := by scalar_tac
      have := J.1
      simp only [tags.shift_loop0.body, e, bind_tc_ok]
      step as ⟨u, eu⟩
      step as ⟨v, ev⟩
      have a1 := J.get (i := p.val) (by omega); have a2 := hy.get hp
      refine spec_bind (L.add u v (eu ▸ a1.1) (ev ▸ a2.1)) fun w hw' => ?_
      step as ⟨o', eo⟩
      refine ⟨_, rfl, ?_⟩
      rw [eo, Slice.set_val_eq]
      refine J.set ⟨hw'.1, ?_⟩ fun i _ c => by simp only [show i < p.val + 1 ↔ i < p.val by omega]
      rw [hw'.2, eu, ev, a1.2, a2.2, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), add_zero]
    · intro it it' o e J
      simp only [tags.shift_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [ly] using J⟩
  refine spec_bind lp fun o1 h1 => ?_
  obtain ⟨f, hf⟩ : ∃ f, f = fun i => x i + if i < n then y i else 0 := ⟨_, rfl⟩
  rw [← hf] at h1
  unfold tags.shift_loop1
  refine index_loop _ (fun p (o : Slice F) => Holds L o.val (2 * n + 3 * N.val) fun i =>
    f i + if n + 2 * N.val ≤ i ∧ i < n + 2 * N.val + p then g (i - (n + 2 * N.val)) else 0) _ _ _ _ (by simp)
    (h1.congr fun i _ => by rw [if_neg (by simp), add_zero]) ?_ ?_
  · intro p it it' o hp e J
    have hp : p.val < n + N.val := by scalar_tac
    have := J.1
    simp only [tags.shift_loop1.body, e, bind_tc_ok, secret_deref]
    step as ⟨j, ej⟩
    step as ⟨u, eu⟩
    step as ⟨v, ev⟩
    have a1 := J.get (i := j.val) (by omega); have a2 := hg.get hp
    refine spec_bind (L.add u v (eu ▸ a1.1) (ev ▸ a2.1)) fun w hw' => ?_
    step as ⟨j', ej'⟩
    obtain rfl : j' = j := UScalar.eq_of_val_eq (by omega)
    step as ⟨o', eo⟩
    refine ⟨_, rfl, ?_⟩
    rw [eo, Slice.set_val_eq]
    refine J.set ⟨hw'.1, ?_⟩ fun i _ c => by simp only [show i < n + 2 * N.val + (p.val + 1) ↔ i < n + 2 * N.val + p.val by omega]
    rw [hw'.2, eu, ev, a1.2, a2.2, if_neg (by omega), if_pos (by omega), add_zero, show j'.val - (n + 2 * N.val) = p.val by omega]
  · intro it it' o e J
    simp only [tags.shift_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J.congr fun i hi => by simp only [show i < n + 2 * N.val + (alloc.vec.Vec.len gain).val by scalar_tac, and_true, hf]⟩
end Refine.Helped.Tags
