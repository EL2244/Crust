import Refine.MoulinHelped.Proof.Tags.Small
/-! # tags.rs: the entries of a side of the tag test -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Tags
open Polynomial Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority moulin_helped Finset
open Refine.Helped (Laws ElemLaws)
open Refine.Helped.Ext (ExtIs Names)
open Rust (index_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] {L : Laws I m} {N : Usize} {a : ZMod m} [NeZero N.val]

/-- The element e holds v, as values. -/
theorem ext_holds {e : extension.Ext F N} {v} (h : ExtIs L a e v) : Holds L e.val N.val fun c => if hc : c < N.val then Extension.vals a N.val v ⟨c, hc⟩ else 0 :=
  ⟨e.property, fun i hi => by show _ ∧ _ = dite _ _ _; rw [dif_pos hi]; exact h ⟨i, hi⟩⟩
/-- a b - r_1 and g b' - r_2. -/
theorem triples_spec (hn : Names a) (hN : N.val * N.val < 2 ^ 32) (hw : Usize.max = 2 ^ 64 - 1) (C : Copies I) {test : Slice F} {k : ℕ} {t : ℕ → ZMod m}
    (ht : Holds L test.val (N.val * k) t) (hk : 6 ≤ k) : tags.triples N I test ⦃ r => Holds L (show alloc.vec.Vec F from r).val (2 * N.val)
      (byElem (N := N) a fun j => elt a t (N.val * (3 * j)) * elt a t (N.val * (3 * j + 1)) - elt a t (N.val * (3 * j + 2))) ⦄ := by
  unfold tags.triples tags.triples_loop
  have hNp := NeZero.pos N.val
  have hN32 : N.val ≤ 2 ^ 16 := by nlinarith
  erw [Moulin.secret_new, bind_tc_ok]
  refine index_loop _ (fun p (o : alloc.vec.Vec F) => Holds L o.val (N.val * p) (byElem (N := N) a fun j => elt a t (N.val * (3 * j)) * elt a t (N.val * (3 * j + 1)) -
    elt a t (N.val * (3 * j + 2)))) _ _ _ _ (by simp) (by simpa using holds_nil _) ?_ ?_
  · intro p it it' o hp e J
    have hp : p.val < 2 := hp
    simp only [tags.triples_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    refine spec_bind (ext_elt (a := a) ht i (by rw [ei]; nlinarith)) fun x hx => ?_
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
    refine spec_bind (ext_elt (a := a) ht i2 (by rw [e2, e1]; nlinarith)) fun y hy => spec_bind (Ext.mul_spec L a hn hN hx hy) fun z hz => ?_
    step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
    refine spec_bind (ext_elt (a := a) ht i4 (by rw [e4, e3]; nlinarith)) fun u hu => spec_bind (Ext.sub_spec L a hz hu) fun w hw' => ?_
    simp only [Std.lift, bind_tc_ok]
    have lw : (Array.to_slice w).val.length = N.val := by rw [Rust.to_slice_val]; exact w.property
    refine spec_bind (extend_spec C o _ (by have : N.val * p.val ≤ N.val * 2 := Nat.mul_le_mul_left _ (by omega); rw [J.length, lw, hw]; omega)) fun o' eo => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [eo, Nat.mul_succ, Rust.to_slice_val]
    refine J.append ((ext_holds hw').congr fun c hc => ?_)
    have d1 : (N.val * p.val + c) / N.val = p.val := by rw [Nat.mul_add_div hNp, Nat.div_eq_of_lt hc, Nat.add_zero]
    have d2 : (N.val * p.val + c) % N.val = c := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    simp only [byElem, dif_pos hc, d1, d2, ei, e1, e2, e3, e4]
  · intro it it' o e J
    simp only [tags.triples_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [Nat.mul_comm] using J⟩
/-- Whether the values are n zeros. -/
theorem zeros_spec (values : Slice F) (n : Usize) (hg : ∀ x ∈ values.val, L.good x) :
    tags.zeros I values n ⦃ b => (b = true ↔ values.val.length = n.val ∧ ∀ x ∈ values.val, L.val x = 0) ⦄ := by
  unfold tags.zeros tags.zeros_loop
  refine index_loop _ (fun p (b : Bool) => (b = true ↔ values.val.length = n.val ∧ ∀ i (h : i < values.val.length), i < p → L.val values.val[i] = 0))
    _ _ _ _ (by simp) ?_ ?_ ?_
  · simp [UScalar.eq_equiv]
  · intro p it it' b hp e J
    have hp : p.val < values.val.length := by simpa using hp
    simp only [tags.zeros_loop.body, e, bind_tc_ok]
    split
    · step as ⟨t, et⟩
      refine spec_bind L.zero fun z ⟨gz, vz⟩ => spec_bind (L.eq t z) fun c hc => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hc]
      have g := hg t (et ▸ List.getElem_mem hp)
      constructor
      · intro e; rw [e] at et
        refine ⟨(J.1 ‹_›).1, fun i h hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact (J.1 ‹_›).2 i h hi
        · rw [← et, vz]
      · rintro ⟨l, h⟩
        have := h p.val hp (by omega)
        exact L.inj g gz (by rw [vz, et]; exact this)
    · refine (spec_ok _).2 ⟨_, rfl, iff_of_false (by simp) fun ⟨l, h⟩ => ?_⟩
      exact ‹¬ b = true› (J.2 ⟨l, fun i h' hi => h i h' (by omega)⟩)
  · intro it it' b e J
    simp only [tags.zeros_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, J.trans (and_congr_right fun _ => ⟨fun h x hx => ?_, fun h i hi _ => h _ (List.getElem_mem hi)⟩)⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact h i hi (by simpa using hi)
end Refine.Helped.Tags
