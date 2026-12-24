import Refine.MoulinHelped.Proof.Tags.Calc
import Refine.MoulinHelped.Proof.Tags.Points
import Refine.MoulinHelped.Proof.Tags.Side
open Refine.Moulin
/-! # tags.rs: the four entries of one field, the products of key generation and the shift -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Tags
open Polynomial Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority moulin_helped Finset
open Refine.Helped.Ext (ExtIs Names)
open Rust (index_loop nextOf extend_spec' to_slice_val)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] {L : Laws I m} {N : Usize} {a : ZMod m} [NeZero N.val]

theorem deref_val' {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem Holds.deref {v : alloc.vec.Vec F} {n x} (h : Holds L v.val n x) : Holds L (alloc.vec.Vec.deref v).val n x := by rwa [deref_val']
theorem Holds.set {l : List F} {n x x'} (h : Holds L l n x) {p : ℕ} {y : F} (hy : L.good y ∧ L.val y = x' p) (e : ∀ i < n, i ≠ p → x i = x' i) :
    Holds L (l.set p y) n x' := ⟨by simp [h.1], fun i hi => by
  simp only [List.getElem_set]
  split
  · subst_vars; exact hy
  · exact ⟨(h.2 i hi).1, (h.2 i hi).2.trans (e i hi (Ne.symm ‹_›))⟩⟩
theorem byElem_at (y : ℕ → Extension.Root a N.val) (p : ℕ) {c : ℕ} (hc : c < N.val) :
    byElem a y (N.val * p + c) = Extension.vals a N.val (y p) ⟨c, hc⟩ := by
  simp only [byElem, Nat.mul_add_div (NeZero.pos _), Nat.div_eq_of_lt hc, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
/-- An element is element p of a row. -/
theorem ext_row {e : extension.Ext F N} {y : ℕ → Extension.Root a N.val} {p : ℕ} (h : ExtIs L a e (y p)) :
    Holds L (Array.to_slice e).val N.val fun c => byElem a y (N.val * p + c) := by
  rw [to_slice_val]; exact (ext_holds h).congr fun c hc => by rw [dif_pos hc, byElem_at _ _ hc]
theorem vec_of {e : extension.Ext F N} {v} (h : ExtIs L a e v) : alloc.slice.Slice.to_vec I.coremarkerCopyInst.cloneInst (Array.to_slice e) ⦃ r =>
    Holds L r.val N.val (byElem (N := N) a fun _ => v) ⦄ :=
  spec_mono (to_vec_spec L.clone _) fun r er => er ▸ (ext_row (y := fun _ => v) (p := 0) h).congr fun c _ => by simp
theorem count_eq {n : ℕ} (hd : N.val ∣ n) : N.val * (n / N.val + 1) = n + N.val := by rw [Nat.mul_succ, Nat.mul_div_cancel' hd]

variable (hn : Names a) (hw : Usize.max = 2 ^ 64 - 1) (C : Copies I) {sd : tags.Side F N} {n : ℕ} {x : ℕ → ZMod m} {k : ℕ} {t s : ℕ → ZMod m}
  (h : SideIs L sd n x k t s)
include hn hw C h
omit C hn hw in
theorem SideIs.square : N.val * N.val < 2 ^ 32 := by have := h.small.2.2.2; nlinarith
theorem second_spec {ρ} (hc : ExtIs L a sd.coin ρ) {e : ℕ} {more} (hd : e = 0 ∧ sd.dealt.val = [] ∨ e = 1 ∧ sd.dealt.val ≠ [] ∧
    open.fit_sum I (extension.Ext.Insts.Moulin_coreFieldElement N I) sd.coin (Array.to_slice (Std.Array.empty F)) (alloc.vec.Vec.deref sd.dealt) ⦃ v =>
      Holds L (show alloc.vec.Vec F from v).val N.val (byElem (N := N) a fun _ => more) ⦄) :
    tags.Side.second I sd ⦃ r => Holds L (show alloc.vec.Vec F from r).val (N.val * (2 + e)) (byElem (N := N) a (second a n x t more ρ)) ⦄ := by
  obtain ⟨s1, s2, s3, s4⟩ := h.small
  unfold tags.Side.second
  simp only [secret_deref, secret_new, bind_tc_ok, Std.lift]
  refine spec_bind (tag_key_spec (a := a) hw h.held.deref s1 s4) fun e0 h0 => spec_bind (side_at (a := a) h 0#usize (by simp; omega)) fun e1 h1 =>
    spec_bind (Ext.sub_spec L a h0 h1) fun e2 h2 => spec_bind (to_vec_spec L.clone _) fun v1 g1 =>
    spec_bind (elements_spec hw h.held.deref s1 s4 C) fun el hel => ?_
  rw [← count_eq h.key] at hel
  refine spec_bind (weighed_spec hn h.square hc hel.deref) fun e3 h3 => spec_bind (side_at (a := a) h 1#usize (by simp; omega)) fun e4 h4 =>
    spec_bind (Ext.sub_spec L a h3 h4) fun e5 h5 => ?_
  simp only [vAt_elements h.key] at h5
  have a0 : Holds L v1.val N.val (byElem (N := N) a (second a n x t more ρ)) :=
    g1 ▸ (ext_row (y := second a n x t more ρ) (p := 0) h2).congr fun c _ => by simp
  have a1 := (ext_row (y := second a n x t more ρ) (p := 1) h5).congr (x' := fun c => byElem a (second a n x t more ρ) (N.val + c)) fun c _ => by simp
  refine spec_bind (extend_spec C v1 _ (by rw [a0.1, a1.1]; omega)) fun o1 g2 => ?_
  have a2 : Holds L (show alloc.vec.Vec F from o1).val (N.val + N.val) (byElem (N := N) a (second a n x t more ρ)) := g2 ▸ a0.append a1
  step as ⟨b, hb⟩
  rcases hd with ⟨rfl, d⟩ | ⟨rfl, d, f⟩
  · rw [if_pos (by simp [hb, d])]
    exact (spec_ok _).2 (by rwa [show N.val * (2 + 0) = N.val + N.val by omega])
  · rw [if_neg (by simp [hb, d])]
    refine spec_bind f fun v hv => spec_mono (extend_spec C o1 _ (by rw [a2.1, hv.deref.1]; omega)) fun r er => ?_
    rw [er, show N.val * (2 + 1) = N.val + N.val + N.val by omega]
    refine a2.append (hv.deref.congr fun c hc => ?_)
    have := byElem_at (a := a) (fun _ => more) 0 hc
    rw [Nat.mul_zero, Nat.zero_add] at this
    rw [this, show N.val + N.val + c = N.val * 2 + c by omega, byElem_at _ _ hc]; rfl
omit C in
theorem third_spec {ρ} (hc : ExtIs L a sd.coin ρ) {o1 o2 u v} (h1 : ExtIs L a o1 u) (h2 : ExtIs L a o2 v) :
    tags.Side.third I sd o1 o2 ⦃ r => ExtIs L a r (third a n x t s ρ u v) ⦄ := by
  obtain ⟨s1, s2, s3, s4⟩ := h.small
  unfold tags.Side.third
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (side_at (a := a) h 1#usize (by simp; omega)) fun _ a1 => spec_bind (Ext.add_spec L a h2 a1) fun _ a2 =>
    spec_bind (Ext.mul_spec L a hn h.square h1 a2) fun _ a3 => spec_bind (side_at (a := a) h 0#usize (by simp; omega)) fun _ a4 =>
    spec_bind (Ext.mul_spec L a hn h.square h2 a4) fun _ a5 => spec_bind (Ext.add_spec L a a3 a5) fun _ a6 =>
    spec_bind (side_at (a := a) h 2#usize (by simp; omega)) fun _ a7 => spec_bind (Ext.add_spec L a a6 a7) fun _ a8 =>
    spec_bind (sums_at (a := a) h 0#usize (by simp)) fun _ a9 => spec_bind (Ext.add_spec L a a8 a9) fun _ b1 =>
    spec_bind (tags_spec hw h.held.deref s1 s4) fun tg b2 => ?_
  rw [Nat.mul_comm] at b2
  refine spec_bind (weighed_spec hn h.square hc b2.deref) fun _ b3 => spec_bind (Ext.sub_spec L a b1 b3) fun _ b4 =>
    spec_bind (side_at (a := a) h 4#usize (by simp; omega)) fun _ b5 => spec_mono (Ext.sub_spec L a b4 b5) fun _ b6 => ?_
  simp only [tagAt_tags] at b6
  exact b6
omit hn hw C in
theorem points_one {step : Usize} (e : step.val = 1) (o : Slice F) : tags.Side.points I sd step o ⦃ r =>
    Holds L (show alloc.vec.Vec F from r.1).val (N.val * 1) (byElem (N := N) a fun _ => first a k t) ∧ r.2 = sd ⦄ := by
  obtain ⟨s1, s2, s3, s4⟩ := h.small
  have l := h.test.1
  have m1 : N.val * k = N.val * (k - 1) + N.val := by rw [← Nat.mul_succ]; congr 1; omega
  unfold tags.Side.points
  rw [if_pos (UScalar.eq_of_val_eq e)]
  simp only [secret_deref, secret_new, bind_tc_ok]
  step as ⟨i, ei⟩
  step as ⟨u, eu, _⟩
  refine spec_bind (to_vec_spec L.clone _) fun v ev => (spec_ok _).2 ⟨?_, rfl⟩
  have ei : i.val = N.val * (k - 1) := by scalar_tac
  have := h.test.drop (N.val * (k - 1)) (by omega)
  rw [show N.val * k - N.val * (k - 1) = N.val * 1 by omega] at this
  show Holds L v.val _ _
  rw [ev, eu, ei]
  refine this.congr fun c hc => ?_
  have b := byElem_at (a := a) (fun _ => first a k t) 0 (show c < N.val by omega)
  rw [Nat.mul_zero, Nat.zero_add] at b
  rw [b, first, tAt, elt, LinearEquiv.apply_symm_apply]
theorem points_two {step : Usize} (e : step.val = 2) {o : Slice F} {no y} (ho : Holds L o.val no y) (hl : N.val ≤ no) {j : ℕ}
    {more : Extension.Root a N.val → Extension.Root a N.val} (hd : j = 0 ∧ sd.dealt.val = [] ∨ j = 1 ∧ sd.dealt.val ≠ [] ∧ ∀ c ρ, ExtIs L a c ρ →
      open.fit_sum I (extension.Ext.Insts.Moulin_coreFieldElement N I) c (Array.to_slice (Std.Array.empty F)) (alloc.vec.Vec.deref sd.dealt) ⦃ v =>
        Holds L (show alloc.vec.Vec F from v).val N.val (byElem (N := N) a fun _ => more ρ) ⦄) : tags.Side.points I sd step o ⦃ r =>
    Holds L (show alloc.vec.Vec F from r.1).val (N.val * (2 + j)) (byElem (N := N) a (second a n x t (more (elt a y 0)) (elt a y 0))) ∧
      ∃ c, r.2 = { sd with coin := c, dealt := alloc.vec.Vec.new F } ∧ ExtIs L a c (elt a y 0) ⦄ := by
  unfold tags.Side.points
  rw [if_neg (by scalar_tac), if_pos (UScalar.eq_of_val_eq e)]
  refine spec_bind (ext_elt (a := a) ho 0#usize (by simpa using hl)) fun c hc => ?_
  replace hc : ExtIs L a c (elt a y 0) := by simpa using hc
  refine spec_bind (second_spec (sd := { sd with coin := c }) hn hw C ⟨h.held, h.test, h.sums, h.key, h.small⟩ hc
    (hd.imp_right fun d => ⟨d.1, d.2.1, d.2.2 c _ hc⟩)) fun r hr => ?_
  simp only [secret_new, bind_tc_ok]
  exact (spec_ok _).2 ⟨hr, c, rfl, hc⟩
omit C in
theorem points_three {step : Usize} (e : step.val = 3) {o : Slice F} {no y} (ho : Holds L o.val no y) (hl : 2 * N.val ≤ no) {ρ}
    (hc : ExtIs L a sd.coin ρ) : tags.Side.points I sd step o ⦃ r =>
    Holds L (show alloc.vec.Vec F from r.1).val (N.val * 1) (byElem (N := N) a fun _ => third a n x t s ρ (elt a y 0) (elt a y N.val)) ∧ r.2 = sd ⦄ := by
  unfold tags.Side.points
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_pos (UScalar.eq_of_val_eq e)]
  simp only [secret_new, bind_tc_ok, Std.lift]
  refine spec_bind (ext_elt (a := a) ho 0#usize (by simp; omega)) fun _ a1 => spec_bind (ext_elt (a := a) ho 1#usize (by simp; omega)) fun _ a2 =>
    spec_bind (third_spec hn hw h hc a1 a2) fun _ a3 => spec_bind (vec_of a3) fun v hv => (spec_ok _).2 ⟨?_, rfl⟩
  simpa using hv
omit C hw in
theorem points_four {step : Usize} (e : step.val = 4) {o : Slice F} {no y} (ho : Holds L o.val no y) (hl : N.val ≤ no) :
    tags.Side.points I sd step o ⦃ r =>
    Holds L (show alloc.vec.Vec F from r.1).val (N.val * 1) (byElem (N := N) a fun _ => fourth a t s (elt a y 0)) ∧ r.2 = sd ⦄ := by
  obtain ⟨s1, s2, s3, s4⟩ := h.small
  unfold tags.Side.points
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac)]
  simp only [secret_new, bind_tc_ok, Std.lift]
  refine spec_bind (ext_elt (a := a) ho 0#usize (by simpa using hl)) fun _ a1 => spec_bind (side_at (a := a) h 3#usize (by simp; omega)) fun _ a2 =>
    spec_bind (Ext.mul_spec L a hn h.square a1 a2) fun _ a3 => spec_bind (side_at (a := a) h 5#usize (by simp; omega)) fun _ a4 =>
    spec_bind (Ext.add_spec L a a3 a4) fun _ a5 => spec_bind (sums_at (a := a) h 1#usize (by simp)) fun _ a6 =>
    spec_bind (Ext.add_spec L a a5 a6) fun _ a7 => spec_bind (vec_of a7) fun v hv => (spec_ok _).2 ⟨?_, rfl⟩
  simpa [fourth] using hv
end Refine.Helped.Tags
