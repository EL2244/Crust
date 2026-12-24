import Refine.LargeEngine.Proof.OnRings.Simple
/-! # The weights of the nodes -/
noncomputable section
namespace Refine.LargeEngine.Calls
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open Proof
open Proof.OnRings

/-- The denominator of the weight of node i among n nodes, over the nodes under t, and the product of the first j denominators. -/
def upTo (ρ : Ring) (t i : ℕ) : Chk ρ := ∏ k ∈ (range t).erase i, (knot ρ i - knot ρ k)
def first (ρ : Ring) (n j : ℕ) : Chk ρ := ∏ i ∈ range j, upTo ρ n i
variable {ρ : Ring}
theorem upTo_succ (t i : ℕ) : upTo ρ (t + 1) i = if t = i then upTo ρ t i else upTo ρ t i * (knot ρ i - knot ρ t) := by
  unfold upTo
  rw [range_add_one]
  split
  · subst_vars; rw [erase_insert (by simp), erase_eq_of_notMem (by simp)]
  · rw [erase_insert_of_ne ‹_›, prod_insert (by simp), mul_comm]
theorem upTo_unit (h : ρ ≠ .Huge) {n i : ℕ} (hn : n ≤ 16) (hi : i < n) : IsUnit (upTo ρ n i) := by
  rw [upTo, IsUnit.prod_iff]
  intro m hm
  rw [mem_erase, mem_range] at hm
  exact knot_unit h (by omega) (by omega) hm.1.symm
theorem first_unit (h : ρ ≠ .Huge) {n j : ℕ} (hn : n ≤ 16) (hj : j ≤ n) : IsUnit (first ρ n j) := by
  rw [first, IsUnit.prod_iff]
  exact fun m hm => upTo_unit h hn (by have := mem_range.1 hm; omega)
theorem first_succ (n j : ℕ) : first ρ n (j + 1) = first ρ n j * upTo ρ n j := prod_range_succ ..
theorem first_Q (n j : ℕ) : ∃ v : ℤ, first .Q n j = v :=
  ⟨∏ i ∈ range j, ∏ k ∈ (range n).erase i, ((i : ℤ) - k), by push_cast; rfl⟩
theorem basisAt_eq (n : ℕ) (x : Chk ρ) : basisAt ρ n x = (List.range n).map fun i =>
    Ring.inverse (upTo ρ n i) * ((∏ k ∈ range i, (x - knot ρ k)) * ∏ k ∈ Ico (i + 1) n, (x - knot ρ k)) := by
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  have get (k : ℕ) (hk : k < n) : ((List.range n).map (knot ρ)).getD k 0 = knot ρ k := by simp [hk]
  rw [weightAt_eq _ _ (by simpa using hi), List.length_map, List.length_range, upTo, get i hi]
  congr 2
  · exact prod_congr rfl fun k hk => by rw [get k (mem_range.1 (mem_of_mem_erase hk))]
  · exact prod_congr rfl fun k hk => by rw [get k ((mem_range.1 hk).trans hi)]
  · exact prod_congr rfl fun k hk => by rw [get k (mem_Ico.1 hk).2]
/-- The inverses of the denominators of n nodes. -/
def Denominators {L T S G U R : Type} (I : Sight ρ L T S G U R) (n : ℕ) (l : List L) : Prop :=
  n ≤ 15 ∧ Lists I.one l n fun i => Ring.inverse (upTo ρ n i)

variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty))
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
include K

theorem basis_after (n : Usize) (hn : n.val ≤ 15) (a : L) (x : Chk ρ) (ha : I.one a x) (v : alloc.vec.Vec L)
    (hv : Lists I.one v.val (n.val + 1) fun _ => 1) : check.ring.basis_loop0 C ⟨0#usize, n⟩ a n v ⦃ r =>
      Lists I.one r.val (n.val + 1) fun j => ∏ k ∈ Ico j n.val, (x - knot ρ k) ⦄ := by
  unfold check.ring.basis_loop0
  refine index_loop _ (fun t (r : alloc.vec.Vec L) => Lists I.one r.val (n.val + 1) fun j =>
    if n.val - t ≤ j then ∏ k ∈ Ico j n.val, (x - knot ρ k) else 1) _ _ _ _ (by simp) (hv.congr fun j _ => ?_) ?_ ?_
  · split
    · rw [Ico_eq_empty (by simp at *; omega), prod_empty]
    · rfl
  · rintro k it it' o hk e h
    have l := h.1
    simp only [check.ring.basis_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨t, ht⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with Check.node_spec C i2 (by omega) as ⟨t1, ht1⟩
    step with minus_spec C a t1 _ _ ha ht1 as ⟨t2, ht2⟩
    step with Check.times_spec C t t2 _ _ (h.get ht) ht2 as ⟨t3, ht3⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, ?_⟩
    simp only [hback, alloc.vec.Vec.set_val_eq]
    refine (h.set i4.val ht3).congr fun j hj => ?_
    split
    · rw [if_pos (by omega), if_pos (by omega), show i.val = j + 1 by omega, show i2.val = j by omega,
        prod_eq_prod_Ico_succ_bot (by omega : j < n.val), mul_comm]
    · exact if_congr (by omega) rfl rfl
  · rintro it it' o e h
    simp only [check.ring.basis_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h.congr fun j _ => if_pos (by omega)⟩

theorem basis_of (below : Slice L) (w : ℕ → Chk ρ) (n : ℕ) (hn : n ≤ 15) (hb : Lists I.one below.val n w) (a : L) (x : Chk ρ) (ha : I.one a x) :
    check.ring.basis C below a ⦃ r => Lists I.one r.val n fun i =>
      w i * ((∏ k ∈ range i, (x - knot ρ k)) * ∏ k ∈ Ico (i + 1) n, (x - knot ρ k)) ⦄ := by
  obtain rfl : below.len.val = n := hb.1
  have l : below.val.length = below.len.val := rfl
  unfold check.ring.basis check.ring.basis_loop1
  step with Check.node_spec C 1#usize (by simp) as ⟨t, ht⟩
  step as ⟨i1, hi1⟩
  step with Check.ones_spec C t i1 as ⟨v, hv⟩
  have one : knot ρ (1#usize).val = 1 := knot_one ρ
  step with basis_after C below.len hn a x ha v (by rw [hv, hi1]; exact one ▸ Lists.same ht _) as ⟨af, haf⟩
  step with Check.node_spec C 1#usize (by simp) as ⟨b, hb'⟩
  refine index_loop _ (fun t (r : alloc.vec.Vec L × L) => (Lists I.one r.1.val t fun i =>
      w i * ((∏ k ∈ range i, (x - knot ρ k)) * ∏ k ∈ Ico (i + 1) below.len.val, (x - knot ρ k))) ∧
    I.one r.2 (∏ k ∈ range t, (x - knot ρ k))) _ _ _ _ (by simp) ⟨⟨by simp, fun j hj => by simp at hj⟩, by simpa [knot_one] using hb'⟩ ?_ ?_
  · rintro i it it' ⟨o, b⟩ hi e ⟨h, h'⟩
    have l1 := h.1
    have l2 := haf.1
    dsimp only at l1 h h'
    simp only [check.ring.basis_loop1.body, e, bind_tc_ok]
    step as ⟨t0, ht0⟩
    step as ⟨i2, hi2⟩
    step as ⟨t1, ht1⟩
    step with Check.times_spec C b t1 _ _ h' (haf.get ht1) as ⟨t2, ht2⟩
    step with Check.times_spec C t0 t2 _ _ (hb.get ht0) ht2 as ⟨t3, ht3⟩
    step as ⟨o', ho'⟩
    step with Check.node_spec C i (by omega) as ⟨t4, ht4⟩
    step with minus_spec C a t4 _ _ ha ht4 as ⟨t5, ht5⟩
    step with Check.times_spec C b t5 _ _ h' ht5 as ⟨b', hb'⟩
    exact ⟨_, rfl, ho' ▸ h.push (hi2 ▸ ht3), by rwa [prod_range_succ]⟩
  · rintro it it' ⟨o, b⟩ e ⟨h, -⟩
    simp only [check.ring.basis_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

@[step] theorem basis_spec (below : Slice L) (a : L) (n : ℕ) (x : Chk ρ) (hb : Denominators I n below.val) (ha : I.one a x) :
    check.ring.basis C below a ⦃ r => List.Forall₂ I.one r.val (basisAt ρ n x) ⦄ :=
  spec_mono (basis_of C below _ n hb.1 hb.2 a x ha) fun _ h => basisAt_eq n x ▸ h.forall₂

theorem denominators_inner (n i : Usize) (hn : n.val ≤ 15) (hi : i.val < n.val) (v : alloc.vec.Vec L) (f : ℕ → Chk ρ)
    (hv : Lists I.one v.val n.val f) : check.ring.denominators_loop0_loop0 C ⟨0#usize, n⟩ v i ⦃ r =>
      Lists I.one r.val n.val fun j => if j = i.val then f j * upTo ρ n.val j else f j ⦄ := by
  unfold check.ring.denominators_loop0_loop0
  refine index_loop _ (fun t (r : alloc.vec.Vec L) => Lists I.one r.val n.val fun j => if j = i.val then f j * upTo ρ t j else f j)
    _ _ _ _ (by simp) (hv.congr fun j _ => by simp [upTo]) ?_ ?_
  · rintro m it it' o hm e h
    have l := h.1
    simp only [check.ring.denominators_loop0_loop0.body, e, bind_tc_ok, uncurry]
    split
    · have c : m.val ≠ i.val := by scalar_tac
      step as ⟨t, ht⟩
      step with Check.node_spec C i (by omega) as ⟨t1, ht1⟩
      step with Check.node_spec C m (by omega) as ⟨t2, ht2⟩
      step with minus_spec C t1 t2 _ _ ht1 ht2 as ⟨t3, ht3⟩
      step with Check.times_spec C t t3 _ _ (h.get ht) ht3 as ⟨t4, ht4⟩
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, ?_⟩
      simp only [hback, alloc.vec.Vec.set_val_eq]
      refine (h.set i.val ht4).congr fun j hj => ?_
      split
      · subst j; rw [if_true, upTo_succ, if_neg c, mul_assoc]
      · rfl
    · have c : m.val = i.val := by scalar_tac
      refine ⟨_, rfl, h.congr fun j _ => ?_⟩
      split
      · subst j; rw [upTo_succ, if_pos c]
      · rfl
  · rintro it it' o e h
    simp only [check.ring.denominators_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem denominators_first (n : Usize) (hn : n.val ≤ 15) (v b : alloc.vec.Vec L) (hv : Lists I.one v.val n.val fun _ => 1)
    (hb : Lists I.one b.val (n.val + 1) fun _ => 1) : check.ring.denominators_loop0 C ⟨0#usize, n⟩ n v b ⦃ v' b' =>
      Lists I.one v'.val n.val (upTo ρ n.val) ∧ Lists I.one b'.val (n.val + 1) (first ρ n.val) ⦄ := by
  unfold check.ring.denominators_loop0
  refine index_loop _ (fun t (r : alloc.vec.Vec L × alloc.vec.Vec L) =>
    (Lists I.one r.1.val n.val fun j => if j < t then upTo ρ n.val j else 1) ∧
    Lists I.one r.2.val (n.val + 1) fun j => if j ≤ t then first ρ n.val j else 1) _ _ _ _ (by simp)
    ⟨hv.congr fun j _ => by simp, hb.congr fun j _ => ?_⟩ ?_ ?_
  · split
    · rw [show j = 0 by simp_all, first, prod_range_zero]
    · rfl
  · rintro i it it' ⟨o, f⟩ hi e ⟨h, h'⟩
    have l := h'.1
    dsimp only at l h h'
    simp only [check.ring.denominators_loop0.body, e, bind_tc_ok]
    step with denominators_inner C n i hn hi o _ h as ⟨o', ho'⟩
    have l' := ho'.1
    step as ⟨t, ht⟩
    step as ⟨t1, ht1⟩
    step with Check.times_spec C t t1 _ _ (h'.get ht) (ho'.get ht1) as ⟨t2, ht2⟩
    step as ⟨i1, hi1⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, ho'.congr fun j _ => ?_, ?_⟩
    · rcases lt_trichotomy j i.val with c | c | c
      · simp [c, c.ne, Nat.lt_succ_of_lt c]
      · simp [c]
      · simp [c.ne', c.not_gt, show ¬ j < i.val + 1 by omega]
    · simp only [hback, alloc.vec.Vec.set_val_eq]
      refine (h'.set i1.val ht2).congr fun j hj => ?_
      split
      · rw [show j = i.val + 1 by omega]; simp [first_succ]
      · exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨o, f⟩ e ⟨h, h'⟩
    simp only [check.ring.denominators_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h.congr fun j hj => if_pos hj, h'.congr fun j hj => if_pos (by omega)⟩

@[step] theorem denominators_spec (n : Usize) (hn : n.val ≤ 15) : check.ring.denominators C n ⦃ d => Denominators I n.val d.val ⦄ := by
  have one : knot ρ (1#usize).val = 1 := knot_one ρ
  unfold check.ring.denominators check.ring.denominators_loop1
  step with Check.node_spec C 1#usize (by simp) as ⟨t, ht⟩
  step with Check.ones_spec C t n as ⟨v, hv⟩
  step with Check.node_spec C 1#usize (by simp) as ⟨t1, ht1⟩
  step as ⟨i, hi⟩
  step with Check.ones_spec C t1 i as ⟨b, hb⟩
  step with denominators_first C n hn v b (by rw [hv]; exact one ▸ Lists.same ht _) (by rw [hb, hi]; exact one ▸ Lists.same ht1 _)
    as ⟨o, f, ho, hf⟩
  have lf := hf.1
  step as ⟨t2, ht2⟩
  step with Check.invert_spec C t2 _ (hf.get ht2) (first_unit K.computes (by omega) le_rfl) (fun q => by subst q; exact first_Q _ _)
    as ⟨rest, hrest⟩
  refine index_loop _ (fun k (r : alloc.vec.Vec L × L) =>
    (Lists I.one r.1.val n.val fun j => if n.val - k ≤ j then Ring.inverse (upTo ρ n.val j) else upTo ρ n.val j) ∧
    I.one r.2 (Ring.inverse (first ρ n.val (n.val - k)))) _ _ _ _ (by simp)
    ⟨ho.congr fun j hj => (if_neg (by simp; omega)).symm, hrest⟩ ?_ ?_
  · rintro k it it' ⟨o, r⟩ hk e ⟨h, h'⟩
    have l := h.1
    dsimp only at l h h'
    simp only [check.ring.denominators_loop1.body, e, bind_tc_ok]
    step as ⟨i0, hi0⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨own, hown⟩
    step as ⟨u, hu⟩
    step with Check.times_spec C r u _ _ h' (hf.get hu) as ⟨u1, hu1⟩
    step as ⟨_, back, _, hback⟩
    step with Check.times_spec C r own _ _ h' (h.get hown) as ⟨r', hr'⟩
    have e1 : n.val - k.val = i1.val + 1 := by omega
    have a := first_unit K.computes (n := n.val) (j := i1.val) (by omega) (by omega)
    have c := upTo_unit K.computes (n := n.val) (i := i1.val) (by omega) (by omega)
    rw [e1, first_succ, Ring.mul_inverse_rev] at hu1 hr'
    rw [mul_assoc, Ring.inverse_mul_cancel _ a, mul_one] at hu1
    rw [if_neg (by omega), show i3.val = i1.val by omega, mul_right_comm, Ring.inverse_mul_cancel _ c, one_mul] at hr'
    refine ⟨_, rfl, ?_, by rwa [show n.val - (k.val + 1) = i1.val by omega]⟩
    simp only [hback, alloc.vec.Vec.set_val_eq]
    refine (h.set i1.val hu1).congr fun j hj => ?_
    split
    · subst j; rw [if_pos (by omega)]
    · exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨o, r⟩ e ⟨h, -⟩
    simp only [check.ring.denominators_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, hn, h.congr fun j hj => if_pos (by omega)⟩

end Refine.LargeEngine.Calls
