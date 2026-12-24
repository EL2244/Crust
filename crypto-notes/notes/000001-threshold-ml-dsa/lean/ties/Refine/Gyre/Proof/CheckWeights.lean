import Refine.Gyre.Proof.CheckAlg
import Refine.Gyre.Proof.Field
/-! # Weights, extensions and folds of vectors -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Finset
open _root_.Gyre _root_.Gyre.Engine

theorem cast_is {j : Usize} (h : j.val < 2 ^ 22) : Is (UScalar.cast .U32 j) (j.val : Fq) :=
  is_lit _ _ (by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)) (by unfold q; omega)
/-- Row `u` of the table holds the weights at `16 + u`. -/
def Table (t : Array Word16 15#usize) : Prop := Row t.val 15 fun u k => lw (16 + u) k.val
theorem table_spec [gyre.Ext] : check.extension ⦃ t => Table t ⦄ := by
  unfold check.extension check.extension_loop
  refine spec_mono (fill_loop _ (fun u a => ExtIs a fun k => lw (16 + u) k.val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro u it it' x _ hu e _ _
    have hu' : u.val < 15 := by simpa using hu
    simp only [check.extension_loop.body, e, bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    step as ⟨s, back', hs, hb'⟩
    simp only [lift, bind_tc_ok]
    have hc : (UScalar.cast .U32 u).val = u.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨i, hi⟩
    refine spec_bind (weights_spec _ i (by decide) (by decide) (by unfold q; omega) (by decide)) fun v hv => ?_
    have hl := hv.length
    step as ⟨s3, hs3⟩
    · have := a.property; simp_all
    refine ⟨back' s3, ?_, by rw [hb]⟩
    have e16 : nats (Array.make 16#usize [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32, 8#u32, 9#u32,
      10#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32]).to_slice.val = List.range 16 := by decide
    rw [e16, show i.val = 16 + u.val by omega] at hv
    rw [e16] at hl
    unfold ExtIs
    rw [hb', hs3, Array.from_slice_val _ _ (by simpa using hl), deref_val]
    convert hv using 1
    exact List.ext_getElem (by simp) fun i _ _ => by rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]; rfl
  · intro it it' x e
    simp [check.extension_loop.body, e]
  · rintro r ⟨h, -⟩
    exact ⟨by simpa using r.property, fun u hu => h u (Nat.zero_le _) (by simpa using hu)⟩

theorem weights_below_spec [gyre.Ext] (n j : Usize) (hn : n.val < 2 ^ 22) (hj : j.val < n.val) :
    check.weights_at_loop1_loop0 ⟨0#usize, n⟩ j 1#u32 ⦃ b => Is b (∏ i ∈ (range n.val).erase j.val, ((j.val : Fq) - i)) ⦄ := by
  unfold check.weights_at_loop1_loop0
  refine index_loop _ (fun k b => Is b (∏ i ∈ (range k).erase j.val, ((j.val : Fq) - i))) _ _ _ _ (by simp)
    (by simpa using is_one) ?_ ?_
  · rintro i it it' b hi e hb
    simp only [check.weights_at_loop1_loop0.body, e, bind_tc_ok]
    show (if (i != j) = true then _ else _ : Result _) ⦃ _ ⦄
    split
    · rename_i c
      have c' : i.val ≠ j.val := fun h => by simp [UScalar.eq_of_val_eq h] at c
      simp only [lift, bind_tc_ok]
      refine spec_bind (sub_is (cast_is (by omega)) (cast_is (by omega))) fun d hd => spec_bind (mul_is hb hd) fun b' hb' =>
        (spec_ok _).2 ⟨_, rfl, hb'.of_eq ?_⟩
      rw [range_add_one, erase_insert_of_ne c', prod_insert (by simp), mul_comm]
    · rename_i c
      have c' : i.val = j.val := by simpa [UScalar.eq_equiv] using c
      refine (spec_ok _).2 ⟨_, rfl, hb.of_eq ?_⟩
      rw [range_add_one, ← c', erase_insert (by simp), erase_eq_of_notMem (by simp)]
  · rintro it it' b e hb
    simp only [check.weights_at_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hb⟩
/-- The element with the given value in the field. -/
def ofK (x : K) : Engine.Ext Fq := toK.symm x
@[simp] theorem ev_ofK (x : K) : (ofK x).ev = x := ev_toK_symm x
theorem weights_at_spec [gyre.Ext] {r : Word16} {ρ : Engine.Ext Fq} (hr : ExtIs r ρ) (n : Usize) (hn : n.val < 2 ^ 22) :
    check.weights_at r n ⦃ w => Row w.val n.val fun j => lagrange n.val j ρ ⦄ := by
  unfold check.weights_at check.weights_at_loop0 check.weights_at_loop1
  let P (j : ℕ) : Engine.Ext Fq := ofK (∏ i ∈ range j, (ρ.ev - i))
  let S (k : ℕ) : Engine.Ext Fq := ofK (∏ i ∈ Ico (n.val - k) n.val, (ρ.ev - i))
  refine spec_bind (constant_spec is_one) fun b hb => ?_
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec Word16 × Word16) => Row s.1.val k P ∧ ExtIs s.2 (P k))
    (fun s => Row s.val n.val P) _ _ _ (by simp) ⟨⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      hb.of_eq (Engine.Ext.ev_injective (by simp [P]))⟩ ?_ ?_) fun o ho => ?_
  · rintro j it it' ⟨o, b⟩ hj e ⟨h1, h2⟩
    simp only [check.weights_at_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (row_push h1 h2 (by omega)) fun o' ho' => spec_bind (constant_spec (cast_is (by omega))) fun c hc =>
      spec_bind (minus_spec hr hc) fun d hd => spec_bind (times_spec h2 hd) fun b' hb' =>
      (spec_ok _).2 ⟨_, rfl, ho', hb'.of_eq (Engine.Ext.ev_injective ?_)⟩
    simp [P, prod_range_succ]
  · rintro it it' ⟨o, b⟩ e ⟨h1, -⟩
    simp only [check.weights_at_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
  refine spec_bind (constant_spec is_one) fun a ha => ?_
  refine index_loop _ (fun k (s : alloc.vec.Vec Word16 × Word16) =>
      Row s.1.val n.val (fun j => if j + k < n.val then P j else lagrange n.val j ρ) ∧ ExtIs s.2 (S k)) _ _ _ _ (by simp)
    ⟨ho.congr fun j hj => (if_pos (by simpa using hj)).symm, ha.of_eq (Engine.Ext.ev_injective (by simp [S]))⟩ ?_ ?_
  · rintro k it it' ⟨o, a⟩ hk e ⟨h1, h2⟩
    simp only [check.weights_at_loop1.body, e, bind_tc_ok, lift]
    dsimp only at h1 h2
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    have ej : j.val + k.val + 1 = n.val := by scalar_tac
    refine spec_bind (weights_below_spec n j hn (by omega)) fun bl hbl => spec_bind (inverse_is hbl) fun iv hiv =>
      spec_bind (row_vec h1 rfl (by omega)) fun x hx => spec_bind (times_spec hx h2) fun y hy =>
      spec_bind (scaled_spec hiv hy) fun z hz => ?_
    have := h1.1
    step as ⟨w, back, _, eb⟩
    refine spec_bind (constant_spec (cast_is (by omega))) fun c hc => spec_bind (minus_spec hr hc) fun d hd =>
      spec_bind (times_spec h2 hd) fun a' ha' => (spec_ok _).2 ⟨_, rfl, ?_, ha'.of_eq (Engine.Ext.ev_injective ?_)⟩
    · rw [eb]
      show Row (o.set j z).val _ _
      rw [alloc.vec.Vec.set_val_eq]
      refine h1.set (hz.of_eq (Engine.Ext.ev_injective ?_)) fun i _ hi => if_congr (by omega) rfl rfl
      rw [if_pos (by omega), if_neg (by omega), ev_lagrange, prod_mul_distrib, prod_inv_distrib]
      have split : (range n.val).erase j.val = range j.val ∪ Ico (n.val - k.val) n.val := by
        ext i; simp; omega
      have dis : Disjoint (range j.val) (Ico (n.val - k.val) n.val) := by
        rw [disjoint_left]; intro i h1 h2; simp at h1 h2; omega
      simp only [Engine.Ext.ev_smul, Engine.Ext.ev_mul, P, S, ev_ofK, map_inv₀, map_prod, map_sub, map_natCast]
      rw [show ∏ i ∈ (range n.val).erase j.val, (ρ.ev - (i : K)) = _ from split ▸ prod_union dis]
    · have e1 : n.val - (k.val + 1) = j.val := by omega
      have e2 : n.val - k.val = j.val + 1 := by omega
      simp only [S, Engine.Ext.ev_mul, ev_ofK, Engine.Ext.ev_sub, Engine.Ext.ev_of, map_natCast, e1, e2]
      rw [prod_eq_prod_Ico_succ_bot (show j.val < n.val by omega), mul_comm]
  · rintro it it' ⟨o, a⟩ e ⟨h1, -⟩
    simp only [check.weights_at_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.congr fun j hj => if_neg (by omega)⟩

theorem weigh_spec [gyre.Ext] {w : Slice Word16} {W : ℕ → Engine.Ext Fq} (hw : Row w.val 16 W) {v : Slice U32} {n : ℕ} {f : ℕ → Fq}
    (hv : Reads v.val n f) {a : Usize} (ha : a.val + 16 ≤ n) :
    check.weigh w v a ⦃ r => ExtIs r (∑ j ∈ range 16, f (a.val + j) • W j) ⦄ := by
  unfold check.weigh check.weigh_loop
  have := hv.1
  refine spec_bind (index_loop _ (fun k s => Acc s (∑ j ∈ range k, f (a.val + j) • W j) (k * 2 ^ 46))
    (fun s => Acc s (∑ j ∈ range 16, f (a.val + j) • W j) (16 * 2 ^ 46)) _ _ _ (by simp) (by simpa using acc_zero) ?_ ?_)
    fun s hs => acc_settle hs (by norm_num)
  · rintro j it it' s hj e hs
    have hj' : j.val < 16 := by simpa using hj
    simp only [check.weigh_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    exact spec_bind (read_slice hv hi (by omega)) fun x hx => spec_bind (row_slice hw rfl hj') fun y hy =>
      spec_bind (acc_gather hs hx hy (by omega)) fun s' hs' =>
      (spec_ok _).2 ⟨_, rfl, hs'.mono (sum_range_succ _ _).symm (by omega)⟩
  · rintro it it' s e hs
    simp only [check.weigh_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩

theorem fill_spec [gyre.Ext] {v : field.Shares} {n : ℕ} {f : ℕ → Fq} (h : Has v.val n f) (h0 : ∀ i, n ≤ i → f i = 0) (hn : n < 2 ^ 30) :
    check.fill v ⦃ r => Has r.val (16 * ((n + 15) / 16)) f ⦄ := by
  unfold check.fill check.fill_loop
  refine spec_bind (loop.spec_decr_nat (fun s : field.Shares => 16 * ((n + 15) / 16) - s.val.length)
    (fun s => ∃ k, n ≤ k ∧ k ≤ 16 * ((n + 15) / 16) ∧ Has s.val k f) (fun r => Has r.val (16 * ((n + 15) / 16)) f) _ _ ?_
    ⟨n, le_rfl, by omega, h⟩) fun r hr => (spec_ok _).2 hr
  rintro s ⟨k, h1, h2, h3⟩
  have hl := h3.1
  show check.fill_loop.body s ⦃ _ ⦄
  unfold check.fill_loop.body
  step as ⟨i, hi⟩
  have hi' : i.val = k % 16 := by simpa [hl] using hi
  split
  · rename_i c
    have c' : k % 16 ≠ 0 := fun e => by simp [UScalar.eq_equiv, hi', e] at c
    refine spec_bind (push_has h3 (is_zero.of_eq (h0 k h1).symm) (by omega)) fun s' hs' => (spec_ok _).2 ?_
    exact ⟨⟨k + 1, by omega, by omega, hs'⟩, by have := hs'.1; omega⟩
  · rename_i c
    have c' : k % 16 = 0 := by simpa [UScalar.eq_equiv, hi'] using c
    exact (spec_ok _).2 ((show k = 16 * ((n + 15) / 16) by omega) ▸ h3)

theorem fold_wide_spec [gyre.Ext] {v w : Slice Word16} {m : ℕ} {V : ℕ → Engine.Ext Fq} {ρ : Engine.Ext Fq} (hv : Row v.val m V)
    (h0 : ∀ i, m ≤ i → V i = 0) (hm : m < 2 ^ 30) (hw : Row w.val 16 fun j => lagrange 16 j ρ) :
    check.fold_wide v w ⦃ r => Row r.val ((m + 15) / 16) (at16 V ρ) ⦄ := by
  unfold check.fold_wide check.fold_wide_loop0
  have hl := hv.1
  have big := usize_big
  step as ⟨i1, h1⟩
  step as ⟨n, hn⟩
  have en : n.val = (m + 15) / 16 := by simp [hn, hl]
  refine index_loop _ (fun k (o : alloc.vec.Vec Word16) => Row o.val k (at16 V ρ)) _ _ _ _ (by simp)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro s it it' o hs e ho
    simp only [check.fold_wide_loop0.body, check.fold_wide_loop0_loop0, e, bind_tc_ok]
    refine spec_bind (index_loop _ (fun k a => ExtIs a (∑ j ∈ range k, (lagrange 16 j ρ).act (V (j + 16 * s.val))))
      (fun a => ExtIs a (at16 V ρ s.val)) _ _ _ (by simp) (by simpa using zero_is) ?_ ?_) fun a ha =>
      spec_bind (row_push ho ha (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'⟩
    · rintro j it2 it2' a hj e2 ha
      have hj' : j.val < 16 := by simpa using hj
      simp only [check.fold_wide_loop0_loop0.body, e2, bind_tc_ok]
      step as ⟨p, hp⟩
      step as ⟨p1, hp1⟩
      split
      · rename_i c
        have c' : p1.val < m := by scalar_tac
        refine spec_bind (row_slice hw rfl hj') fun x hx => ?_
        step as ⟨p2, hp2⟩
        step as ⟨p3, hp3⟩
        exact spec_bind (row_slice hv (k := j.val + 16 * s.val) (by omega) (by omega)) fun y hy => spec_bind (times_spec hx hy)
          fun z hz => spec_bind (plus_spec ha hz) fun a' ha' => (spec_ok _).2 ⟨_, rfl, ha'.of_eq (sum_range_succ _ _).symm⟩
      · rename_i c
        have c' : m ≤ p1.val := by scalar_tac
        refine (spec_ok _).2 ⟨_, rfl, ha.of_eq (Engine.Ext.ev_injective ?_)⟩
        rw [sum_range_succ, h0 (j.val + 16 * s.val) (by omega), Engine.Ext.ev_add, Engine.Ext.ev_act, Engine.Ext.ev_zero, mul_zero,
          add_zero]
    · rintro it2 it2' a e2 ha
      simp only [check.fold_wide_loop0_loop0.body, e2, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ha⟩
  · rintro it it' o e ho
    simp only [check.fold_wide_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, en ▸ ho⟩
end Refine.Gyre
