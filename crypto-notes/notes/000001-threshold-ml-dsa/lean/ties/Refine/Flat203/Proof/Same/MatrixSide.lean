-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Same.KeySide
/-! # The sums over the pairs of the keys -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Finset Refine.Flat Rust aggregate_flat_verify_203
open Aggregate.Flat (Digested eqR)

theorem DEGREE_val : matrix.DEGREE.val = 4096 := by simp [matrix.DEGREE]
theorem PLACES_val : sides.plain.PLACES.val = 256 := by simp [sides.plain.PLACES]

theorem squared_spec {a : fp.Fp} {x : Fp} (ha : IsG a x) (k : Usize) : weights.plain.squared a k ⦃ r => IsG r (x ^ 2 ^ k.val) ⦄ := by
  unfold weights.plain.squared weights.plain.squared_loop
  refine index_loop _ (fun n s => IsG s (x ^ 2 ^ n)) _ _ _ _ (by simp) (by simpa using ha) ?_ ?_
  · intro i it it' s _ e hs
    simp only [weights.plain.squared_loop.body, e, bind_tc_ok]
    step with fp_mul_spec hs hs as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [pow_succ 2, mul_two, pow_add]; exact hy⟩
  · intro it it' s e hs
    simp only [weights.plain.squared_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

theorem shift_table_spec {q : ℕ → Fp} {a : fp.Fp} {x : Fp} (y : Slice fp.Fp) (hy : Pt IsG y.val 12 q) (ha : IsG a x) :
    weights.plain.shift_table y a ⦃ r => Pt IsG r.val 4096 (shiftW x (eqR 12 q)) ⦄ := by
  unfold weights.plain.shift_table weights.plain.shift_table_loop
  step with fp_eq_table_spec y hy (by omega) as ⟨eq, he⟩
  step with squared_spec ha 12#usize as ⟨f, hf⟩
  step with fp_ONE_spec as ⟨f1, h1⟩
  step with fp_add_spec hf h1 as ⟨wrap, hw⟩
  step with power_sum_spec y hy ha as ⟨next, hn⟩
  refine index_loop _ (fun n (s : alloc.vec.Vec fp.Fp × fp.Fp) => Pt IsG s.1.val n (shiftW x (eqR 12 q)) ∧
    IsG s.2 (shiftW x (eqR 12 q) n)) _ _ _ _ (by simp) ⟨Pt.nil, ⟨hn.1.trans (shiftW_zero x _).symm, hn.2⟩⟩ ?_ ?_
  · rintro t it it' ⟨tb, nx⟩ ht e ⟨h2, h3⟩
    have hD := DEGREE_val
    rw [hD] at ht
    have := he.1
    have := h2.1
    have := usize_big
    dsimp only at *
    simp only [weights.plain.shift_table_loop.body, e, bind_tc_ok]
    step as ⟨tb', hb⟩
    step with fp_mul_spec ha h3 as ⟨g, hg⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨u, hu⟩
    have hu' : IsG u (eqR 12 q i1.val) := hu ▸ he.get (by omega)
    step with fp_mul_spec hw hu' as ⟨g2, hg2⟩
    step with fp_sub_spec hg hg2 as ⟨g3, hg3⟩
    refine ⟨_, rfl, hb ▸ (h2.push h3).congr fun j _ => by rw [Function.update_eq_self], ?_⟩
    rw [shiftW_succ _ _ ht, show 4095 - t.val = i1.val by omega]
    exact hg3
  · rintro it it' ⟨tb, nx⟩ e ⟨h2, -⟩
    simp only [weights.plain.shift_table_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by rwa [DEGREE_val] at h2⟩

/-- An unreduced sum of 2 c products at most, which stands for y. -/
def WideIs (c : ℕ) (s : SumP) (y : Fp) : Prop := (∀ t < dp, s.val[t]!.val ≤ c * 2 ^ 83) ∧ B.of (fun t => s.val[t]!.val) = y

theorem WideIs.zero : WideIs 0 (Array.repeat _ 0#u128) 0 := by
  have h (t : ℕ) : ((Array.repeat _ 0#u128 : SumP).val[t]!).val = 0 := by
    rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  exact ⟨fun t _ => (h t).le, by simp only [h, Aggregate.Flat.Ext.of, Nat.cast_zero, zero_mul, sum_const_zero]⟩

theorem product_le {a b : ℕ} (ha : a < Aggregate.Flat.p) (hb : b < Aggregate.Flat.p) : a * b ≤ 2 ^ 82 :=
  (Nat.mul_le_mul ha.le hb.le).trans (by decide)

theorem add_pair_spec {c : ℕ} {s : SumP} {y z z' : Fp} {w v : fp.Fp} (h : WideIs c s y) (hc : c < 2 ^ 20) (a b : U64)
    (ha : a.val < Aggregate.Flat.p) (hb : b.val < Aggregate.Flat.p) (hw : IsG w z) (hv : IsG v z') :
    sides.plain.add_pair s a w b v ⦃ r => WideIs (c + 1) r (y + (a.val * z + b.val * z')) ⦄ := by
  unfold sides.plain.add_pair sides.plain.add_pair_loop
  refine WP.spec_mono (index_loop _ (fun k (o : SumP × fp.Fp × fp.Fp) => w = o.2.1 ∧ v = o.2.2 ∧ ∀ t < dp,
    o.1.val[t]!.val = s.val[t]!.val + if t < k then a.val * w.val[t]!.val + b.val * v.val[t]!.val else 0)
    (fun r => ∀ t < dp, r.val[t]!.val = s.val[t]!.val + (a.val * w.val[t]!.val + b.val * v.val[t]!.val)) _ _ _ (by simp)
    ⟨rfl, rfl, by simp⟩ ?_ ?_) fun r hr => ⟨fun t ht => ?_, ?_⟩
  · rintro t it it' ⟨o, _, _⟩ ht e ⟨rfl, rfl, ho⟩
    rw [fp_DEGREE] at ht
    dsimp only at ho
    simp only [sides.plain.add_pair_loop.body, e, bind_tc_ok]
    have hl := SumP_length o
    have p1 := product_le ha (hw.2 _ ht)
    have p2 := product_le hb (hv.2 _ ht)
    have hs : s.val[t.val]!.val ≤ 2 ^ 20 * 2 ^ 83 := (h.1 _ ht).trans (Nat.mul_le_mul_right _ hc.le)
    have h0 := ho _ ht
    rw [if_neg (lt_irrefl _), add_zero] at h0
    step as ⟨i, hi⟩
    step with Fp_index w t ht as ⟨u, hu⟩
    subst hu
    step as ⟨i2, hi2⟩
    have e1 : i.val = a.val := by rw [hi]; simp
    have e2 : i2.val = w.val[t.val]!.val := by rw [hi2]; simp
    have h5 : i.val * i2.val ≤ 2 ^ 82 := by rw [e1, e2]; exact p1
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step with Fp_index v t ht as ⟨u, hu⟩
    subst hu
    step as ⟨i6, hi6⟩
    have e4 : i4.val = b.val := by rw [hi4]; simp
    have e6 : i6.val = v.val[t.val]!.val := by rw [hi6]; simp
    have h6 : i4.val * i6.val ≤ 2 ^ 82 := by rw [e4, e6]; exact p2
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    have e9 : i9.val = s.val[t.val]!.val := by rw [hi9, ← h0, getElem!_pos]
    step as ⟨i10, hi10⟩
    step as ⟨a1, ha1⟩
    refine ⟨_, rfl, rfl, rfl, fun j hj => ?_⟩
    show a1.val[j]!.val = _
    rw [ha1, Array.set_val_eq, set_get (by omega)]
    split
    · subst j; rw [if_pos (by omega), hi10, e9, hi8, hi3, hi7, e1, e2, e4, e6]
    · rw [ho j hj]; congr 1; split <;> split <;> first | rfl | omega
  · rintro it it' ⟨o, _, _⟩ e ⟨rfl, rfl, ho⟩
    rw [fp_DEGREE] at ho
    simp only [sides.plain.add_pair_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, fun t ht => by rw [ho t ht, if_pos ht]⟩
  · have := h.1 t ht
    have p1 := product_le ha (hw.2 _ ht)
    have p2 := product_le hb (hv.2 _ ht)
    rw [hr t ht, add_mul]; omega
  · rw [← h.2, ← hw.1, ← hv.1, mul_comm, mul_comm (b.val : Fp), toG, toG,
      ← of_scale (u := fun t => a.val * w.val[t]!.val) fun t _ => by push_cast; ring,
      ← of_scale (u := fun t => b.val * v.val[t]!.val) fun t _ => by push_cast; ring,
      ← of_add (u := fun t => a.val * w.val[t]!.val + b.val * v.val[t]!.val) fun t _ => by push_cast; rfl]
    exact of_add fun t ht => by rw [hr t ht]; push_cast; rfl

theorem narrowed_spec {c : ℕ} {s : SumP} {y : Fp} (h : WideIs c s y) (hc : c ≤ 2 ^ 20) :
    sides.plain.narrowed s ⦃ r => IsG r y ⦄ := by
  unfold sides.plain.narrowed sides.plain.narrowed_loop
  refine WP.spec_bind (fill_packed id _ (fun t v => v.val = s.val[t]!.val % Aggregate.Flat.p) _ _ (fp_DEGREE.trans_le le_rfl)
    ?_ ?_) fun r hr => ?_
  · intro t it it' o ht e
    rw [fp_DEGREE] at ht
    simp only [sides.plain.narrowed_loop.body, e, bind_tc_ok, id]
    have hl := SumP_length s
    have hs : s.val[t.val]!.val ≤ 2 ^ 20 * 2 ^ 83 := (h.1 _ ht).trans (Nat.mul_le_mul_right _ hc)
    step as ⟨i, hi⟩
    have e1 : i.val = s.val[t.val]!.val := by rw [hi, getElem!_pos]
    step with fp_reduce_spec i (by omega) as ⟨i1, hi1⟩
    step with Fp_update o t i1 ht as ⟨z, hz⟩
    subst hz
    exact ⟨i1, e1 ▸ hi1, rfl⟩
  · intro it it' o e
    simp [sides.plain.narrowed_loop.body, e]
  · rw [fp_DEGREE] at hr
    exact (WP.spec_ok _).2 ⟨h.2 ▸ of_congr fun t ht => by rw [hr t ht, fp_cast_mod],
      fun t ht => hr t ht ▸ Nat.mod_lt _ (by decide)⟩

theorem matrix_place_spec (job x : Usize) (hj : job.val < 16) (hx : x.val < 256) :
    sides.plain.place job x ⦃ r => r.val = 32 * job.val + x.val % 32 + 512 * (x.val / 32) ⦄ := by
  unfold sides.plain.place
  have := usize_big
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  omega

variable [X : Ext] {S : Digested} {c j : ℕ} {f : ℕ → Fp} {key : keys.Key} {w : fp.Fp} {z : Fp}

/-- The pair of signer j at place t, as one element. -/
def keyPair (S : Digested) (j t : ℕ) : Fp := algebraMap _ Fp (S.mat 0 j t) + B.x * algebraMap _ Fp (S.mat 1 j t)
theorem cast_val_p (u : ZMod Aggregate.Flat.p) : ((u.val : ℕ) : Fp) = algebraMap _ Fp u := by
  rw [← map_natCast (algebraMap (ZMod Aggregate.Flat.p) Fp), ZMod.natCast_zmod_val]

theorem add_matrix_spec (sums : Slice SumP) (h : Pt (WideIs c) sums.val 256 f) (hc : c < 2 ^ 20) (hk : SignerIs key true S j)
    (job : Usize) (hj : job.val < 16) (hw : IsG w z) : sides.plain.add_matrix sums key job w ⦃ r =>
      Pt (WideIs (c + 1)) r.val 256 fun x => f x + z * keyPair S j (32 * job.val + x % 32 + 512 * (x / 32)) ⦄ := by
  unfold sides.plain.add_matrix sides.plain.add_matrix_loop
  step with times_x_spec hw as ⟨v, hv⟩
  rw [← PLACES_val] at h
  refine WP.spec_mono (each_loop (R' := WideIs (c + 1)) (q := fun x => f x + z * keyPair S j (32 * job.val + x % 32 + 512 * (x / 32)))
    _ _ _ h ?_ ?_) fun r hr => by rwa [PLACES_val] at hr
  · intro i it it' x hi e hl hx
    rw [PLACES_val] at hi hl
    simp only [sides.plain.add_matrix_loop.body, e, bind_tc_ok]
    step with matrix_place_spec job i hj hi as ⟨t, ht⟩
    step as ⟨a, back, ha, hb⟩
    step with hk.2 rfl 0#usize t (by simp) (by omega) as ⟨u0, h0⟩
    step with hk.2 rfl 1#usize t (by simp) (by omega) as ⟨u1, h1⟩
    have ha' : WideIs c a (f i.val) := by rw [ha, ← getElem!_pos]; exact hx
    step with add_pair_spec ha' hc u0 u1 (h0 ▸ ZMod.val_lt _) (h1 ▸ ZMod.val_lt _) hw hv as ⟨a1, h3⟩
    refine ⟨a1, ?_, by rw [hb]⟩
    replace h0 : u0.val = (S.mat 0 j t.val).val := h0
    replace h1 : u1.val = (S.mat 1 j t.val).val := h1
    rw [h0, h1, cast_val_p, cast_val_p, ht] at h3
    convert h3 using 2
    rw [keyPair]; ring
  · intro it it' x e
    simp [sides.plain.add_matrix_loop.body, e]

variable {st : statement.held.Statement} {n : ℕ} {q : ℕ → Fp}

theorem matrix_sums_spec (h : StIs st true S) (v : Slice fp.Fp) (hv : Pt IsG v.val n q) (hn : S.s ≤ n) (job : Usize)
    (hj : job.val < 16) : sides.plain.matrix_sums st v job ⦃ r => Pt (WideIs S.s) r.val 256 fun x =>
      ∑ j ∈ range S.s, q j * keyPair S j (32 * job.val + x % 32 + 512 * (x / 32)) ⦄ := by
  unfold sides.plain.matrix_sums sides.plain.matrix_sums_loop
  refine WP.spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_array _ (fun _ => rfl) _)) fun t ht => ?_
  refine WP.spec_bind h.count_eq fun s hs => ?_
  have := h.few
  refine index_loop _ (fun a (x : alloc.vec.Vec SumP) => Pt (WideIs a) x.val 256 fun x =>
    ∑ j ∈ range a, q j * keyPair S j (32 * job.val + x % 32 + 512 * (x / 32))) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [ht.1, PLACES_val]
    exact Pt.copies WideIs.zero 256
  · intro j it it' x hj' e hx
    have := hv.1
    simp only [sides.plain.matrix_sums_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    step with h.signer j (by omega) as ⟨key, hk⟩
    step as ⟨u, hu⟩
    have hu' : IsG u (q j.val) := hu ▸ hv.get (by omega)
    step with add_matrix_spec _ hx (by omega) hk job hj hu' as ⟨y, hy⟩
    exact ⟨_, rfl, hy.congr fun i _ => (sum_range_succ _ _).symm⟩
  · intro it it' x e hx
    simp only [sides.plain.matrix_sums_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by rwa [hs] at hx⟩

theorem matrix_shifted_spec {g : ℕ → Fp} (ws : Slice fp.Fp) (hw : Pt IsG ws.val 4096 g) (sums : Slice SumP)
    (h : Pt (WideIs c) sums.val 256 f) (hc : c ≤ 2 ^ 20) (job : Usize) (hj : job.val < 16) : sides.plain.shifted ws sums job ⦃ r =>
      IsG r (∑ x ∈ range 256, g (32 * job.val + x % 32 + 512 * (x / 32)) * f x) ⦄ := by
  unfold sides.plain.shifted sides.plain.shifted_loop
  refine index_loop _ (fun a y => IsG y (∑ x ∈ range a, g (32 * job.val + x % 32 + 512 * (x / 32)) * f x)) _ _ _ _ (by simp)
    (by simpa using IsG.zero) ?_ ?_
  · intro i it it' x hi e hx
    rw [PLACES_val] at hi
    have := hw.1
    have := h.1
    simp only [sides.plain.shifted_loop.body, e, bind_tc_ok]
    step with matrix_place_spec job i hj hi as ⟨t, ht⟩
    step as ⟨u, hu⟩
    have hu' : IsG u (g t.val) := hu ▸ hw.get (by omega)
    step as ⟨a, ha⟩
    have ha' : WideIs c a (f i.val) := ha ▸ h.get (by omega)
    step with narrowed_spec ha' hc as ⟨f1, h1⟩
    step with fp_mul_spec hu' h1 as ⟨f2, h2⟩
    step with fp_add_spec hx h2 as ⟨f3, h3⟩
    exact ⟨_, rfl, by rw [sum_range_succ, ← ht]; exact h3⟩
  · intro it it' x e hx
    simp only [sides.plain.shifted_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by rwa [PLACES_val] at hx⟩

theorem wide_total_spec (v : Slice fp.Fp) (hv : Pt IsG v.val n q) : sides.plain.wide_total v ⦃ r => IsG r (∑ i ∈ range n, q i) ⦄ := by
  unfold sides.plain.wide_total sides.plain.wide_total_loop
  have hl : v.len.val = n := by simpa using hv.1
  refine index_loop _ (fun a y => IsG y (∑ i ∈ range a, q i)) _ _ _ _ (by simp) (by simpa using IsG.zero) ?_ ?_
  · intro i it it' x hi e hx
    have := hv.1
    simp only [sides.plain.wide_total_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    have hu' : IsG u (q i.val) := hu ▸ hv.get (by omega)
    step with fp_add_spec hx hu' as ⟨f3, h3⟩
    exact ⟨_, rfl, by rw [sum_range_succ]; exact h3⟩
  · intro it it' x e hx
    simp only [sides.plain.wide_total_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by rwa [hl] at hx⟩

theorem matrix_side_spec {R : Type} (rn : run.Runner R) (r : R) (h : StIs st true S) {y : ℕ → Fp} (v a : Slice fp.Fp)
    (hv : Pt IsG v.val n q) (hn : S.s ≤ n) (ha : Pt IsG a.val 12 y) (hw : IsG w z) : sides.plain.matrix_side rn st v a w r ⦃ o =>
      IsG o (∑ t ∈ range 4096, shiftW z (eqR 12 y) t * ∑ j ∈ range S.s, q j * keyPair S j t) ⦄ := by
  unfold sides.plain.matrix_side sides.plain.matrix_side_loop
  step with shift_table_spec a ha hw as ⟨om, ho⟩
  have hD := DEGREE_val
  have hP := PLACES_val
  step as ⟨k, hk⟩
  have hk' : k.val = 16 := by rw [hk, hD, hP]
  have := h.few
  refine WP.spec_bind (pushing_loop (R := IsG) (p := fun job => ∑ x ∈ range 256, (fun t => shiftW z (eqR 12 y) t *
    ∑ j ∈ range S.s, q j * keyPair S j t) (32 * job + x % 32 + 512 * (x / 32))) _ k _ rfl ?_ ?_) fun t ht => ?_
  · intro job it it' x hj e hl
    simp only [sides.plain.matrix_side_loop.body, e, bind_tc_ok]
    step with matrix_sums_spec h v hv hn job (by omega) as ⟨cs, hc⟩
    step with matrix_shifted_spec om.deref (by simpa using ho) cs.deref (by simpa using hc) (by omega) job (by omega) as ⟨u, hu⟩
    have := usize_big
    step as ⟨x', hx'⟩
    exact ⟨u, x', hu, hx', rfl⟩
  · intro it it' x e
    simp [sides.plain.matrix_side_loop.body, e]
  · rw [hk'] at ht
    rw [← sum_places]
    exact wide_total_spec t.deref (by simpa using ht)

end Refine.Flat203.Code
