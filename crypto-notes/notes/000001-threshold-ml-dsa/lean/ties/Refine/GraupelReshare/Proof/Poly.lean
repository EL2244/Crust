import Refine.GraupelReshare.Proof.Small
import Refine.GraupelReshare.Proof.Run
import Refine.Graupel.Proof.Prepared
/-! # The tests on the lists of round 7 -/
noncomputable section
namespace Refine.GraupelReshare.Poly
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Small
abbrev Words' := zeroize.Zeroizing (alloc.vec.Vec U32)
/-- A loop from 0 that pushes one value in each turn. -/
theorem push_loop {T : Type} (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (P : ℕ → T → Prop) (n : Usize) (v₀ : alloc.vec.Vec T) (h0 : v₀.val = [])
    (hs : ∀ (i : Usize) it it' v, i.val < n.val → nextOf it = .ok (some i, it') → v.val.length = i.val →
      body (it, v) ⦃ r => ∃ y v', r = .cont (it', v') ∧ v'.val = v.val ++ [y] ∧ P i.val y ⦄)
    (hd : ∀ it it' v, nextOf it = .ok (none, it') → body (it, v) ⦃ r => r = .done v ⦄) :
    loop body (⟨0#usize, n⟩, v₀) ⦃ v => v.val.length = n.val ∧ ∀ j (h : j < v.val.length), P j v.val[j] ⦄ := by
  refine index_loop body (fun k v => v.val.length = k ∧ ∀ j (h : j < v.val.length), P j v.val[j]) _ _ _ _ (by simp)
    (by simp [h0]) ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' v hi e h1) ?_
    rintro r ⟨y, v', rfl, e', p⟩
    refine ⟨_, rfl, by simp [e', h1], fun j h => ?_⟩
    simp only [e', List.getElem_append]
    split
    · exact h2 _ _
    · have : j = i.val := by simp [e'] at h; omega
      simpa [this] using p
  · rintro it it' v e h
    exact spec_mono (hd it it' v e) fun r e => ⟨_, e, h⟩

/-- The points 1 to T. -/
def Points (T : ℕ) (v : List U8) : Prop := v.length = T ∧ ∀ j (h : j < v.length), v[j].val = j + 1
theorem points_spec (t : Usize) (v₀ : alloc.vec.Vec U8) (h0 : v₀.val = []) (ht : t.val ≤ 128) :
    graupel_reshare.one_polynomial_loop0 ⟨0#usize, t⟩ v₀ ⦃ v => Points t.val v.val ⦄ := by
  have := usize_big
  unfold graupel_reshare.one_polynomial_loop0
  refine push_loop _ (fun j (y : U8) => y.val = j + 1) t v₀ h0 ?_ ?_
  · intro i it it' v hi hit hv
    simp only [graupel_reshare.one_polynomial_loop0.body, hit, bind_tc_ok, Std.uncurry_apply_pair, lift]
    have : (UScalar.cast .U8 i).val = i.val := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨v', hv'⟩
    exact ⟨_, _, rfl, hv', by omega⟩
  · intro it it' v hit
    simp [graupel_reshare.one_polynomial_loop0.body, hit]

theorem ofNat_val {j : ℕ} (h : j < 128) : (Fin.ofNat 128 j).val = j := Nat.mod_eq_of_lt h
theorem basis_points {T : ℕ} {v : List U8} (h : Points T v) (hT : T ≤ 128) (a : ZQ) {j : ℕ} (hj : j < T) :
    basis (fun n : ℕ => (n : ZQ)) (nats v).toFinset a (j + 1) = basis point {i | i.val < T} a (.ofNat 128 j) := by
  have mem (m : ℕ) : m ∈ (nats v).toFinset ↔ 1 ≤ m ∧ m ≤ T := by
    rw [List.mem_toFinset, List.mem_iff_getElem]
    simp only [nats, List.length_map, List.getElem_map, h.2, h.1]
    exact ⟨fun ⟨i, a, b⟩ => by omega, fun ⟨a, b⟩ => ⟨m - 1, by omega, by omega⟩⟩
  have e := ofNat_val (j := j) (by omega)
  unfold basis
  symm
  refine prod_nbij (fun i : Party => i.val + 1) (fun i hi => ?_) (fun i _ k _ e => Fin.ext (by simpa using e)) (fun m hm => ?_)
    fun i _ => by simp only [point, e]
  · simp only [mem_erase, mem_filter, mem_univ, true_and, mem, ne_eq, Fin.ext_iff, e] at hi ⊢; omega
  · simp only [coe_erase, Set.mem_diff, mem_coe, mem, Set.mem_singleton_iff] at hm
    refine ⟨⟨m - 1, by omega⟩, ?_, by simp; omega⟩
    simp only [coe_erase, Set.mem_diff, mem_coe, mem_filter, mem_univ, true_and, Set.mem_singleton_iff, Fin.ext_iff, e]; omega
theorem weight_spec {T : ℕ} (points : alloc.vec.Vec U8) (x a : U8) (j : ℕ) (h : Points T points.val) (hT : T ≤ 128)
    (hx : x.val ≤ 128) (hj : j < T) (ha : a.val = j + 1) : graupel.sharing.lagrange points.deref x a ⦃ k =>
      Scalar k (basis point {i | i.val < T} x.val (.ofNat 128 j)) ⦄ := by
  have hd : points.deref.val = points.val := by simp [alloc.vec.Vec.deref]
  have := lagrange_any points.deref x a (by
      rw [hd, List.nodup_iff_injective_getElem]
      intro i k e
      have := congrArg UScalar.val e
      simp only [h.2] at this
      exact Fin.ext (by omega))
    (by rw [hd]; intro y hy; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy; rw [h.2]; have := h.1; omega) hx
    (by rw [hd]; exact List.mem_iff_getElem.2 ⟨j, by rw [h.1]; exact hj, UScalar.eq_of_val_eq (by rw [h.2, ha])⟩)
  rwa [hd, ha, basis_points h hT _ hj] at this

/-- The value at a of the polynomial through the first T lists. -/
def valueAt (T : ℕ) (v : Party → Values) (a : ZQ) : Values := ∑ j with j.val < T, basis point {j | j.val < T} a j • v j
/-- The words of the first N lists. -/
def Lists (N : ℕ) (x : List Words') (v : Party → Values) : Prop :=
  x.length = N ∧ ∀ j (h : j < x.length), Limbs 40 x[j].val.val fun k => v (.ofNat 128 j) (.ofNat 40 k)
theorem valueAt_node {T : ℕ} (v : Party → Values) {k : Party} (hk : k.val < T) : valueAt T v (point k) = v k := by
  rw [valueAt, sum_eq_single k (fun j _ hj => ?_) (fun h => (h (by simpa using hk)).elim)]
  · rw [basis, prod_eq_one (f := fun m => (point k - point m) * Ring.inverse (point k - point m))
      fun m hm => Ring.mul_inverse_cancel _ (unit_sub (mem_erase.1 hm).1), one_smul]
  · rw [basis, prod_eq_zero (i := k) (mem_erase.2 ⟨hj.symm, by simpa using hk⟩) (by simp), zero_smul]
theorem combine_at (r : graupel_fhe.opening.Ring) (hr : IsRing r) (lists first : Slice Words') (w : alloc.vec.Vec (Std.Array U64 6#usize))
    (N T : ℕ) (v : Party → Values) (a : ZQ) (hl : Lists N lists.val v) (hT : 0 < T) (hN : T ≤ N) (h128 : N ≤ 128)
    (hf : first.val = lists.val.take T) (hw : w.val.length = T)
    (hk : ∀ j (h : j < w.val.length), Scalar w.val[j] (basis point {i | i.val < T} a (.ofNat 128 j))) :
    graupel_fhe.opening.Ring.combine r first w.deref ⦃ out => Limbs 40 out.val.val fun k => valueAt T v a (.ofNat 40 k) ⦄ := by
  have hd : w.deref.val = w.val := by simp [alloc.vec.Vec.deref]
  have l1 : first.val.length = T := by rw [hf, List.length_take, hl.1]; omega
  refine spec_mono (Ring.combine_spec hr first w.deref 40 (fun j k => v (.ofNat 128 j) (.ofNat 40 k))
    (fun j => basis point {i | i.val < T} a (.ofNat 128 j)) (by omega) (by omega) (by rw [hd, hw, l1])
    (fun j h => by simp only [hf, List.getElem_take]; exact hl.2 j _) (fun j h => by simp only [hd]; exact hk j _)) fun out h => ?_
  convert h using 2 with k
  rw [valueAt, l1, Finset.sum_apply]
  refine sum_nbij' (fun j : Party => j.val) (fun j => .ofNat 128 j) (fun j hj => by simpa using hj)
    (fun j hj => by rw [mem_range] at hj; rw [mem_filter, ofNat_val (by omega)]; exact ⟨mem_univ _, hj⟩)
    (fun j _ => Fin.ext (ofNat_val j.2)) (fun j hj => ofNat_val (by rw [mem_range] at hj; omega)) fun j _ => ?_
  rw [show Fin.ofNat 128 j.val = j from Fin.ext (ofNat_val j.2)]; rfl
theorem values_ext {u v : Values} : (∀ k < 40, u (.ofNat 40 k) = v (.ofNat 40 k)) ↔ u = v :=
  ⟨fun h => funext fun k => by simpa [Fin.ofNat, Nat.mod_eq_of_lt k.2] using h k.val k.2, fun h _ _ => by rw [h]⟩
theorem slice_eq32 (a b : Slice U32) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 a b = .ok (decide (a.val = b.val)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a b
    fun x y => by simp)
  rw [e, Bool.eq_iff_iff.2 (h.trans ((Slice.eq_iff a b).trans decide_eq_true_iff.symm))]

variable (r : graupel_fhe.opening.Ring) (hr : IsRing r) (lists : Slice Words') (t : Usize) (N : ℕ) (v : Party → Values)
  (hl : Lists N lists.val v) (hT : 0 < t.val) (hN : t.val ≤ N) (h128 : N ≤ 128)
include hr hl hT hN h128
theorem one_polynomial_spec : graupel_reshare.one_polynomial r lists t ⦃ b =>
    (b ↔ ∀ k : Party, k.val < N → v k = valueAt t.val v (point k)) ⦄ := by
  have := usize_big; have hlen := hl.1
  unfold graupel_reshare.one_polynomial
  step with points_spec t (alloc.vec.Vec.with_capacity U8 t) rfl (by omega) as ⟨points, hp⟩
  unfold graupel_reshare.one_polynomial_loop1
  refine spec_mono (all_loop _ (fun k => v (.ofNat 128 k) = valueAt t.val v (point (.ofNat 128 k))) t lists.len true
    (by simp; omega) ?_ ?_) fun b hb => hb.trans ?_
  · intro k it it' b hk0 hk hit
    have hk' : k.val < N := by scalar_tac
    simp only [graupel_reshare.one_polynomial_loop1.body, hit, bind_tc_ok, Std.uncurry_apply_pair]
    have weights : graupel_reshare.one_polynomial_loop1_loop0 ⟨0#usize, t⟩ points k
        (alloc.vec.Vec.with_capacity (Std.Array U64 6#usize) t) ⦃ w => w.val.length = t.val ∧ ∀ j (h : j < w.val.length),
          Scalar w.val[j] (basis point {i | i.val < t.val} (point (.ofNat 128 k.val)) (.ofNat 128 j)) ⦄ := by
      unfold graupel_reshare.one_polynomial_loop1_loop0
      refine push_loop _ (fun j s => Scalar s (basis point {i | i.val < t.val} (point (.ofNat 128 k.val)) (.ofNat 128 j))) t
        (alloc.vec.Vec.with_capacity _ t) rfl ?_ ?_
      · intro a it it' w ha hit hw
        simp only [graupel_reshare.one_polynomial_loop1_loop0.body, hit, bind_tc_ok, Std.uncurry_apply_pair, lift]
        have : (UScalar.cast .U8 k).val = k.val := by scalar_tac
        have : (UScalar.cast .U8 a).val = a.val := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        step with weight_spec points x y a.val hp (by omega) (by omega) ha (by omega) as ⟨s, hs⟩
        step as ⟨w', hw'⟩
        refine ⟨_, _, rfl, hw', ?_⟩
        rwa [point, ofNat_val (by omega), show k.val + 1 = x.val by omega]
      · intro it it' w hit
        simp [graupel_reshare.one_polynomial_loop1_loop0.body, hit]
    step with weights as ⟨w, hw, hw'⟩
    cases b
    · exact ok_of ⟨_, rfl, by simp⟩
    simp only [if_true]
    step as ⟨first, hf⟩
    step with combine_at r hr lists first w N t.val v _ hl hT hN h128 (by rw [hf]; simp [List.slice]) hw hw' as ⟨z, hz⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, vec_full]
    step as ⟨z1, hz1⟩
    simp only [slice_eq32, bind_tc_ok]
    refine ok_of ⟨_, rfl, ?_⟩
    rw [decide_eq_true_eq, show z.val.slice.val = z.val.val from rfl, show z1.val.slice.val = z1.val.val from rfl,
      hz1, limbs_unique hz (hl.2 _ _), values_ext, eq_comm]
  · intro it it' b hit
    simp [graupel_reshare.one_polynomial_loop1.body, hit]
  · simp only [true_and, Slice.len_val, Slice.length, hlen]
    refine ⟨fun h k hk => ?_, fun h k _ hk => h _ (by rw [ofNat_val (by omega)]; exact hk)⟩
    by_cases e : k.val < t.val
    · rw [valueAt_node v e]
    · simpa [show Fin.ofNat 128 k.val = k from Fin.ext (ofNat_val k.2)] using h k.val (by omega) hk

theorem small_at_zero_spec : graupel_reshare.small_at_zero r lists t ⦃ b =>
    (b ↔ ∀ m, |(valueAt t.val v 0 m).valMinAbs| < 2 ^ 85) ⦄ := by
  have := usize_big; have hlen := hl.1
  unfold graupel_reshare.small_at_zero
  rw [show graupel_reshare.small_at_zero_loop0 = graupel_reshare.one_polynomial_loop0 from rfl]
  step with points_spec t (alloc.vec.Vec.with_capacity U8 t) rfl (by omega) as ⟨points, hp⟩
  have weights : graupel_reshare.small_at_zero_loop1 ⟨0#usize, t⟩ points
      (alloc.vec.Vec.with_capacity (Std.Array U64 6#usize) t) ⦃ w => w.val.length = t.val ∧ ∀ j (h : j < w.val.length),
        Scalar w.val[j] (basis point {i | i.val < t.val} 0 (.ofNat 128 j)) ⦄ := by
    unfold graupel_reshare.small_at_zero_loop1
    refine push_loop _ (fun j s => Scalar s (basis point {i | i.val < t.val} 0 (.ofNat 128 j))) t
      (alloc.vec.Vec.with_capacity _ t) rfl ?_ ?_
    · intro a it it' w ha hit hw
      simp only [graupel_reshare.small_at_zero_loop1.body, hit, bind_tc_ok, Std.uncurry_apply_pair, lift]
      have : (UScalar.cast .U8 a).val = a.val := by scalar_tac
      step as ⟨y, hy⟩
      step with weight_spec points 0#u8 y a.val hp (by omega) (by simp) ha (by omega) as ⟨s, hs⟩
      step as ⟨w', hw'⟩
      exact ⟨_, _, rfl, hw', by simpa using hs⟩
    · intro it it' w hit
      simp [graupel_reshare.small_at_zero_loop1.body, hit]
  step with weights as ⟨w, hw, hw'⟩
  step as ⟨first, hf⟩
  step with combine_at r hr lists first w N t.val v _ hl hT hN h128 (by rw [hf]; simp [List.slice]) hw hw' as ⟨z, hz⟩
  unfold graupel_reshare.small_at_zero_loop2
  refine spec_mono (all_loop _ (fun k => |(valueAt t.val v 0 (.ofNat 40 k)).valMinAbs| < 2 ^ 85) 0#usize graupel_reshare.BLINDS true
    (by simp) ?_ ?_) fun b hb => hb.trans ?_
  · intro k it it' b _ hk hit
    rw [blinds_val] at hk
    simp only [graupel_reshare.small_at_zero_loop2.body, hit, bind_tc_ok, Std.uncurry_apply_pair]
    cases b
    · exact ok_of ⟨_, rfl, by simp⟩
    simp only [if_true, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step with small_value_spec z.val.deref k _ (by simpa [alloc.vec.Vec.deref] using hz) hk as ⟨b', hb'⟩
    exact ⟨_, rfl, by simpa using hb'⟩
  · intro it it' b hit
    simp [graupel_reshare.small_at_zero_loop2.body, hit]
  · rw [blinds_val]
    exact ⟨fun h m => by simpa [Fin.ofNat, Nat.mod_eq_of_lt m.2] using h.2 m.val (by simp) m.2, fun h => ⟨rfl, fun j _ _ => h _⟩⟩
omit hr hl hT hN h128

theorem listBytes_length (u : Values) : (listBytes u).length = 840 := limbBytes_length _ _
theorem listBytes_inj {u v : Values} (h : listBytes u = listBytes v) : u = v := values_ext.1 (limbBytes_inj h)
theorem place_below {n : ℕ} {j : Party} (h : j.val < n) : place ({i : Party | i.val < n} : Finset Party) j = j.val := by
  show #{i ∈ ({i : Party | i.val < n} : Finset Party) | i < j} = _
  rw [filter_filter]
  have : ∀ a : Party, (a.val < n ∧ a < j) ↔ a.val < j.val :=
    fun a => ⟨fun h => Fin.lt_def.1 h.2, fun h' => ⟨by omega, Fin.lt_def.2 h'⟩⟩
  simp only [this]
  exact card_below _ (by omega)
theorem on_below {β : Type} {n : ℕ} {l : ByParty β} : On (·.val < n) l ↔ On (· ∈ ({i : Party | i.val < n} : Finset Party)) l := by
  simp only [mem_filter, mem_univ, true_and]
theorem lists_length {n : ℕ} {l : ByParty Values} (h : On (·.val < n) l) (hn : n ≤ 128) : (listsBytes l).length = 840 * n := by
  rw [listsBytes, Prepared.flat_length _ _ 840 fun a _ => listBytes_length a, entries_length (on_below.1 h), card_below _ hn]
theorem lists_piece {n : ℕ} {l : ByParty Values} (h : On (·.val < n) l) {j : Party} (hj : j.val < n) :
    ((listsBytes l).drop (840 * j.val)).take 840 = listBytes ((l j).getD 0) := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((h j).2 hj)
  rw [hu, Option.getD_some]
  refine Prepared.flat_piece _ _ 840 _ (fun a _ => listBytes_length a) u ?_
  rw [← place_below hj, entries_place (on_below.1 h) (by simpa using hj), hu]

theorem read_lists_spec (x : Slice U8) (n : Usize) (hn : n.val ≤ 128) : graupel_reshare.read_lists x n ⦃ out => match out with
    | .Ok y => ∃ l, On (·.val < n.val) l ∧ bytes x.val = listsBytes l ∧ Lists n.val y.val fun k => (l k).getD 0
    | .Err e => e = .Malformed ∧ ∀ l, On (·.val < n.val) l → bytes x.val ≠ listsBytes l ⦄ := by
  have := usize_big; have hb := blinds_val
  unfold graupel_reshare.read_lists
  step with length_any graupel_reshare.BLINDS (by omega) as ⟨c, hc⟩
  have b1 : n.val * c.val ≤ 128 * 840 := Nat.mul_le_mul hn (by omega)
  step as ⟨m, hm⟩
  have em : m.val = 840 * n.val := by rw [hm, hc, hb]; ring
  split
  · refine ok_of ⟨rfl, fun l hl e => ?_⟩
    have := congrArg List.length e
    rw [lists_length hl hn, bytes_length] at this
    scalar_tac
  have hlen : x.val.length = 840 * n.val := by scalar_tac
  have main : graupel_reshare.read_lists_loop ⟨0#usize, n⟩ x (alloc.vec.Vec.with_capacity Words' n) true ⦃ y b =>
      (b → ∃ u : List Values, u.length = n.val ∧ bytes x.val = u.flatMap listBytes ∧ y.val.length = n.val ∧
        ∀ j (h : j < y.val.length), Limbs 40 y.val[j].val.val fun k => u.getD j 0 (.ofNat 40 k)) ∧
      (¬ b → ∀ l, On (·.val < n.val) l → bytes x.val ≠ listsBytes l) ⦄ := by
    unfold graupel_reshare.read_lists_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec Words' × Bool) => s.1.val.length ≤ k ∧
      (s.2 → ∃ u : List Values, u.length = k ∧ (bytes x.val).take (840 * k) = u.flatMap listBytes ∧ s.1.val.length = k ∧
        ∀ j (h : j < s.1.val.length), Limbs 40 s.1.val[j].val.val fun k => u.getD j 0 (.ofNat 40 k)) ∧
      (¬ s.2 → ∀ l, On (·.val < n.val) l → bytes x.val ≠ listsBytes l)) _ _ _ _ (by simp)
      ⟨by simp [alloc.vec.Vec.with_capacity], fun _ => ⟨[], rfl, by simp, rfl, by simp [alloc.vec.Vec.with_capacity]⟩, by simp⟩ ?_ ?_
    · rintro k it it' ⟨y, b⟩ hk hit ⟨h0, h1, h2⟩
      dsimp only at h0 h1 h2
      simp only [graupel_reshare.read_lists_loop.body, hit, bind_tc_ok, Std.uncurry_apply_pair]
      step with length_any graupel_reshare.BLINDS (by omega) as ⟨c, hc⟩
      have ec : c.val = 840 := by omega
      step with piece_spec x c k (by simp only [Slice.length, hlen, ec]; omega) (by omega) as ⟨s, hs⟩
      have hs' : bytes s.val = ((bytes x.val).drop (840 * k.val)).take 840 := by rw [hs, ec, bytes_take, bytes_drop]
      step with read_any s graupel_reshare.BLINDS (by omega) as ⟨r, hr⟩
      rcases r with w | e
      · obtain ⟨f, a1, a2⟩ := hr
        rw [hb] at a1 a2
        step as ⟨y', hy'⟩
        refine ⟨_, rfl, by simp [hy']; omega, fun hb' => ?_, h2⟩
        obtain ⟨u, b1, b2, b3, b4⟩ := h1 hb'
        have a3 : Limbs 40 w.val.val fun j => f (Fin.ofNat 40 j).val :=
          ⟨a1.1, fun i hi j hj => by rw [a1.2 i hi j hj]; simp [Nat.mod_eq_of_lt hj]⟩
        refine ⟨u ++ [fun i => f i.val], by simp [b1], ?_, by simp [hy', b3], fun j h => ?_⟩
        · rw [Prepared.take_piece, b2, ← hs', ← a2, List.flatMap_append, List.flatMap_singleton, listBytes,
            ← limbBytes_of_limbs a1, ← limbBytes_of_limbs a3]
        · simp only [hy', List.getElem_append]
          split
          · rw [List.getD_append _ _ _ _ (by omega)]; exact b4 _ _
          · have : j = u.length := by simp [hy'] at h; omega
            subst this
            simp only [List.getElem_singleton, List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]
            exact a3
      · refine ok_of ⟨_, rfl, by dsimp only; omega, by simp, fun _ l hl e => ?_⟩
        have := lists_piece hl (j := ⟨k.val, by omega⟩) hk
        rw [← e, ← hs'] at this
        exact hr.2 _ (by rw [hb]; exact this.symm)
    · rintro it it' ⟨y, b⟩ hit ⟨-, h1, h2⟩
      simp only [graupel_reshare.read_lists_loop.body, hit, bind_tc_ok, Std.uncurry_apply_pair]
      refine ok_of ⟨_, rfl, fun hb => ?_, h2⟩
      obtain ⟨u, b1, b2, b3⟩ := h1 hb
      exact ⟨u, b1, by rw [← b2, List.take_of_length_le (by simp [hlen])], b3⟩
  step with main as ⟨y, b, h1, h2⟩
  split
  · obtain ⟨u, b1, b2, b3, b4⟩ := h1 ‹_›
    obtain ⟨l, c1, c2⟩ := exists_entries ({i : Party | i.val < n.val} : Finset Party) u (by rw [b1, card_below _ hn])
    refine ok_of ⟨l, on_below.2 c1, by rw [b2, listsBytes, c2], b3, fun j h => ?_⟩
    have hj : (Fin.ofNat 128 j).val < n.val := by rw [ofNat_val (by omega)]; omega
    have := entries_place c1 (j := .ofNat 128 j) (by simpa using hj)
    rw [place_below hj, ofNat_val (by omega), c2] at this
    simpa only [← this, List.getD_eq_getElem?_getD] using b4 j h
  · exact ok_of ⟨rfl, h2 ‹_›⟩
end Refine.GraupelReshare.Poly
