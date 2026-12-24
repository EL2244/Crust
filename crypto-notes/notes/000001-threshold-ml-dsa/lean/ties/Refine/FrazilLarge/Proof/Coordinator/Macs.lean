import Refine.FrazilLarge.Proof.Coordinator.Number
/-! # The parts of Release -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof (bang nats_getD!)
open Refine.LargeEngine.Proof.Gauss (sget vget vput aget aput bang_set bang_replicate)
open View (vat vlend)
open Refine.LargeEngine.Proof (elems_length)
variable {c : Coordinator}

theorem entry_append (kind : ℕ) (x : Ident) (a b : Bytes) : entry kind x a ++ b = entry kind x (a ++ b) := List.append_assoc ..
theorem released_spec (W : Words64) (p : Profile) (r : coordinator.Run) (a b : Slice U8) (h : a.val.length + b.val.length < 2 ^ 40) :
    coordinator.released p r a b ⦃ v => bytes v.val = entry 2 (ident r.coin) (if p.chain then le 1 r.asked.val else []) ++ (bytes a.val ++ bytes b.val) ∧
      v.val.length ≤ 12 + a.val.length + b.val.length ⦄ := by
  simp only [coordinator.released, lift, bind_tc_ok]
  have := flag_val p.chain
  have := Bool.toNat_le p.chain
  step as ⟨s, hs, _⟩
  have es : bytes s.val = if p.chain then le 1 r.asked.val else [] := by
    rw [hs, ← Calls.cast8]; cases p.chain <;> simp [List.slice, Array.make, bytes]
  have e : joined (Array.make 3#usize [s, a, b]).to_slice = bytes s.val ++ (bytes a.val ++ bytes b.val) := by simp [joined, parts, Array.make]
  have ls : s.val.length ≤ 1 := by rw [← bytes_length, es]; split <;> simp
  refine spec_mono (Sums.entry_spec _ _ _ W (by simp [e]; omega)) fun v hv => ⟨by rw [hv, e, es, entry_append]; simp [view.RELEASE], ?_⟩
  rw [← bytes_length, hv, entry_length, e]; simp; omega
theorem point_at {γ : Type} (v : alloc.vec.Vec U8) (i : Usize) (h : 64 * (i.val + 1) ≤ v.val.length) (f : Element → Result γ) (post : γ → Prop)
    (k : ∀ a, IsElem .Wide a (pointNo (bytes v.val) i.val) → f a ⦃ post ⦄) : (do
      let a ← view.POINT * i
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) v ⟨a⟩
      let x ← view.take_point s
      f x) ⦃ post ⦄ := by
  have := v.property
  have e : view.POINT.val = 64 := by simp [view.POINT]
  refine spec_bind (Usize.mul_spec (by rw [e]; omega)) fun a ha => spec_bind (cut_from v a (by rw [ha, e]; omega)) fun s hs => ?_
  refine spec_bind (View.take_point_spec s (by rw [hs, List.length_drop, ha, e]; omega)) fun x hx => k x ?_
  rw [pointNo, ← bytes_drop, ← e, ← ha, ← hs, ← hx]; exact View.pointIn_elem x
theorem chain_push (r : coordinator.Run) (j : Usize) (key : Slice U8) (h : r.chains.val.length < 2 ^ 16) {γ : Type}
    (f : alloc.vec.Vec Digest → Result γ) (post : γ → Prop)
    (k : ∀ v, digests v = digests r.chains ++ [chainStart (bytes r.d.val) j.val (bytes key.val)] → f v ⦃ post ⦄) : (do
      let a ← view.chain r.d j key
      let v ← alloc.vec.Vec.push r.chains a
      f v) ⦃ post ⦄ := by
  have := usize_big
  refine spec_bind (View.chain_spec _ _ _) fun a ha => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v hv => k v ?_
  simp [digests, hv, ha]
theorem read_points_spec (r : coordinator.Run) (j : Usize) (keeper : Bool) (key b : Slice U8) (x : Slice (alloc.vec.Vec Element))
    (hb : 64 * x.val.length ≤ b.val.length) (hx : ∀ v ∈ x.val, v.val.length < 2 ^ 16) (hr : r.chains.val.length < 2 ^ 16) :
    coordinator.read_points r (j, keeper) key b x ⦃ r' x' => r' = { r with chains := r'.chains } ∧
      digests r'.chains = digests r.chains ++ [chainStart (bytes r.d.val) j.val (bytes key.val)] ∧ x'.val.length = x.val.length ∧
      ∀ i < x.val.length, (x'.val[i]!).val.map pointIn = (x.val[i]!).val.map pointIn ++
        if keeper then [pointNo (wrapped (bytes r.d.val) j.val (bytes key.val) (bytes b.val)) i] else [] ⦄ := by
  have := usize_big
  have := x.property
  simp only [coordinator.read_points, to_vec_eq, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (View.wrap_spec _ _ _ _) fun s ⟨hs, ls⟩ => ?_
  refine spec_bind (Usize.mul_spec (by cases keeper <;> simp)) fun n hn => ?_
  have hn : n.val = if keeper then x.val.length else 0 := by cases keeper <;> simpa [flag_val] using hn
  unfold coordinator.read_points_loop
  refine spec_bind (index_loop _ (fun k (y : Slice (alloc.vec.Vec Element)) => y.val.length = x.val.length ∧ ∀ i < x.val.length,
    (y.val[i]!).val.map pointIn = (x.val[i]!).val.map pointIn ++ if i < k then [pointNo (bytes s.val) i] else [])
    (fun y => y.val.length = x.val.length ∧ ∀ i < x.val.length, (y.val[i]!).val.map pointIn = (x.val[i]!).val.map pointIn ++
      if keeper then [pointNo (bytes s.val) i] else []) _ _ _ (by simp) (by simp) ?_ ?_) fun y hy => ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    have li : i.val < x.val.length := by split at hn <;> omega
    have old := h2 _ li
    rw [if_neg (lt_irrefl _), List.append_nil] at old
    have lv := congrArg List.length old
    have := hx _ (List.getElem_mem li)
    rw [List.length_map, List.length_map, bang li] at lv
    simp only [coordinator.read_points_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Slice.index_mut_usize_spec y i (show _ < y.val.length by omega)) ?_
    rintro ⟨v, back⟩ ⟨rfl, rfl⟩
    rw [← bang (l := y.val) (by omega)]
    refine point_at ⟨s⟩ i (show _ ≤ s.val.length by omega) _ _ fun a ha => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun w hw => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [h1], fun k hk => ?_⟩
    rw [Slice.set_val_eq, bang_set _ (by omega)]
    split
    · subst k; rw [hw, List.map_append, old, if_pos (by omega), List.map_singleton, View.pointIn_eq ha]; rfl
    · rw [h2 k hk]; exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' y e ⟨h1, h2⟩
    simp only [coordinator.read_points_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => by rw [h2 i hi, hn]; cases keeper <;> simp [hi]⟩
  · exact chain_push r j key hr _ _ fun v hv => (spec_ok _).2 ⟨rfl, hv, hy.1, hs ▸ hy.2⟩
theorem bare_spec (c : Coordinator) (r : coordinator.Run) (j : Usize) (key b : Slice U8) (h16 : r.positions.val.length ≤ 16)
    (hr : r.chains.val.length < 2 ^ 16) : Coordinator.bare c r j key b ⦃ v r' => r' = { r with chains := r'.chains } ∧
      digests r'.chains = digests r.chains ++ [chainStart (bytes r.d.val) j.val (bytes key.val)] ∧
      bytes v.val = wrapped (bytes r.d.val) j.val (bytes key.val) (bytes b.val) ∧ v.val.length = b.val.length ⦄ := by
  have := usize_big
  have e : view.POINT.val = 64 := by simp [view.POINT]
  simp only [Coordinator.bare, to_vec_eq, bind_tc_ok, Calls.rule.holds_eq, if_true, bind_assoc]
  refine spec_bind (Usize.mul_spec (by simp [e]; omega)) fun _ _ => spec_bind Calls.rule.WRAPPED_MACS_spec fun _ _ => ?_
  refine spec_bind (alloc.vec.Vec.index_mut_RangeTo_spec _ _ (by simp)) ?_
  rintro ⟨s, back⟩ ⟨h1, -, h3⟩
  have h1 : s.val = b.val := by simpa [List.slice, alloc.vec.Vec.val] using h1
  simp only [uncurry_apply_pair, bind_assoc, bind_tc_ok]
  refine spec_bind (View.wrap_spec _ _ _ _) fun u ⟨hu, lu⟩ => ?_
  have ev : (back u).val = u.val := by rw [h3]; simp [List.setSlice!, alloc.vec.Vec.val, lu, h1]
  exact chain_push r j key hr _ _ fun v hv => (spec_ok _).2 ⟨rfl, hv, by rw [ev, hu, h1], by rw [ev, lu, h1]⟩
/-- The place of the MAC for keeper k among those of signer j. -/
def slotOf (j k : ℕ) : ℕ := if k < j then k else k - 1
theorem add_macs_spec (macs : Slice (Array U8 32#usize)) (j : Usize) (b : Slice U8)
    (hb : b.val.length = 32 * if j.val < macs.val.length then macs.val.length - 1 else macs.val.length) :
    coordinator.add_macs macs j b ⦃ r => r.val.length = macs.val.length ∧ ∀ k < macs.val.length, bytes (r.val[k]!).val =
      if k ≠ j.val then xorBytes (bytes (macs.val[k]!).val) (cutAt (bytes b.val) (32 * slotOf j.val k) 32) else bytes (macs.val[k]!).val ⦄ := by
  have := macs.property
  unfold coordinator.add_macs coordinator.add_macs_loop
  refine index_loop _ (fun i (y : Slice (Array U8 32#usize)) => y.val.length = macs.val.length ∧ ∀ k < macs.val.length, ∀ t < 32,
    ((y.val[k]!).val[t]!).val = if k ≠ j.val ∧ 32 * slotOf j.val k + t < i then ((macs.val[k]!).val[t]!).val ^^^ (b.val[32 * slotOf j.val k + t]!).val
      else ((macs.val[k]!).val[t]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    have hi : i.val < b.val.length := by simpa using hi
    obtain ⟨m, e1, hm⟩ := spec_imp_exists (Usize.div_spec i (y := 32#usize) (by simp))
    obtain ⟨t, e2, ht⟩ := spec_imp_exists (Usize.rem_spec i (y := 32#usize) (by simp))
    have hm : m.val = i.val / 32 := hm
    have ht : t.val = i.val % 32 := ht
    have flag : (UScalar.cast_fromBool .Usize (m >= j)).val = if j.val ≤ m.val then 1 else 0 := by
      rw [flag_val]; by_cases u : j.val ≤ m.val <;> simp [u]
    simp only [coordinator.add_macs_loop.body, e, e1, e2, bind_tc_ok, uncurry_apply_pair, lift, sget b i hi]
    refine spec_bind (Usize.add_spec (by rw [flag]; split at hb <;> split <;> omega)) fun k hk => ?_
    rw [flag] at hk
    have lk : k.val < macs.val.length := by split at hb <;> split at hk <;> omega
    have slot : k.val ≠ j.val ∧ 32 * slotOf j.val k.val + t.val = i.val := by unfold slotOf; split at hk <;> split <;> omega
    rw [sget y k (by omega), bind_tc_ok, aget _ t (show _ < 32 by omega), bind_tc_ok]
    refine spec_bind (Slice.index_mut_usize_spec y k (show _ < y.val.length by omega)) ?_
    rintro ⟨v, back⟩ ⟨rfl, rfl⟩
    rw [uncurry_apply_pair, aput _ t _ (show _ < 32 by omega), bind_tc_ok, ← bang (l := y.val) (by omega)]
    refine (spec_ok _).2 ⟨_, rfl, by simp [h1], fun k' hk' t' ht' => ?_⟩
    rw [Slice.set_val_eq, bang_set _ (by omega)]
    split
    · subst k'
      rw [Array.set_val_eq, bang_set _ (by simp; omega)]
      split
      · subst t'
        rw [if_pos ⟨slot.1, by omega⟩, UScalar.val_xor, h2 _ lk _ ht', if_neg (by omega), slot.2]
      · rw [h2 _ lk _ ht']; exact if_congr (by omega) rfl rfl
    · rw [h2 _ hk' _ ht']
      refine if_congr ?_ rfl rfl
      unfold slotOf at slot ⊢
      split at slot <;> split <;> omega
  · rintro it it' y e ⟨h1, h2⟩
    simp only [coordinator.add_macs_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun k hk => ?_⟩
    have l1 : (y.val[k]!).val.length = 32 := (y.val[k]!).property
    have l2 : (macs.val[k]!).val.length = 32 := (macs.val[k]!).property
    have := h2 k hk
    split <;> rename_i u
    · have room : 32 * slotOf j.val k + 32 ≤ b.val.length := by unfold slotOf; split at hb <;> split <;> omega
      refine List.ext_getElem (by simp [xorBytes, cutAt]; omega) fun t a _ => Fin.ext ?_
      have lt : t < 32 := by simpa using a
      have := this t lt
      rw [if_pos ⟨u, by simp; omega⟩, bang (l := (y.val[k]!).val) (by omega), bang (l := (macs.val[k]!).val) (by omega), bang (l := b.val) (by omega)] at this
      have lt : ((y.val[k]!).val[t]'(by omega)).val < 256 := by scalar_tac
      simp only [xorBytes, cutAt, bytes, List.getElem_zipWith, List.getElem_map, List.getElem_take, List.getElem_drop, byte_val, Fin.val_ofNat, ← this]
      exact (Nat.mod_eq_of_lt lt).symm
    · refine congrArg _ (List.ext_getElem (by omega) fun t a _ => UScalar.eq_of_val_eq ?_)
      simpa only [u, false_and, if_false, bang a, bang (show t < (macs.val[k]!).val.length by omega)] using this t (by omega)
variable [W : Fact Words64]
theorem polynomials_spec (p : Profile) (hp : Seated p) (S : Slice Usize) (hS : ∀ l ∈ S.val, l.val < p.terms.n.val) (hl : p.terms.f.val < S.val.length)
    (x : Slice (alloc.vec.Vec Element)) (h16 : x.val.length ≤ 16) (y : ℕ → List (Pt .Wide))
    (hx : ∀ i < x.val.length, (x.val[i]!).val.map pointIn = y i ∧ (y i).length = p.terms.f.val + 1) : coordinator.polynomials p S x ⦃ r =>
      bytes r.val = (List.range x.val.length).flatMap (fun i => polynomialBytes p (nats S.val) (y i)) ∧ r.val.length ≤ 2 ^ 16 ⦄ := by
  have := usize_big
  have := hp.sizes
  unfold coordinator.polynomials coordinator.polynomials_loop
  refine spec_mono (grow_loop (fun i => polynomialBytes p (nats S.val) (y i)) (64 * 34) _ _ _ ?_ ?_) fun r hr => ⟨by simpa using hr.1, by
    have := hr.2; simp at this; omega⟩
  · intro i it it' o hi e h
    have hi : i.val < x.val.length := by simpa using hi
    obtain ⟨h1, h2⟩ := hx _ hi
    have lv := congrArg List.length h1
    have l : (polynomialBytes p (nats S.val) (y i.val)).length ≤ 64 * 34 := by
      simp [polynomialBytes, List.length_flatMap, View.pointBytes_length]; omega
    simp only [coordinator.polynomials_loop.body, e, bind_tc_ok, uncurry_apply_pair, sget x i hi]
    refine spec_bind (Sums.polynomial_spec p S _ hp hS hl (by simp at lv ⊢; omega)) fun v hv => ?_
    rw [deref_val, h1] at hv
    refine spec_bind (extend_spec _ _ (by rw [← hv] at l; simp at h l ⊢; omega)) fun o' ho => (spec_ok _).2 ⟨_, rfl, ?_, l⟩
    rw [ho, bytes_append, deref_val, hv]
  · intro it it' o e
    simp [coordinator.polynomials_loop.body, e]
theorem numbers_spec (p : Profile) (hp : Seated p) (S : Slice Usize) (hS : ∀ l ∈ S.val, l.val < p.terms.n.val) (hl : p.terms.f.val < S.val.length)
    (m : Messages) (n : Usize) (h16 : n.val ≤ 16) (hm : p.terms.f.val < m.val.length) (hx : ∀ x ∈ m.val, 64 * n.val ≤ x.val.length) :
    coordinator.numbers p S m n ⦃ r => r.val.length = 8 * n.val ∧ bytes r.val = (List.range n.val).flatMap fun i =>
      le 8 (traceOf (inSlot p (nats S.val) ((List.range (p.terms.f.val + 1)).map fun j => pointNo (owned m.val)[j]! i))) ⦄ := by
  have := usize_big
  have := hp.sizes
  unfold coordinator.numbers coordinator.numbers_loop0
  step as ⟨a, _⟩
  step as ⟨k, hk⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ k (clone_point _)) fun x ⟨_, lx⟩ => ?_
  refine index_loop _ (fun i (s : alloc.vec.Vec U8 × alloc.vec.Vec Element) => s.2.val.length = p.terms.f.val + 1 ∧ s.1.val.length = 8 * i ∧
    bytes s.1.val = (List.range i).flatMap fun i =>
      le 8 (traceOf (inSlot p (nats S.val) ((List.range (p.terms.f.val + 1)).map fun j => pointNo (owned m.val)[j]! i)))) _ _ _ _ (by simp)
    ⟨lx.trans hk, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨o, y⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [coordinator.numbers_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    unfold coordinator.numbers_loop0_loop0
    refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec Element) => z.val.length = p.terms.f.val + 1 ∧
      ∀ j < k, IsElem .Wide z.val[j]! (pointNo (owned m.val)[j]! i.val)) (fun z => z.val.length = p.terms.f.val + 1 ∧
        z.val.map pointIn = (List.range (p.terms.f.val + 1)).map fun j => pointNo (owned m.val)[j]! i.val) _ _ _ (by simp) ⟨h1, by simp⟩ ?_ ?_) fun z ⟨z1, z2⟩ => ?_
    · rintro j it it' z hj e ⟨z1, z2⟩
      have hj : j.val < p.terms.f.val + 1 := by simpa [h1] using hj
      have := hx _ (List.getElem_mem (show j.val < m.val.length by omega))
      simp only [coordinator.numbers_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, slice_at m j (by omega), vput z j (by omega)]
      refine point_at _ i (by omega) _ _ fun a ha => (spec_ok _).2 ⟨_, rfl, by simp [z1], fun u hu => ?_⟩
      rw [alloc.vec.Vec.set_val_eq, bang_set _ (by omega)]
      split
      · subst u; rwa [owned_at (by omega)]
      · exact z2 u (by omega)
    · rintro it it' z e ⟨z1, z2⟩
      simp only [coordinator.numbers_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, z1, List.ext_getElem (by simp [z1]) fun j a _ => ?_⟩
      have lj : j < z.val.length := by simpa using a
      rw [List.getElem_map, List.getElem_map, List.getElem_range, ← bang lj]
      exact View.pointIn_eq (z2 j (by simp; omega))
    refine spec_bind (Sums.number_spec p S _ hp hS hl (by simp; omega)) fun u hu => spec_bind (extend_spec _ _ (by simp; omega)) fun o' ho => ?_
    refine (spec_ok _).2 ⟨_, rfl, z1, by simp [ho]; omega, ?_⟩
    rw [ho, bytes_append, h3, to_slice_val, u64_to_le, hu, deref_val, z2, List.range_succ (n := i.val), List.flatMap_append, List.flatMap_singleton]
  · rintro it it' ⟨o, y⟩ e h
    simp only [coordinator.numbers_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h.2⟩
omit W in
theorem give_spec (c : Coordinator) (hp : Seated c.group.profile) (j : Usize) (hj : j.val ≤ c.group.profile.terms.f.val) (m : Messages) (each : Usize)
    (he : each.val ≤ 2 ^ 10) (hm : c.group.profile.terms.f.val < m.val.length) (hx : ∀ x ∈ m.val, each.val ≤ x.val.length) (mac : Array U8 32#usize)
    (v : alloc.vec.Vec U8) (hv : v.val.length ≤ 2 ^ 10) : Coordinator.give c j (m, each) mac v ⦃ r =>
      bytes r.val = bytes v.val ++ ((givenTo c.group.profile j.val).flatMap (fun l => (owned m.val)[l]!.take each.val) ++ bytes mac.val) ⦄ := by
  have := usize_big
  have := hp.sizes
  simp only [Coordinator.give, uncurry_apply_pair, lift, bind_tc_ok, Calls.rule.holds_eq, if_true]
  refine spec_bind (View.given_spec _ hp j) fun g hg => ?_
  have lg : g.val.length = c.group.profile.terms.f.val := by
    have := List.length_erase_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hj))
    rw [List.nodup_range.erase_eq_filter, List.length_range] at this
    rw [← nats_length, hg, givenTo]
    exact (congrArg _ (List.filter_congr fun x _ => by by_cases u : x = j.val <;> simp [u])).trans this
  unfold Coordinator.give_loop
  refine spec_bind (grow_loop (fun i => (owned m.val)[(nats g.val)[i]!]!.take each.val) (2 ^ 10) _ _ _ ?_ ?_) fun o ⟨h1, h2⟩ => ?_
  · intro i it it' o hi e h
    have li : i.val < g.val.length := by omega
    have lt : g.val[i.val].val < m.val.length := by
      have := List.mem_range.1 (List.mem_of_mem_filter (show g.val[i.val].val ∈ givenTo _ _ by rw [← hg]; exact List.mem_map_of_mem (List.getElem_mem li)))
      omega
    simp only [Coordinator.give_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq g i li, slice_at m _ lt]
    refine spec_bind (cut_to _ each (hx _ (List.getElem_mem lt))) fun s hs => spec_bind (extend_spec _ _ (by simp [hs]; omega)) fun o' ho => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, bytes_append, hs, bytes_take, nats_at li, owned_at lt], by simp; omega⟩
  · intro it it' o e
    simp [Coordinator.give_loop.body, e]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o' ho => spec_bind Calls.rule.OWN_POINT_spec fun _ _ => (spec_ok _).2 ?_
  rw [ho, bytes_append, h1, to_slice_val, List.append_assoc, ← hg, ← lg, ← nats_length]
  congr 2
  conv_rhs => rw [← map_range (nats g.val), List.flatMap_map]

end Refine.FrazilLarge.Desk
