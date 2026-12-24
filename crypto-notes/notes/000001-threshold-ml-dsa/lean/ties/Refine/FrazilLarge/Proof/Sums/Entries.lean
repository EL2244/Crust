import Refine.FrazilLarge.Statement.Sums
import Refine.FrazilLarge.Proof.Facts
import Refine.FrazilLarge.Proof.View.Digests
import Refine.FrazilLarge.Proof.View.Points
import Refine.SeedEngine.Proof.K.Pack
/-! # Entries, sums of bytes and the number -/
noncomputable section
namespace Refine.FrazilLarge.Sums
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open large_engine.base (Ring)
open large_engine.points (Terms)
open Common (Bytes Vec)
open large_engine.base (Planes)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Gauss Finset View

theorem append_spec (out : alloc.vec.Vec U8) (ps : Slice (Slice U8)) (k : Usize)
    (h : out.val.length + (Rust.parts (ps.val.drop k.val)).flatten.length ≤ Usize.max) :
    coordinator.sums.append out ps k ⦃ r => bytes r.val = bytes out.val ++ (Rust.parts (ps.val.drop k.val)).flatten ⦄ := by
  generalize hn : ps.val.length - k.val = n
  induction n generalizing out k with
  | zero =>
    unfold coordinator.sums.append
    rw [if_neg (by scalar_tac), spec_ok, List.drop_eq_nil_of_le (by omega)]
    simp [Rust.parts]
  | succ n ih =>
    unfold coordinator.sums.append
    have hk : k.val < ps.val.length := by omega
    rw [List.drop_eq_getElem_cons hk] at h ⊢
    simp only [Rust.parts, List.map_cons, List.flatten_cons, List.length_append, bytes_length] at h ⊢
    rw [if_pos (by scalar_tac)]
    step as ⟨s, hs⟩
    step
    step as ⟨o, ho⟩
    step as ⟨k', hk'⟩
    refine spec_mono (ih o k' (by rw [ho, hk', List.length_append, hs, Rust.parts]; omega) (by omega)) fun r hr => ?_
    rw [hr, ho, hs, hk', bytes_append, List.append_assoc, Rust.parts]
@[step] theorem entry_spec (kind : U8) (x : view.Name) (rest : Slice (Slice U8)) (W : Words64) (h : (joined rest).length < 2 ^ 59) :
    coordinator.sums.entry kind x rest ⦃ r => bytes r.val = entry kind.val (ident x) (joined rest) ⦄ := by
  have := View.most W
  simp only [coordinator.sums.entry, lift, bind_tc_ok]
  refine spec_bind (name_bytes_spec x 8#usize (by simp)) fun v ⟨h1, h2⟩ => ?_
  have h2 : v.val.length = 10 := h2
  generalize hy : alloc.slice.Slice.into_vec _ = y
  have ey : y.val = [kind] := by rw [← hy]; simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val]
  refine spec_bind (extend_spec _ _ (by simp [ey]; omega)) fun o ho => ?_
  refine spec_mono (append_spec o rest 0#usize (by rw [joined] at h; simp only [ho, ey]; simp at h ⊢; omega)) fun r hr => ?_
  rw [hr, ho, ey, bytes_append, deref_val, h1, FrazilLarge.entry, le_one]; rfl
theorem xor_one (m : Messages) (i len j : Usize) (hj : j.val < m.val.length) (h : i.val + len.val ≤ m.val[j.val].val.length)
    (s : alloc.vec.Vec U8) (hs : s.val.length = len.val) : coordinator.sums.xor_loop0_loop0 ⟨0#usize, len⟩ m i s j ⦃ r =>
      r.val.length = len.val ∧ bytes r.val = xorBytes (bytes s.val) (((bytes m.val[j.val].val).drop i.val).take len.val) ⦄ := by
  have := m.val[j.val].property
  unfold coordinator.sums.xor_loop0_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length = len.val ∧ ∀ a < len.val,
    (o.val[a]!).val = if a < k then (s.val[a]!).val ^^^ (m.val[j.val].val[i.val + a]!).val else (s.val[a]!).val) _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
  · rintro k it it' o hk e ⟨h1, h2⟩
    simp only [coordinator.sums.xor_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    subst hv
    step as ⟨z, hz⟩
    simp only [vat m.val[j.val] z (by omega), vlend o k (by omega), bind_tc_ok, uncurry_apply_pair, lift]
    refine (spec_ok _).2 ⟨_, rfl, by simp [h1], fun a ha => ?_⟩
    rw [alloc.vec.Vec.set_val_eq, bang_set _ (by omega)]
    split
    · subst a; rw [if_pos (by omega), UScalar.val_xor, h2 _ hk, if_neg (by omega), hz]
    · rw [h2 a ha]; exact if_congr (by omega) rfl rfl
  · rintro it it' o e ⟨h1, h2⟩
    simp only [coordinator.sums.xor_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, List.ext_getElem (by simp [xorBytes]; omega) fun k k1 k2 => Fin.ext ?_⟩
    have k1 : k < len.val := by simpa [h1] using k1
    have := h2 k k1
    rw [if_pos k1, bang (by omega), bang (by omega), bang (by omega)] at this
    have lt : (o.val[k]'(by omega)).val < 256 := by scalar_tac
    simp only [xorBytes, bytes, List.getElem_zipWith, List.getElem_map, List.getElem_take, List.getElem_drop, byte_val, Fin.val_ofNat, ← this]
    exact (Nat.mod_eq_of_lt lt).symm
@[step] theorem xor_spec (m : Messages) (i len : Usize) (h : ∀ x ∈ m.val, i.val + len.val ≤ x.val.length) :
    coordinator.sums.xor m i len ⦃ r => bytes r.val = xorAt (owned m.val) i.val len.val ∧ r.val.length = len.val ⦄ := by
  unfold coordinator.sums.xor coordinator.sums.xor_loop0
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 len rfl as ⟨v, hv, _⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => s.val.length = len.val ∧ bytes s.val = xorAt (owned (m.val.take k)) i.val len.val)
    _ _ _ _ (by simp) ⟨by simp [hv], by simp [hv, xorAt, owned, zeros, bytes]; exact .inr rfl⟩ ?_ ?_
  · rintro j it it' s hj e ⟨h1, h2⟩
    have hj : j.val < m.val.length := by simpa using hj
    simp only [coordinator.sums.xor_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (xor_one m i len j hj (h _ (List.getElem_mem hj)) s h1) fun r ⟨h3, h4⟩ => (spec_ok _).2 ⟨_, rfl, h3, ?_⟩
    rw [h4, h2, List.take_succ_eq_append_getElem hj]
    simp only [xorAt, owned, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  · rintro it it' s e ⟨h1, h2⟩
    simp only [coordinator.sums.xor_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h2, h1⟩

/-! ## The value in slot 0 -/
theorem zip_through {R : Type} [CommRing R] (nodes y : List R) (x : R) (h : nodes.length ≤ y.length) :
    (List.zipWith (· * ·) (weightTable nodes [x]) (y.take nodes.length)).sum = through nodes y x := by
  have := dot_range (weightTable nodes [x]) (y.take nodes.length) (by simp [weightTable_length, h])
  rw [SeedEngine.dot] at this
  rw [this, weightTable_length, List.length_singleton, Nat.one_mul, through]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have := weightTable_at nodes [x] (r := 0) (by simp) hi
  rw [Nat.zero_mul, Nat.zero_add] at this
  rw [this, List.getD_eq_getElem?_getD (l := y.take _), List.getElem?_take_of_lt hi, ← List.getD_eq_getElem?_getD]; rfl
theorem below_n {n : ℕ} {S : List Usize} (h : Rising n (nats S)) : ∀ l ∈ S, l.val < n := fun _ hl => h.2 _ (List.mem_map_of_mem hl)
theorem nats_take {ty} (l : List (UScalar ty)) (n : ℕ) : nats (l.take n) = (nats l).take n := List.map_take
theorem nats_drop {ty} (l : List (UScalar ty)) (n : ℕ) : nats (l.drop n) = (nats l).drop n := List.map_drop
variable [W : Fact Words64]
/-- The calls that number and polynomial share. -/
theorem slot_zero {β : Type} (p : Profile) (hp : Seated p) (S : Slice Usize) (hS : ∀ l ∈ S.val, l.val < p.terms.n.val)
    (hl : p.terms.f.val < S.val.length) (x : Slice Element) (hx : p.terms.f.val < x.val.length) (f : Element → Result β) (post : β → Prop)
    (h : ∀ a, IsElem .Wide a (inSlot p (nats S.val) (x.val.map pointIn)) → f a ⦃ post ⦄) : (do
      let i ← p.terms.f + 1#usize
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Usize) S { «end» := i }
      let nodes ← view.nodes large_engine.base.Wide.Insts.Large_engineBaseBaseU64 p s
      let a ← large_engine.points.Terms.slot large_engine.base.Wide.Insts.Large_engineBaseBaseU64 p.terms 0#usize
      let v ← large_engine.points.lagrange large_engine.base.Wide.Insts.Large_engineBaseBaseU64 nodes.deref (Array.to_slice (Array.make 1#usize [a]))
      let s4 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Element) x { «end» := nodes.len }
      let a1 ← view.combine v.deref s4
      f a1) ⦃ post ⦄ := by
  have := hp.sizes
  have := usize_big
  step as ⟨i, hi⟩
  step as ⟨s, hs, ls⟩
  have hs : s.val = S.val.take i.val := by simpa [List.slice] using hs
  refine spec_bind (nodes_spec (ρ := .Wide) _ p hp s fun l hl => hS l (List.mem_of_mem_take (hs ▸ hl))) fun nodes hn => ?_
  rw [hs, nats_take, hi] at hn
  generalize hN : ((nats S.val).take (p.terms.f.val + 1)).map (pointAt p.terms .Wide) = N at hn
  have lN : N.length = p.terms.f.val + 1 := by rw [← hN]; simp; omega
  have ln := elems_length hn
  refine spec_bind (Terms.slot_spec (ρ := .Wide) _ p.terms 0#usize (by simp)) fun a ha => ?_
  refine spec_bind (points.lagrange_spec (ρ := .Wide) _ nofun _ _ N [slotAt .Wide 0] (by rwa [deref_val])
    (by rw [to_slice_val]; exact .cons ha .nil) (by omega) (by simp)) fun v hv => ?_
  have lv := elems_length hv
  rw [weightTable_length] at lv
  step as ⟨u, hu, lu⟩
  have hu : u.val = x.val.take N.length := by simpa [List.slice, ln] using hu
  refine spec_bind (combine_spec _ u (by simp [hu] at lv ⊢; omega)) fun r hr => h r ?_
  rw [deref_val, map_pointIn hv, hu, List.map_take, zip_through _ _ _ (by simp; omega)] at hr
  rw [inSlot, hN, ← hr]
  exact pointIn_elem r
@[step] theorem number_spec (p : Profile) (S : Slice Usize) (x : Slice Element) (hp : Seated p) (hS : ∀ l ∈ S.val, l.val < p.terms.n.val)
    (hl : p.terms.f.val < S.val.length) (hx : p.terms.f.val < x.val.length) :
    coordinator.sums.number p S x ⦃ r => r.val = traceOf (inSlot p (nats S.val) (x.val.map pointIn)) ⦄ := by
  simp only [coordinator.sums.number, lift, bind_tc_ok]
  exact slot_zero p hp S hS hl x hx _ _ fun a ha => pointIn_eq ha ▸ trace_spec a
@[step] theorem polynomial_spec (p : Profile) (S : Slice Usize) (x : Slice Element) (hp : Seated p) (hS : ∀ l ∈ S.val, l.val < p.terms.n.val)
    (hl : p.terms.f.val < S.val.length) (hx : p.terms.f.val < x.val.length) :
    coordinator.sums.polynomial p S x ⦃ r => bytes r.val = polynomialBytes p (nats S.val) (x.val.map pointIn) ⦄ := by
  have := hp.sizes
  have := usize_big
  simp only [coordinator.sums.polynomial, lift, bind_tc_ok]
  refine slot_zero p hp S hS hl x hx _ _ fun a ha => spec_bind (put_point_spec a) fun b hb => spec_bind (to_vec_spec _) fun v hv => ?_
  unfold coordinator.sums.polynomial_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length = 64 + 64 * k ∧
    bytes o.val = (pointIn a :: (x.val.map pointIn).take k).flatMap pointBytes) _ _ _ _ (by simp) ⟨by simp [hv], by simp [hv, hb]⟩ ?_ ?_
  · rintro j it it' o hj e ⟨h1, h2⟩
    simp only [coordinator.sums.polynomial_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨y, hy⟩
    refine spec_bind (put_point_spec y) fun c hc => spec_bind (extend_spec _ _ (by simp; omega)) fun o' ho' => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [ho']; omega, ?_⟩
    rw [ho', bytes_append, h2, to_slice_val, hc, List.take_succ_eq_append_getElem (by simp; omega), hy]
    simp
  · rintro it it' o e ⟨-, h2⟩
    simp only [coordinator.sums.polynomial_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, pointIn_eq ha, polynomialBytes]⟩

end Refine.FrazilLarge.Sums
