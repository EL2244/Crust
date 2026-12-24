import Refine.Frazil.Proof.Garble.Rows
/-! # Parts and bundles -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
open seed_engine (k.K)
variable [X : Ext]

theorem rank_spec (all : Slice Usize) (me : Usize) : garble.rank all me ⦃ r =>
    (∃ h : r.val < all.val.length, all.val[r.val] = me) ∨ r.val = all.val.length ∧ me.val ∉ nats all.val ⦄ := by
  unfold garble.rank garble.rank_loop
  refine index_loop _ (fun k (r : Usize) => (∃ h : r.val < all.val.length, all.val[r.val] = me) ∨
    r.val = all.val.length ∧ me.val ∉ (nats all.val).take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro g it it' r hg nx a
    have hg : g.val < all.val.length := by simpa using hg
    simp only [garble.rank_loop.body, nx, bind_tc_ok]
    step as ⟨i, hi⟩
    split <;> rename_i c
    · exact (spec_ok _).2 ⟨_, rfl, .inl ⟨hg, hi ▸ c⟩⟩
    · refine (spec_ok _).2 ⟨_, rfl, a.imp_right fun a => ⟨a.1, ?_⟩⟩
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hg)]
      rw [List.mem_append, not_or]
      refine ⟨a.2, fun e => c (UScalar.eq_of_val_eq ?_)⟩
      simpa [nats, ← hi, eq_comm] using e
  · rintro it it' r nx a
    simp only [garble.rank_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a⟩
/-- S is the seed σ^b at the place of me. -/
def SeedAt (all : List Usize) (me : Usize) (own : List k.K) (b : ℕ) (S : Bytes) : Prop := ∀ g (h : g < all.length), all[g] = me →
  2 * g + 1 < own.length ∧ S = kBytes (elK own[2 * g]! + b * elK own[2 * g + 1]!)
theorem put_parts_spec (W : Words64) (n : garble.Name) (layer : Slice (Array U8 32#usize)) (all : Slice Usize) (me b : Usize) (own : Slice k.K)
    (out : alloc.vec.Vec U8) {S} (hb : b.val < 2) (ha : all.val.length ≤ 32) (hl : ∀ g ∈ nats all.val, g < layer.val.length)
    (hS : SeedAt all.val me own.val b.val S) (ho : out.val.length ≤ 2 ^ 20) :
    garble.put_parts (n, layer) all (me, b) own out ⦃ r => r.val.length = out.val.length + 32 * all.val.length ∧ bytes r.val = bytes out.val ++
      (nats all.val).flatMap fun g => if g = me.val then S else partOf (nameOf n) g me.val b.val (asKeys layer.val)[g]! ⦄ := by
  have := big W
  unfold garble.put_parts garble.put_parts_loop
  rw [flat_by_index]
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = out.val.length + 32 * k ∧ bytes r.val = bytes out.val ++
    (List.range k).flatMap fun i => if (nats all.val)[i]! = me.val then S else
      partOf (nameOf n) (nats all.val)[i]! me.val b.val (asKeys layer.val)[(nats all.val)[i]!]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro g it it' r hg nx ⟨a1, a2⟩
    have hg : g.val < all.val.length := by simpa using hg
    simp only [garble.put_parts_loop.body, nx, bind_tc_ok]
    have l : garble.put_part (n, layer) (all, g) (me, b) own r ⦃ y => y.val.length = r.val.length + 32 ∧ bytes y.val = bytes r.val ++
        if all.val[g.val].val = me.val then S else partOf (nameOf n) all.val[g.val].val me.val b.val (asKeys layer.val)[all.val[g.val].val]! ⦄ := by
      unfold garble.put_part
      step as ⟨i, hi⟩
      have il : i.val < layer.val.length := hi ▸ lt_of_nats hl hg
      rw [← hi]
      split <;> rename_i c
      · have c : i.val ≠ me.val := by scalar_tac
        step as ⟨i1, h1⟩
        obtain rfl : i1 = i := by rw [h1, hi]
        step as ⟨a, ha⟩
        step as ⟨i2, h2⟩
        obtain rfl : i2 = i1 := by rw [h2, hi]
        step as ⟨y, hy⟩
        step as ⟨s, hs⟩
        step as ⟨o, ho⟩
        exact ⟨by simp [ho, hs], by rw [ho, bytes_append, hs, to_slice_val, hy, if_neg c, asKeys_get _ il, ha]⟩
      · have c : i = me := by scalar_tac
        obtain ⟨s1, s2⟩ := hS _ hg (hi ▸ c)
        rw [if_pos (congrArg UScalar.val c), s2, getElem!_pos own.val (2 * g.val + 1) s1, getElem!_pos own.val (2 * g.val) (by omega)]
        split <;> rename_i d
        · step as ⟨j, hj⟩
          step as ⟨y, hy⟩
          refine spec_mono (encodeK_spec y r (by omega)) fun o e => ⟨by rw [bytes_len e]; simp, ?_⟩
          simp [e, d, hy, hj]
        · have d : b.val = 1 := by scalar_tac
          step as ⟨j, hj⟩
          step as ⟨y, hy⟩
          step as ⟨j1, hj1⟩
          step as ⟨j2, hj2⟩
          step as ⟨z, hz⟩
          step as ⟨u, hu⟩
          refine spec_mono (encodeK_spec u r (by omega)) fun o e => ⟨by rw [bytes_len e]; simp, ?_⟩
          simp [e, d, hu, hy, hz, hj, hj1, hj2]
    step with l as ⟨y, b1, b2⟩
    exact ⟨_, rfl, by omega, by rw [b2, a2, range_snoc, List.append_assoc, nats_get _ hg]⟩
  · rintro it it' r nx a
    simp only [garble.put_parts_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using a⟩
theorem parts_spec (W : Words64) (n : garble.Name) (layer : Slice (Array U8 32#usize)) (all : Slice Usize) (me : Usize) (own : Slice k.K)
    {S : ℕ → Bytes} (ha : all.val.length ≤ 32) (hl : ∀ g ∈ nats all.val, g < layer.val.length) (h0 : SeedAt all.val me own.val 0 (S 0))
    (h1 : SeedAt all.val me own.val 1 (S 1)) {Q : ℕ → Bytes}
    (hQ : Q = fun b => (nats all.val).flatMap fun g => if g = me.val then S b else partOf (nameOf n) g me.val b (asKeys layer.val)[g]!) :
    garble.parts n layer all me own ⦃ r => bytes r.val.val = Q 0 ++ Q 1 ∧ (Q 0).length = 32 * all.val.length ∧
      (Q 1).length = 32 * all.val.length ⦄ := by
  have := big W
  unfold garble.parts
  step as ⟨i, _⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  step with put_parts_spec W n layer all me 0#usize own (alloc.vec.Vec.with_capacity U8 i) (by simp) ha hl h0 (by simp) as ⟨a, a1, a2⟩
  simp only [with_capacity_val, List.length_nil, bytes_nil, List.nil_append, Nat.zero_add] at a1 a2
  step with put_parts_spec W n layer all me 1#usize own a (by simp) ha hl h1 (by omega) as ⟨b, b1, b2⟩
  have a3 : bytes a.val = Q 0 := by rw [a2, hQ]
  have b3 : bytes b.val = Q 0 ++ Q 1 := by rw [b2, a3, hQ]
  have l0 := bytes_len a3
  have l1 := bytes_len b3
  rw [List.length_append] at l1
  exact ⟨b3, by omega, by omega⟩

theorem bundle_spec (W : Words64) (n : garble.Name) (layer : Slice (Array U8 32#usize)) (c me b : Usize) (seed : Slice U8)
    (out : alloc.vec.Vec U8) (hc : c.val = layer.val.length) (h : c.val ≤ 32) (ho : out.val.length < 2 ^ 62) :
    garble.bundle n layer (c, me, b) seed out ⦃ r => r.val.length ≤ out.val.length + 1024 ∧ bytes r.val = bytes out.val ++
      bundled (nameOf n) me.val b.val (bytes seed.val)
        (((List.range c.val).erase me.val).flatMap fun l => partOf (nameOf n) me.val l b.val (asKeys layer.val)[l]!) ⦄ := by
  have := big W
  unfold garble.bundle
  have l : garble.bundle_loop ⟨0#usize, c⟩ n layer me b out ⦃ r => r.val.length ≤ out.val.length + 32 * c.val ∧ bytes r.val = bytes out.val ++
      ((List.range c.val).filter (· != me.val)).flatMap fun l => partOf (nameOf n) me.val l b.val (asKeys layer.val)[l]! ⦄ := by
    unfold garble.bundle_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length ≤ out.val.length + 32 * k ∧ bytes r.val = bytes out.val ++
      ((List.range k).filter (· != me.val)).flatMap fun l => partOf (nameOf n) me.val l b.val (asKeys layer.val)[l]!) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro l it it' r hl nx ⟨a1, a2⟩
      rw [List.range_succ, List.filter_append, List.flatMap_append, ← List.append_assoc, ← a2]
      simp only [garble.bundle_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
      split <;> rename_i d
      · have d : l.val ≠ me.val := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨y, hy⟩
        step as ⟨s, hs⟩
        step as ⟨o, ho⟩
        refine ⟨_, rfl, by simp [ho, hs]; omega, ?_⟩
        rw [ho, bytes_append, hs, to_slice_val, hy, ha, ← asKeys_get _ (by omega)]
        simp [d]
      · have d : l.val = me.val := by scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [d]⟩
    · rintro it it' r nx a
      simp only [garble.bundle_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  step with l as ⟨o, a1, a2⟩
  rw [← List.nodup_range.erase_eq_filter] at a2
  have l1 := bytes_len a2
  rw [List.length_append, bytes_length] at l1
  step as ⟨s, back, s1, s2, s3⟩
  step as ⟨t, t1, t2⟩
  have ls : s.val.length = o.val.length - out.val.length := by simp [s1]
  simp only [vec_len_val] at s1 s3
  rw [s3, splice (by omega), List.drop_of_length_le (by omega), List.append_nil]
  refine ⟨by simp; omega, ?_⟩
  rw [bytes_append, bytes_take, t1, s1, bytes_drop, a2, ← bytes_length out.val, List.take_left, List.drop_left]

end Refine.Frazil.Proof
