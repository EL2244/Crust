import Refine.RimeWider.Proof.Keygen.Base
/-! # Lists of bodies -/
noncomputable section
namespace Refine.RimeWider.Lengths
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_index slice_index)

theorem take_succ_get {α : Type} [Inhabited α] (l : List α) {k : ℕ} (h : k < l.length) : l.take (k + 1) = l.take k ++ [l[k]!] := by
  rw [getElem!_pos l k h, List.take_succ_eq_append_getElem h]
theorem owned_take_succ (v : List (alloc.vec.Vec U8)) {k : ℕ} (h : k < v.length) :
    owned (v.take (k + 1)) = owned (v.take k) ++ [bytes (v[k]!).val] := by
  rw [take_succ_get v h]; simp [owned]
theorem flatten_take_le (v : List (alloc.vec.Vec U8)) (k : ℕ) : (owned (v.take k)).flatten.length ≤ (owned v).flatten.length := by
  conv_rhs => rw [← List.take_append_drop k v]
  simp only [owned, List.map_append, List.flatten_append, List.length_append]; omega
theorem get_mem {α : Type} [Inhabited α] {l : List α} {k : ℕ} (h : k < l.length) : l[k]! ∈ l := by
  rw [getElem!_pos l k h]; exact List.getElem_mem h

theorem digest_of_spec (b : Slice U8) (h : 64 ≤ b.val.length) : keygen.digest_of b ⦃ a => a.val = b.val.take 64 ⦄ := by
  unfold keygen.digest_of
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨s, hs, hl⟩
  step as ⟨t, ht⟩
  rw [ht, Array.from_slice_val _ _ (by simpa using hl), hs]
  simp [List.slice]
theorem digests_of_spec (v : Values) (h : ∀ b ∈ v.val, 64 ≤ b.val.length) :
    keygen.digests_of v ⦃ y => y.val.map (bytes ·.val) = (owned v.val).map (·.take 64) ⦄ := by
  have top := v.property
  unfold keygen.digests_of keygen.digests_of_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (Array U8 64#usize)) => o.val.length = k ∧
    o.val.map (bytes ·.val) = (owned (v.val.take k)).map (·.take 64)) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
  · rintro j it it' o hj e ⟨hl, ho⟩
    have hj : j.val < v.val.length := by simpa using hj
    simp only [keygen.digests_of_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_index _ _ hj) fun u hu => ?_
    refine spec_bind (digest_of_spec _ (by rw [deref_val, hu]; exact h _ (get_mem hj))) fun a ha => ?_
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by simp [ho', hl], ?_⟩
    rw [ho', owned_take_succ _ hj, List.map_append, List.map_append, ho, List.map_singleton, List.map_singleton, ha, deref_val, hu,
      bytes_take]
  · rintro it it' o e ⟨-, ho⟩
    simp only [keygen.digests_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
theorem tails_of_spec (v : Values) (h : ∀ b ∈ v.val, 64 ≤ b.val.length) :
    keygen.tails_of v ⦃ y => owned y.val = (owned v.val).map (·.drop 64) ⦄ := by
  have top := v.property
  unfold keygen.tails_of keygen.tails_of_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => o.val.length = k ∧
    owned o.val = (owned (v.val.take k)).map (·.drop 64)) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
  · rintro j it it' o hj e ⟨hl, ho⟩
    have hj : j.val < v.val.length := by simpa using hj
    simp only [keygen.tails_of_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_index _ _ hj) fun u hu => ?_
    have hu' : 64 ≤ u.val.length := hu ▸ h _ (get_mem hj)
    step as ⟨s, hs, _⟩
    step as ⟨w, hw⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by simp [ho', hl], ?_⟩
    rw [owned_take_succ _ hj, List.map_append, ← ho, ho', List.map_singleton, ← hu, ← bytes_drop]
    simp only [owned, List.map_append, List.map_singleton, hw, hs]
  · rintro it it' o e ⟨-, ho⟩
    simp only [keygen.tails_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
theorem joined_spec (v : Values) (h : (owned v.val).flatten.length < 2 ^ 31) :
    keygen.joined v ⦃ (Same · (owned v.val).flatten) ⦄ := by
  have big := usize_big
  unfold keygen.joined keygen.joined_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = (owned (v.val.take k)).flatten) _ _ _ _ (by simp)
    (by simp [owned]) ?_ ?_
  · intro j it it' o hj e ho
    have hj : j.val < v.val.length := by simpa using hj
    have k := flatten_take_le v.val (j.val + 1)
    rw [owned_take_succ _ hj, List.flatten_append, ← ho, List.length_append] at k
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, bytes_length] at k
    simp only [keygen.joined_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_index _ _ hj) fun u hu => ?_
    refine spec_bind (extend_spec _ _ (by rw [deref_val, hu]; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho', owned_take_succ _ hj, bytes_append, ho, deref_val, hu]; simp
  · intro it it' o e ho
    simp only [keygen.joined_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [Same] using ho⟩
theorem both_spec (a b : Slice U8) (h : a.val.length + b.val.length < 2 ^ 32) : keygen.both a b ⦃ v => v.val = a.val ++ b.val ⦄ := by
  have big := usize_big
  unfold keygen.both
  step as ⟨room, _⟩
  have empty : (alloc.vec.Vec.with_capacity U8 room).val = [] := rfl
  refine spec_bind (extend_spec _ _ (by rw [empty, List.length_nil]; omega)) fun front ef => ?_
  rw [empty, List.nil_append] at ef
  exact spec_mono (extend_spec _ _ (by rw [ef]; omega)) fun out eo => by rw [eo, ef]
theorem openings_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) (v : Values) (h : v.val.length ≤ 64) :
    keygen.openings v ⦃ (Same · ((owned v.val).flatMap (φ.H "opening" [·]))) ⦄ := by
  have big := usize_big
  unfold keygen.openings keygen.openings_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length = 64 * k ∧
    bytes o.val = (owned (v.val.take k)).flatMap (φ.H "opening" [·])) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
  · rintro j it it' o hj e ⟨hl, ho⟩
    have hj : j.val < v.val.length := by simpa using hj
    simp only [keygen.openings_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_index _ _ hj) fun u hu => ?_
    refine spec_bind (hX.opening _) fun a ha => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, by simp [ho', hl]; omega, ?_⟩
    rw [ho', owned_take_succ _ hj, bytes_append, ho, to_slice_val, ha, deref_val, hu]; simp
  · rintro it it' o e ⟨-, ho⟩
    simp only [keygen.openings_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [Same] using ho⟩
end Refine.RimeWider.Lengths
