import Refine.Ogive.Proof.Making.Late
/-! # Show -/
noncomputable section
namespace Refine.Ogive.Pooling
set_option linter.unusedSectionVars false
attribute [local irreducible] Row.program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
variable [X : ogive.Ext] {φ : Fns} {x : making.Making} {m : Making} {y : signer.Signer} {s : Signer} {u : making.Run} {r : Run}
variable (hX : Computes φ) (h : IsHead x m) (f : m.τ.form = .three) (hd : m.digests.length = 384)
include hX h f hd
theorem show_spec (k : IsRun m.τ.row m.order.kits (m.τ.row.program.layers + 1) u r) (hr : m.round = m.τ.row.program.layers + 4)
    (hp : ∀ c ∈ r.pairs, c.length = 96) (b : Slice U8) :
    making.Making.show x u b ⦃ v => Gave (IsMade IsMaking m.τ) v (m.show φ r (bytes b.val)) ⦄ := by
  have := usize_big; have er := h.round.1; have e32 := mac_eq; have e96 := pair_eq
  obtain ⟨l1, l2, l3⟩ := k.layers
  unfold making.Making.show Making.show
  step as ⟨len, el⟩
  step as ⟨i1, e1⟩
  split
  · rw [need_neg (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  have l : b.length = 256 := by scalar_tac
  rw [need_pos (by rw [bytes_length]; exact l), step_ok]
  refine spec_bind (to_bytes b len (n := 128) (by omega) (by omega)) fun before eb =>
    spec_bind (from_bytes b len (n := 128) (by omega) (by omega)) fun next en => spec_bind (party_spec h _ (by decide)) fun p1 q1 =>
    spec_bind (run_chain_spec k _ (by decide)) fun c1 ec1 => spec_bind (holds_spec hX k _ _ p1 (by decide) (by omega) before _ (by omega)) fun b1 g1 =>
    spec_bind (party_spec h _ (by decide)) fun p0 q0 => spec_bind (run_chain_spec k _ (by decide)) fun c0 ec0 =>
    spec_bind (holds_spec hX k _ _ p0 (by decide) (by omega) next _ (by omega)) fun b2 g2 => ?_
  rw [ec1, er, q1, eb.1] at g1
  rw [ec0, er, q0, en.1] at g2
  subst g1 g2
  split
  swap
  · rename_i c; rw [need_neg (by simpa using c)]; exact (spec_ok _).2 rfl
  rename_i c
  rw [need_pos (by simpa using c), step_ok, ← eb.1, ← en.1]
  have pr (i : Usize) (hi : i.val < 2) : u.pairs.index_usize i ⦃ v => bytes v.deref.val = r.pairs[i.val]! ∧ v.deref.length = 96 ⦄ :=
    spec_mono (array_at _ _ hi) fun v ev => by
      have e : bytes v.deref.val = r.pairs[i.val]! := by rw [← k.pairs.1, owned_at _ (by simpa using hi), deref_val, ev]
      have n : i.val < r.pairs.length := by rw [← k.pairs.1]; simpa [owned] using hi
      exact ⟨e, by rw [Slice.length, ← bytes_length, e, getElem!_pos r.pairs _ n]; exact hp _ (List.getElem_mem n)⟩
  refine spec_bind (party_spec h _ (by decide)) fun p0 q0 => spec_bind (to_bytes next _ e96 (by omega)) fun s2 e2 =>
    spec_bind (padded_spec hX k _ _ p0 (by decide) (by omega) s2) fun one e1' => spec_bind (party_spec h _ (by decide)) fun p1 q1 =>
    spec_bind (to_bytes before _ e96 (by omega)) fun s3 e3 => spec_bind (padded_spec hX k _ _ p1 (by decide) (by omega) s3) fun two e2' =>
    spec_bind (pr _ (by decide)) fun w0 g0 => spec_bind (accepts_spec _ _ (by rw [Slice.length, deref_val, e1'.2, e2.2]) g0.2) fun b1 t1 =>
    spec_bind (pr _ (by decide)) fun w1 g1 => spec_bind (accepts_spec _ _ g1.2 (by rw [Slice.length, deref_val, e2'.2, e3.2])) fun b2 t2 => ?_
  rw [g0.1, deref_val, e1'.1, e2.1, er, q0] at t1
  rw [g1.1, deref_val, e2'.1, e3.1, er, q1] at t2
  subst t1 t2
  split
  swap
  · rename_i c; rw [need_neg (by simpa using c)]; simp only [kept_eq, bind_tc_ok, if_true]; exact (spec_ok _).2 rfl
  rename_i c
  rw [need_pos (by simpa using c), step_ok, pure_eq]
  refine spec_bind (making_fold_spec hX h k next before) fun u1 k2 => spec_bind (fresh_second _) fun f2 ef => ?_
  rw [h.fresh] at ef
  have lf : f2.val.length = 48 := by rw [← bytes_length, ef, ← h.fresh]; simp
  simp only [to_vec_eq, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, cheat_eq, full_index]
  step as ⟨_, _⟩
  step as ⟨i, ei⟩
  refine spec_bind (mac_spec hX k2 _ i _ (by decide) (by omega) _ _) fun m0 g0 => ?_
  step as ⟨j, ej⟩
  refine spec_bind (mac_spec hX k2 _ j _ (by decide) (by omega) _ _) fun m1 g1 => spec_bind (array_at _ _ (by decide)) fun a0 t0 =>
    spec_bind (array_at _ _ (by decide)) fun a1 t1 => ?_
  obtain rfl : a0 = m0 := t0
  obtain rfl : a1 = m1 := t1
  refine spec_bind (join_spec _ _ (by simp; omega)) fun v ev => spec_bind (join_spec _ _ (by simp [ev, lf]; omega)) fun z ez =>
    next_spec h (by omega) hd _ _ z ?_ fun q eq hq => ⟨hq, ?_⟩
  · simp only [deref_val, vec_mk_val, empty_bytes, ef, h.i, show i.val = m.round + 1 by omega, show j.val = m.round + 1 by omega] at g0 g1
    rw [Same, ez, deref_val, deref_val, ev, bytes_append, bytes_append, to_slice_val, to_slice_val, g0, g1, vec_mk_val, ef]; rfl
  · rw [eq]
    refine ⟨f, by show 3 ≤ m.round + 1; omega, by show m.round + 1 ≤ m.τ.row.program.layers + 5; omega, ?_,
      fun g => absurd g (by show m.round + 1 ≠ m.τ.row.program.layers + 4; omega)⟩
    show IsRun m.τ.row m.order.kits (min (m.round + 1 - 2) (m.τ.row.program.layers + 1)) _ _
    rwa [min_eq_right (by omega)]
end Refine.Ogive.Pooling
