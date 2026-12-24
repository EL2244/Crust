import Refine.Frazil.Proof.Draw.AddLabel
/-! # A kit and gamma added to their sums -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Add
variable [X : Ext] {aes : Cipher} {σ : Source} {p : Profile}

omit X in
theorem Kitted.congr {s n : ℕ} {reach reach' : ℕ → ℕ} {k : draw.Kits} (hk : Kitted σ p s n reach k) (e : ∀ i < n, reach' i = reach i) :
    Kitted σ p s n reach' k :=
  ⟨hk.firsts, ⟨hk.masks.1, fun i hi => e i hi ▸ hk.masks.2 i hi⟩, hk.scaled.1, fun i hi => e i hi ▸ hk.scaled.2 i hi⟩
omit X in
theorem SumGamma.three (h3 : Three p) {y a a' : ℕ} {g s : List U128} (h : SumGamma σ p y a g s) : SumGamma σ p y a' g s := by
  have : ifTwo p 128 = 0 := if_pos h3
  exact ⟨⟨h.gamma.1, fun i hi => by omega⟩, h.scaled.1, fun i hi => by omega⟩

omit X in
theorem along_add {R : Type} [CommRing R] (two : (2 : R) ^ 32 = 0) (z : R) (m : ℕ) {f g w : ℕ → ℕ} {x : ℕ}
    (h : ∀ d < m, f d = (g d + x * w d) % 2 ^ 32) : along z m f = along z m g + x * along z m w := by
  simp only [along, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [h d (Finset.mem_range.1 hd), Proof.Gr.cast_mod two]
  push_cast; ring
omit X in
theorem widen (x : U64) : (UScalar.cast .U128 x).val = x.val := U64.cast_U128_val_eq x
omit X in
theorem add_mul128 (s : U128) (a b : U64) (h : s.val + a.val * b.val < 2 ^ 128) : (core.num.U128.wrapping_add s
    (core.num.U128.wrapping_mul (UScalar.cast .U128 a) (UScalar.cast .U128 b))).val = s.val + a.val * b.val := by
  have := wmul128 (UScalar.cast .U128 a) (UScalar.cast .U128 b) (by rw [widen, widen]; omega)
  rw [widen, widen] at this
  rw [wadd128 _ _ (by omega), this]

omit X in
theorem turn_spec (w sum : Array U32 8#usize) (piece : U64) (h : piece.val < 2 ^ 32) :
    draw.Task.add_kit_loop ⟨0#usize, 8#usize⟩ w piece sum ⦃ r => ∀ c < 8, nth r.val c = (nth sum.val c + piece.val * nth w.val c) % 2 ^ 32 ⦄ := by
  unfold draw.Task.add_kit_loop
  refine spec_mono (fill_loop _ (fun c v => v.val = (nth sum.val c + piece.val * nth w.val c) % 2 ^ 32) _ _ sum (by simp) (by simp) ?_ ?_)
    fun r hr c hc => by rw [nth_eq]; exact hr.1 c (by simp) hc
  · intro i it it' x _ hi e _ rest
    have hi : i.val < 8 := hi
    simp only [draw.Task.add_kit_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨y, hy⟩
    refine ⟨_, ?_, by rw [hy]⟩
    have eu : u.val = nth sum.val i.val := by rw [nth_eq, ← rest i.val (.inr le_rfl), hu, getElem!_pos]
    have ev : v.val = nth w.val i.val := by rw [hv, nth_get]
    rw [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, UScalar.cast_val_eq, Rust.Scalar.size_eq, eu, ev]
    show (_ + _ * (piece.val % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 = _
    rw [Nat.mod_eq_of_lt h, Nat.add_mod_mod, Nat.mul_comm]
  · intro it it' x e
    simp [draw.Task.add_kit_loop.body, e]

theorem add_kit_spec (R : Real X aes) (ha : σ.aes = aes) (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) (a : Usize)
    (h : a.val < σ.keys.sets.val.length) {s n count : ℕ} {reach : ℕ → ℕ} (pair : Slice U64) (w : draw.Weights) (k : draw.Kits) (i : Usize)
    (hi : i.val < n ∧ p.slots.val * i.val + s < 2 ^ 20) (hw : IsWeights σ p s a.val count w) (hk : Kitted σ p s n reach k) (hr : reach i.val = a.val)
    (hx : Holds σ a.val pair.val (kitAt (p.slots.val * i.val + s)) 1) : draw.Task.add_kit t a pair w k i ⦃ x k' => x.val.length = 2 ∧
      Kitted σ p s n (Function.update reach i.val (a.val + 1)) k' ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, few, -, -, dg, -⟩ := G.sizes
  have d8 : σ.deg ≤ 8 := by rcases dg with e | e | e <;> omega
  have xl : pair.val.length = 2 := hx.1
  have fl : k.firsts.val.length = n := by simpa using congrArg List.length hk.firsts
  have ml := hk.masks.1
  have sl := hk.scaled.1
  have big := m_lt G
  unfold draw.Task.add_kit
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  step as ⟨b, hb⟩
  have eb : b.val = kitAt (p.slots.val * i.val + s) := by
    rw [hb, ← nth_get, nth, hk.firsts, getElem!_pos _ _ (by simpa using hi.1)]; simp
  have lb : b.val < 2 ^ 56 := by rw [eb, kitAt]; omega
  refine spec_bind (mend_spec R σ ha G.fit _ ht.pieces a b h pair _ (m₀ p) ht.m.range ht.m.bound ⟨lb, by omega⟩
    fun j hj => eb ▸ hx.2 j (by omega)) fun x ⟨x1, x2⟩ => ?_
  rw [xl] at x1 x2
  have c22 : profile.CIRCLE.val = 22 := by simp [profile.CIRCLE]
  step as ⟨M, hM⟩
  have eM : M.val = 2 ^ 22 := by rw [hM, c22]; simp [U64.size, U64.numBits]
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  have eu : u.val = σ.eight (m₀ p) a.val (4 * b.val) := by rw [hu, ← nth_get]; exact x2 0 (by omega)
  have ev : v.val = σ.eight (m₀ p) a.val (4 * b.val + 2) := by rw [hv, ← nth_get]; exact x2 1 (by omega)
  rw [ht.fixed.2.2.1]
  refine spec_bind (scale_spec ht.m M u v (by omega)) fun ⟨value, piece⟩ ⟨v1, v2, v3⟩ => ?_
  have pos : 0 < m₀ p := by have := ht.m.range; omega
  have lv : value.val < 2 ^ 49 := by have := Nat.mod_lt u.val pos; omega
  obtain ⟨q1, q2⟩ := hr ▸ hk.masks.2 i.val hi.1
  have prod := Nat.mul_le_mul lv.le (hw.m.1.trans big).le
  step as ⟨old, ho⟩
  have eo : old.val = nth k.masks.val i.val := by rw [ho, nth_get]
  simp only [lift, bind_tc_ok]
  step as ⟨_, back, _, hback⟩
  step as ⟨sum, hsum⟩
  refine spec_bind (turn_spec w.ring sum piece (by omega)) fun new hnew => ?_
  step as ⟨_, back', _, hback'⟩
  subst hback hback'
  refine ⟨x1, hk.firsts, ⟨by simpa using ml, fun j hj => ?_⟩, by simpa using sl, fun j hj => ?_⟩
  · simp only [alloc.vec.Vec.set_val_eq]
    rw [nth_set (by omega)]
    split
    · subst j
      rw [Function.update_self, formTo_free, add_mul128 _ _ _ (by omega), eo]
      refine ⟨?_, by omega⟩
      rw [Nat.cast_add, q1, Nat.cast_mul, hw.m.2, v1, eu, eb]; rfl
    · rw [Function.update_of_ne ‹_›]; exact hk.masks.2 j hj
  · simp only [alloc.vec.Vec.set_val_eq]
    by_cases e : j = i.val
    · subst e
      have e1 : (k.scaled.val.set i.val new)[i.val]! = new := by simp_lists
      have e2 : k.scaled.val[i.val]! = sum := by rw [hsum, getElem!_pos]
      have e3 := hk.scaled.2 i.val hi.1
      rw [hr, e2] at e3
      rw [Function.update_self, e1]
      refine (along_add (Proof.two_pow_G _ le_rfl) _ _ fun d hd => hnew d (by omega)).trans (Eq.trans ?_ (formTo_free ..).symm)
      rw [hw.ring.2, e3, v2, eM, eu, ev, eb]
      rfl
    · rw [Function.update_of_ne e, show (k.scaled.val.set i.val new)[j]! = k.scaled.val[j]! by simp_lists]
      exact hk.scaled.2 j hj

end Refine.Frazil.Draw
