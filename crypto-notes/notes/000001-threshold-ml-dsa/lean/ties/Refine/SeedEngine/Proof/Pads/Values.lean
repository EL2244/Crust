import Refine.SeedEngine.Proof.Pads.Draw
import Refine.Mldsa.Proof.Scalar
/-! # Pads of residues modulo q -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)
open ControlFlow Rust.Scalar
namespace Pads

theorem byte_at {b : List U8} {t : Tape} {a n : ℕ} (h : bytes b = read t a n) (k : ℕ) (hk : k < n) :
    (b[k]!).val = (t (a + k)).val := by
  have l : b.length = n := by simpa using congrArg List.length h
  have e := congrArg (fun y => (y.getD k 0).val) h
  rw [bytes_getD (by omega)] at e
  rw [getElem!_pos b k (by omega), e]
  simp [Refine.Mldsa.read, List.getD_eq_getElem?_getD, hk]
theorem residues_fill (X : ℕ → ℕ) (b : Slice U8) (pad : Pad) (c : Usize) (hc : c.val ≤ 64) (hl : b.val.length = 3 * c.val)
    (hb : ∀ k < c.val, X k = (b.val[3 * k]!).val + (b.val[3 * k + 1]!).val * 2 ^ 8 + (b.val[3 * k + 2]!).val % 128 * 2 ^ 16) :
    pads.residues_loop0 ⟨0#usize, c⟩ b pad 0#u32 ⦃ r w =>
      (∀ k < c.val, (r.val[k]!).val = X k) ∧ (w.val >>> 31 = 0 ↔ ∀ k < c.val, X k < q) ⦄ := by
  unfold pads.residues_loop0
  refine index_loop _ (fun n (x : Pad × U32) => (∀ k < n, (x.1.val[k]!).val = X k) ∧ (x.2.val >>> 31 = 0 ↔ ∀ k < n, X k < q))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨o, w⟩ hi e ⟨h3, h4⟩
    dsimp only at h3 h4
    simp only [pads.residues_loop0.body, e, bind_tc_ok]
    have hq : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
    have lo : o.val.length = 64 := by simp
    step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post⟩
    step as ⟨i3, i3_post⟩
    step as ⟨i4, i4_post⟩
    step as ⟨i5, i5_post⟩
    step as ⟨i6, i6_post⟩
    step as ⟨i7, i7_post⟩
    step as ⟨i8, i8_post⟩
    step as ⟨i9, i9_post⟩
    step as ⟨i10, i10_post⟩
    step as ⟨i11, i11_post⟩
    step as ⟨i12, i12_post⟩
    step as ⟨i13, i13_post⟩
    step as ⟨i14, i14_post⟩
    step as ⟨i15, i15_post⟩
    step as ⟨x, x_post⟩
    step as ⟨s, s_post⟩
    step as ⟨i17, i17_post⟩
    step as ⟨x', hx'⟩
    have ex' : x' = x := by rw [hx']; simp [s_post]
    subst ex'
    step as ⟨i18, i18_post⟩
    step as ⟨over1, over1_post⟩
    have b0 : i3.val = (b.val[3 * i.val]!).val := by
      rw [i3_post, U8.cast_U32_val_eq, i2_post, ← i1_post, getElem!_pos]
    have b1 : i7.val = (b.val[3 * i.val + 1]!).val := by
      rw [i7_post, U8.cast_U32_val_eq, i6_post, ← i4_post, ← i5_post, getElem!_pos]
    have b2 : i13.val = (b.val[3 * i.val + 2]!).val := by
      rw [i13_post, U8.cast_U32_val_eq, i12_post, ← i10_post, ← i11_post, getElem!_pos]
    have l0 : (b.val[3 * i.val]!).val < 2 ^ 8 := UScalar.hBounds _
    have l1 : (b.val[3 * i.val + 1]!).val < 2 ^ 8 := UScalar.hBounds _
    have e8 : i8.val = i7.val * 2 ^ 8 := by rw [i8_post, Nat.shiftLeft_eq, U32.size_eq]; omega
    have e9 : i9.val = i3.val + i7.val * 2 ^ 8 := by rw [i9_post]; exact or_high (by omega) e8
    have e14 : i14.val = i13.val % 2 ^ 7 := by rw [i14_post]; exact and_low rfl
    have e15 : i15.val = i14.val * 2 ^ 16 := by rw [i15_post, Nat.shiftLeft_eq, U32.size_eq]; omega
    have ex : x'.val = X i.val := by
      rw [x_post, or_high (k := 16) (by omega) e15, hb _ hi]; omega
    have xl : x'.val < 2 ^ 23 := by rw [ex, hb _ hi]; omega
    have e18 : i18.val >>> 31 = if i17.val < x'.val then 1 else 0 := by
      rw [i18_post]; exact top_of_sub (ty := .U32) (k := 31) rfl (by omega) (by omega)
    refine ⟨_, rfl, fun k hk => ?_, ?_⟩
    · rw [s_post, Array.set_val_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
      · rw [← h3 k c]; simp_lists
      · rw [← ex]; simp_lists
    · rw [over1_post, UScalar.val_or, Nat.shiftRight_or_distrib, Nat.or_eq_zero_iff, h4, Nat.forall_lt_succ_right, e18, ← ex]
      have : q = 8380417 := rfl
      refine and_congr_right fun _ => ?_
      split <;> omega
  · rintro it it' ⟨o, w⟩ e h
    simp only [pads.residues_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem cast_eq {r s : ℕ} (hr : r < q) (e : (r : Fq) = (s : Fq)) : r = s % q := by
  rw [← Nat.mod_eq_of_lt hr]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
theorem residues_run (t : Tape) (plus : Bool) (b : Slice U8) (s : Slice U32) (a : ℕ) (hs : s.val.length ≤ 64)
    (hb : bytes b.val = read t a (3 * s.val.length)) (hx : ∀ u < s.val.length, (s.val[u]!).val < q) :
    pads.residues b s plus ⦃ k y => k.val = (good q (fun k => triple t (a + 3 * k)) s.val.length).length ∧
      Moved (shift q plus) s.val y.val (good q (fun k => triple t (a + 3 * k)) s.val.length) k.val ⦄ := by
  have hq : mldsa.ring.Q.val = q := by simp [mldsa.ring.Q, q]
  have lx : (Slice.len s).val = s.val.length := by simp
  show (do
    let (pad1, w) ← pads.residues_loop0 ⟨0#usize, Slice.len s⟩ b (Array.repeat 64#usize 0#u32) 0#u32
    tail mldsa.ring.Q mldsa.ring.add mldsa.ring.sub s plus pad1 w) ⦃ _ ⦄
  step with residues_fill (fun k => triple t (a + 3 * k)) b (Array.repeat 64#usize 0#u32) s.len (by omega)
    (by simpa using congrArg List.length hb) (fun k hk => by
      rw [triple_eq, byte_at hb _ (by omega), byte_at hb _ (by omega), byte_at hb _ (by omega), Nat.add_assoc a, Nat.add_assoc a])
    as ⟨pad, w, f1, f2⟩
  rw [lx] at f1 f2
  rw [← hq] at hx f2 ⊢
  refine tail_spec _ (by rw [hq]; decide) (fun x y h1 h2 => ?_) (fun x y h1 h2 => ?_) _ s plus pad w hs hx f1
    (fun k _ => (Nat.mod_lt _ (by norm_num)).trans (by norm_num)) f2
  · rw [hq] at h1 h2 ⊢
    exact spec_mono (Refine.Mldsa.add_spec x y h1 h2) fun r hr => cast_eq hr.1 (by simpa using hr.2)
  · rw [hq] at h1 h2 ⊢
    refine spec_mono (Refine.Mldsa.sub_spec x y h1 h2) fun r hr => cast_eq hr.1 (hr.2.trans ?_)
    simp only [Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_sub h2.le, ZMod.natCast_self]
    ring

end Pads
open Pads
theorem add_values_spec (W : Words64) {p n t next l j} (i : Usize) (x : alloc.vec.Vec U32) (plus : Bool) (h : Holds p n t next)
    (hi : i.val < n) (hj : j ≤ 2 ^ 56) (hx : Red x.val) (e : manyBelowQ (t i.val) x.val.length (next i.val) = some (l, j)) :
    pads.Pads.add p i (.Values x) plus ⦃ p' r =>
      ∃ y, r = .Values y ∧ nats y.val = moved q plus (nats x.val) l ∧ Holds p' n t (Function.update next i.val j) ⦄ := by
  simp only [pads.Pads.add]
  have key := add_loop W (m := q) i 3#usize x plus (triple (t i.val)) (f := pads.residues)
    (fun r a l => manyBelowQ (t i.val) r a = some (l, j)) (by decide) (by decide)
    (fun e => (Prod.mk.inj (Option.some.inj e)).2) (fun e => ⟨(manyBelowQ_facts e).1, (manyBelowQ_facts e).2.2⟩)
    (fun e c hc => many_pass e c hc) (residues_run (t i.val) plus) h hi hj hx e
  refine spec_bind (Pₘ := _) key ?_
  rintro ⟨p', y⟩ ⟨h1, h2⟩
  exact (spec_ok _).2 ⟨y, rfl, h1, h2⟩

end Refine.SeedEngine.Proof
