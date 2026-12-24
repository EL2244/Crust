import Refine.Rime87.Proof.Base
import Refine.Rime87.Proof.PackMath
import Refine.Rime87.Proof.Wire
/-! # pack.rs on one polynomial -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding
open Common hiding fixed
open Rust.Scalar

/-! ## From polynomials to vectors -/
theorem coef_at (v : List Poly) (l : ℕ) {k : ℕ} (hk : k < 256) : coef v (256 * l + k) = co1 v[l]! k := by
  rw [coef, show (256 * l + k) / 256 = l by omega, show (256 * l + k) % 256 = k by omega]
theorem coef_all {v : List Poly} {n : ℕ} {P : ℕ → ℤ → Prop} :
    (∀ i < 256 * n, P i (coef v i)) ↔ ∀ l < n, ∀ k < 256, P (256 * l + k) (co1 v[l]! k) :=
  ⟨fun h l hl k hk => by rw [← coef_at v l hk]; exact h _ (by omega), fun h i hi => by
    have := h (i / 256) (by omega) (i % 256) (by omega); rwa [Nat.div_add_mod] at this⟩
theorem in_iff {lo hi : ℤ} {v : List Poly} : In lo hi v ↔ ∀ i < 256 * v.length, lo ≤ coef v i ∧ coef v i < hi := by
  rw [coef_all (P := fun _ x => lo ≤ x ∧ x < hi)]
  exact ⟨fun h l hl => h _ (get_mem hl), fun h a ha => by obtain ⟨l, hl, rfl⟩ := mem_get ha; exact h l hl⟩
theorem co1_set (a : Poly) (i : Usize) (hi : i.val < 256) (x : I32) (k : ℕ) :
    co1 (a.set i x) k = if k = i.val then x.val else co1 a k := by
  simp only [co1, Array.set_val_eq]
  rw [get_set _ _ _ _ (by simpa using hi)]
  split_ifs <;> rfl

theorem zeros_eq (n : Usize) : arith.zeros n ⦃ r => r.val = List.replicate n.val (Array.repeat 256#usize 0#i32) ⦄ := by
  unfold arith.zeros
  dsimp only
  generalize Array.repeat 256#usize 0#i32 = a
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 a fun x _ => rfl)
  exact spec_mono (alloc.vec.from_elem_spec _ _ n e) fun v h => h.1

theorem Took.fills {b m k acc held r : ℕ} {x : Bytes} (h : Took b x m k acc held) (hk : k + r ≤ x.length) :
    Took b x m (k + r) (acc ||| Rust.number ((x.drop k).take r) <<< held) (held + 8 * r) := by
  rw [or_shift h.small]
  refine ⟨by have := h.count; omega, hk, ?_⟩
  rw [List.take_add, number_append, List.length_take, min_eq_left h.within, pow256, h.count, pow_add, mul_assoc,
    Nat.add_mul_div_left _ _ (by positivity), ← h.value, mul_comm]
theorem low_mask (bits : U32) (hb : bits.val ≤ 32) {β : Type} {f : U64 → Result β} {P : β → Prop}
    (h : ∀ m : U64, m.val = 2 ^ bits.val - 1 → f m ⦃ P ⦄) :
    (do let i1 ← 1#u64 <<< bits; let i2 ← i1 - 1#u64; f i2 : Result β) ⦃ P ⦄ := by
  have : 2 ^ bits.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hb
  have p : 0 < 2 ^ bits.val := by positivity
  step as ⟨i, hi⟩
  simp only [Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.numBits, one_mul] at hi
  rw [Nat.mod_eq_of_lt (by omega)] at hi
  step as ⟨j, hj⟩
  exact h j (by omega)

theorem take_poly_spec (b : Slice U8) (bits : U32) (hb : 0 < bits.val ∧ bits.val ≤ 25) (hl : b.val.length = 32 * bits.val) :
    pack.take_poly b bits ⦃ o => ∀ k < 256, co1 o k = (Rust.number (bytes b.val) / 2 ^ (bits.val * k) % 2 ^ bits.val : ℕ) ⦄ := by
  unfold pack.take_poly pack.take_poly_loop
  refine index_loop _ (fun m (s : U64 × U32 × Usize × Poly) => Took bits.val (bytes b.val) m s.2.2.1.val s.1.val s.2.1.val ∧
    s.2.1.val < 32 ∧ 4 ∣ s.2.2.1.val ∧ ∀ k < m, co1 s.2.2.2 k = (Rust.number (bytes b.val) / 2 ^ (bits.val * k) % 2 ^ bits.val : ℕ))
    _ _ _ _ (by simp) ⟨Took.start, by simp, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨acc, n, p, o⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hi : i.val < 256 := hi
    unfold pack.take_poly_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (Pₘ := fun s : U64 × U32 × Usize => Took bits.val (bytes b.val) i.val s.2.2.val s.1.val s.2.1.val ∧
      bits.val ≤ s.2.1.val ∧ s.2.1.val < 32 + bits.val ∧ 4 ∣ s.2.2.val) ?_ ?_
    · split
      · have c : n.val < bits.val := by scalar_tac
        have := h1.count
        have : bits.val * i.val + bits.val ≤ bits.val * 256 := by nlinarith
        have w : p.val + 4 ≤ b.val.length := by omega
        step*
        have e8 : i8.val = Rust.number (((bytes b.val).drop p.val).take 4) := by
          rw [show i8 = core.num.U32.from_le_bytes _ from ueq i8_post, u32_from_le, ← bytes_drop, ← bytes_take]
          congr 2
          refine List.ext_getElem (by simp; omega) fun j a _ => ?_
          have : j < 4 := by simpa using a
          interval_cases j <;> simp [i1_post, i3_post, i5_post, i7_post, i2_post, i4_post, i6_post]
        have e9 : i9.val = i8.val := by rw [i9_post]; simp
        have lt : i9.val <<< n.val < 2 ^ (n.val + 32) := shift_lt (by rw [e9]; scalar_tac)
        have : 2 ^ (n.val + 32) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega), e9, e8] at i10_post
        refine ⟨?_, by omega, by omega, by omega⟩
        rw [at2_post, n2_post, acc2_post, UScalar.val_or, i10_post]
        exact h1.fills (r := 4) (by simpa using w)
      · exact (spec_ok _).2 ⟨h1, by scalar_tac, by dsimp only; omega, h3⟩
    · rintro ⟨acc, n, p⟩ ⟨g1, g2, g3, g4⟩
      dsimp only at g1 g2 g3 g4 ⊢
      refine low_mask bits (by omega) fun m hm => ?_
      have lo := and_low (x := acc) hm
      have : 2 ^ bits.val ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) hb.2
      have : acc.val % 2 ^ bits.val < 2 ^ bits.val := Nat.mod_lt _ (by positivity)
      rw [show lift (acc &&& m) = ok (acc &&& m) from rfl, bind_tc_ok]
      refine spec_bind (UScalar.hcast_inBounds_spec .I32 _ (by scalar_tac)) fun v hv => ?_
      step as ⟨a, ha⟩
      step as ⟨acc', h5, _⟩
      step as ⟨n', h6, _⟩
      refine ⟨_, rfl, by rw [h5, h6]; exact g1.give g2, by dsimp only; omega, g4, fun k hk => ?_⟩
      dsimp only
      rw [ha, co1_set _ _ hi]
      split_ifs with c
      · rw [hv, lo, g1.low g2, c]
      · exact h4 k (by omega)
  · rintro it it' ⟨acc, n, p, o⟩ e ⟨-, -, -, h4⟩
    unfold pack.take_poly_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h4⟩

theorem put_poly_spec (out : alloc.vec.Vec U8) (p : Poly) (bits : U32) (hb : 0 < bits.val ∧ bits.val ≤ 32)
    (h : out.val.length + 32 * bits.val ≤ Usize.max) : pack.put_poly out p bits ⦃ r => ∃ w, bytes r.val = bytes out.val ++ w ∧
      w.length = 32 * bits.val ∧ Rust.number w = joined bits.val (fun k => (co1 p k % 2 ^ bits.val).toNat) 256 ⦄ := by
  unfold pack.put_poly pack.put_poly_loop
  refine index_loop _ (fun m (s : alloc.vec.Vec U8 × U64 × U32) => ∃ w, bytes s.1.val = bytes out.val ++ w ∧
    Wrote bits.val (fun k => (co1 p k % 2 ^ bits.val).toNat) m w s.2.1.val s.2.2.val ∧ s.2.2.val < 32 ∧ 4 ∣ w.length)
    _ _ _ _ (by simp) ⟨[], by simp, Wrote.start, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨o, acc, n⟩ hi e ⟨w, h0, h1, h2, h3⟩
    dsimp only at h0 h1 h2
    have hi : i.val < 256 := hi
    unfold pack.put_poly_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (array_index p i (by simpa using hi)) fun x hx => ?_
    rw [show lift (IScalar.hcast .U64 x) = ok (IScalar.hcast .U64 x) from rfl, bind_tc_ok]
    refine low_mask bits hb.2 fun m hm => ?_
    have lo : (IScalar.hcast .U64 x &&& m).val = (co1 p i.val % 2 ^ bits.val).toNat := by
      rw [and_low hm, co1, ← hx, IScalar.hcast_val_eq]
      have d : (2 : ℤ) ^ bits.val ∣ 2 ^ 64 := pow_dvd_pow _ (by omega)
      zify
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
      exact Int.emod_emod_of_dvd _ d
    have pos : (0 : ℤ) < 2 ^ bits.val := by positivity
    have lt : (co1 p i.val % 2 ^ bits.val).toNat < 2 ^ bits.val := by
      have := Int.emod_lt_of_pos (co1 p i.val) pos
      have := Int.emod_nonneg (co1 p i.val) pos.ne'
      zify; rw [Int.toNat_of_nonneg this]; assumption
    have g := h1.take lt
    have hs := shift_lt (held := n.val) lt
    have : 2 ^ (n.val + bits.val) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show lift (IScalar.hcast .U64 x &&& m) = ok (IScalar.hcast .U64 x &&& m) from rfl, bind_tc_ok]
    step as ⟨i6, e6, _⟩
    step as ⟨acc1, e1, _⟩
    step as ⟨n1, en⟩
    rw [lo, Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)] at e6
    rw [UScalar.val_or, e6] at e1
    rw [← e1, ← en] at g
    have cnt := g.count
    have : bits.val * (i.val + 1) ≤ bits.val * 256 := Nat.mul_le_mul_left _ (by omega)
    have lw : o.val.length = out.val.length + w.length := by simpa using congrArg List.length h0
    split
    · have c : 32 ≤ n1.val := by scalar_tac
      step*
      have ea : bytes a.val = Rust.le 4 (acc1.val % 2 ^ 32) := by
        rw [a_post, show acc1.val % 2 ^ 32 = i7.val by rw [i7_post, UScalar.cast_val_eq]; rfl]; exact toLE_bytes 4 i7.bv
      refine ⟨_, rfl, w ++ bytes a.val, by simp [out1_post, s_post, h0], ?_, by dsimp only; omega, by simp; omega⟩
      rw [acc2_post, n2_post]
      exact g.send (r := 4) _ (by simp) c (by rw [ea, number_le]; norm_num)
    · exact (spec_ok _).2 ⟨_, rfl, w, h0, g, by scalar_tac, h3⟩
  · rintro it it' ⟨o, acc, n⟩ e ⟨w, h0, h1, h2, h3⟩
    dsimp only at h0 h1 h2
    unfold pack.put_poly_loop.body
    simp only [e, bind_tc_ok]
    have c := h1.count
    have z : n.val = 0 := by simp only [show (256#usize).val = 256 from rfl] at c; omega
    rw [z] at h1 c
    exact (spec_ok _).2 ⟨_, rfl, w, h0, by simp only [show (256#usize).val = 256 from rfl] at c; omega, h1.done⟩

theorem below_poly_spec (p : Poly) (bound : I32) : pack.below_poly p bound ⦃ r => r = true ↔ ∀ k < 256, co1 p k < bound.val ⦄ := by
  unfold pack.below_poly pack.below_poly_loop
  refine spec_mono (all_loop _ (fun k => co1 p k < bound.val) _ _ _ (by simp) ?_ ?_) fun r hr => by simpa using hr
  · intro i it it' x _ hi e
    unfold pack.below_poly_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (array_index p i (by simpa using hi)) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp [co1, ← hy]
  · intro it it' x e
    unfold pack.below_poly_loop.body
    simp [e]

theorem wrap_poly_spec (sign : I32) (x acc : Poly) (bits : U32) (hb : bits.val < 31) : pack.wrap_poly sign x bits acc
    ⦃ r => ∀ k < 256, co1 r k = (co1 acc k + sign.val * co1 x k) % 2 ^ bits.val ⦄ := by
  unfold pack.wrap_poly pack.wrap_poly_loop
  refine spec_mono (fill_loop _ (fun k (u : I32) => u.val = (co1 acc k + sign.val * co1 x k) % 2 ^ bits.val) _ _ _ (by simp)
    (by simp) ?_ ?_) fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' a _ hi e _ h2
    unfold pack.wrap_poly_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (array_index a i (by simpa using hi)) fun y hy => spec_bind (array_index x i (by simpa using hi)) fun z hz => ?_
    have : 2 ^ bits.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
    step as ⟨i5, e5, _⟩
    have p : (2 : ℤ) ^ bits.val ≤ 2 ^ 30 := by exact_mod_cast this
    have p0 : (0 : ℤ) < 2 ^ bits.val := by positivity
    have e5 : i5.val = 2 ^ bits.val := by
      rw [e5, Int.shiftLeft_eq, one_mul]; exact Int.bmod_eq_of_le (by simp [I32.size, I32.numBits]; omega) (by simp [I32.size, I32.numBits]; omega)
    step as ⟨i6, e6⟩
    step as ⟨r, hr⟩
    refine ⟨_, ?_, by rw [hr]⟩
    have d : (2 : ℤ) ^ bits.val ∣ ((2 ^ 32 : ℕ) : ℤ) := by push_cast; exact pow_dvd_pow 2 (show bits.val ≤ 32 by omega)
    rw [i32_and_low _ _ (k := bits.val) (by omega) (by rw [e6, e5]), core.num.I32.wrapping_add_val_eq, core.num.I32.wrapping_mul_val_eq, hy, hz,
      h2 _ (.inr le_rfl)]
    refine Int.ModEq.of_dvd d (Int.bmod_emod.trans ?_)
    exact (Int.ModEq.refl _).add Int.bmod_emod
  · intro it it' x e
    unfold pack.wrap_poly_loop.body
    simp [e]
end Rime.Mldsa87.MaskedForm.Tie
