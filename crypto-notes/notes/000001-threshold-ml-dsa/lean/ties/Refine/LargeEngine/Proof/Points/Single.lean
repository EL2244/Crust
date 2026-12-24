import Refine.LargeEngine.Proof.Pointed
import Refine.SeedEngine.Proof.Gr.Base
/-! # Calls on single elements -/
noncomputable section
namespace Refine.LargeEngine.Proof.Points
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring)
open Gr (aget bit_val)
open Roots (set_same set_other)
variable {Self : Type} {ty : UScalarTy} {B : base.Base Self (UScalar ty)} {ρ : Ring}

theorem eq_same (a : Ring) : base.Ring.Insts.CoreCmpPartialEqRing.eq a a = ok true := by simp [base.Ring.Insts.CoreCmpPartialEqRing.eq]
theorem eq_other {a b : Ring} (h : a ≠ b) : base.Ring.Insts.CoreCmpPartialEqRing.eq a b = ok false := by
  cases a <;> cases b <;>
    first | exact absurd rfl h | simp [base.Ring.Insts.CoreCmpPartialEqRing.eq, read_discriminant, base.Ring.read_discriminant]
theorem ne_huge (h : ρ ≠ .Huge) : core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing ρ .Huge = ok true :=
  ne_of_eq base.Ring.Insts.CoreCmpPartialEqRing (c := false) (eq_other h)
theorem planes_ok (ρ : Ring) : ∃ w : Usize, base.Ring.planes ρ = ok w ∧ w.val = coords ρ := by
  unfold base.Ring.planes
  by_cases h : ρ = .Q
  · rw [h, eq_same]; exact ⟨1#usize, by simp, rfl⟩
  · rw [eq_other h, coords_eq h]; exact ⟨8#usize, by simp, rfl⟩

/-- Modulo 2^128 the calls on scalars are right for small values alone. -/
def Tame (ρ : Ring) (x : ℤ) : Prop := ρ = .Huge → |x| < 2 ^ 62
theorem tame_of (h : ρ ≠ .Huge) (x : ℤ) : Tame ρ x := fun e => absurd e h
theorem huge_val {a : U64} {x : ℤ} (h : IsScalar .Huge a x) (t : |x| < 2 ^ 62) :
    (if a.val < 2 ^ 63 then (a.val : ℤ) else a.val - 2 ^ 64) = x := by
  obtain ⟨k, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.2
  have : a.val < 2 ^ 64 := a.hBounds
  rw [abs_lt] at t
  simp only [scalar, pub] at e
  push_cast at e
  split at e <;> split <;> omega
variable [L : Laws B ρ]
theorem neg_tame {a : U64} {x : ℤ} (h : IsScalar ρ a x) (t : Tame ρ x) : B.neg a ⦃ r => IsScalar ρ r (-x) ⦄ := by
  by_cases e : ρ = .Huge
  · rw [(L.huge e a a).2.1, spec_ok]
    subst e
    have v := huge_val h (t rfl)
    have := abs_lt.1 (t rfl)
    have : a.val < 2 ^ 64 := a.hBounds
    refine ⟨trivial, congrArg _ ?_⟩
    simp only [scalar, UScalar.wrapping_sub_val_eq, Scalar.size_eq, UScalarTy.numBits, show (0#u64 : U64).val = 0 from rfl]
    split at v <;> split <;> omega
  · exact L.neg e a x h
theorem add_tame {a b : U64} {x y : ℤ} (h : IsScalar ρ a x) (h' : IsScalar ρ b y) (t : Tame ρ x) (t' : Tame ρ y) :
    B.add a b ⦃ r => IsScalar ρ r (x + y) ⦄ := by
  by_cases e : ρ = .Huge
  · rw [(L.huge e a b).1, spec_ok]
    subst e
    have v := huge_val h (t rfl)
    have v' := huge_val h' (t' rfl)
    have := abs_lt.1 (t rfl)
    have := abs_lt.1 (t' rfl)
    have : a.val < 2 ^ 64 := a.hBounds
    have : b.val < 2 ^ 64 := b.hBounds
    refine ⟨trivial, congrArg _ ?_⟩
    have e : (a.wrapping_add b).val = (a.val + b.val) % 2 ^ 64 := (UScalar.wrapping_add_val_eq a b).trans (by rw [Scalar.size_eq]; rfl)
    simp only [scalar, e]
    split at v <;> split at v' <;> split <;> omega
  · exact L.add e a b x y h h'

omit L in
theorem constant_row {a : U64} {x : ℤ} (h : IsScalar ρ a x) : points.constant a ⦃ r => IsRow ρ r.val fun c => if c = 0 then x else 0 ⦄ := by
  unfold points.constant
  rw [spec_ok, row_eight]
  intro c hc
  interval_cases c
  · exact h
  all_goals exact scalar_zero ρ
omit L in
theorem constant_spec {a : U64} {x : ℤ} (h : IsScalar ρ a x) : points.constant a ⦃ r => IsElem ρ r x ⦄ :=
  spec_mono (constant_row h) fun _ hr => elem_of_row hr (elem_const x) fun c hc _ => by
    have := coords_pos ρ
    rw [if_neg (by omega), Int.cast_zero]
omit L in
theorem one_spec : points.constant 1#u64 ⦃ r => IsElem ρ r 1 ⦄ :=
  spec_mono (constant_spec (scalar_one ρ)) fun _ hr => by rwa [Int.cast_one] at hr
omit L in
theorem digits_spec (h : ρ ≠ .Q) (a : Usize) (ha : a.val < 256) : points.digits a ⦃ r => IsElem ρ r (digits (zed ρ) a.val) ⦄ := by
  unfold points.digits points.digits_loop
  refine spec_mono (fill_loop _ (fun c (v : U64) => v.val = (a.val.testBit c).toNat) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · rintro i it it' x - hi nx - -
    have hi : i.val < 8 := hi
    simp only [points.digits_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨y, hy⟩
    refine ⟨w, ?_, by rw [hy]⟩
    rw [hw, UScalar.val_and, hv, hu, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
    exact bit_val ..
  · rintro it it' x nx
    simp only [points.digits_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rw [← elem_digits h ha]
    refine elem_of_full h (row_eight.2 fun c hc => ?_)
    have e := hr.1 c (by simp) hc
    rw [← e]
    exact scalar_bit ρ (e ▸ Bool.toNat_le _)

theorem double_row {a : Element} {f : ℕ → ℤ} (h : IsRow ρ a.val f) (t : ∀ c, Tame ρ (f c)) :
    points.double B a ⦃ r => IsRow ρ r.val (twice f) ⦄ := by
  have h := row_eight.1 h
  have t7 : Tame ρ (-f 7) := fun e => by rw [abs_neg]; exact t 7 e
  unfold points.double
  simp only [aget a _ (show (7#usize : Usize).val < _ by simp), aget a _ (show (0#usize : Usize).val < _ by simp),
    aget a _ (show (1#usize : Usize).val < _ by simp), aget a _ (show (2#usize : Usize).val < _ by simp),
    aget a _ (show (3#usize : Usize).val < _ by simp), aget a _ (show (4#usize : Usize).val < _ by simp),
    aget a _ (show (5#usize : Usize).val < _ by simp), aget a _ (show (6#usize : Usize).val < _ by simp), bind_tc_ok]
  refine spec_bind (neg_tame (h 7 (by norm_num)) (t 7)) fun top ht => spec_bind (add_tame (h 0 (by norm_num)) ht (t 0) t7) fun u hu =>
    spec_bind (add_tame (h 2 (by norm_num)) ht (t 2) t7) fun v hv => spec_bind (add_tame (h 3 (by norm_num)) ht (t 3) t7) fun w hw => ?_
  rw [spec_ok, row_eight]
  intro c hc
  interval_cases c
  · simpa [twice] using ht
  · simpa [twice, sub_eq_add_neg] using hu
  · simpa [twice] using h 1 (by norm_num)
  · simpa [twice, sub_eq_add_neg] using hv
  · simpa [twice, sub_eq_add_neg] using hw
  · simpa [twice] using h 4 (by norm_num)
  · simpa [twice] using h 5 (by norm_num)
  · simpa [twice] using h 6 (by norm_num)
theorem double_power {a : Element} {k : ℕ} (h : IsRow ρ a.val (powerAt k)) (hk : ρ = .Huge → k < 62) :
    points.double B a ⦃ r => IsRow ρ r.val (powerAt (k + 1)) ⦄ :=
  double_row h fun c e => (powerAt_small k c).trans_lt (pow_lt_pow_right₀ one_lt_two (hk e))
theorem double_spec (ne : ρ ≠ .Huge) (a : Element) (h : ∀ c ∈ a.val, Good ρ c) :
    points.double B a ⦃ r => (∀ c ∈ r.val, Good ρ c) ∧ ∀ x, ρ ≠ .Q → IsElem ρ a x → IsElem ρ r (zed ρ * x) ⦄ := by
  refine spec_mono (double_row (row_self h) fun _ => tame_of ne _) fun r hr => ⟨row_good hr, fun x q hx => ?_⟩
  rw [← elem_unique (elem_of_full q (row_self h)) hx, ← elem_twice q]
  exact elem_of_full q hr

omit L in
theorem elem_of_fill {r : Element} {f : ℕ → ℤ} (h : ∀ d < coords ρ, IsScalar ρ r.val[d]! (f d))
    (past : ∀ d, coords ρ ≤ d → d < 8 → IsScalar ρ r.val[d]! 0) : IsElem ρ r (elem ρ f) := by
  refine row_eight.2 fun d hd => ?_
  by_cases c : d < coords ρ
  · exact scalar_congr (h d c) (coord_elem_mod f c).symm
  · rw [coord_past _ (by omega)]; exact past d (by omega) hd
omit L in
theorem zero_at {N : Usize} {c : ℕ} (h : c < N.val) : IsScalar ρ (Array.repeat N 0#u64).val[c]! 0 := by
  rw [Gr.repeat_at _ _ h]; exact scalar_zero ρ

theorem sub_spec (ne : ρ ≠ .Huge) {a b : Element} {x y : Pt ρ} (ha : IsElem ρ a x) (hb : IsElem ρ b y) :
    points.sub B a b ⦃ r => IsElem ρ r (x - y) ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok ρ
  have le := coords_le ρ
  unfold points.sub points.sub_loop
  simp only [L.ring, ew, bind_tc_ok]
  refine spec_mono (fill_loop _ (fun c (v : U64) => IsScalar ρ v (coord ρ x c - coord ρ y c)) _ _ _ (by simp) (by show _ ≤ 8; omega) ?_ ?_)
    fun r hr => ?_
  · rintro i it it' s - hi nx - -
    have hi : i.val < 8 := by omega
    simp only [points.sub_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget a i hi, aget b i hi]
    refine spec_bind (L.neg ne _ _ (elem_at hb hi)) fun u hu => spec_bind (L.add ne _ _ _ _ (elem_at ha hi) hu) fun v hv => ?_
    step as ⟨z, hz⟩
    exact ⟨v, sub_eq_add_neg (coord ρ x i.val) _ ▸ hv, by rw [hz]⟩
  · rintro it it' s nx
    simp only [points.sub_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rw [← elem_coord x, ← elem_coord y, ← elem_sub]
    exact elem_of_fill (fun d hd => hr.1 d (by simp) (by omega)) fun d h1 h2 => hr.2 d (.inr (by omega)) ▸ zero_at h2

theorem mul_row (ne : ρ ≠ .Huge) {b out shifted : Element} {p : Pt ρ} {s : ℕ → ℤ} {y : ℤ} (c w : Usize) (hc : c.val < 8) (hw : w.val = coords ρ)
    (hb : IsScalar ρ b.val[c.val]! y) (ho : IsElem ρ out p) (hs : IsRow ρ shifted.val s) :
    points.mul_loop0_loop0 B ⟨0#usize, w⟩ b out shifted c ⦃ r => IsElem ρ r (p + y * elem ρ s) ⦄ := by
  have le := coords_le ρ
  unfold points.mul_loop0_loop0
  refine spec_mono (fill_loop _ (fun d (v : U64) => IsScalar ρ v (coord ρ p d + y * s d)) _ _ _ (by simp) (by show _ ≤ 8; omega) ?_ ?_)
    fun r hr => ?_
  · rintro i it it' z - hi nx - same
    have hi : i.val < 8 := by omega
    simp only [points.mul_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget z i hi, aget shifted i hi, aget b c hc,
      same _ (.inr le_rfl)]
    refine spec_bind (L.mul ne _ _ _ _ (row_eight.1 hs _ hi) hb) fun u hu => spec_bind (L.add ne _ _ _ _ (elem_at ho hi) hu) fun v hv => ?_
    step as ⟨z, hz⟩
    exact ⟨v, mul_comm y _ ▸ hv, by rw [hz]⟩
  · rintro it it' s nx
    simp only [points.mul_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rw [← elem_coord p, ← elem_scale, ← elem_add]
    refine elem_of_fill (fun d hd => hr.1 d (by simp) (by omega)) fun d h1 h2 => ?_
    rw [hr.2 d (.inr (by omega)), ← coord_past p h1]
    exact elem_at ho h2
theorem mul_spec (ne : ρ ≠ .Huge) {a b : Element} {x y : Pt ρ} (ha : IsElem ρ a x) (hb : IsElem ρ b y) :
    points.mul B a b ⦃ r => IsElem ρ r (x * y) ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok ρ
  have le := coords_le ρ
  unfold points.mul points.mul_loop0
  simp only [L.ring, ew, bind_tc_ok]
  refine index_loop _ (fun k (s : Element × Element) => IsElem ρ s.1 (x * ∑ c ∈ range k, (coord ρ y c : Pt ρ) * zed ρ ^ c) ∧
    ∃ f, IsRow ρ s.2.val f ∧ (k < coords ρ → elem ρ f = x * zed ρ ^ k)) _ _ _ _ (by simp) ⟨?_, _, ha, fun _ => by simp⟩ ?_ ?_
  · refine row_eight.2 fun d hd => ?_
    simp only [show (0#usize : Usize).val = 0 from rfl, sum_range_zero, mul_zero, coord_zero]
    exact zero_at hd
  · rintro c it it' ⟨out, shifted⟩ hc nx ⟨ho, f, hf, e⟩
    dsimp only at ho hf
    simp only [points.mul_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, L.ring, ew]
    refine spec_bind (mul_row ne c w (by omega) hw (elem_at hb (by omega)) ho hf) fun o1 h1 =>
      spec_bind (double_row hf fun _ => tame_of ne _) fun s1 h2 => (spec_ok _).2 ⟨_, rfl, ?_, _, h2, fun lt => ?_⟩
    · rw [sum_range_succ, mul_add, mul_left_comm, ← e (by omega)]; exact h1
    · rw [elem_twice (by rintro rfl; rw [coords_Q] at lt; omega), e (by omega)]; ring
  · rintro it it' ⟨out, shifted⟩ nx ⟨ho, -⟩
    simp only [points.mul_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hw, ← elem, elem_coord] at ho
    exact (spec_ok _).2 ⟨_, rfl, ho⟩

end Refine.LargeEngine.Proof.Points
