import Refine.Rime87.Proof.FipsDraws
import Refine.Rime87.Proof.ArithTurns
import Refine.Rime87.Proof.Keycheck.Base
import Refine.Rime87.Proof.Keycheck.Word
/-! # The small arithmetic of arith.rs -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Rust.Scalar
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}

/-! ## Readings -/
theorem coef_zeros (n i : ℕ) : coef (List.replicate n (Array.repeat 256#usize 0#i32)) i = 0 := by
  have z (k : ℕ) : co1 (Array.repeat 256#usize 0#i32) k = 0 := by
    simp only [co1, Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  simp only [coef, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs
  exacts [z _, z _]
theorem in_abs {B : ℕ} {v : List Poly} (h : In (-B) (B + 1) v) {i : ℕ} (hi : i < 256 * v.length) : |coef v i| ≤ B := by
  have := in_iff.1 h i hi; rw [abs_le]; omega
theorem in_of_abs {B : ℕ} {v : List Poly} (h : ∀ i < 256 * v.length, |coef v i| ≤ B) : In (-B) (B + 1) v :=
  in_iff.2 fun i hi => by have := abs_le.1 (h i hi); omega
theorem isVq_of {n : ℕ} {v : List Poly} {g : ℕ → ℤ} {x : Vec n Fq} (hl : v.length = n) (h : ∀ i < 256 * n, coef v i = g i % q)
    (hx : ∀ i : Fin (n * 256), (g i : Fq) = x i) : IsVq n v x :=
  ⟨hl, in_iff.2 fun i hi => by rw [h i (hl ▸ hi)]; exact freeze_lt _, funext fun i => by
    rw [vq, h i (by have := i.isLt; omega), cast_mod, hx]⟩
theorem Chal.sum_le {w : ℕ} {c : Poly} (h : Chal w c) : ∑ k, |pz c k| ≤ w := by
  rw [← Finset.sum_filter_of_ne (p := fun k => pz c k ≠ 0) fun k _ e => by simpa using e]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => h.1 k).trans ?_
  simpa [terms] using h.2
theorem times_le {w B : ℕ} {c p : Fin 256 → ℤ} (hc : ∑ k, |c k| ≤ w) (hp : ∀ k, |p k| ≤ B) (k : Fin 256) : |times c p k| ≤ w * B := by
  rw [times_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun e => B * |c e|) fun e _ => ?_).trans ?_)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    split_ifs
    exacts [hp _, by rw [abs_neg]; exact hp _]
  · rw [← Finset.mul_sum, mul_comm]; exact mul_le_mul_of_nonneg_right hc (by positivity)
theorem scale_vz (c : Fin 256 → ℤ) {n : ℕ} (v : List Poly) (i : Fin (n * 256)) :
    Common.scale c (vz n v) i = times c (pz v[i.val / 256]!) i.modNat := by
  simp only [Common.scale, ringMul, times, vz, pz]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show ((finProdFinEquiv (i.divNat, e) : Fin (n * 256)) : ℕ) = 256 * (i.val / 256) + e by simp [finProdFinEquiv]; ring,
    coef_at _ _ e.isLt]
  rfl

/-! ## One polynomial -/
theorem add_poly_spec (weight : I32) (x acc : Poly) (h : ∀ k < 256, |co1 acc k + weight.val * co1 x k| < 2 ^ 31) :
    arith.add_poly weight x acc ⦃ r => ∀ k < 256, co1 r k = co1 acc k + weight.val * co1 x k ⦄ := by
  unfold arith.add_poly arith.add_poly_loop
  refine spec_mono (fill_loop _ (fun k (u : I32) => u.val = co1 acc k + weight.val * co1 x k) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' a _ hi e _ h2
    unfold arith.add_poly_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (array_index a i (by simpa using hi)) fun y hy => spec_bind (array_index x i (by simpa using hi)) fun z hz => ?_
    step as ⟨r, hr⟩
    refine ⟨_, ?_, by rw [hr]⟩
    rw [core.num.I32.wrapping_add_val_eq, core.num.I32.wrapping_mul_val_eq, Int.add_bmod_bmod, hy, hz, h2 _ (.inr le_rfl)]
    exact wrap32 (h i hi)
  · intro it it' x e
    unfold arith.add_poly_loop.body
    simp [e]
theorem reduce_poly_spec (p : Poly) : arith.reduce_poly p ⦃ r => ∀ k < 256, co1 r k = co1 p k % q ⦄ := by
  unfold arith.reduce_poly arith.reduce_poly_loop
  refine spec_mono (fill_loop _ (fun k (u : I32) => u.val = co1 p k % q) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' a _ hi e _ h2
    unfold arith.reduce_poly_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (array_index a i (by simpa using hi)) fun y hy => spec_bind (freeze_spec y) fun z hz => ?_
    step as ⟨r, hr⟩
    exact ⟨z, by rw [hz, hy, h2 _ (.inr le_rfl), co1], by rw [hr]⟩
  · intro it it' x e
    unfold arith.reduce_poly_loop.body
    simp [e]
@[step] theorem freeze64_spec (a : I64) (h : |a.val| < 2 ^ 50) : arith.freeze64 a ⦃ r => r.val = a.val % q ⦄ := by
  unfold arith.freeze64
  refine spec_bind (Refine.Mldsa.reduce_signed_spec a (by rw [abs_lt] at h; omega)) fun i hi => (spec_ok _).2 ?_
  have := freeze_lt a.val
  rw [q_int] at this hi ⊢
  rw [UScalar.hcast_val_eq, hi]
  exact wrap32 (by rw [abs_lt]; omega)
theorem respond_poly_spec (y w : Poly) (inverse : I32) (hy : In1 (-(2 ^ 30)) (2 ^ 30) y)
    (h : ∀ k < 256, |co1 w k * inverse.val| < 2 ^ 50) :
    arith.respond_poly y w inverse ⦃ r => ∀ k < 256, co1 r k = (co1 y k + co1 w k * inverse.val) % q ⦄ := by
  unfold arith.respond_poly arith.respond_poly_loop
  refine spec_mono (fill_loop _ (fun k (u : I32) => u.val = (co1 y k + co1 w k * inverse.val) % q) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' a _ hi e _ _
    unfold arith.respond_poly_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (array_index y i (by simpa using hi)) fun u hu => spec_bind (array_index w i (by simpa using hi)) fun z hz => ?_
    have b := abs_lt.1 (h i hi)
    have m : (core.num.I64.wrapping_mul (IScalar.cast .I64 z) (IScalar.cast .I64 inverse)).val = co1 w i.val * inverse.val := by
      rw [Kern.wrapping_mul_i64] <;> rw [Kern.cast_32_64, Kern.cast_32_64, hz]
      · rfl
      · show (co1 w i.val * inverse.val).natAbs < _; omega
    refine spec_bind (freeze64_spec _ (m ▸ h i hi)) fun s hs => spec_bind (freeze_spec _) fun t ht => ?_
    step as ⟨r, hr⟩
    refine ⟨t, ?_, by rw [hr]⟩
    have := hy i hi
    have := freeze_lt (co1 w i.val * inverse.val)
    rw [m] at hs
    rw [ht, core.num.I32.wrapping_add_val_eq, hs, hu, ← co1, wrap32 (by rw [q_int] at *; rw [abs_lt]; omega), Int.add_emod_emod]
  · intro it it' x e
    unfold arith.respond_poly_loop.body
    simp [e]
theorem or_zero (x y : I32) : (x ||| y).val = 0 ↔ x.val = 0 ∧ y.val = 0 := by
  have z (u : I32) : u.val = 0 ↔ u.bv = 0#32 := ⟨fun e => BitVec.eq_of_toInt_eq (by simpa using e), fun e => by
    rw [← IScalar.bv_toInt_eq]; exact congrArg BitVec.toInt e⟩
  rw [z, z, z]; exact BitVec.or_eq_zero_iff
theorem xor_zero (x y : I32) : (x ^^^ y).val = 0 ↔ x.val = y.val := by
  have z (u : I32) : u.val = 0 ↔ u.bv = 0#32 := ⟨fun e => BitVec.eq_of_toInt_eq (by simpa using e), fun e => by
    rw [← IScalar.bv_toInt_eq]; exact congrArg BitVec.toInt e⟩
  rw [z]
  refine BitVec.xor_eq_zero_iff.trans ⟨fun e => ?_, fun e => BitVec.eq_of_toInt_eq (by simpa using e)⟩
  rw [← IScalar.bv_toInt_eq, ← IScalar.bv_toInt_eq]; exact congrArg _ e
theorem differ_poly_spec (a b : Poly) : arith.differ_poly a b ⦃ d => d.val = 0 ↔ ∀ k < 256, co1 a k = co1 b k ⦄ := by
  unfold arith.differ_poly arith.differ_poly_loop
  refine index_loop _ (fun m (d : I32) => d.val = 0 ↔ ∀ k < m, co1 a k = co1 b k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' d hi e h
    unfold arith.differ_poly_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (array_index a i (by simpa using hi)) fun x hx => spec_bind (array_index b i (by simpa using hi)) fun y hy =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [or_zero, xor_zero, h, Nat.forall_lt_succ_right, hx, hy]; rfl
  · intro it it' d e h
    unfold arith.differ_poly_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-! ## Vectors -/
@[step] theorem zero_spec (l : params.Level) : arith.zero l ⦃ r =>
    r.one.val = List.replicate l.l.val (Array.repeat 256#usize 0#i32) ∧ r.two.val = List.replicate l.k.val (Array.repeat 256#usize 0#i32) ⦄ := by
  unfold arith.zero
  refine spec_bind (zeros_eq _) fun a ha => spec_bind (zeros_eq _) fun b hb => spec_mono (wiped_spec _ _) fun r hr => ?_
  rw [hr]; exact ⟨ha, hb⟩
theorem zero_pair {l : params.Level} (hl : Is87 l) : arith.zero l ⦃ r => IsPair 0 r 0 ⦄ := by
  refine spec_mono (zero_spec l) fun r ⟨h1, h2⟩ => ⟨⟨by simp [h1, hl.l'], by simp [h2, hl.k]⟩, ?_, in_of_abs ?_, in_of_abs ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [pair, vz, h1, h2, coef_zeros]
  · simp [h1, coef_zeros]
  · simp [h2, coef_zeros]
/-- c v over the integers, for a challenge c of at most w terms and values of size at most B. -/
@[step] theorem scale_spec (c : Poly) (v out : Slice Poly) {w B : ℕ} (hc : Chal w c) (hv : In (-B) (B + 1) v.val)
    (hwB : w * B < 2 ^ 31) (hB : B < 2 ^ 31) (hl : v.length = out.length) : arith.scale c v out ⦃ r => r.length = out.length ∧
      (∀ n, v.length = n → vz n r.val = Common.scale (pz c) (vz n v.val)) ∧ In (-(w * B)) (w * B + 1) r.val ⦄ := by
  unfold arith.scale arith.scale_loop
  simp only [Slice.length] at hl ⊢
  have bound (l : ℕ) (h : l < v.val.length) (k) : |times (pz c) (pz v.val[l]!) k| ≤ w * B :=
    times_le hc.sum_le (fun k => by have := hv _ (get_mem h) k k.isLt; rw [abs_le, pz]; omega) k
  refine spec_bind (turns_spec c) fun t ht => spec_mono (fill_list (·.val) _ (fun l (u : Poly) => pz u = times (pz c) (pz v.val[l]!))
    _ _ out (by simp) (by simp [hl]) ?_ ?_) ?_
  · intro l it it' s _ hi e h1 _ _
    have hi : l.val < v.val.length := by simpa using hi
    unfold arith.scale_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index v l hi) fun a ha => spec_bind (mul_turns_spec t a ht hc.1 (fun k hk => ?_) fun k => ?_) fun z hz => ?_
    · have := hv _ (get_mem hi) k hk; rw [ha]; omega
    · have := bound _ hi k; rw [ha]; push_cast at this; exact this.trans_lt (by exact_mod_cast hwB)
    step as ⟨r, hr⟩
    exact ⟨_, z, ha ▸ hz, by simp [hr], rfl⟩
  · intro it it' s e
    unfold arith.scale_loop.body
    simp [e]
  · rintro r ⟨h1, h2, -⟩
    have g (i : ℕ) (hi : i < 256 * v.val.length) : coef r.val i = times (pz c) (pz v.val[i / 256]!) ⟨i % 256, Nat.mod_lt _ (by norm_num)⟩ :=
      congrFun (h2 (i / 256) (by simp) (by simp; omega)) ⟨i % 256, Nat.mod_lt _ (by norm_num)⟩
    refine ⟨h1, fun n hn => funext fun i => ?_, in_iff.2 fun i hi => ?_⟩
    · rw [scale_vz, vz, g i (by have := i.isLt; omega)]; rfl
    · rw [h1, ← hl] at hi
      have := abs_le.1 (bound (i / 256) (by omega) ⟨i % 256, Nat.mod_lt _ (by norm_num)⟩)
      rw [g i hi]; omega
@[step] theorem times_spec {l : params.Level} (hl : Is87 l) (c : Poly) (s : arith.Pair) {w B : ℕ} {N : Pair} (hc : Chal w c)
    (hs : IsPair B s N) (hwB : w * B < 2 ^ 31) (hB : B < 2 ^ 31) :
    arith.times l c s ⦃ r => IsPair (w * B) r (Common.scale (pz c) N.1, Common.scale (pz c) N.2) ⦄ := by
  unfold arith.times
  obtain ⟨⟨l1, l2⟩, rfl, b1, b2⟩ := hs
  refine spec_bind (zero_spec l) fun z ⟨z1, z2⟩ => ?_
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (scale_spec c _ _ hc (by simpa using b1) hwB hB (by simp [l1]; exact (by simp [z1, hl.l'] : z.one.val.length = 7)))
    fun x ⟨x1, x2, x3⟩ => spec_bind (scale_spec c _ _ hc (by simpa using b2) hwB hB
      (by simp [l2]; exact (by simp [z2, hl.k] : z.two.val.length = 8))) fun y ⟨y1, y2, y3⟩ => (spec_ok _).2 ?_
  refine ⟨⟨x1.trans (by simp [z1, hl.l'] : z.one.val.length = 7), y1.trans (by simp [z2, hl.k] : z.two.val.length = 8)⟩,
    Prod.ext ?_ ?_, by exact_mod_cast x3, by exact_mod_cast y3⟩
  · simpa [pair] using x2 7 (by simp [l1])
  · simpa [pair] using y2 8 (by simp [l2])
/-- Adds weight times x to acc over the integers, where no sum leaves 32 bits. -/
@[step] theorem add_times_spec (weight : I32) (x acc : Slice Poly) (hl : x.length = acc.length)
    (h : ∀ i < 256 * acc.length, |weight.val * coef x.val i| < 2 ^ 31 ∧ |coef acc.val i + weight.val * coef x.val i| < 2 ^ 31) :
    arith.add_times weight x acc ⦃ r => r.length = acc.length ∧ ∀ i < 256 * acc.length, coef r.val i = coef acc.val i + weight.val * coef x.val i ⦄ := by
  unfold arith.add_times arith.add_times_loop
  simp only [Slice.length] at hl h ⊢
  refine spec_mono (fill_list (·.val) _ (fun l (u : Poly) => ∀ k < 256, co1 u k = co1 acc.val[l]! k + weight.val * co1 x.val[l]! k)
    _ _ acc (by simp) (by simp [hl]) ?_ ?_) ?_
  · intro l it it' s _ hi e h1 _ h2
    have hi : l.val < x.val.length := by simpa using hi
    unfold arith.add_times_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index x l hi) fun a ha => ?_
    step as ⟨y, back, hy, hback⟩
    have ey : y = acc.val[l.val]! := by rw [← h2 _ (.inr le_rfl), getElem!_pos s.val _ (by omega), hy]
    refine spec_bind (add_poly_spec weight a y fun k hk => ?_) fun z hz => (spec_ok _).2 ⟨_, z, by rw [← ey, ← ha]; exact hz, by simp [hback], rfl⟩
    have := (h (256 * l.val + k) (by omega)).2
    rwa [coef_at _ _ hk, coef_at _ _ hk, ← ey, ← ha] at this
  · intro it it' s e
    unfold arith.add_times_loop.body
    simp [e]
  · rintro r ⟨h1, h2, -⟩
    exact ⟨h1, fun i hi => h2 (i / 256) (by simp) (by simp; omega) (i % 256) (by omega)⟩
@[step] theorem add_scaled_spec (weight : I32) (e acc : arith.Pair) {B A : ℕ} {E N : Pair} (he : IsPair B e E) (ha : IsPair A acc N)
    (h : A + 4 * |weight.val|.toNat * B < 2 ^ 31) (hw : |weight.val| < 2 ^ 29) :
    arith.add_scaled weight e acc ⦃ r => IsPair (A + 4 * |weight.val|.toNat * B) r (N + weight.val • scaled E) ⦄ := by
  unfold arith.add_scaled
  obtain ⟨⟨l1, l2⟩, rfl, b1, b2⟩ := he
  obtain ⟨⟨m1, m2⟩, rfl, c1, c2⟩ := ha
  have cast : ((A + 4 * |weight.val|.toNat * B : ℕ) : ℤ) = A + 4 * (|weight.val| * B) := by
    push_cast; rw [Int.toNat_of_nonneg (abs_nonneg _)]; ring
  have h' : (A : ℤ) + 4 * (|weight.val| * B) < 2 ^ 31 := by rw [← cast]; exact_mod_cast h
  have pos : 0 ≤ |weight.val| * B := by positivity
  have small {v : List Poly} (hv : In (-B) (B + 1) v) {i : ℕ} (hi : i < 256 * v.length) : |weight.val * coef v i| ≤ |weight.val| * B := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (in_abs hv hi) (abs_nonneg _)
  have one (i : ℕ) (hi : i < 256 * 7) := And.intro (abs_le.1 (small b1 (l1 ▸ hi))) (abs_le.1 (in_abs c1 (m1 ▸ hi)))
  have two (i : ℕ) (hi : i < 256 * 8) := And.intro (abs_le.1 (small b2 (l2 ▸ hi))) (abs_le.1 (in_abs c2 (m2 ▸ hi)))
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have s1 : acc.one.slice.val = acc.one.val := rfl
  have s2 : acc.two.slice.val = acc.two.val := rfl
  refine spec_bind (add_times_spec weight _ _ (by simp [Slice.length, s1, l1, m1]) fun i hi => ?_) fun x ⟨x1, x2⟩ => ?_
  · simp only [Slice.length, s1, m1, deref_val, abs_lt] at hi ⊢
    have := one i hi; omega
  rw [abs_lt] at hw
  step as ⟨f, hf⟩
  refine spec_bind (add_times_spec f _ _ (by simp [Slice.length, s2, l2, m2]) fun i hi => ?_) fun y ⟨y1, y2⟩ => (spec_ok _).2 ?_
  · simp only [Slice.length, s2, m2, deref_val, abs_lt, hf, mul_assoc] at hi ⊢
    have := two i hi; omega
  simp only [Slice.length, s1, s2, m1, m2, deref_val, hf, mul_assoc] at x1 x2 y1 y2
  refine ⟨⟨x1, y1⟩, Prod.ext (funext fun i => ?_) (funext fun i => ?_), in_of_abs fun i hi => ?_, in_of_abs fun i hi => ?_⟩
  · simpa [pair, vz, scaled] using x2 i (by have := i.isLt; omega)
  · simpa [pair, vz, scaled, mul_left_comm] using y2 i (by have := i.isLt; omega)
  · simp only [vec_mk_val, x1] at hi ⊢
    have := one i hi; rw [x2 i hi, cast, abs_le]; omega
  · simp only [vec_mk_val, y1] at hi ⊢
    have := two i hi; rw [y2 i hi, cast, abs_le]; omega
/-- Adds weight times x to acc and reduces mod q, where no sum leaves 32 bits. -/
theorem add_mod_coef (weight : I32) (x acc : Slice Poly) (hl : x.val.length = acc.val.length)
    (h : ∀ i < 256 * acc.val.length, |coef acc.val i + weight.val * coef x.val i| < 2 ^ 31) : arith.add_mod weight x acc
    ⦃ r => r.val.length = acc.val.length ∧ ∀ i < 256 * acc.val.length, coef r.val i = (coef acc.val i + weight.val * coef x.val i) % q ⦄ := by
  unfold arith.add_mod arith.add_mod_loop
  refine spec_mono (fill_list (·.val) _ (fun l (u : Poly) => ∀ k < 256,
    co1 u k = (co1 acc.val[l]! k + weight.val * co1 x.val[l]! k) % q) _ _ acc (by simp) (by simp [hl]) ?_ ?_) ?_
  · intro l it it' s _ hi e h1 _ h2
    have hi : l.val < x.val.length := by simpa using hi
    unfold arith.add_mod_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index x l hi) fun a ha => ?_
    step as ⟨y, back, hy, hback⟩
    have ey : y = acc.val[l.val]! := by rw [← h2 _ (.inr le_rfl), getElem!_pos s.val _ (by omega), hy]
    refine spec_bind (add_poly_spec weight a y fun k hk => ?_) fun z hz => ?_
    · have := h (256 * l.val + k) (by omega)
      rwa [coef_at _ _ hk, coef_at _ _ hk, ← ey, ← ha] at this
    subst hback
    step as ⟨u, back', hu, hback'⟩
    have eu : u = z := by simp [hu]
    refine spec_bind (reduce_poly_spec u) fun t ht => (spec_ok _).2 ⟨_, t, fun k hk => ?_, by simp [hback'], rfl⟩
    rw [ht k hk, eu, hz k hk, ey, ha]
  · intro it it' s e
    unfold arith.add_mod_loop.body
    simp [e]
  · rintro r ⟨h1, h2, -⟩
    exact ⟨h1, fun i hi => h2 (i / 256) (by simp) (by simp; omega) (i % 256) (by omega)⟩
@[step] theorem add_mod_spec (weight : I32) (x acc : Slice Poly) {n : ℕ} {y : Vec n Fq} (ha : IsVq n acc.val y) (hx : x.length = n)
    (h : ∀ i < 256 * n, |coef acc.val i + weight.val * coef x.val i| < 2 ^ 31 ∧ |weight.val * coef x.val i| < 2 ^ 31) :
    arith.add_mod weight x acc ⦃ r => IsVq n r.val (y + (weight.val : Fq) • vq n x.val) ⦄ := by
  refine spec_mono (add_mod_coef weight x acc (hx.trans ha.1.symm) fun i hi => (h i (ha.1 ▸ hi)).1) fun r ⟨h1, h2⟩ => ?_
  rw [ha.1] at h1 h2
  exact isVq_of h1 h2 fun i => by simp [← ha.2.2, vq]
/-- y + w / D mod q, for w / D read as w times the inverse. -/
@[step] theorem respond_spec (y w : Slice Poly) (inverse : I32) (hl : y.length ≤ w.length) (hy : In (-(2 ^ 30)) (2 ^ 30) y.val)
    (h : ∀ i < 256 * y.length, |coef w.val i * inverse.val| < 2 ^ 50) :
    arith.respond y w inverse ⦃ r => IsVq y.length r.val (fun i => (coef y.val i : Fq) + (coef w.val i * inverse.val : ℤ)) ⦄ := by
  unfold arith.respond arith.respond_loop
  simp only [Slice.length] at hl h ⊢
  refine spec_bind (zeros_eq _) fun v hv => spec_bind (wiped_spec _ _) fun z hz => ?_
  have lz : z.val.length = y.val.length := by simp [hz, hv]
  refine spec_mono (fill_list (fun u : alloc.vec.Vec Poly => u.val) _ (fun l (u : Poly) => ∀ k < 256,
    co1 u k = (co1 y.val[l]! k + co1 w.val[l]! k * inverse.val) % q) _ _ z (by simp) (by simp [lz]) ?_ ?_) ?_
  · intro l it it' s _ hi e h1 _ _
    have hi : l.val < y.val.length := by simpa using hi
    unfold arith.respond_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index y l hi) fun a ha => spec_bind (slice_index w l (by omega)) fun b hb =>
      spec_bind (respond_poly_spec a b inverse (ha ▸ hy _ (get_mem hi)) fun k hk => ?_) fun t ht => ?_
    · have := h (256 * l.val + k) (by omega)
      rwa [coef_at _ _ hk, ← hb] at this
    step as ⟨u, back, _, hback⟩
    exact ⟨_, t, by rw [← ha, ← hb]; exact ht, by simp [hback], rfl⟩
  · intro it it' s e
    unfold arith.respond_loop.body
    simp [e]
  · rintro r ⟨h1, h2, -⟩
    exact isVq_of (g := fun i => coef y.val i + coef w.val i * inverse.val) (h1.trans lz)
      (fun i hi => h2 (i / 256) (by simp) (by simp; omega) (i % 256) (by omega)) fun i => by simp
@[step] theorem equal_spec (a b : Slice Poly) (hl : a.length ≤ b.length) :
    arith.equal a b ⦃ r => r = decide (∀ i < 256 * a.length, coef a.val i = coef b.val i) ⦄ := by
  unfold arith.equal arith.equal_loop
  simp only [Slice.length] at hl ⊢
  refine spec_bind (index_loop _ (fun m (d : I32) => d.val = 0 ↔ ∀ l < m, ∀ k < 256, co1 a.val[l]! k = co1 b.val[l]! k)
    (fun d : I32 => d.val = 0 ↔ ∀ l < a.val.length, ∀ k < 256, co1 a.val[l]! k = co1 b.val[l]! k) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' d hi e h
    have hi : i.val < a.val.length := by simpa using hi
    unfold arith.equal_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index a i hi) fun x hx => spec_bind (slice_index b i (by omega)) fun y hy =>
      spec_bind (differ_poly_spec x y) fun t ht => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [or_zero, ht, h, Nat.forall_lt_succ_right (n := i.val), hx, hy]
  · intro it it' d e h
    unfold arith.equal_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  · intro d hd
    step*
    subst_vars
    rw [decide_eq_decide, IScalar.eq_equiv]
    refine hd.trans ⟨fun h i hi => h (i / 256) (by omega) (i % 256) (by omega), fun h l hl k hk => ?_⟩
    rw [← coef_at _ _ hk, ← coef_at _ _ hk]; exact h _ (by omega)
@[step] theorem image_spec (a : mldsa.ring.Matrix) {A : Mat} (ha : IsMat a A) (x : arith.Pair) {B : ℕ} {y : Pair} (hx : IsPair B x y)
    (hB : B < 2 ^ 30) : arith.image a x ⦃ r => IsVq 8 r.val (image A y) ⦄ := by
  unfold arith.image
  obtain ⟨⟨l1, l2⟩, rfl, -, b2⟩ := hx
  refine spec_bind (zeros_eq _) fun v hv => spec_bind (wiped_spec _ _) fun o ho => ?_
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (mat_vec_spec a ha _ _ (by simp [l1]) (show o.val.length = 8 by simp [ho, hv, ha.1])) fun s hs => ?_
  refine spec_bind (add_mod_spec 1#i32 _ _ (n := 8) hs (by simp [l2]) fun i hi => ?_) fun r hr => (spec_ok _).2 ?_
  · have := abs_le.1 (in_abs b2 (l2 ▸ hi))
    have := in_iff.1 hs.2.1 i (hs.1 ▸ hi)
    simp only [deref_val, abs_lt, q_int, show (1#i32).val = 1 from rfl, one_mul] at *
    omega
  · simp only [deref_val, show (1#i32).val = 1 from rfl, Int.cast_one, one_smul] at hr
    exact hr
end Rime.Mldsa87.MaskedForm.Tie
