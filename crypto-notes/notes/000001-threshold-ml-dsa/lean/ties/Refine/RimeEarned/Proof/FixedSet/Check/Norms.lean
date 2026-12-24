import Refine.RimeEarned.Proof.FixedSet.Check.Words
import Refine.RimeEarned.Proof.Accept
import Refine.RimeEarned.Proof.Signed
/-! # Line 1 of the key check, and the sums of a piece -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {x : params.Row} {ρ : Row} {X : ℕ → ℤ}
theorem or_zero {ty : UScalarTy} (a b : UScalar ty) : (a ||| b).val = 0 ↔ a.val = 0 ∧ b.val = 0 := by
  rw [UScalar.val_or, Nat.or_eq_zero_iff]
/-- A loop that keeps a word at zero as long as the test p holds. -/
theorem zero_loop {ty : UScalarTy} (body : Span × UScalar ty → Result (ControlFlow (Span × UScalar ty) (UScalar ty))) (p : ℕ → Prop)
    (b : Usize) (s : UScalar ty)
    (hs : ∀ (i : Usize) it it' x, i.val < b.val → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ (x'.val = 0 ↔ x.val = 0 ∧ p i.val) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => r.val = 0 ↔ s.val = 0 ∧ ∀ j < b.val, p j ⦄ := by
  refine index_loop body (fun k x => x.val = 0 ↔ s.val = 0 ∧ ∀ j < k, p j) _ _ b s (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h2
    refine spec_mono (hs i it it' x hi e) ?_
    rintro _ ⟨x', rfl, e'⟩
    exact ⟨_, rfl, by rw [e', h2, Nat.forall_lt_succ_right, and_assoc]⟩
  · intro it it' x e h2
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h2⟩
theorem outside_spec (v : Slice SignedPoly) {n : ℕ} (hv : Holds n v.val X) (hX : Within (256 * n) (2 ^ 19) X) (nb : U32) (hn : nb.val ≤ 18) :
    check.outside v nb ⦃ r => r.val = 0 ↔ ∀ p < 256 * n, -2 ^ nb.val ≤ X p ∧ X p < 2 ^ nb.val ⦄ := by
  have hp : 2 ^ nb.val ≤ 2 ^ 18 := Nat.pow_le_pow_right (by norm_num) hn
  have h0 : 0 < 2 ^ nb.val := by positivity
  generalize hq : 2 ^ nb.val = q at hp h0
  have hz : (2 : ℤ) ^ nb.val = q := by rw [← hq]; simp
  unfold check.outside check.outside_loop0
  refine spec_mono (zero_loop _ (fun l => ∀ i < 256, -2 ^ nb.val ≤ X (256 * l + i) ∧ X (256 * l + i) < 2 ^ nb.val) _ _ ?_ ?_) fun r hr => ?_
  · intro l it it' s hl e
    have hl : l.val < n := by rw [← hv.1]; simpa using hl
    unfold check.outside_loop0.body check.outside_loop0_loop0
    simp only [e, bind_tc_ok]
    refine spec_bind (zero_loop _ (fun i => -2 ^ nb.val ≤ X (256 * l.val + i) ∧ X (256 * l.val + i) < 2 ^ nb.val) _ _ ?_ ?_)
      fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    · intro i it it' s hi e
      have hi : i.val < 256 := hi
      unfold check.outside_loop0_loop0.body
      simp only [e, bind_tc_ok, lift]
      refine spec_bind (sget v l (hv.1 ▸ hl)) fun a ha => spec_bind (aget a i hi) fun u hu => ?_
      have eu : u.val = X (256 * l.val + i.val) := by rw [hu, ha, Holds.at hv hl hi]
      have b := abs_le.1 (hX (256 * l.val + i.val) (by omega))
      step as ⟨w, hw⟩
      have ew : w.val = q := by
        rw [hw, Int.shiftLeft_eq, one_mul, hz,
          show I32.size = 4294967296 by simp [I32.size, I32.numBits]]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      step as ⟨k, hk⟩
      step as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [or_zero, hy, IScalar.hcast_val_eq, add32 _ _ (by rw [abs_lt, ew]; push_cast at b; omega), hk, eu, ew, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_zero_iff, pow_succ, hq]
      refine and_congr_right fun _ => ?_
      rw [hz, show (2 : ℤ) ^ UScalarTy.U32.numBits = 4294967296 from rfl]
      push_cast at b
      omega
    · intro it it' x e; simp [check.outside_loop0_loop0.body, e]
  · intro it it' x e; simp [check.outside_loop0.body, e]
  · rw [hr]
    have : (Slice.len v).val = n := by rw [← hv.1]; simp
    rw [this]
    refine ⟨fun h p hp => ?_, fun h => ⟨rfl, fun l hl i hi => h _ (by omega)⟩⟩
    have := h.2 (p / 256) (by omega) (p % 256) (by omega)
    rwa [Nat.div_add_mod] at this
/-- One more term of an inner product. -/
theorem term_spec (s : I64) (u w : I32) {S : ℤ} {k α β : ℕ} (hs : s.val = S) (hS : |S| ≤ (k * (α * β) : ℕ)) (hu : |u.val| ≤ α)
    (hw : |w.val| ≤ β) (h : (k + 1) * (α * β) < 2 ^ 63) : (core.num.I64.wrapping_add s (core.num.I64.wrapping_mul
      (core.convert.num.FromI64I32.from u) (core.convert.num.FromI64I32.from w))).val = S + u.val * w.val := by
  have m := Signed.mul_le hu hw
  have h' : ((k * (α * β) : ℕ) : ℤ) + (α * β : ℕ) < 2 ^ 63 := by rw [Nat.succ_mul] at h; exact_mod_cast h
  have e : (core.num.I64.wrapping_mul (core.convert.num.FromI64I32.from u) (core.convert.num.FromI64I32.from w)).val = u.val * w.val := by
    rw [mul64] <;> simp only [core.convert.num.FromI64I32.from_val_eq]; omega
  rw [add64, e, hs]
  rw [e, hs]; exact (abs_add_le _ _).trans_lt (by omega)
theorem squares_val (a : Slice SignedPoly) {n A s} (ha : Holds n a.val A) (hA : Within (256 * n) (2 ^ 19) A) (h : n ≤ 8)
    (es : ∑ p ∈ range (256 * n), A p * A p = (s : ℕ)) (bs : s ≤ 2 ^ 49) : check.squares a ⦃ r => r.val = s ⦄ := by
  unfold check.squares check.squares_loop0
  have la : a.len.val = n := by simpa using ha.1
  have small (k : ℕ) (hk : k ≤ 256 * n) : |∑ p ∈ range k, A p * A p| ≤ (k * (2 ^ 19 * 2 ^ 19) : ℕ) :=
    Signed.sum_le fun p hp => Signed.mul_le (hA p (by omega)) (hA p (by omega))
  refine spec_bind (Pₘ := fun r : I64 => r.val = ∑ p ∈ range (256 * n), A p * A p) ?_ fun d hd => (spec_ok _).2 ?_
  swap
  · rw [IScalar.hcast_val_eq, hd, es, show (2 : ℤ) ^ UScalarTy.U128.numBits = 2 ^ 128 from rfl]; omega
  refine index_loop _ (fun k (s : I64) => s.val = ∑ p ∈ range (256 * k), A p * A p) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' s hl e hs
    rw [la] at hl
    simp only [check.squares_loop0.body, e, bind_tc_ok, check.squares_loop0_loop0]
    refine spec_bind (Pₘ := fun s : I64 => s.val = ∑ p ∈ range (256 * (l.val + 1)), A p * A p) ?_ fun s' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
    refine index_loop _ (fun k (s : I64) => s.val = ∑ p ∈ range (256 * l.val + k), A p * A p) _ _ _ _ (by simp) hs ?_ ?_
    · rintro j it it' s hj e hs
      have hj : j.val < 256 := hj
      simp only [check.squares_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (Signed.slice_read a l (by rw [ha.1]; omega)) fun a1 e1 => ?_
      refine spec_bind (aget a1 j hj) fun u eu => ?_
      refine spec_bind (Signed.slice_read a l (by rw [ha.1]; omega)) fun a2 e2 => ?_
      refine spec_bind (aget a2 j hj) fun w ew => ?_
      have eu : u.val = A (256 * l.val + j.val) := by rw [eu, e1, ha.at hl hj]
      have ew : w.val = A (256 * l.val + j.val) := by rw [ew, e2, ha.at hl hj]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [term_spec s u w hs (small _ (by omega)) (eu ▸ hA _ (by omega)) (ew ▸ hA _ (by omega)) (by omega), ← Nat.add_assoc,
        sum_range_succ, eu, ew]
    · rintro it it' s e hs
      simp only [check.squares_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · rintro it it' s e hs
    simp only [check.squares_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, la ▸ hs⟩
theorem rows_norms : ∀ ρ ∈ rows, ρ.a1 * ρ.X2 < 2 ^ 46 ∧ ρ.a2 * ρ.X1 < 2 ^ 46 ∧ ρ.X1 * ρ.X2 < 2 ^ 60 ∧ ρ.nr < 2 ^ 30 := by decide +kernel
theorem squares_le {n : ℕ} (hX : Within n (2 ^ 19) X) (hn : n ≤ 2048) :
    ∃ s : ℕ, ∑ p ∈ range n, X p * X p = s ∧ s ≤ 2 ^ 49 := by
  have a : 0 ≤ ∑ p ∈ range n, X p * X p := sum_nonneg fun _ _ => mul_self_nonneg _
  have b : ∑ p ∈ range n, X p * X p ≤ n * 2 ^ 38 := (sum_le_card_nsmul _ _ ((2 : ℤ) ^ 38) fun p hp =>
    (le_abs_self _).trans ((abs_mul_le (hX p (mem_range.1 hp)) (hX p (mem_range.1 hp))).trans (by norm_num))).trans (by simp)
  exact ⟨(∑ p ∈ range n, X p * X p).toNat, by omega, by omega⟩
theorem norms (h : IsRow x ρ) (v : Slice SignedPoly) (hv : Holds (ρ.l + ρ.k) v.val X) (hX : Within (256 * (ρ.l + ρ.k)) (2 ^ 19) X) :
    check.norms x v ⦃ r => (r = true ↔ Short ρ X) ⦄ := by
  obtain ⟨r1, r2, r3, r4⟩ := rows_norms ρ h.1
  have hk := h.sizes.k
  have hl : v.val.length = ρ.l + ρ.k := hv.1
  have w1 : Within (256 * ρ.l) (2 ^ 19) X := fun p hp => hX p (by omega)
  have w2 : Within (256 * ρ.k) (2 ^ 19) fun p => X (256 * ρ.l + p) := fun p hp => hX _ (by omega)
  obtain ⟨s1, e1, b1⟩ := squares_le w1 (by omega)
  obtain ⟨s2, e2, b2⟩ := squares_le w2 (by omega)
  have nb := h.sizes.nb
  unfold check.norms
  refine spec_bind (l1_spec h) fun i0 h0 => ?_
  step as ⟨one, ho, _⟩
  refine spec_bind (l1_spec h) fun i1 h1 => ?_
  step as ⟨two, ht, _⟩
  have ho : Holds ρ.l one.val X := by rw [ho, List.slice_zero_j, h0]; exact hv.take (by omega)
  have ht : Holds ρ.k two.val fun p => X (256 * ρ.l + p) := by
    have := hv.drop (k := ρ.l) (by omega)
    rwa [Nat.add_sub_cancel_left, ← h1, ← ht, h1] at this
  have := h.a1; have := h.a2; have := h.x1; have := h.x2; have := h.nr
  refine spec_bind (U64.mul_spec (x := x.a1) (y := x.x2) (by rw [h.a1, h.x2]; scalar_tac)) fun i hi => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (squares_val one ho w1 (by omega) e1 b1) fun d1 hd1 => ?_
  refine spec_bind (U64.mul_spec (x := x.a2) (y := x.x1) (by rw [h.a2, h.x1]; scalar_tac)) fun j hj => ?_
  refine spec_bind (squares_val two ht w2 (by omega) e2 b2) fun d2 hd2 => ?_
  refine spec_bind (U64.mul_spec (x := x.x1) (y := x.x2) (by rw [h.x1, h.x2]; scalar_tac)) fun k hk => ?_
  rw [h.a1, h.x2] at hi; rw [h.a2, h.x1] at hj; rw [h.x1, h.x2] at hk
  have m3 : ρ.nr * (ρ.X1 * ρ.X2) ≤ 2 ^ 30 * 2 ^ 60 := Nat.mul_le_mul r4.le r3.le
  refine spec_bind (U128.mul_spec (x := core.convert.num.FromU128U64.from x.nr) (y := core.convert.num.FromU128U64.from k) (by
    simp only [core.convert.num.FromU128U64.from_val_eq, h.nr, hk]; scalar_tac)) fun bd hbd => ?_
  simp only [core.convert.num.FromU128U64.from_val_eq, h.nr, hk] at hbd
  have m1 : ρ.a1 * ρ.X2 * s1 ≤ 2 ^ 46 * 2 ^ 49 := Nat.mul_le_mul r1.le b1
  have m2 : ρ.a2 * ρ.X1 * s2 ≤ 2 ^ 46 * 2 ^ 49 := Nat.mul_le_mul r2.le b2
  step as ⟨o, ho'⟩
  rw [core.num.U128.wrapping_sub_val_eq, core.num.U128.wrapping_add_val_eq, core.num.U128.wrapping_mul_val_eq,
    core.num.U128.wrapping_mul_val_eq, core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq,
    hd1, hd2, hi, hj, hbd, Nat.shiftRight_eq_div_pow,
    show UScalar.size .U128 = 2 ^ 128 by simp [U128.size, U128.numBits]] at ho'
  refine spec_bind (outside_spec one ho w1 x.nb1 (by rw [h.nb1]; omega)) fun a ha => ?_
  refine spec_bind (outside_spec two ht w2 x.nb2 (by rw [h.nb2]; omega)) fun b hb => ?_
  step as ⟨z, hz⟩
  have eo : (UScalar.cast .U32 o).val = 0 ↔ ρ.a1 * ρ.X2 * s1 + ρ.a2 * ρ.X1 * s2 ≤ ρ.nr * (ρ.X1 * ρ.X2) := by
    rw [UScalar.cast_val_eq, ho', show 2 ^ UScalarTy.U32.numBits = 2 ^ 32 from rfl]
    generalize ρ.a1 * ρ.X2 * s1 = A at *; generalize ρ.a2 * ρ.X1 * s2 = B at *; generalize ρ.nr * (ρ.X1 * ρ.X2) = C at *
    omega
  rw [decide_eq_true_iff, UScalar.eq_equiv, hz, show (0#u32).val = 0 from rfl, or_zero, or_zero, ha, hb, eo, h.nb1, h.nb2, and_assoc]
  have e1 : ∑ p ∈ range (256 * ρ.l), X p ^ 2 = s1 := (sum_congr rfl fun _ _ => pow_two _).trans e1
  have e2 : ∑ p ∈ range (256 * ρ.k), X (256 * ρ.l + p) ^ 2 = s2 := (sum_congr rfl fun _ _ => pow_two _).trans e2
  simp only [Short, Row.nP]
  rw [e1, e2, mul_assoc (ρ.nr : ℤ)]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [← Nat.cast_le (α := ℤ)]; simp only [Nat.cast_add, Nat.cast_mul]
end Refine.RimeEarned.FixedSet.Check
