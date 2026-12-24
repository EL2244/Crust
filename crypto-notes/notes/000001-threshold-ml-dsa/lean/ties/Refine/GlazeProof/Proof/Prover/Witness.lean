import Refine.GlazeProof.Proof.Prover.Block
/-! # The witness -/
noncomputable section
namespace Refine.Glaze.Safe
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Refine.Glaze.Argument
open Mldsa (Took Gives)
variable {l : relation.Layout}

/-- A range of signed numbers gives its start and steps by one, or it has ended. -/
theorem next_signed {ty} (c p) (hc : ∀ x, c.clone x = ok x) (hp : ∀ x y, p.lt x y = ok (decide (x.val < y.val)))
    (it : core.ops.range.Range (IScalar ty)) : core.iter.range.IteratorRange.next (core.iter.range.IScalarStep ty c p) it
      ⦃ o it' => it'.end = it.end ∧ (o = none ∨ o = some it.start ∧ it.start.val < it.end.val ∧ it'.start.val = it.start.val + 1) ⦄div := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.IScalarStep, hc, hp, bind_tc_ok, decide_eq_true_eq]
  split
  · have : it.start.val + (1#usize).val ≤ IScalar.max ty := by have := it.end.hBounds; simp; scalar_tac
    simp only [core.iter.range.IScalarStep.forward_checked, dif_pos this, bind_tc_ok]
    exact .ret ⟨rfl, .inr ⟨rfl, ‹_›, by simp⟩⟩
  · exact .ret ⟨rfl, .inl rfl⟩
theorem or_small (a b : I64) (ha : 0 ≤ a.val ∧ a.val < 2 ^ 31) (hb : 0 ≤ b.val ∧ b.val < 2 ^ 31) : 0 ≤ (a ||| b).val ∧ (a ||| b).val < 2 ^ 31 := by
  have e (x : I64) : x.val = if 2 * x.bv.toNat < 2 ^ 64 then (x.bv.toNat : ℤ) else x.bv.toNat - (2 ^ 64 : ℕ) := BitVec.toInt_eq_toNat_cond x.bv
  have n (x : I64) (h : 0 ≤ x.val ∧ x.val < 2 ^ 31) : x.bv.toNat < 2 ^ 31 := by
    have := e x; have : x.bv.toNat < 2 ^ 64 := x.bv.isLt
    omega
  have : ∀ x : I64, x.bv.toNat < 2 ^ 31 → 0 ≤ x.val ∧ x.val < 2 ^ 31 := fun x q => by have := e x; omega
  exact this _ (BitVec.toNat_or a.bv b.bv ▸ Nat.or_lt_two_pow (n a ha) (n b hb))
theorem bit_at (k : I32) (h : 0 ≤ k.val ∧ k.val ≤ 30) : (1#i64 <<< k : Result I64) ⦃ r => 0 ≤ r.val ∧ r.val < 2 ^ 31 ⦄div :=
  total (I64.ShiftLeft_IScalar_spec 1#i64 k h.1 (by omega)) fun r e => by
    have q : ∀ n : ℕ, n < 31 → 0 ≤ Int.bmod ((1 : ℤ) <<< n) (2 ^ 64) ∧ Int.bmod ((1 : ℤ) <<< n) (2 ^ 64) < 2 ^ 31 := by decide +kernel
    rw [e.1]; simp only [I64.size, I64.numBits]; exact q k.val.toNat (by omega)
@[step] theorem isqrt_safe (x : I64) (h : 0 ≤ x.val) (h' : x.val < 2 ^ 62) : relation.isqrt x ⦃ r => 0 ≤ r.val ∧ r.val < 2 ^ 31 ⦄div := by
  unfold relation.isqrt relation.isqrt_loop
  refine dloop _ (fun s => s.1.end.val = 31 ∧ 0 ≤ s.1.start.val ∧ 0 ≤ s.2.val ∧ s.2.val < 2 ^ 31) _ _ (by simp) ?_
  rintro ⟨it, r⟩ ⟨h1, h2, h3⟩
  simp only [relation.isqrt_loop.body, lift, bind_tc_ok] at *
  refine dspec_bind' (next_signed _ _ (fun _ => rfl) (fun _ _ => rfl) it) ?_
  rintro ⟨o, it'⟩ ⟨e, rfl | ⟨rfl, e1, e2⟩⟩ <;> simp only [uncurry_apply_pair]
  · exact .ret h3
  step as ⟨k, _⟩
  step with bit_at k (by omega) as ⟨b, b1, b2⟩
  have := or_small r b h3 ⟨b1, b2⟩
  step as ⟨k', _⟩
  step with bit_at k' (by omega) as ⟨c, c1, c2⟩
  have : 0 ≤ (r ||| b).val * (r ||| b).val ∧ (r ||| b).val * (r ||| b).val ≤ 2 ^ 31 * 2 ^ 31 := by constructor <;> nlinarith
  step; step as ⟨d⟩; step as ⟨s, hs⟩
  have q : (~~~s).val = if ¬ d.val < 0 then -1 else 0 := by
    have := Scalar.sign_xor (s := (-1)#i64) (c := True) (by simp) s
    rw [show ~~~s = s ^^^ (-1)#i64 from congrArg IScalar.mk (BitVec.xor_allOnes ..).symm, this, hs, if_pos trivial]
    split_ifs <;> rfl
  have := (Scalar.sign_and q c).2
  exact .ret ⟨e ▸ h1, by dsimp only; omega, or_small r _ h3 (by rw [this]; split <;> omega)⟩
@[step] theorem slack_split_safe (x : I64) (h : |x.val| < 2 ^ 45) :
    relation.slack_split x ⦃ o => ∀ v ∈ o, |v.2.val| < 2 ^ 62 ⦄div := by
  unfold relation.slack_split; simp only [plain]
  have : relation.SLACK_DIGITS.val = 10 := by simp [relation.SLACK_DIGITS]
  have h62 : |x.val| < 2 ^ 62 := by omega
  have := abs_nonneg x.val
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  step; step
  split
  · exact .ret nofun
  refine dspec_bind' (Pₘ := fun c => 0 ≤ c.val ∧ c.val ≤ 4) ?_ fun c hc => ?_
  · unfold relation.slack_split_loop
    refine dloop _ (fun s => s.1.end.val = 4 ∧ 0 ≤ s.2.val ∧ s.2.val ≤ s.1.start.val ∧ s.1.start.val ≤ 4) _ _ (by simp) ?_
    rintro ⟨it, r⟩ ⟨h1, h2, h3, h4⟩
    simp only [relation.slack_split_loop.body] at *
    refine dspec_bind' (next_signed _ _ (fun _ => rfl) (fun _ _ => rfl) it) ?_
    rintro ⟨o, it'⟩ ⟨e, rfl | ⟨rfl, e1, e2⟩⟩ <;> simp only [uncurry_apply_pair]
    · exact .ret ⟨h2, by omega⟩
    step
    step with slack_top as ⟨t, ht⟩
    have : it.start.val * t.val = it.start.val * 99514690 := by rw [ht]
    step; step; step; step; step as ⟨s, hs⟩
    have : -1 ≤ s.val ∧ s.val ≤ 0 := by rw [hs]; split <;> simp
    step
    exact .ret ⟨e ▸ h1, by dsimp only; omega⟩
  step as ⟨s, hs⟩
  have := Scalar.sign_xor hs c
  have : -4 ≤ (c ^^^ s).val - s.val ∧ (c ^^^ s).val - s.val ≤ 4 := by rw [this, hs]; split <;> omega
  step as ⟨top, _⟩
  step with slack_top as ⟨t, ht⟩
  have : t.val * top.val = 99514690 * top.val := by rw [ht]
  step; step as ⟨r, hr⟩
  exact .ret (by rintro _ ⟨⟩; rw [abs_lt]; dsimp only; omega)
@[step] theorem equal_safe (a b : Usize) (ha : a.val < 32) (hb : b.val < 32) : relation.equal a b ⦃ r => r.val = 0 ∨ r.val = 1 ⦄div := by
  unfold relation.equal; simp only [plain]
  have : (a ^^^ b).val < 2 ^ 5 := Nat.xor_lt_two_pow ha hb
  have : (UScalar.hcast .I64 (a ^^^ b)).val = (a ^^^ b).val := by
    rw [UScalar.hcast_val_eq]
    exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  step; step as ⟨s, hs⟩
  exact .ret (by rw [(Scalar.sign_and hs _).1]; split <;> simp)
theorem and_bit (a b : I64) (ha : a.val = 0 ∨ a.val = 1) (hb : b.val = 0 ∨ b.val = 1) : (a &&& b).val = 0 ∨ (a &&& b).val = 1 := by
  have e (x : I64) (h : x.val = 0 ∨ x.val = 1) : x = 0#i64 ∨ x = 1#i64 := by scalar_tac
  rcases e a ha with rfl | rfl <;> rcases e b hb with rfl | rfl <;> decide
theorem wide32 (x : U32) : (UScalar.hcast .I64 x).val = x.val ∧ x.val < 2 ^ 32 := ⟨by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; scalar_tac), by scalar_tac⟩
/-- A bit times the end of a shell. -/
theorem times_end (b : I64) (x : U32) (h : b.val = 0 ∨ b.val = 1) :
    (b * UScalar.hcast .I64 x : Result I64) ⦃ r => 0 ≤ r.val ∧ r.val < 2 ^ 32 ⦄div := by
  obtain ⟨e, _⟩ := wide32 x
  have : 0 ≤ b.val * (UScalar.hcast .I64 x).val ∧ b.val * (UScalar.hcast .I64 x).val < 2 ^ 32 := by
    rw [e]; rcases h with h | h <;> rw [h] <;> omega
  onward
theorem put_shell_safe (h : LayoutIs l) (w : Slice Fps) (hw : Mx w.val 146 16) (lo hi') (t u : Usize) (ht : t.val < 32) (hu : u.val < 32) :
    relation.put_shell l w lo hi' t u ⦃ r => (0 ≤ r.1.1.val ∧ r.1.1.val ≤ 2 ^ 40) ∧ (0 ≤ r.1.2.val ∧ r.1.2.val ≤ 2 ^ 40) ∧ Mx r.2.val 146 16 ⦄div := by
  unfold relation.put_shell
  have := shells; have := blkJB; have := blkJT; have := blkHB
  refine dspec_bind' (Pₘ := fun r => (0 ≤ r.2.1.val ∧ r.2.1.val ≤ 2 ^ 40) ∧ (0 ≤ r.2.2.val ∧ r.2.2.val ≤ 2 ^ 40) ∧ Mx r.1.val 146 16) ?_
    fun _ q => .ret q
  unfold relation.put_shell_loop
  refine dspan _ (fun (k : ℕ) r => (0 ≤ r.2.1.val ∧ r.2.1.val ≤ 2 ^ 33 * (k : ℤ)) ∧ (0 ≤ r.2.2.val ∧ r.2.2.val ≤ 2 ^ 33 * (k : ℤ)) ∧
    Mx r.1.val 146 16)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨w, a, b⟩ ha hi e hI => ?_) fun _ _ ⟨w, a, b⟩ e hI => by
      simp only [relation.put_shell_loop.body, e, plain] at hI ⊢; sizes
  simp only [relation.put_shell_loop.body, e, plain] at hI ⊢
  obtain ⟨_, _, hw⟩ := hI
  step as ⟨j, hj⟩; step as ⟨j2, hj2⟩; step
  refine dspec_bind' (Pₘ := fun p => p.val = 0 ∨ p.val = 1) (by split; exacts [.ret hj, .ret (.inl rfl)]) fun p hp => ?_
  step; step as ⟨q, hq⟩
  have hh := and_bit q j2 hq hj2
  iterate 7 step
  step with times_end _ _ hp; step; step; step; step with times_end _ _ hh; step; step
  step; step with times_end _ _ hp; step; step; step; step with times_end _ _ hh; step; step
  exact .ret (turn_cont.2 ⟨by dsimp only; omega, by dsimp only; push_cast; omega, by dsimp only; omega, by dsimp only; push_cast; omega, ‹_›⟩)
theorem mul_within {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) : -(A * B) ≤ a * b ∧ a * b ≤ A * B :=
  abs_le.1 (abs_mul a b ▸ mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
theorem square_norm_safe (x : relation.Pre) (h : Fits x) : relation.square_norm x.a ⦃ r => 0 ≤ r.val ∧ r.val ≤ 2 ^ 33 ⦄div := by
  unfold relation.square_norm relation.square_norm_loop
  have := vNA
  refine dspan _ (fun (k : ℕ) s => 0 ≤ s.val ∧ s.val ≤ 2 ^ 24 * (k : ℤ))
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' s ha hi e hI => ?_) fun _ _ s e hI => by
      simp only [relation.square_norm_loop.body, e, plain] at hI ⊢; sizes
  simp only [relation.square_norm_loop.body, e, plain] at hI ⊢
  step as ⟨a, ea⟩; step as ⟨b, eb⟩
  obtain rfl : b = a := eb.trans ea.symm
  have q := h b (ea ▸ List.getElem_mem _)
  have := mul_within q q; have := mul_self_nonneg b.val; have := (cast_small b).1
  onward
theorem times_kappa_safe (row : Std.Array I64 128#usize) (x) (hr : RowIs row x) (k) (hk : Short k) :
    relation.times_kappa row k ⦃ r => |r.val| ≤ 2 ^ 30 ⦄div := by
  unfold relation.times_kappa relation.times_kappa_loop
  have := vNK
  refine dspan _ (fun (k : ℕ) s => |s.val| ≤ 2 ^ 23 * (k : ℤ))
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' s ha hi e hI => ?_) fun _ _ s e hI => by
      simp only [relation.times_kappa_loop.body, e, plain] at hI ⊢; sizes
  simp only [relation.times_kappa_loop.body, e, plain] at hI ⊢
  step as ⟨a, ea⟩; step as ⟨b, eb⟩
  have q : |a.val| ≤ 256 := by
    have := hr i.val (by omega)
    rw [getElem!_pos _ _ (by scalar_tac), ← ea] at this; exact this.1 ▸ this.2
  have := mul_within q (hk b (eb ▸ List.getElem_mem _)); have := (cast_small b).1
  rw [abs_le] at hI
  step; step
  exact .ret (turn_cont.2 (by rw [abs_le]; push_cast; scalar_tac))
/-- The sum of the sizes of the first n entries. -/
def sizesTo (k : List I64) (n : ℕ) : ℤ := ∑ j ∈ Finset.range n, |(k[j]!).val|
theorem sizesTo_set (k : List I64) {n i : ℕ} (h : n ≤ i) (x) : sizesTo (k.set i x) n = sizesTo k n :=
  Finset.sum_congr rfl fun j m => by
    have := Finset.mem_range.1 m
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show i ≠ j by omega)]
theorem sizesTo_last (k : List I64) {n : ℕ} (h : n < k.length) (x) : sizesTo (k.set n x) (n + 1) = sizesTo k n + |x.val| := by
  rw [sizesTo, Finset.sum_range_succ, ← sizesTo, sizesTo_set k le_rfl]; simp [h]
theorem put_product_safe (h : LayoutIs l) (w : Slice Fps) (hw : Mx w.val 146 16) (k : Slice I64) (hk : k.val.length = 257) (c κ) (hκ : Short κ) :
    relation.put_product l w k c κ ⦃ r => (0 ≤ r.1.val ∧ r.1.val ≤ 2 ^ 70) ∧ Mx r.2.1.val 146 16 ∧ r.2.2.val.length = 257 ∧
      8192 * sizesTo r.2.2.val 256 ≤ r.1.val + 2 ^ 32 ⦄div := by
  unfold relation.put_product relation.put_product_loop
  have := blkKB
  step with kappa_c_has c as ⟨kc, hc⟩
  have lc : kc.val.length = 256 := by simpa using hc.length_eq
  refine dspan _ (fun (n : ℕ) r => (0 ≤ r.2.2.val ∧ r.2.2.val ≤ 2 ^ 60 * (n : ℤ)) ∧ Mx r.1.val 146 16 ∧
    r.2.1.val.length = 257 ∧ 8192 * sizesTo r.2.1.val n ≤ r.2.2.val + 2 ^ 24 * (n : ℤ))
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨w, k, s⟩ ha hi e hI => ?_) fun _ _ ⟨w, k, s⟩ e hI => by
      simp only [relation.put_product_loop.body, e, plain] at hI ⊢; sizes
  simp only [relation.put_product_loop.body, e, plain] at hI ⊢
  obtain ⟨_, hw, hk, hs⟩ := hI
  step as ⟨a, _, ma⟩
  obtain ⟨_, q⟩ := partner hc ma
  step with times_kappa_safe a _ q κ hκ as ⟨x, hx⟩
  step as ⟨k', hk'⟩
  have := mul_within hx hx; have := mul_self_nonneg x.val
  have : (IScalar.cast .I128 x).val = x.val := by simp
  have : 8192 * |x.val| ≤ x.val * x.val + 2 ^ 24 := by nlinarith [mul_self_nonneg (|x.val| - 4096), abs_mul_abs_self x.val]
  step as ⟨y, hy⟩; step; step; step
  refine .ret (turn_cont.2 ⟨by dsimp only; scalar_tac, by dsimp only; push_cast; scalar_tac, ‹_›, by simp [*], ?_⟩)
  simp only [hk', Slice.set_val_eq]
  rw [sizesTo_last _ (by scalar_tac)]; push_cast; scalar_tac
theorem times_a_safe (rot : Slice I16) (hr : rot.val.length = 257 * 257) (t : Usize) (ht : t.val < 257) (x) (h : Fits x) :
    relation.times_a rot t x.a ⦃ r => |r.val| ≤ 2 ^ 35 ⦄div := by
  unfold relation.times_a relation.times_a_loop
  have := vNA
  refine dspan _ (fun (k : ℕ) s => |s.val| ≤ (2 ^ 15 * 3280) * (k : ℤ))
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' s ha hi e hI => ?_) fun _ _ s e hI => by
      simp only [relation.times_a_loop.body, e, plain] at hI ⊢; sizes
  simp only [relation.times_a_loop.body, e, plain] at hI ⊢
  have : t.val * relation.NA.val = t.val * 257 := by rw [vNA]
  step; step; step as ⟨a, _, _⟩; step as ⟨b, eb⟩
  have q : |a.val| ≤ 2 ^ 15 := by rw [abs_le]; scalar_tac
  have := mul_within q (h b (eb ▸ List.getElem_mem _)); have := (cast_small b).1
  have : (IScalar.cast .I64 a).val = a.val := by simp
  rw [abs_le] at hI
  step; step
  exact .ret (turn_cont.2 (by rw [abs_le]; push_cast; scalar_tac))
theorem put_rotated_safe (h : LayoutIs l) (w : Slice Fps) (hw : Mx w.val 146 16) (rot : Slice I16) (hr : rot.val.length = 257 * 257)
    (x) (hx : Fits x) (k : Slice I64) (hk : k.val.length = 257) (hs : sizesTo k.val 257 ≤ 2 ^ 21) :
    relation.put_rotated l w rot x.a k ⦃ r => |r.1.val| ≤ 2 ^ 56 ∧ Mx r.2.val 146 16 ⦄div := by
  unfold relation.put_rotated relation.put_rotated_loop
  have := blkFB
  refine dspan _ (fun n r => |r.2.val| ≤ 2 ^ 35 * sizesTo k.val n ∧ Mx r.1.val 146 16)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨w, s⟩ ha hi e hI => ?_) fun _ _ ⟨w, s⟩ e hI => by
      simp only [relation.put_rotated_loop.body, e, plain] at hI ⊢; sizes
  simp only [relation.put_rotated_loop.body, e, plain] at hI ⊢
  obtain ⟨h1, hw⟩ := hI
  step with times_a_safe rot hr i (by scalar_tac) x hx as ⟨f, hf⟩
  step; step; step as ⟨y, ey, _⟩
  have e : sizesTo k.val (i.val + 1) = sizesTo k.val i.val + |y.val| := by
    rw [sizesTo, Finset.sum_range_succ, getElem!_pos _ _ (by scalar_tac), ← ey]; rfl
  have : sizesTo k.val (i.val + 1) ≤ sizesTo k.val 257 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by scalar_tac)) fun _ _ _ => abs_nonneg _
  have := mul_within hf (le_refl |y.val|); have := abs_nonneg s.val; have := abs_nonneg y.val
  rw [abs_le] at h1
  step; step
  exact .ret (turn_cont.2 ⟨by rw [abs_le]; dsimp only; omega, ‹_›⟩)
theorem put_fixed_safe (h : LayoutIs l) (w : Slice Fps) (hw : Mx w.val 146 16) (e' : Slice field.Fp) (he : e'.val.length = 1035)
    (key : Slice Fps) (hk : Mx key.val 33 16) : relation.put_fixed l w e' key ⦃ r => Mx r.val 146 16 ⦄div := by
  unfold relation.put_fixed
  step as ⟨p, p1, p2⟩
  refine dspec_bind' (Pₘ := fun r => Mx r.val 146 16) ?_ fun w hw => ?_
  · unfold relation.put_fixed_loop0
    refine dspan _ (fun _ s => Mx s.val 146 16)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' w ha hi e hI => ?_) fun _ _ w e hI => by
        simp only [relation.put_fixed_loop0.body, e, plain] at hI ⊢; sizes
    simp only [relation.put_fixed_loop0.body, e, plain] at hI ⊢
    step as ⟨xy, _, m⟩; obtain ⟨r, c⟩ := xy; simp only [uncurry_apply_pair] at *
    have := p2 _ m; have := hI.1
    step
    step as ⟨xy, _, mv, hb⟩; obtain ⟨v, back⟩ := xy; simp only [uncurry_apply_pair] at *
    have := hI.2 v mv
    step as ⟨xy, _, _, hb'⟩; obtain ⟨w, back'⟩ := xy; simp only [uncurry_apply_pair] at *
    exact .ret (turn_cont.2 (hb _ ▸ hI.set _ (by rw [hb', List.length_set]; exact hI.2 v mv)))
  unfold relation.put_fixed_loop1
  have := hk.1
  refine dspan _ (fun _ s => Mx s.val 146 16)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' w ha hi e hI => ?_) fun _ _ w e hI => by
      simp only [relation.put_fixed_loop1.body, e, plain] at hI ⊢; sizes
  simp only [relation.put_fixed_loop1.body, e, plain] at hI ⊢
  have := hI.1
  step as ⟨u, _, mu⟩; step as ⟨u', hu⟩
  step with word_at _ _ h.first _ blkKV.1 as ⟨a, ha'⟩
  rw [blkKV.2] at ha'
  step
  step as ⟨xy, _, mv, hb⟩; obtain ⟨v, back⟩ := xy; simp only [uncurry_apply_pair] at *
  have q : Mx (back v).val 146 16 := hb _ ▸ hI.set _ (hI.2 v mv)
  have := q.1
  step as ⟨s, hs⟩
  exact .ret (turn_cont.2 (by rw [hs, Slice.set_val_eq]; exact q.set _ (hu ▸ hk.2 u mu)))
/-- The digits of a number, or the refusal. -/
theorem digits_or {x : I64} {m : Usize} {ε γ : Type} {err : ε} {f : _ → Result γ} {post : γ → Prop} (hx : |x.val| < 2 ^ 62) (hm : m.val ≤ 10)
    (h1 : ∀ ds, ds.val.slice.val.length ≤ 10 → |x.val| ≤ half m.val → f (.Continue ds) ⦃ post ⦄div) (h2 : f (.Break (.Err err)) ⦃ post ⦄div) :
    (do let o ← relation.balanced x m
        let r ← core.option.Option.ok_or o err
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        f cf) ⦃ post ⦄div :=
  dspec_bind' (balanced_safe x m hx hm) fun _ ho => try_or (fun ds q => h1 ds ((ho ds q).1.trans_le hm) (ho ds q).2) h2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem witness_safe (h : LayoutIs l) (st) (hs : WellFormed (input st)) (x r) : relation.witness l st x r ⦃ Good fun w => Mx w.val.val 146 16 ⦄div := by
  unfold relation.witness; simp only [plain]
  have b1 := blkKB; have b2' := blkFB; have b3 := blkDIGITS
  have d0 : relation.SLACK_DIGITS.val = 10 := by simp [relation.SLACK_DIGITS]
  have : relation.NORM.val * relation.NORM.val = 4101 * 4101 := by simp [relation.NORM]
  obtain ⟨-, s1, -, -, -, s2, -⟩ := hs
  replace s1 : st.rotation.val.length = 257 * 257 := (List.length_map _).symm.trans s1
  replace s2 : st.b_scaled.val < 2 ^ 16 := s2
  step with plan_has l as ⟨d, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩
  step as ⟨v, hv, _⟩; step as ⟨w, hw, _⟩
  rw [hv, h.s, h.rows] at hw
  step as ⟨r1, hr1⟩
  refine try_res hr1 (fun en he => ?_) (by simp)
  obtain ⟨e1, -, fits⟩ := he
  clear hr1
  step as ⟨r2, hr2⟩
  refine try_res hr2 (fun key hk => ?_) (by simp)
  obtain ⟨k1, short⟩ := hk
  clear hr2
  step with put_fixed_safe h w.slice hw en.val.slice e1 key.val.slice k1 as ⟨w, hw⟩
  step; step; step
  step with square_norm_safe x fits
  step
  refine digits_or (by rw [abs_lt]; omega) (by decide) ?_ (by simp); rintro ds ho -
  step as ⟨w, hw⟩
  step
  split
  · exact .ret trivial
  step; step as ⟨t⟩; step; step as ⟨u⟩
  refine dspec_bind' (put_shell_safe h _ hw _ _ _ _ (Nat.lt_succ_of_le Nat.and_le_right) (Nat.lt_succ_of_le Nat.and_le_right)) ?_
  rintro ⟨⟨lo, hi⟩, w⟩ ⟨_, _, hw⟩
  simp only [uncurry_apply_pair] at *
  have : 0 ≤ (UScalar.hcast .I64 r).val ∧ (UScalar.hcast .I64 r).val < 2 ^ 32 := by have := wide32 r; omega
  generalize UScalar.hcast .I64 r = ρ at *
  step; step; step
  refine digits_or (by rw [abs_lt]; omega) (by decide) ?_ (by simp); rintro ds ho -
  step; step; step
  refine digits_or (by rw [abs_lt]; omega) (by decide) ?_ (by simp); rintro ds ho -
  step as ⟨w, hw⟩; step as ⟨w, hw⟩
  step; step as ⟨w, hw⟩
  clear * - h b1 b2' b3 d0 d4 d5 d6 d7 d8 d9 hw s1 s2 fits short
  step with alloc.vec.from_elem_spec core.clone.CloneI64 0#i64 257#usize rfl as ⟨k, _, hk⟩
  refine dspec_bind' (put_product_safe h _ hw k.slice hk _ _ short) ?_
  rintro ⟨kk, w, k⟩ ⟨_, hw, hk, sum⟩
  simp only [uncurry_apply_pair] at *
  have : (UScalar.hcast .I128 st.b_scaled).val = st.b_scaled.val := by
    rw [UScalar.hcast_val_eq]
    exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  generalize UScalar.hcast .I128 st.b_scaled = β at *
  replace this : 0 ≤ β.val * β.val ∧ β.val * β.val ≤ 2 ^ 16 * 2 ^ 16 :=
    ⟨mul_self_nonneg _, mul_self_le_mul_self (by omega) (by omega)⟩
  step as ⟨b2, hb2⟩
  have : b2.val ≤ 2 ^ 32 := by omega
  clear hb2
  step
  split
  · exact .ret trivial
  step
  split
  · exact .ret trivial
  have : kk.val ≤ b2.val := by scalar_tac
  step as ⟨y, hy⟩
  have : (IScalar.cast .I64 y).val = y.val := by
    rw [IScalar.cast_val_eq]
    exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)
  step as ⟨σ, σ1, σ2⟩
  have : 0 ≤ σ.val * σ.val ∧ σ.val * σ.val ≤ (2 ^ 31 - 1) * (2 ^ 31 - 1) :=
    ⟨mul_self_nonneg _, mul_self_le_mul_self σ1 (by omega)⟩
  step; step
  step with vec_at_mut ⟨k⟩ 256#usize (by simp [hk]) as ⟨x', _, _, hb⟩
  obtain ⟨_, back⟩ := x'
  simp only [uncurry_apply_pair] at *
  step; step as ⟨w, hw⟩; step with half_eq 6#usize (by decide) as ⟨h6, e6, _⟩; step as ⟨z, ez⟩
  refine digits_or (by rw [abs_lt]; omega) (by decide) ?_ (by simp); rintro ds ho hz
  have : σ.val ≤ 531440 := by
    have := (abs_le.1 hz).2
    rw [show half (6#usize).val = 265720 by decide] at this
    rw [show half 6 = 265720 by decide] at e6
    omega
  clear e6 hz
  step as ⟨w, hw⟩
  step; step
  refine digits_or (by rw [abs_lt]; omega) (by decide) ?_ (by simp); rintro ds ho -
  step as ⟨w, hw⟩
  step; step; step; step
  refine digits_or (by rw [abs_lt]; omega) (by decide) ?_ (by simp); rintro ds ho -
  step as ⟨w, hw⟩
  refine dspec_bind' (put_rotated_safe h _ hw _ s1 x fits (back σ).slice (by simp [hb, hk]) ?_) ?_
  · rw [slice_val, hb]
    have := sizesTo_last k.val (n := 256) (by omega) σ
    rw [abs_of_nonneg σ1] at this
    exact this.trans_le (by scalar_tac)
  rintro ⟨ip, w⟩ ⟨hip, hw⟩
  simp only [uncurry_apply_pair] at *
  clear * - h b2' b3 d0 d7 d8 d9 hw hip
  rw [abs_le] at hip
  step as ⟨a, ha⟩; step as ⟨a1, _⟩; step as ⟨b, hb', _⟩
  have ha : a.val = 265720 := by rw [ha]; decide
  have hb' : b.val = 531441 * 2 ^ 38 := by rw [hb']; simp only [I64.size, I64.numBits]; decide +kernel
  step as ⟨c, hc⟩
  have : ((IScalar.hcast .U64 c).val : ℤ) = c.val := by
    rw [IScalar.hcast_val_eq]
    show (((_ : ℤ) % 2 ^ 64).toNat : ℤ) = _
    omega
  have n6 : (IScalar.hcast .U64 531441#i64).val = 531441 := by decide
  step with quotient_spec (IScalar.hcast .U64 c) (IScalar.hcast .U64 531441#i64) (by omega) (by omega) as ⟨q, hq⟩
  rw [n6] at hq
  replace hq : q.val ≤ 2 ^ 40 := by omega
  have : (UScalar.hcast .I64 q).val = q.val := by
    rw [UScalar.hcast_val_eq]
    exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  step as ⟨e, he, _⟩
  have he : e.val = 2 ^ 38 := by rw [he]; simp only [I64.size, I64.numBits]; decide +kernel
  step; step; step
  refine digits_or (by rw [abs_lt]; omega) (by decide) ?_ (by simp); rintro ds ho -
  step as ⟨w, hw⟩
  refine digits_or (by rw [abs_lt]; omega) (by decide) ?_ (by simp); rintro ds ho -
  step as ⟨w, hw⟩
  step; step as ⟨w, hw⟩
  iterate 9 step
  step as ⟨o, ho⟩
  refine try_or (fun ⟨top, rest⟩ m => ?_) (by simp)
  have := abs_lt.1 (ho _ m)
  simp only [uncurry_apply_pair]
  refine digits_or (by rw [abs_lt]; omega) (by omega) ?_ (by simp); rintro ds ho -
  step as ⟨w, hw⟩
  step; step; step as ⟨w, hw⟩
  exact .ret hw

end Refine.Glaze.Safe
