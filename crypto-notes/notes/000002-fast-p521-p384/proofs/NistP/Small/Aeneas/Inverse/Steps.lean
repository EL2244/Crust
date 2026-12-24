import NistP.Small.Aeneas.Numbers
import NistP.Inversion.InverseWord
/-! # divsteps -/
namespace NistP.Small.Aeneas.Inverse
open _root_.Aeneas _root_.Aeneas.Std WP fastp NistP.Inversion

@[step] theorem next_I32 (r : core.ops.range.Range I32) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 r ⦃ (o : Option I32) (r' : core.ops.range.Range I32) =>
      (if r.start.val < r.end.val then o = some r.start ∧ r'.start.val = r.start.val + 1 else o = none) ∧ r'.end = r.end ⦄ := by
  have : r.start.val < r.end.val → r.start.val < I32.max := by scalar_tac
  by_cases h : r.start.val < r.end.val <;>
    simp [core.iter.range.IteratorRange.next, core.iter.range.IScalarStep, core.iter.range.IScalarStep.forward_checked, core.cmp.impls.PartialOrdI32.lt, *]

/-- A loop over 0..n that applies f. -/
theorem times_spec {σ τ : Type} (body : core.ops.range.Range I32 × σ → Result (ControlFlow (core.ops.range.Range I32 × σ) σ)) (see : σ → τ) (f : τ → τ)
    (h : ∀ r s, body (r, s) ⦃ y => if r.start.val < r.end.val then ∃ r' s', y = .cont (r', s') ∧ r'.start.val = r.start.val + 1 ∧ r'.end = r.end ∧ see s' = f (see s) else y = .done s ⦄)
    (n : ℕ) (r : core.ops.range.Range I32) (s : σ) (h0 : r.start.val = 0) (hn : r.end.val = n) : loop body (r, s) ⦃ y => see y = Nat.repeat f n (see s) ⦄ := by
  refine loop.spec_decr_nat (fun x => ((n : ℤ) - x.1.start.val).toNat) (fun x => x.1.end.val = (n : ℤ) ∧ ∃ i : ℕ, i ≤ n ∧ x.1.start.val = (i : ℤ) ∧ see x.2 = Nat.repeat f i (see s)) _ _ _ ?_ ⟨hn, 0, by omega, h0, rfl⟩
  rintro ⟨r, t⟩ ⟨e, i, hi, a, b⟩
  refine spec_mono (h r t) fun y hy => ?_
  split at hy
  · obtain ⟨r', t', rfl, c, d, g⟩ := hy
    exact ⟨⟨d ▸ e, i + 1, by simp only at *; omega, by simp only at *; omega, by rw [g, b]; rfl⟩, by simp only at *; omega⟩
  · obtain rfl : i = n := by simp only at *; omega
    subst hy; exact b

@[step] theorem dot_spec (a x b y : U64) : modulus.dot a x b y ⦃ r => r.bv = a.bv * x.bv + b.bv * y.bv ⦄ := by
  simp [modulus.dot, lift]
@[step] theorem sar_spec (x : U64) (k : U32) (h : k.val < 64) : modulus.sar x k ⦃ r => r.bv = sar x.bv k.val ⦄ := by
  unfold modulus.sar; step*; simp [*, sar]

theorem add_bv {x y z : U64} (h : z.val = x.val + y.val) : z.bv = x.bv + y.bv :=
  BitVec.eq_of_toNat_eq (by have := z.hBounds; simp [BitVec.toNat_add, ← h])
theorem mul_bv {x y z : U64} (h : z.val = x.val * y.val) : z.bv = x.bv * y.bv :=
  BitVec.eq_of_toNat_eq (by have := z.hBounds; simp [BitVec.toNat_mul, ← h])

def newton (f i : Word) : Word := i * (2 - f * i)

@[step] theorem divsteps_loop0_spec (f i : U64) : modulus.divsteps_loop0 ⟨0#i32, 3#i32⟩ f i ⦃ r => r.bv = Nat.repeat (newton f.bv) 3 i.bv ⦄ := by
  refine times_spec _ (fun s : U64 => s.bv) _ (fun r s => ?_) 3 _ i rfl rfl
  unfold modulus.divsteps_loop0.body
  step*
  all_goals simp_all [newton]

@[step] theorem divsteps_loop1_spec (t x y : U64) : modulus.divsteps_loop1 ⟨0#i32, 30#i32⟩ t x y ⦃ r =>
    (⟨r.2.1.bv, r.2.2.bv, r.1.bv⟩ : Regs Word) = Nat.repeat halvedStep 30 ⟨x.bv, y.bv, t.bv⟩ ⦄ := by
  refine times_spec _ (fun (s : U64 × U64 × U64) => (⟨s.2.1.bv, s.2.2.bv, s.1.bv⟩ : Regs Word)) _ (fun r (t, x, y) => ?_) 30 _ (t, x, y) rfl rfl
  unfold modulus.divsteps_loop1.body
  step*
  all_goals simp_all [halvedStep]

@[step] theorem solve_spec (g i z v : U64) : modulus.divsteps.closure.Insts.CoreOpsFunctionFnPairU64U64U64.call (g, i) (z, v) ⦃ r => r.bv = sx32 ((z.bv <<< 30 - v.bv * g.bv) * i.bv) ⦄ := by
  unfold modulus.divsteps.closure.Insts.CoreOpsFunctionFnPairU64U64U64.call
  step*
  simp_all [sx32]

theorem solve_eq (z v g i : Word) : sx32 ((z <<< 30 - v * g) * i) = sx32 ((z - v <<< 31) * (i <<< 30) - v * (g * i)) := by
  have s (w : Word) (n : ℕ) : w <<< n = w * word (2 ^ n) := by rw [← word_of_toNat w, word_shl, word_mul]
  rw [← word_of_toNat z, ← word_of_toNat v, ← word_of_toNat g, ← word_of_toNat i]
  simp only [sx32, word_shl, word_mul, word_sub]
  congr 1
  exact word_congr_dvd ⟨v.toNat * i.toNat * 2 ^ 29, by ring⟩

theorem divsteps_spec (f g t : U64) : modulus.divsteps f g t ⦃ r =>
    let A := halvedGroup 30 (f.bv &&& word (2 ^ 30 - 1)) (g.bv &&& word (2 ^ 30 - 1)) t.bv 0 0
    wl r.1.val = [A.2.u, A.2.v, A.2.q, A.2.r] ∧ r.2.bv = A.1 ⦄ := by
  unfold modulus.divsteps
  have low (a b : U64) : (a &&& b).val ≤ b.val := by simp [Nat.and_le_right]
  step*
  have m {j : U64} (h : j.val = i.val - 1) : j.bv = word (2 ^ 30 - 1) := BitVec.eq_of_toNat_eq (by simp [h, i_post, U64.size, U64.numBits]; rfl)
  have e3 := mul_bv (x := 3#u64) i3_post; have ey := add_bv y_post; have e9 := add_bv (y := 1#u64) i9_post
  have w : Nat.repeat halvedStep 30 (halvedInit 30 f1.bv g1.bv t.bv) = ⟨x1.bv, y1.bv, t1.bv⟩ := by
    rw [t1_post]; congr 1; simp [halvedInit, x_post1, ey, i4_post1]; rfl
  have k : inv40 f1.bv = inv1.bv := by simp only [U64.bv] at *; rw [inv1_post, inv_post1, e3]; rfl
  have ev : sar (x1.bv + word (2 ^ (30 - 1))) 30 = v.bv := by simp [v_post, i6_post, i5_post1]; rfl
  have er : sar (y1.bv + word (2 ^ 30)) (30 + 1) = r.bv := by simp [r_post, i7_post, i_post1]; rfl
  have e2 : x1.bv <<< 1 = 2 * x1.bv := by rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]; rfl
  erw [← m i1_post, ← f1_post1, (m i1_post).trans (m i2_post).symm, ← g1_post1]
  simp only [halvedGroup, halvedFinish, w, k, ev, er, Nat.reduceAdd, ← solve_eq, and_true]
  simp [wl, i10_post, i11_post, e9, i8_post1, e2]

end NistP.Small.Aeneas.Inverse
