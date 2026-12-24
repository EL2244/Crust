import Refine.MoulinUnaided.Proof.Ring.Ntt
import Refine.MoulinUnaided.Proof.Ring.Patch
import Refine.MoulinUnaided.Proof.CoreField
/-! # src/ring/evals.rs: the readings, the auxiliary primes and rows -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open ring.evals

/-- The auxiliary primes and their roots. -/
def aux : ℕ → ℕ | 0 => 2305843009211662337 | 1 => 2305843009211596801 | _ => 2305843009211400193
def auxRoot (c : ℕ) : ZMod (aux c) :=
  (match c with | 0 => 2046744674361858571 | 1 => 144043840689699904 | _ => 1099332825839878591 : ℕ)
/-- The count of auxiliary primes for a count of bits, and the largest size of an exact result on k primes. -/
def primesFor (bits : ℕ) : ℕ := (bits + 62) / 61
def cap (k : ℕ) : ℤ := 3 * (∏ c ∈ range k, aux c : ℕ) / 8
/-- Place n of the transform of elements of degree 2^e w, each read as w columns of degree 2^e. -/
def transform (c e w : ℕ) (x : ℕ → ℤ) (n : ℕ) : ZMod (aux c) :=
  at' (2 ^ e) (fun i => (x (2 ^ e * w * (n / (2 ^ e * w)) + w * i + n % w) : ZMod (aux c)))
    (pointOf (auxRoot c) e (n % (2 ^ e * w) / w))
/-- v holds n coefficients x as elements of degree 2^e w in w columns, on k primes, times 2^(64 s). -/
structure EvalsAre (v : Evals) (e w k s n : ℕ) (x : ℕ → ℤ) : Prop where
  (degree : v.degree.val = 2 ^ e * w) (len : v.len.val = n) (primes : v.primes.val = k)
  shape : (2 ≤ e ∧ e ≤ 14) ∧ 0 < w ∧ 2 ^ e * w ∣ n ∧ n < 2 ^ 26 ∧ k ≤ 3
  length : v.values.val.length = k * n
  holds : ∀ c < k, ∀ i < n, (v.values.val[n * c + i]!).val < aux c ∧
    ((v.values.val[n * c + i]!).val : ZMod (aux c)) = 2 ^ (64 * s) * transform c e w x i
/-- v holds n coefficients x as elements of degree 2^e, on k primes, over 2^64. -/
structure SumsAre (v : Sums) (e k n : ℕ) (x : ℕ → ℤ) : Prop where
  (degree : v.degree.val = 2 ^ e) (len : v.len.val = n) (primes : v.primes.val = k)
  shape : (2 ≤ e ∧ e ≤ 14) ∧ 2 ^ e ∣ n ∧ n < 2 ^ 26 ∧ k ≤ 3
  length : v.values.val.length = k * n
  holds : ∀ c < k, ∀ i < n, (v.values.val[n * c + i]!).val < aux c ∧
    ((v.values.val[n * c + i]!).val : ZMod (aux c)) * 2 ^ 64 = transform c e 1 x i
/-- Coefficient i of a matrix of elements of degree d, row by row with this many columns, times a vector. -/
def matVec (d cols : ℕ) (M v : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ range cols, nega d (fun t => M (d * (cols * (i / d) + j) + t)) (fun t => v (d * j + t)) (i % d)
/-- Coefficient i of the sums, one for each row, of the products of all parts in the base subring, for a vector of n
coefficients in elements of degree 128 w. -/
def innerParts (w n : ℕ) (M v : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ a ∈ range (n / (128 * w)), ∑ t ∈ range w,
    nega 128 (fun u => M (n * (i / 128) + 128 * w * a + w * u + t)) (fun u => v (128 * w * a + w * u + t)) (i % 128)

theorem aux_root0 : (2046744674361858571 : ZMod 2305843009211662337) ^ 16384 = -1 := by reduce_mod_char
theorem aux_root1 : (144043840689699904 : ZMod 2305843009211596801) ^ 16384 = -1 := by reduce_mod_char
theorem aux_root2 : (1099332825839878591 : ZMod 2305843009211400193) ^ 16384 = -1 := by reduce_mod_char
theorem aux_spec : AUX ⦃ a => ∀ c < 3, NttIs a.val[c]! (aux c) (auxRoot c) ⦄ := by
  unfold AUX
  refine spec_bind (ntt_new _ _ (by simp) (by simp) ?_) fun a ha => ?_
  · exact aux_root0
  refine spec_bind (ntt_new _ _ (by simp) (by simp) ?_) fun b hb => ?_
  · exact aux_root1
  refine spec_bind (ntt_new _ _ (by simp) (by simp) ?_) fun c hc => (spec_ok _).2 fun i hi => ?_
  · exact aux_root2
  interval_cases i
  exacts [ha, hb, hc]
/-- Reading the tables of prime c. -/
theorem aux_bind {β : Type} {c : Usize} (hc : c.val < 3) {f : ring.ntt.Ntt → Result β} {post : β → Prop}
    (k : ∀ t, NttIs t (aux c.val) (auxRoot c.val) → f t ⦃ post ⦄) :
    (do let a ← AUX; let t ← Array.index_usize a c; f t) ⦃ post ⦄ := by
  refine spec_bind aux_spec fun a ha => ?_
  step as ⟨t, ht⟩
  refine k t ?_
  have := ha c hc
  rwa [getElem!_pos _ _ (by simpa using hc), ← ht] at this
theorem aux_range (c : ℕ) : 2 ^ 60 < aux c ∧ aux c < 2 ^ 61 := by unfold aux; split <;> norm_num
instance (c : ℕ) : NeZero (aux c) := ⟨by have := (aux_range c).1; omega⟩
theorem wide_spec (a b : U64) : wide a b ⦃ r => r.val = a.val * b.val ⦄ := by
  unfold wide
  step*
  have : a.val * b.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' a.bv.isLt b.bv.isLt
  simp only [core.num.U128.wrapping_mul_val_eq, *, UScalar.cast_val_eq, UScalarTy.numBits, UScalar.size]
  rw [Nat.mod_eq_of_lt (a := a.val) (by scalar_tac), Nat.mod_eq_of_lt (a := b.val) (by scalar_tac), Nat.mod_eq_of_lt (by omega)]
theorem primes_for_spec (bits : U32) (hb : bits.val ≤ 181) : primes_for bits ⦃ r => r.val = primesFor bits.val ∧ r.val ≤ 3 ⦄ := by
  unfold primes_for primesFor
  step*
theorem aux_deref_mut_eq {T : Type} (i : moulin_core.secret.Wipe T) (v : T) :
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut i v = ok (v, fun t => t) := rfl
theorem wide_lt {a b p : ℕ} (ha : a < p) (hb : b < p) (hp : p < 2 ^ 61) : a * b < 2 ^ 61 * p :=
  Nat.mul_lt_mul'' (ha.trans hp) hb
variable [X : Ext]
theorem aux_row_spec (v : Evals) (c : Usize) {k : ℕ} (hl : v.values.val.length = k * v.len.val) (hc : c.val < k) (hk : k ≤ 3) :
    Evals.row v c ⦃ r => r.val.length = v.len.val ∧ ∀ i < v.len.val, r.val[i]! = v.values.val[v.len.val * c.val + i]! ⦄ := by
  have := row_le (n := v.len.val) hc
  have := v.values.property
  unfold Evals.row
  simp only [secret_deref, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have e : v.len.val * j.val = v.len.val * c.val + v.len.val := by rw [hj, Nat.mul_succ]
  step as ⟨z, hz⟩
  step as ⟨r, h1, h2⟩
  exact ⟨by scalar_tac, fun t ht => by rw [h1, sliced_at (by omega), hi]⟩
theorem evals_row {v e w k s n x} (h : EvalsAre v e w k s n x) (c : Usize) (hc : c.val < k) :
    Evals.row v c ⦃ r => Loose (aux c) (aux c) r.val n fun i => 2 ^ (64 * s) * transform c e w x i ⦄ := by
  refine spec_mono (aux_row_spec v c (h.len ▸ h.length) hc h.shape.2.2.2.2) fun r ⟨h1, h2⟩ => ⟨h1.trans h.len, fun i hi => ?_⟩
  rw [h2 i (h.len ▸ hi), h.len]; exact h.holds c hc i hi
end Refine.MoulinUnaided.Ring
