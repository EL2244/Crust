import Aggregate.Circuit.Proof.Fidelity.BoolFits
import Aggregate.Circuit.Proof.Fidelity.BoolMap
import Aggregate.Circuit.Statement.Fidelity.Run
import Aggregate.Inner.Statement.VerifierBase

open Finset

namespace Aggregate.Iop.Fidelity.BoolHalf

open Aggregate.Iop.Fields Aggregate.Iop.Inner

theorem ck_word (n : ℕ) : ops.ck n = algebraMap K Q (word n) := limbs.ck n

theorem cb_32 : cb 32 = word 17102365122859196996 := by
  rw [cb_eq]; exact congrArg word (by decide +kernel)

theorem wd_iter (n : ℕ) (x : UInt64) :
    (fun z : K => z ^ 2 + z)^[n] (wd x) = wd ((fun u => kmul u u ^^^ u)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih, wd_xor, wd_kmul, pow_two]

theorem cb_16 : cb 16 = word 16820830284098177968 := by
  have h : cb 16 = (fun z : K => z ^ 2 + z)^[16] (cb 32) := Function.iterate_add_apply _ 16 31 _
  rw [h, cb_32, ← wd_toUInt64, wd_iter, ← wd_toUInt64]
  exact congrArg wd (by decide +kernel)

theorem word_two_pow {z : ℕ} (h : z < 64) : word (2 ^ z) = Circuit.xK ^ z := by
  rw [word, sum_eq_single z (fun k _ hk => by simp [hk.symm])
    (fun c => absurd (mem_range.2 h) c)]
  simp

theorem r0_row : (words ops).r0 * (ops.ck 1 + ops.ck 17102365122859196996) =
    ops.ck 17102365122859196996 ∧ ops.ck 1 + ops.ck 17102365122859196996 ≠ 0 := by decide +kernel

theorem limbs_iff {p q : Q} : p = q ↔ p.a = q.a ∧ p.b = q.b ∧ p.c = q.c ∧ p.d = q.d := by
  cases p; cases q; exact Q.mk.injEq .. ▸ Iff.rfl

theorem d_rows : (words ops).A ≠ 0 ∧ ∀ k < 5, (words ops).d k *
    (g ops (words ops) k * g ops (words ops) ((k + 2) % 5)) = g ops (words ops) 5 := by
  simp only [limbs_iff]
  decide +kernel

theorem step_rows : ∀ k < 6, whatC ops (words ops) (k + 1) (2 ^ (k + 1)) = 1 := by decide +kernel

def stepW (k : ℕ) : ℕ := [5313623929546259084, 17410004451884903872, 6840247247740520325,
  18174738647891815068, 6695336625821358735, 909273441170553856].getD k 0
def dW (k : ℕ) : ℕ := [909273441170553857, 233317187178767958, 1846737356058583256,
  5847396588373319944, 1].getD k 0

noncomputable def whatK : ℕ → ℕ → K
  | 0, z => ∑ i ∈ range 8, if z.testBit i then word 0x033ce8beddc8a656 ^ i else 0
  | k + 1, z => (whatK k z * whatK k z + whatK k z) * word (stepW k)

section Any
variable {R : Type} [Field R] [Algebra K R] {X : Model K R} (hw : ∀ n < 2 ^ 64, X.wd n = word n)
include hw

theorem ck_any {n : ℕ} (h : n < 2 ^ 64) : X.O.ck n = algebraMap K R (word n) := by rw [X.ck, hw n h]

theorem whatC_any (z : ℕ) : ∀ k ≤ 6, whatC X.O (words X.O) k z = algebraMap K R (whatK k z)
  | 0, _ => by
    have h0 : X.O.ck 0 = 0 := by rw [ck_any hw (by norm_num)]; simp [word]
    have hA : (words X.O).A = algebraMap K R (word 0x033ce8beddc8a656) := ck_any hw (by norm_num)
    have e : ∀ (b : Bool) (s t : R), (if b = true then s + t else s) = s + if b = true then t else 0 := by
      intro b s t; cases b <;> simp
    simp only [whatC, whatK, f8, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.foldl_cons, List.foldl_nil, sum_range_succ, sum_range_zero, pw_eq, h0, hA, e, map_add,
      apply_ite (algebraMap K R), map_pow, map_zero]
  | k + 1, h => by
    have hs : (words X.O).step k = algebraMap K R (word (stepW k)) :=
      ck_any hw ((by decide : ∀ k < 6, stepW k < 2 ^ 64) k h)
    simp only [whatC, whatK, whatC_any z k (by omega), hs, map_mul, map_add]

theorem g_any (k : ℕ) : g X.O (words X.O) k = algebraMap K R (word 0x033ce8beddc8a656 ^ k) := by
  rw [g, pw_eq, map_pow]; exact congrArg (· ^ k) (ck_any hw (by norm_num))

end Any

theorem step_K (k : ℕ) (h : k < 6) : whatK (k + 1) (2 ^ (k + 1)) = 1 :=
  (algebraMap K Q).injective (by
    rw [← whatC_any (X := limbs) (fun _ _ => rfl) _ _ h, map_one]; exact step_rows k h)

theorem r0_K : word 11390254567257268196 = cb 32 / (1 + cb 32) := by
  have h1 : ops.ck 1 = 1 := ck_one (X := limbs)
  have h := r0_row
  rw [h1] at h
  refine (algebraMap K Q).injective ?_
  rw [cb_32, map_div₀, map_add, map_one, ← ck_word, ← ck_word]
  exact eq_div_of_mul_eq h.2 h.1

theorem d_K (k : ℕ) (hk : k < 5) : let A := word 0x033ce8beddc8a656
    word (dW k) = A ^ 5 / (A ^ k * A ^ ((k + 2) % 5)) := by
  intro A
  have hA : A ≠ 0 := fun e => d_rows.1 ((ck_word _).trans (by rw [show word _ = A from rfl, e, map_zero]))
  refine eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hA))
    ((algebraMap K Q).injective ?_)
  have hg := g_any (X := limbs) fun _ _ => rfl
  rw [map_mul, map_mul, ← hg, ← hg, ← hg, ← ck_word]
  exact d_rows.2 k hk

theorem fits_words {R : Type} [Field R] [Algebra K R] (X : Model K R)
    (hw : ∀ n < 2 ^ 64, X.wd n = word n) (S : Statement) :
    FitsR X (words X.O) (S.bool8.pull (X.O.y 1)) := by
  refine ⟨ck_any hw (by norm_num), ?_, ?_, ?_, fun k hk => ?_, rfl, fun k hk => ?_, fun z hz => ?_⟩
  · show _ = algebraMap K R (cb 8)
    rw [points.2.2.1]; exact ck_any hw (by norm_num)
  · show _ = algebraMap K R (cb 16)
    rw [cb_16]; exact ck_any hw (by norm_num)
  · show _ = algebraMap K R (cb 32 / (1 + cb 32))
    rw [← r0_K]; exact ck_any hw (by norm_num)
  · refine (ck_any hw ((by decide : ∀ k < 5, dW k < 2 ^ 64) k hk)).trans ?_
    rw [d_K k hk, map_div₀, map_mul, map_pow, map_pow, map_pow]; rfl
  · rw [whatC_any hw _ _ hk, step_K k hk, map_one]
  · rw [hw _ (Nat.pow_lt_pow_right (by norm_num) hz)]; exact word_two_pow hz

end Aggregate.Iop.Fidelity.BoolHalf
