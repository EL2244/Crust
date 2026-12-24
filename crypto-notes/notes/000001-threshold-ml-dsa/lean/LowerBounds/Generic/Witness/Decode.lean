import LowerBounds.Generic.Statement
import Fips204.Main
import Fips204.Proof.RoundTrips
import Fips204.Proof.Sample
/-! # Witness: an encoding that can be undone

A signature of ML-DSA-65 has 3,309 bytes, so 26,473 bits hold a signature or a refusal. This meets the premise on `decode` of
`SignsValid`, for all hash functions and loop bounds. -/
namespace LowerBounds.Generic
open Fips204 Common

theorem attempt_length {X : Xof} {b : Bound} {A s1 s2 t0 mu r k a}
    (h : Fips204.attempt ml65 X b A s1 s2 t0 mu r k = some (some a)) : a.1.length = 48 := by
  unfold Fips204.attempt at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, -, h⟩ := h
  split_ifs at h <;> simp only [pure, Option.some.injEq, reduceCtorEq] at h
  subst h
  simp only [Xof.h, List.length_ofFn]

theorem signMu_length {X : Xof} {b : Bound} {sk mu rnd s} (h : signMu ml65 X b sk mu rnd = some s) : s.length = 3309 := by
  unfold signMu at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨A, -, ⟨ct, z, hh⟩, h1, h2⟩ := h
  obtain ⟨t, -, h3, -⟩ := (attempts_eq_some _ _ _ _).1 h1
  have hc : ct.length = 48 := attempt_length h3
  simp only [pure, Option.some.injEq] at h2
  subst h2
  have len (w : R) : (Fips204.bitPack w (ml65.gamma1 - 1) ml65.gamma1).length = 640 := by
    rw [Fips204.bitPack_length]; decide +kernel
  have m := length_flatMap_const (centre z).toList (Fips204.bitPack · (ml65.gamma1 - 1) ml65.gamma1) _ len
  rw [sigEncode, List.length_append, List.length_append, m, hc, hintBitPack_length, Vector.length_toList]
  rfl

set_option exponentiation.threshold 30000 in
/-- At 26,473 bits some encoding of what the signer outputs can be undone. -/
theorem decode_witness (X : Xof) (b : Bound) :
    ∃ (encode : Option Bytes → Fin 26473 → Bool) (decode : (Fin 26473 → Bool) → Option Bytes),
      ∀ sk c mu, decode (encode ((standard X b).signMu sk c mu)) = (standard X b).signMu sk c mu := by
  classical
  obtain ⟨e⟩ : Nonempty (Option (List.Vector (Fin 256) 3309) ↪ (Fin 26473 → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_option, card_vector, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, show 26473 = 8 * 3309 + 1 from rfl, pow_succ]
    have : 0 < 2 ^ (8 * 3309) := Nat.two_pow_pos _
    omega
  refine ⟨fun o => e (o.bind fun s => if h : s.length = 3309 then some ⟨s, h⟩ else none),
    fun v => (Function.invFun e v).map (·.1), fun sk c mu => ?_⟩
  simp only [Function.leftInverse_invFun e.injective _]
  cases h : (standard X b).signMu sk c mu with
  | none => rfl
  | some s =>
    have := signMu_length (X := X) (b := b) h
    show Option.map _ (if h : s.length = 3309 then some _ else none) = some s
    rw [dif_pos this]; rfl

end LowerBounds.Generic
