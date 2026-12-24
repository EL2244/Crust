import LowerBounds.Rounds.Statement.Verifier
/-! # From a message to a uniform digest

A signer of FIPS 204 reads the message through its representative $\mu = H(H(\mathsf{pk}) \Vert 0 \Vert \lvert ctx
\rvert \Vert ctx \Vert M)$. The bounds of `Statement/Fresh` draw digests uniformly. Here a forger draws messages of 64
uniform bytes instead, and SHAKE256 answers the inputs of their digests from a uniform table. Distinct messages give
distinct inputs, so their digests are independent and uniform, and the digests of `n` messages differ from `n` uniform
values only when two messages are equal. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

/-- **Fresh digests.** Let `x` be injective, as the map from a message to the input of its digest, and let the digest hash
`D` be a uniform table. For any event on `n` digests, hashing `n` uniform messages in place of drawing `n` uniform digests
changes its chance by at most `n^2 / |A|`, which bounds the chance that two messages are equal. -/
def FreshDigests : Prop :=
  ∀ (A B Y : Type) [Fintype A] [Nonempty A] [Fintype B] [Fintype Y] [Nonempty Y] (x : A → B) (n : ℕ)
    (E : (Fin n → Y) → Prop), Injective x →
    |pr (fun z : (B → Y) × (Fin n → A) => E (z.1 ∘ x ∘ z.2)) - pr E| ≤ n ^ 2 / Fintype.card A

/-- The hash functions `X` with the table `D` in place of SHAKE256 on inputs of 130 bytes, which are the inputs of the
digests of 64-byte messages with no context. -/
def withDigest (X : Xof) (D : Str 130 → Str 64) : Xof where
  H x i := if h : x.length = 130 then (D ⟨x, h⟩).1.getD i 0 else X.H x i
  G := X.G

/-- The input of the digest of the message `M` under the key `pk`, with no context: $H(\mathsf{pk}) \Vert 0 \Vert 0 \Vert M$. -/
def digestInput (X : Xof) (pk : Bytes) (M : Str 64) : Str 130 :=
  ⟨X.h pk 64 ++ [0, 0] ++ M.1, by simp [Xof.h, M.2]⟩

/-- **The digest is the table's value.** With no context, the representative of a 64-byte message is the value of `D` at
its input, for a key whose length is not 130 bytes (ML-DSA's keys have 1,312, 1,952 or 2,592). Distinct messages have
distinct inputs. -/
def DigestOf : Prop :=
  ∀ (X : Xof) (D : Str 130 → Str 64) (pk : Bytes), pk.length ≠ 130 →
    (∀ M : Str 64, digestOf (withDigest X D) pk M.1 [] = (D (digestInput X pk M)).1) ∧ Injective (digestInput X pk)

end LowerBounds.Rounds
