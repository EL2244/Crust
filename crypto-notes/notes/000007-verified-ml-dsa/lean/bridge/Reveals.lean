import Statement
import Spec.Real
import Leaky.Spec
import Leaky.View
import Spec.DsaApi
/-! The leakage that the contracts of note 000003 list for key generation and for signing with an encoded key (seen), at the round function of
FIPS 202, is computed from the events of the signer under the claim leaky. The sponge states of the public hashes (view) are not covered. -/
namespace Bridge
open MlDsa Standards Standards.Fips204 Classical
open PQ.MlDsa (FullC)

/-- The index of the first polynomial of z, then of r₀, with a failing place. -/
def first (x : List (List Nat)) : Nat := (x[2]! ++ x[3]!).idxOf 1 / 256
/-- For each attempt c~ and, if 272 bytes give the challenge, that index, and the reply σ in the last one. -/
noncomputable def entries (P : ParameterSet) (σ : List Nat) : List (List (List Nat)) → List (List Nat)
  | [] => []
  | x :: v => if FullC P (x[0]!.map (.ofNat 8)) then (x[0]! ++ first x :: if v = [] then σ else []) :: entries P σ v else [x[0]!]
/-- ρ, the marks for entries of s₁ and s₂ in range, and 1,024 entries, from ρ and the events l as the adversary sees them. -/
noncomputable def signing (P : ParameterSet) (ρ : List Nat) (l : List Ev) : List (List Nat) :=
  ρ :: .replicate (P.ℓ + P.k) 1 :: (entries P (View.answer l) (View.parts (View.reveals l))).rightpad 1024 []
/-- Where 272 bytes give the challenge, so does the bounded stream of this note (256 bytes, 384 at ML-DSA-87). -/
def Complete (P : ParameterSet) (l : List Ev) : Prop := ∀ x ∈ View.parts (View.reveals l),
  FullC P (x[0]!.map (.ofNat 8)) → ∃ c, Gives keccakOracle (Fips.sampleInBall x[0]!) c ∧ 256 ≤ c.2
/-- ρ, and one mark for each half-byte. -/
def generating (P : ParameterSet) (l : List Ev) : List (List Nat) :=
  (View.reveals l)[1]! :: (((View.reveals l).drop 2).take (P.ℓ + P.k)).map (·.flatMap fun b => [b % 2, b / 2])

structure Reveals (P : ParameterSet) : Prop where
  /-- The marks for the first 512 of the 544 bytes of each stream. -/
  keyGen : ∀ ξ l, Gives keccakOracle (Signer.Leaky.exec .keygen [[], [], [], nat ξ]) l →
    ((PQ.MlDsa.keygen P).seen [ξ]).map (nat <| ·.take 1024) = generating P (l.map outside)
  signMu : ∀ ξ pk sk μ rnd quick l, Gives keccakOracle (Fips.keyGen (nat ξ)) (some (pk, nat sk)) → μ.length = 64 → rnd.length = 32 →
    Gives keccakOracle (Signer.Leaky.exec (.sign quick true) [[], nat μ, nat sk, nat rnd]) l →
    (P.lam = 256 ∨ Complete P (l.map outside)) →
    ((PQ.MlDsa.signMuC P).seen [sk, μ, rnd]).map nat = signing P (pk.take 32) (l.map outside)
  /-- a and b are the lengths of the message and of the context. -/
  sign : ∀ ξ pk sk M a ctx b rnd quick l, Gives keccakOracle (Fips.keyGen (nat ξ)) (some (pk, nat sk)) → ctx.length < 256 → rnd.length = 32 →
    Gives keccakOracle (Signer.Leaky.exec (.sign quick false) [[], nat (IntegerToBytes 0 1 ++ IntegerToBytes ctx.length 1 ++ ctx ++ M), nat sk, nat rnd]) l →
    (P.lam = 256 ∨ Complete P (l.map outside)) →
    ((PQ.MlDsa.signC P).seen [sk, M, a, ctx, b, rnd]).map nat = nat a :: nat b :: nat a :: nat b :: signing P (pk.take 32) (l.map outside)

end Bridge
