import Reveals
import Proof.Twin.DsaApi
/-! The statement on leakage against the contracts of note 000003 in their form on lists. -/
namespace Bridge.Twin
open MlDsa PQ.Spec Classical
open PQ.Dsa (FullC)

/-- For each attempt c~ and, if 272 bytes give the challenge, that index, and the reply σ in the last one. -/
noncomputable def entries (P : Dsa.Params) (σ : Bytes) : List (List Bytes) → List Bytes
  | [] => []
  | x :: v => if FullC P (x[0]!.map (.ofNat 8)) then (x[0]! ++ first x :: if v = [] then σ else []) :: entries P σ v else [x[0]!]
/-- ρ, the marks for entries of s₁ and s₂ in range, and 1,024 entries, from ρ and the events l as the adversary sees them. -/
noncomputable def signing (P : Dsa.Params) (ρ : Bytes) (l : List Ev) : List Bytes :=
  ρ :: .replicate (P.l + P.k) 1 :: (entries P (View.answer l) (View.parts (View.reveals l))).rightpad 1024 []
/-- Where 272 bytes give the challenge, so does the bounded stream of this note (256 bytes, 384 at ML-DSA-87). -/
def Complete (P : Dsa.Params) (l : List Ev) : Prop := ∀ x ∈ View.parts (View.reveals l),
  FullC P (x[0]!.map (.ofNat 8)) → ∃ c, Gives keccakOracle (Fips.sampleInBall x[0]!) c ∧ 256 ≤ c.2
/-- ρ, and one mark for each half-byte. -/
def generating (P : Dsa.Params) (l : List Ev) : List Bytes :=
  (View.reveals l)[1]! :: (((View.reveals l).drop 2).take (P.l + P.k)).map (·.flatMap fun b => [b % 2, b / 2])

structure Reveals (P : Dsa.Params) : Prop where
  /-- The marks for the first 512 of the 544 bytes of each stream. -/
  keyGen : ∀ ξ l, Gives keccakOracle (Signer.Leaky.exec .keygen [[], [], [], nat ξ]) l →
    ((PQ.Dsa.keygen P).seen [ξ]).map (nat <| ·.take 1024) = generating P (l.map outside)
  signMu : ∀ ξ pk sk μ rnd quick l, Gives keccakOracle (Fips.keyGen (nat ξ)) (some (pk, nat sk)) → μ.length = 64 →
    Gives keccakOracle (Signer.Leaky.exec (.sign quick true) [[], nat μ, nat sk, nat rnd]) l →
    (P = Dsa.mldsa87 ∨ Complete P (l.map outside)) →
    ((PQ.Dsa.signMuC P).seen [sk, μ, rnd]).map nat = signing P (pk.take 32) (l.map outside)
  /-- a and b are the lengths of the message and of the context. -/
  sign : ∀ ξ pk sk M a ctx b rnd quick l, Gives keccakOracle (Fips.keyGen (nat ξ)) (some (pk, nat sk)) → ctx.length < 256 →
    Gives keccakOracle (Signer.Leaky.exec (.sign quick false) [[], nat (Dsa.formatted ctx M), nat sk, nat rnd]) l →
    (P = Dsa.mldsa87 ∨ Complete P (l.map outside)) →
    ((PQ.Dsa.signC P).seen [sk, M, a, ctx, b, rnd]).map nat = nat a :: nat b :: nat a :: nat b :: signing P (pk.take 32) (l.map outside)

end Bridge.Twin
