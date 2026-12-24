import Fips204.Statement.Algorithms
/-!
# The algorithms of this folder are those of note 000014, over all hashes

Note 000014 takes the functions of FIPS 202 as a parameter F. Its loops have no bound, and its none means that a loop never ends.
-/
namespace Fips204
open Adapt
open Standards (IfEnds bitsOfBytesLsb)
open Standards.Fips202 (Functions)
open Standards.Fips204 hiding q d bitlen R Rq

/-- f takes the bounds, and c writes a value of note 000014 in the types of this note. A value that f gives under some bound
is the value of g, and all large bounds give the value of g. -/
structure Gives {α β : Type} (f : Bound → Option α) (g : IfEnds β) (c : β → α) : Prop where
  sound : ∀ b x, f b = some x → g.map c = some x
  complete : ∀ y, g = some y → ∃ n, ∀ b : Bound, n ≤ b.ball → n ≤ b.bounded → n ≤ b.ntt → n ≤ b.tries → f b = some (c y)

/-- A string of fixed length of note 000014 as a string of this note. -/
abbrev Adapt.str {n : ℕ} (v : 𝔹 n) : Bytes := bytesIn v.toList

/-- The streams H and G of X give the bytes of the functions that F puts for SHAKE256 and SHAKE128. -/
def Serves (F : Functions) (X : Xof) : Prop :=
  ∀ M i, X.H M i = last i (F.SHAKE256 (bits M) _) ∧ X.G M i = last i (F.SHAKE128 (bits M) _)

section
variable (p : Params) (X : Xof) [Functions]

/-- Algorithms 29 to 34. -/
def SamplersAgree : Prop := letI := p.set
  (∀ ρ, Gives (sampleInBall p X · (str ρ)) (SampleInBall ρ) id) ∧
  (∀ ρ, Gives (rejNTTPoly X · (str ρ)) (RejNTTPoly ρ) id) ∧
  (∀ ρ, Gives (rejBoundedPoly p X · (str ρ)) (RejBoundedPoly ρ) (·.map (·.val))) ∧
  (∀ ρ, Gives (expandA p X · (str ρ)) (ExpandA ρ) id) ∧
  (∀ ρ, Gives (expandS p X · (str ρ)) (ExpandS ρ) fun s => (Bounded.val s.1, Bounded.val s.2)) ∧
  ∀ ρ μ, expandMask p X (str ρ) μ = ExpandMask ρ μ
/-- Algorithms 6 to 8, the last two also from μ, on messages of whole bytes. Verify takes keys and signatures of any length. -/
def InternalAgree : Prop := letI := p.set
  (∀ ξ, Gives (keyGenInternal p X · (str ξ)) (ML_DSA.KeyGen_internal ξ) fun x => (str x.1, str x.2)) ∧
  (∀ sk μ rnd, Gives (signMu p X · (str sk) (str μ) (str rnd)) (ML_DSA.Sign_μ sk μ rnd) str) ∧
  (∀ sk M rnd, Gives (signInternal p X · (str sk) (bytesIn M) (str rnd))
    (ML_DSA.Sign_internal sk (bitsOfBytesLsb M) rnd) str) ∧
  (∀ pk μ σ, Gives (verifyMu p X · (bytesIn pk) (str μ) (bytesIn σ)) (LengthChecked (ML_DSA.Verify_μ · μ) pk σ) id) ∧
  ∀ pk M σ, Gives (verifyInternal p X · (bytesIn pk) (bytesIn M) (bytesIn σ))
    (LengthChecked (ML_DSA.Verify_internal · (bitsOfBytesLsb M)) pk σ) id
/-- Algorithms 1 to 5. For a context of more than 255 bytes, verify gives ⊥ and note 000014 gives false. Algorithms 4 and 5
start here from the identifier and the digest of the pre-hash function. -/
def ExternalAgree : Prop := letI := p.set
  (∀ ξ, Gives (some <$> keyGen p X · (str ξ)) (ML_DSA.KeyGen (some ξ)) (·.map fun x => (str x.1, str x.2))) ∧
  (∀ sk M ctx rnd, Gives (sign p X · (str sk) (bytesIn M) (bytesIn ctx) (str rnd))
    (ML_DSA.Sign sk (bitsOfBytesLsb M) ctx (some rnd)) (·.map str)) ∧
  (∀ pk M σ ctx, Gives (verify p X · (bytesIn pk) (bytesIn M) (bytesIn σ) (bytesIn ctx))
    (LengthChecked (ML_DSA.Verify · (bitsOfBytesLsb M) · ctx) pk σ) fun v => if ctx.length > 255 then none else some v) ∧
  (∀ sk M ctx (PH : PreHash) rnd h, Gives (hashSign p X · (str sk) (bytesIn ctx) (bytesIn (PH.switch M h).1)
    (bytesIn (PH.switch M h).2) (str rnd)) (HashML_DSA.Sign sk M ctx PH (some rnd) h) (·.map str)) ∧
  ∀ pk σ M ctx (PH : PreHash) h, Gives (hashVerify p X · (bytesIn pk) (bytesIn σ) (bytesIn ctx) (bytesIn (PH.switch M h).1)
    (bytesIn (PH.switch M h).2)) (LengthChecked (HashML_DSA.Verify · M · ctx PH h) pk σ) some
end

/-- The three parameter sets, the identifiers of three pre-hash functions and Algorithm 11 are those of note 000014, and the
algorithms agree at each parameter set and pair of hashes. The hashes real are those of FIPS 202, and each X has an F. -/
def AsStandard : Prop := (ml44.set = ML_DSA_44 ∧ ml65.set = ML_DSA_65 ∧ ml87.set = ML_DSA_87) ∧
  (∀ M h h' h'', hashOid 1 = bytesIn (PreHash.switch .SHA_256 M h).1 ∧ hashOid 3 = bytesIn (PreHash.switch .SHA_512 M h').1 ∧
    hashOid 11 = bytesIn (PreHash.switch .SHAKE128 M h'').1) ∧
  (∀ x α, integerToBytes x α = str (IntegerToBytes x α)) ∧ Serves .text real ∧ (∀ X, ∃ F, Serves F X) ∧
  ∀ p X [F : Functions], Serves F X → SamplersAgree p X ∧ InternalAgree p X ∧ ExternalAgree p X

end Fips204
