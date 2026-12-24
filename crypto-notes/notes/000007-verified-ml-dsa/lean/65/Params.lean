/-! The numbers of ML-DSA-65 that the claims name. -/
namespace MlDsa.Params
/-- FIPS 204, Table 1. -/
abbrev q : Nat := 8380417
abbrev k : Nat := 6
abbrev l : Nat := 5
abbrev η : Nat := 4
abbrev τ : Nat := 49
abbrev γ₁ : Nat := 2 ^ 19
abbrev γ₂ : Nat := (q - 1) / 32
abbrev β : Nat := 196
/-- Bytes of c~, bytes of its stream that SampleInBall reads, and queries counted for one call. -/
def hashBytes : Nat := 48
def ballBytes : Nat := 256
def perCall : Nat := 2 ^ 18
/-- The coefficients of z: 256ℓ. -/
def cols : Nat := 1280
/-- The factor of the step to SelfTargetMSIS with one oracle. -/
def factor : Rat := 51 / 40
/-- Calls of Keccak-f for one call of an entry, beside one for each 136 bytes of the message. -/
def permCalls : Nat := 36000
/-- The exponents in the bounds on the mean of Δ and on w1. -/
abbrev mean : Nat := 551
abbrev entropy : Nat := 6143
/-- The length of a private key. -/
def skBytes : Nat := 4032
/-- The inputs that the verifier reads on. -/
abbrev readable (pk M σ : List Nat) : Prop := pk.length = 1952 ∧ σ.length = 3309
/-- The bounds of completeness: at most 2^-keyBits for a key and 2^-callBits for each query to the oracles. -/
def keyBits : Nat := 105
def callBits : Nat := 125
/-- Their values: at most 2^-trialBits for one key and one signature, 2^-firstBits for one key and one call of a binary, and 2^-manyBits
for 2^10 keys with 2^many calls and queries. -/
def trialBits : Nat := 104
def firstBits : Nat := 104
def many : Nat := 64
def manyBits : Nat := 32
/-- Every M' is signed. -/
def signs (_ : List Nat) : Bool := true
/-- The terms beside the advantages are at most 2^-level for 2^10 keys, 2^64 calls and 2^64 queries. -/
def level : Nat := 172
end MlDsa.Params
