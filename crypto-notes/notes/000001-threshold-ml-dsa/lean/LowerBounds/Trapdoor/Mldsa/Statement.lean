import LowerBounds.Trapdoor.Wrap.Statement
import Fips204.Statement.Derived
/-! # The bounds on middle layers and wraps at ML-DSA-65

`LowerBounds.Trapdoor.Middle` and `LowerBounds.Trapdoor.Wrap` hold for any signature scheme that meets `Signs`, and for any layout
`Room` of a salt and a signature in a proof string. This file supplies both at ML-DSA-65, for every function in place of
SHAKE256 and ExpandA.

* `SignsClaim`. The signer's outputs always verify, so `Signs` asks only that a call seldom gives up (`GivesUp`). For the
  real SHAKE that is a heuristic, since it binds every key and message.
* `RoomClaim`. A string of `3309 + m` bytes holds a signature in the standard's encoding and a salt of `m` bytes.
* `MiddleClaim` and `WrapClaim`. Over inner proofs of `3309 + m` bytes, a middle statement keeps `8 m - log₂ J - 2` bits,
  and so does an outer proof, less the bits of the register.

The signer draws a uniform nonce in each of at most `L` attempts. What the two general files leave out is left out here
too. -/
noncomputable section
namespace LowerBounds.Trapdoor.Mldsa
open Classical Function Common Middle

/-- Strings of `n` bytes. -/
abbrev Str (n : ℕ) := Fin n → Fin 256
/-- A signature in the standard's encoding, and the signature that 3,309 bytes spell. -/
def bytes (s : Sig) : Str 3309 := fun i => (Fips204.encodeSig s).getD i 0
def spelled (b : Str 3309) : Sig := Fips204.decodeSig (List.ofFn b)

/-- Under every honest key and on every message, a call of the signer gives up with chance at most `η`. The flag `full` only
says whether the public key shows `t₀`, and `SignsClaim` holds for both values. -/
def GivesUp (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (η : ℝ) : Prop :=
  ∀ rho, ∀ s ∈ Stock.key.support, ∀ m, (distr ((mldsa H expandA true L).sign ((rho, expandA rho), s) m) none).toReal ≤ η

/-- **The signer's outputs verify.** -/
def SignsClaim : Prop := ∀ H expandA full L η, GivesUp H expandA L η → Signs (mldsa H expandA full L) η

/-- **There is room.** Let proofs be strings of `3309 + m` bytes, and let statements have an encoding as bytes. Then the
first 3,309 bytes hold a signature and the others a salt, and the message is the salt followed by the statement. The same
strings also hold a signature with no salt. -/
def RoomClaim : Prop :=
  ∀ H expandA full L (X Pf : Type) (m : ℕ) (e : Pf ≃ Str (3309 + m)) (code : X → Bytes), Injective code →
    (∃ ρ : Room (mldsa H expandA full L) X Pf (Str m),
      (∀ π, ρ.split π = (fun i => e π (Fin.natAdd 3309 i), spelled fun i => e π (Fin.castAdd m i))) ∧
      (∀ r s, ρ.join r s = e.symm (Fin.append (bytes s) r)) ∧ ∀ x r, ρ.enc (x, r) = List.ofFn r ++ code x) ∧
    Nonempty (Room (mldsa H expandA full L) X Pf Unit)

/-- **A middle statement holds its child.** With a salt of `m` bytes, middle statements of at most `b` bits have
`b ≥ 8 m - log₂ J - 2`. Middle proofs must have room for an ML-DSA-65 signature too (`ρ₂`), so shorter ones lie outside this
instance. -/
def MiddleClaim : Prop :=
  ∀ H expandA full L {X P M ι : Type} [Fintype M] (m : ℕ) (V₁ : Arg X) (ρ₁ : Room (mldsa H expandA full L) X V₁.Pf (Str m))
    (V₂ : Arg (Mid (V₁.changed ρ₁) P M)) (ρ₂ : Room (mldsa H expandA full L) (Mid (V₁.changed ρ₁) P M) V₂.Pf Unit)
    (S : Layers (V₁.changed ρ₁) (V₂.changed ρ₂)) (lang : X → Prop) D₁ D₂ (G : ι → Game) D (q b : ℕ) (η δ J : ℝ),
    GivesUp H expandA L η → S.Takes δ → 0 ≤ δ → δ + 2 * η ≤ 1 / 2 → 0 < J →
    (∀ p z π, (S.outer p z π).Calls (fun _ => true) q) → Proves (S := S) lang D₁ D₂ G D q J → Hard lang D₁ D₂ G D J →
    Fintype.card M + 1 ≤ 2 ^ (b + 1) → (8 * m : ℝ) - Real.logb 2 J - 2 ≤ b

/-- **A wrap keeps its child.** Under a register of `L₀` bits, outer proofs of at most `b` bits with their statements have
`b ≥ 8 m - L₀ - log₂ J - 2`. -/
def WrapClaim : Prop :=
  ∀ H expandA full L {X P Reg ι : Type} [Fintype Reg] (m : ℕ) (V : Arg X) (ρ : Room (mldsa H expandA full L) X V.Pf (Str m))
    (S : Wrap.Levels (P := P) (V.changed ρ)) [Fintype S.Out] (lang : X → Prop)
    (D₁ : Wrap.ShortRecord S Reg Empty (fun _ => Unit) (X × V.Pf)) (G : ι → Game)
    (D : (i : ι) → Wrap.Reduction S (G i).C (G i).R (G i).T) (q b L₀ : ℕ) (η δ J : ℝ),
    GivesUp H expandA L η → S.Takes δ → 0 ≤ δ → δ + η ≤ 1 / 2 → 0 < J →
    (∀ p pp x π, (S.outer p pp x π).Calls (fun _ => true) q) → Wrap.Proves (S := S) lang D₁ G D q J →
    Wrap.Hard lang D₁ G D J → Fintype.card S.Out + 1 ≤ 2 ^ (b + 1) → Fintype.card Reg ≤ 2 ^ L₀ →
    (8 * m : ℝ) - L₀ - Real.logb 2 J - 2 ≤ b

end LowerBounds.Trapdoor.Mldsa
