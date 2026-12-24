import LowerBounds.Trapdoor.Mldsa.Statement
/-! # The sharper count under strong unforgeability

The bounds of `LowerBounds.Trapdoor.Middle` and `LowerBounds.Trapdoor.Wrap` lose the length of one signature, since a reduction must
name the salt alone. If the signature scheme is strongly unforgeable, the reduction must return the signature too, which
carries `κ` bits of its own entropy. At ML-DSA-65 with uniform nonces and at most 1,024 attempts `κ = 25,590`, so the loss
falls from 26,472 bits to 882. The models, attackers and reductions are those of the two files: inner and middle proofs
need room for the 3,309 bytes of a signature, the length `l` is tied to the proofs only through `Mldsa.RoomClaim`, and
`GivesUp` binds every key and message. The strong premise is on the signer with uniform nonces.
`Witness/FromHedged.lean` gives it from the hedged signer's, at one advantage and `2^-256`. The witnesses have no oracle
and meet the bound with all its slack, so they show no tightness. The first part of `Hard` follows from the strong premise. -/
noncomputable section
namespace LowerBounds.Trapdoor.Sharp
open Classical Function Common Middle Mldsa

/-- Under each honest key, no signature on any message has probability above `2^-κ`. -/
def Spreads (Γ : Scheme) (κ : ℝ) : Prop := ∀ k ∈ (distr Γ.keygen).support, ∀ m, Spread Γ κ k.2 m

/-- **The inner game under a middle layer.** A reduction wins it only by breaking the old argument, by a strong forgery,
or by guessing salt and signature from the middle statement. -/
def MiddleGame : Prop :=
  ∀ {Γ : Scheme} {X P M Salt : Type} [Fintype Salt] [Nonempty Salt] [Fintype M] (V₁ : Arg X) (ρ₁ : Room Γ X V₁.Pf Salt)
    (V₂ : Arg (Mid (V₁.changed ρ₁) P M)) (ρ₂ : Room Γ (Mid (V₁.changed ρ₁) P M) V₂.Pf Unit)
    (S : Layers (V₁.changed ρ₁) (V₂.changed ρ₂)) (κ : ℝ), Spreads Γ κ → ∀ D₁ L, innerWin D₁ L (unbounded S) ≤
      V₁.snd L (B₁ D₁) + Γ.suf Env.closed (B₂ D₁) + (Fintype.card M + 1) * (2 ^ (-κ) / Fintype.card Salt)
/-- **The inner game under a wrap.** The guess reads the outer proof and the register. -/
def WrapGame : Prop :=
  ∀ {Γ : Scheme} {X P Salt Reg : Type} [Fintype Salt] [Nonempty Salt] [Fintype Reg] (V : Arg X) (ρ : Room Γ X V.Pf Salt)
    (S : Wrap.Levels (P := P) (V.changed ρ)) [Fintype S.Out] (κ : ℝ), Spreads Γ κ →
    ∀ (D : Wrap.ShortRecord S Reg Empty (fun _ => Unit) (X × V.Pf)) L, Wrap.innerWin D L (Wrap.unbounded S) ≤
      V.snd L (Wrap.B₁ D) + Γ.suf Env.closed (Wrap.B₂ D) +
        (Fintype.card S.Out + 1) * Fintype.card Reg * (2 ^ (-κ) / Fintype.card Salt)

/-- **A middle statement at ML-DSA-65.** Under the premises of `Mldsa.MiddleClaim`, and if the forger against the first key
also fails in the strong game, a middle statement over inner proofs of `l = 8 (3309 + m)` bits has
`l - 882 - log₂ J - 2` bits. -/
def MiddleClaim : Prop :=
  ∀ H expandA full L {X P M ι : Type} [Fintype M] (m : ℕ) (V₁ : Arg X) (ρ₁ : Room (mldsa H expandA full L) X V₁.Pf (Str m))
    (V₂ : Arg (Mid (V₁.changed ρ₁) P M)) (ρ₂ : Room (mldsa H expandA full L) (Mid (V₁.changed ρ₁) P M) V₂.Pf Unit)
    (S : Layers (V₁.changed ρ₁) (V₂.changed ρ₂)) (lang : X → Prop) D₁ D₂ (G : ι → Game) D (q b : ℕ) (η δ J : ℝ),
    L ≤ 1024 → GivesUp H expandA L η → S.Takes δ → 0 ≤ δ → δ + 2 * η ≤ 1 / 2 → 0 < J →
    (∀ p z π, (S.outer p z π).Calls (fun _ => true) q) → Proves (S := S) lang D₁ D₂ G D q J → Hard lang D₁ D₂ G D J →
    V₁.snd lang (B₁ D₁) + (mldsa H expandA full L).suf Env.closed (B₂ D₁) ≤ 1 / (2 * J) →
    Fintype.card M + 1 ≤ 2 ^ (b + 1) → (8 * (3309 + m) : ℝ) - 882 - Real.logb 2 J - 2 ≤ b
/-- **A wrap at ML-DSA-65** keeps `l - 882 - L₀ - log₂ J - 2` bits under the same further premise. -/
def WrapClaim : Prop :=
  ∀ H expandA full L {X P Reg ι : Type} [Fintype Reg] (m : ℕ) (V : Arg X) (ρ : Room (mldsa H expandA full L) X V.Pf (Str m))
    (S : Wrap.Levels (P := P) (V.changed ρ)) [Fintype S.Out] (lang : X → Prop)
    (D₁ : Wrap.ShortRecord S Reg Empty (fun _ => Unit) (X × V.Pf)) (G : ι → Game)
    (D : (i : ι) → Wrap.Reduction S (G i).C (G i).R (G i).T) (q b L₀ : ℕ) (η δ J : ℝ),
    L ≤ 1024 → GivesUp H expandA L η → S.Takes δ → 0 ≤ δ → δ + η ≤ 1 / 2 → 0 < J →
    (∀ p pp x π, (S.outer p pp x π).Calls (fun _ => true) q) → Wrap.Proves (S := S) lang D₁ G D q J →
    Wrap.Hard lang D₁ G D J → V.snd lang (Wrap.B₁ D₁) + (mldsa H expandA full L).suf Env.closed (Wrap.B₂ D₁) ≤ 1 / (2 * J) →
    Fintype.card S.Out + 1 ≤ 2 ^ (b + 1) → Fintype.card Reg ≤ 2 ^ L₀ →
    (8 * (3309 + m) : ℝ) - 882 - L₀ - Real.logb 2 J - 2 ≤ b

end LowerBounds.Trapdoor.Sharp
