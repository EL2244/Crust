import Fips204.Proof.Derived.Programs
/-! # The games between the standard and the signer on ideal draws

Game 0 is the standard's own game, with H sampled as it is read and the algorithms written as programs. Game 1 differs in one
point: the reads that hold secrets (the seed's expansion, ExpandS, rho'' and ExpandMask) are new uniform draws, apart from H. -/
noncomputable section
namespace Fips204.Derived
open Common

variable {Q : Type} {A : Q → Type} (strong full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound)

/-- The standard's scheme, whose public reads of H go through pub and whose secret reads go through priv. -/
def schemeWith (pub priv : Bytes → Prog Q A Long) : SigScheme Q A where
  PK := Bytes × Vector R 6
  SK := Bytes
  Sig := Bytes
  keygen := do
    let xi ← sample (unif (Fin 32 → Fin 256))
    let k := (← keyGenP G b pub priv (List.ofFn xi)).getD ([], [])
    pure ((k.1, if full then (skDecode ml65 k.2).t0 else Vector.replicate 6 (Vector.replicate 256 0)), k.2)
  sign sk M := do
    let rnd ← sample (unif (Fin 32 → Fin 256))
    signP G b pub priv sk M (List.ofFn rnd)
  verify pk M s := (· = some true) <$> verifyP G b pub pk.1 M s

/-- The existential or the strong forgery game of a scheme. -/
def forge (Γ : SigScheme Q A) (E : Env Q A) (B : Γ.Forger (Bytes × Γ.Sig)) : ℝ := if strong then Γ.suf E B else Γ.euf E B

/-- One oracle H with answers of 1,024 bytes. -/
def env0 : Env Bytes fun _ => Long := .random fun _ => unif Long
/-- Game 0's scheme: every read goes to H. -/
abbrev scheme0 : SigScheme Bytes fun _ => Long := schemeWith full G b call call
/-- Game 0. -/
def game0 (B : RealForger) : ℝ := forge strong (scheme0 full G b) env0 B

/-- Game 1's scheme: each secret read is a new uniform answer, drawn apart from H. -/
abbrev scheme1 : SigScheme Bytes fun _ => Long := schemeWith full G b call fun _ => sample (unif Long)
/-- Game 1. -/
def game1 (B : RealForger) : ℝ := forge strong (scheme1 full G b) env0 B

/-- The loss of the step from Game 0 to Game 1, for qH calls of H and qS requests. -/
def hideLoss (qH qS : ℕ) : ℝ := qS ^ 2 / 2 ^ 256 + (qH + qS + 1) * (2 / 2 ^ 256 + (11 + qS) / 2 ^ 512)

end Fips204.Derived
