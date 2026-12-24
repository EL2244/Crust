import Graupel.Flat.Statement.Reductions.Forger
/-! # Flat Graupel's reductions: the solver for MLWE on the signing key -/
noncomputable section
namespace Graupel.Flat.Signer
open Classical Finset Function Common
open Graupel.Proof.Sign (Caps Cover)
open Graupel.Rejection (valueDistribution acceptRate)
variable {Q' : Type} {R : Q' → Type} (C : Caps) (G : Given) (up : (z : Inner) → Prog Q' R z.Ans)

/-- All attempts run soon with simulated outcomes, which read the vector r and no key. -/
def keyless (r : Fin 128 → ℝ) : Code R Inner.Ans PlainBlock (Fin 8) (Fin 8 → Seed) Try Cover :=
  soon C G up (fresh C fun _ => Rejection.idealBlock) fun x b c u =>
    sample (Rejection.simulated valueDistribution acceptRate r b x.k c x.dev u)
/-- The solver gets ρ, A and a vector t that is the image of a stock key or uniform. It starts as the forger does, answers
by keyless, and accepts if the caller has forged. -/
def toKey : Layer Given InReply Output ((Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) Prop where
  σ := (toForger C).σ
  Z := Inner
  V := Inner.Ans
  ν := Inner.dist
  first := (toForger C).first
  host := hosting C (fun k => keyless C k.1 outer k.2) (·.1.pk)
  last o s := (· = true) <$> (keyless C s.1.1 outer s.1.2).forges s.1.1.pk o s.2
end Graupel.Flat.Signer
