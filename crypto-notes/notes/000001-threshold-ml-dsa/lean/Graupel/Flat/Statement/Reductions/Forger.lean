import Graupel.Flat.Statement.Reductions.Lock
import Graupel.Statement.LastMessage.Spare
/-! # Flat Graupel's reductions: the key-only forger

The forger holds no signing key, no Γ and no lock secret. It draws the challenge and the verdict of an attempt when the
masked w is sent. A forgery may use the μ of an attempt that opened and was never released, so the forger rejects some
attempts ahead and writes no hash value for them. -/
noncomputable section
namespace Graupel.Flat.Signer
open Classical Finset Function Common
open Graupel.Proof.Sign (Caps Cover values)
open Graupel.Rejection (Outcome valueDistribution acceptRate)
open Graupel.LastMessage (most erase)
variable {Q' β : Type} {R : Q' → Type} (C : Caps) (G : Given) (up : (z : Inner) → Prog Q' R z.Ans)

/-- On a false key with a good challenge, a uniform value stands for v. -/
def blind (hash : Bytes → Prog Q' R Out) (d : Try) : Prog Q' R (Option (Fin P4 × Try)) := do
  (← pick hash G.A d.μ (unmasked G.wMatrix d.W d.report.key)).elim (pure none) fun c =>
    (fun v => some (v, { d with held := some (c.1, ⟨0, v, fun _ => false⟩, 0) })) <$> sample (unif (Fin P4))
/-- Attempts in which the challenge and the verdict come first. fix draws the gate key and the 16 hash values, picks, and
gets v and the response Z from shoot. It shows A Z₁ + Z₂ - c t plus the mask on accept, and a uniform vector otherwise.
The opening writes the values at the ranked points of the true key. At close a shut attempt shows uniform symbols, or 0 if the lock was not agreed, and z under uniform masks. -/
def soon (more : Fin 8 → ℕ → Cover → Prog Q' R (Option ((Fin 8 → Seed) × List β × Cover)))
    (shoot : Fix → β → Challenge → RealPair → Prog Q' R Outcome) :
    Code R Inner.Ans β (Fin 8) (Fin 8 → Seed) Try Cover where
  ora z set := (·, set) <$> reading up z set
  hash := read up
  more := more
  fixes x b set := do
    let gk ← sample gateKeys; let o ← sample values
    let d : Try := { τ := x.τ, gk := gk, values := o }
    (← firstPick (read up set) o).elim ((·, d) <$> sample (unif _)) fun c => do
      let v ← shoot x b c.2 (x.shift G gk)
      (·, { d with held := some (c.1, ⟨0, v.1, fun _ => v.2.isSome⟩, modq (v.2.getD 0).1) }) <$>
        sample (v.2.elim (unif _) fun Z => pure (Common.image G.A Z - scale c.2 G.t + wMask G.wMatrix gk))
  opens d μ W set := pure (d.gk, { d with μ := μ, W := W }, set.put (points G μ W d.gk) d.values)
  tells d r set := telling (blind G (read up set)) d r
  closes := unlocked C G.zMatrix (unif _)
  frees := Released
/-- The simulated attempt, given that it was not rejected ahead: the rate of acceptance is divided by most. The vector r
stands for the rounding error of Γ. -/
def kept (r : Fin 128 → ℝ) : Rejection.Answer := fun b k c dev u => valueDistribution.bind fun l =>
  (Rejection.coin (acceptRate l * Real.exp (-Rejection.slope * ∑ i, autocorrelation c i * r i) / most)).bind fun acc =>
    Rejection.outcome l acc dev (scaledNonce (nonce b k) - u)
/-- With chance 1 - most an attempt is rejected ahead. It shows a uniform vector at fix. At the opening it draws the gate
key, reads H itself at the ranked points, drops any value written there, picks, and draws v with all accept bits false.
Other attempts run soon with outcomes from kept. -/
def sparing (r : Fin 128 → ℝ) : Code R Inner.Ans PlainBlock (Fin 8) (Fin 8 → Seed) Try Cover :=
  let c := soon C G up (fresh C fun _ => Rejection.idealBlock) fun x b c u => sample (kept r b x.k c x.dev u)
  { c with
    fixes x b set := sample (Rejection.coin most) >>= fun
      | true => c.fixes x b set
      | false => (·, { τ := x.τ, gk := 0, written := false }) <$> sample (unif _)
    opens d μ W set := if d.written then c.opens d μ W set else do
      let gk ← sample gateKeys; let y := points G μ W gk; let o ← each 16 fun j => up (.inl (.H (y j)))
      let h ← (← firstPick (read up set) o).elim (pure none) fun c =>
        (fun l => some (c.1, ⟨0, l, fun _ => false⟩, 0)) <$> sample valueDistribution
      pure (gk, { d with gk := gk, values := o, μ := μ, W := W, held := h }, erase set y) }
/-- Sends the calls of H below, and keeps the other oracles as private ones. -/
def outer : (z : Inner) → Prog (Bytes ⊕ Inner) (Two (fun _ => Out) Inner.Ans) z.Ans
  | .inl (.H y) => call (Sum.inl y)
  | z => call (Sum.inr z)
/-- The forger gets ρ, A and t of a stock key. It draws M_w, M and the Gaussian vector r, and answers by sparing. It
outputs the caller's forgery unchanged, or a fixed pair that the verifier refuses. -/
def toForger : Layer Given InReply Output ((Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig) where
  σ := (Given × (Fin 128 → ℝ)) × Tries PlainBlock Try × Cover
  Z := Inner
  V := Inner.Ans
  ν := Inner.dist
  first i := do
    let G : Given := ⟨i.1.1, i.1.2, i.2, ← sample (unif _), ← sample (unif _)⟩
    pure (G, (G, ← sample (Rejection.gridGaussian C.bits)), .start, fun _ => none)
  host := hosting C (fun k => sparing C k.1 outer k.2) (·.1.pk)
  last o _ := pure (o.getD ([], ⟨[], 0, fun _ => false⟩))
end Graupel.Flat.Signer
