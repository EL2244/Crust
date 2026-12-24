import Common.KeyOnly.Statement.Lattices
import Fips204.ReadsOn.Statement
/-! # The simulated signer where SampleInBall reads on

The bounds hold for each game that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). They cover signers that read their challenges by `Ask.ball`, a call of H. -/
noncomputable section
namespace Common.KeyOnly.ReadsOn
open Classical _root_.ReadsOn

/-- `KeyOnly.game` in three parts, with the key in the state. -/
def parts (F : Signer) (C : Caps) : Game Unit (Two (fun _ : Bytes => Out) F.Reply) (Bytes × Sig) :=
  .on (σ := Key × F.State × List Bytes) (fun _ => unif Out) ((fun k => ((), k, F.start, [])) <$> sample F.key)
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> host F C s.1 x s.2)
    fun o s => (fun ok => decide (ok ∧ F.valid s.2.1 ∧ o.1 ∉ s.2.2)) <$> accepts call 55 s.1.pub.pk o.1 o.2
/-- The step, for classical and quantum adversaries with N messages. A step of the game makes at most (m + 2) w + 4 calls. -/
def Step : Prop := ∀ (F : Signer) (C : Caps) (A : Forger F) (v : Gains) (N w : ℕ), Light F w → Sends Sum.isLeft (fun _ : Unit => A) N →
  v.Bounds Sum.isLeft (fun _ : Unit => A) → (parts F C).chance (fun _ => A) = Pr (game F C A) ∧
  WithinGames (parts F C) alone Sum.isLeft (fun _ => A) (Pr (game F C A) + max 0 (v.search 1 (((C.m + 2) * w + 4) * (N + 2)) (1 / 2 ^ 425)))
/-- The bound of `KeyOnly.ToLattices`, with `Near` solved for the chance. -/
def Lead : Prop := ∀ (F : Signer) (C : Caps) (χ : PMF Pair) good (stages : List Stage) (κ y e : ℝ) (A : Forger F)
  (v : Gains) (N w : ℕ), (∀ s ∈ stages, s.Ok) → Close F C good (chain stages) → 0 ≤ κ → RatioLe (.ofReal κ) F.key (ideal χ) →
  0 ≤ C.ε → Light F w → Sends Sum.isLeft (fun _ : Unit => A) N → v.Bounds Sum.isLeft (fun _ : Unit => A) → 0 < y →
  Ending (toNma F A) χ e → κ * (e + v.collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512) ≤ y →
  let n := ((C.m + 2) * w + 7) * (N + 2)
  WithinGames (parts F C) alone Sum.isLeft (fun _ => A)
    ((√(chain stages y + spoilt F good + v.freshE 1 n C.Q C.ε) + v.freshX 1 n C.Q C.ε) ^ 2 +
      max 0 (v.search 1 (((C.m + 2) * w + 4) * (N + 2)) (1 / 2 ^ 425)))
end Common.KeyOnly.ReadsOn
