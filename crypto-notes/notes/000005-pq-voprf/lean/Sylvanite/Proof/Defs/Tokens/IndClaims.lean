import Sylvanite.Proof.Defs.Tokens.IndGame
import Sylvanite.Spec.Tokens.Sizes
/-! The clients of IndGame.lean are simulated from their state without secrets, unless lists select two keys for tokens with one end. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind

variable {Q : Type} {R : Q → Type} {M : Model Q R} (l : Limits) (slack : ℕ) (ok : accept.Config → Prop) (k : Kind)

abbrev Adv (M : Model Q R) := M.Adv (Obs leakage) (Obs.Ans _)

/-- The game against the Rust clients. -/
noncomputable def played {T K St Sk E α} (I : sylvanite_core.scheme.Scheme T K St Sk E) (code : U8)
    [sylvanite_core.Hasher] (A : Adv M α) : PMF α :=
  keying l fun _ => M.run (Prod.fst <$> serve (σ := Unit) nofun ((clients l slack ok I code k M).play leak A) ())

def Split (c : List (ℕ × Bytes)) : Prop := ∃ t r r', (t, r) ∈ c ∧ (t, r') ∈ c ∧ r ≠ r'

section
variable {Leak : Type} {S : Scheme Q R Leak} (X : S.ClientSim) (code : U8) (short : Bytes → Comp Q R (Option Bytes))
  (mac : Bytes → Bytes → Comp Q R Bytes)

/-- The simulator draws the MAC keys itself. -/
def macOf [Secrets] (n : Bytes) : Bytes → Comp Q R Bytes := mac (bytesV (Secrets.key n.length).val)

/-- The game against the simulator, whose Finalize stops after as many errors as the limits allow all clients. -/
noncomputable def simulated {α} (A : Adv M α) : PMF α :=
  keying l fun _ => withCore X false (l.stores * l.failures * l.windows : ℕ)
    ((simulator l slack ok code k X.one short (macOf mac) M Leak).play A)

/-- The probability that lists select two keys for tokens with one end. -/
noncomputable def split {α} (A : Adv M α) : ℝ≥0∞ :=
  Pr (keying l fun _ => let Y := simulator l slack ok code k X.one short (macOf mac) M Leak
    withCore X false (l.stores * l.failures * l.windows : ℕ)
      ((·.2.2.chosen) <$> wrap Y.ideal A (fun _ => abstract.blank, Y.init))) Split
end

end Sylvanite.Tok.Ind

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Sylvanite.Tok.Ind Final Final.Model Code sylvanite_core

variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : Nizk.ClientCfg P F} {p : Nizk.KeyCfg P} (D : Data C (proofs C.hashes c p)) (id : U8) (k : Kind) (x : Numbers)
  {M : Model Bytes (Bridge.RB Bytes Block)} (X : M.Slices)

/-- The game on the code. -/
noncomputable def playedIn {𝒪} [Hashing 𝒪] {N : Model Bytes (Bridge.RB Bytes Block)} (l : Gate.Limits) (slack : ℕ)
    (ok : sylvanite_tokens.accept.Config → Prop)
    (A : Adv N Bool) : PMF Bool :=
  played l slack ok k Impl.Scheme.plain id A

noncomputable def simulatedIn (l : Gate.Limits) (slack : ℕ)
    (ok : sylvanite_tokens.accept.Config → Prop) (A : Adv M Bool) : PMF Bool :=
  simulated l slack ok k (D.sim.mapLeak noAttempt) id D.lazySpec.shorten MacRom.roMac A

/-- Averaged over the hash function. The code has `slack` 300 (engine.rs) and `skew` 3600 (machine.rs). -/
def IndShip (ε κ : Count → ℕ → ℝ≥0∞) (δ μ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (h : ∀ O, Hashing O) (l : Gate.Limits) slack ok, 3000 + 2 * slack ≤ l.skew → l.skew ≤ 3600 →
    ∀ (A : Adv M Bool) y, Sized weight l 1 (2 ^ 14) A y →
      gap (mean fun O => letI := h O; playedIn (N := X.slice O) id k l slack ok A true) (simulatedIn D id k l slack ok A true) ≤
        loss ε κ δ μ l 1 y + split l slack ok k (D.sim.mapLeak noAttempt) id D.lazySpec.shorten MacRom.roMac A

end Sylvanite.Impl.Tok
