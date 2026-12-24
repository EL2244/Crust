import Graupel.Gyre.Statement
import Wrapped.Statement
/-! # Encrypted Gyre: the coin and the reductions to the stock signer

This file holds definitions, and it states no bound on forgery. `after` gives the wide values of an attempt of `Graupel.Gyre.Statement` once `D` is fixed. The
coin `asks`, which `DealtWrap.Statement` reads, takes any factor `κ`, and the reductions `toStock` and `test` take any `Wrapped.Prep` with it. Read
`Graupel.Gyre.Statement` first, then the game and the loop `failing` in `Wrapped.Statement`, and the parts of the coin in
`_root_.Gyre.Online.Statement` with `LowerBounds.Exact.simulate`.

**The stock game** shows all of `t`, and its signer draws its key and fresh uniform nonces. The steps to the standard's public key (`Common.LowBits`) and to
its derived key and nonces (`Fips204.Statement.DerivedFixed`) are not composed here.

**Cost.** The reductions are those of `Wrapped` with the factor `κ` in the coin that decides whether to ask the
stock signer. Each runs the forger once and programs nothing.
No claim counts steps. The coin takes about `L` simulated stock passes an attempt and at most `208 L (L - 1)`. The world has
no oracle, so a forger stands for any algorithm, quantum ones among them, that meets the parties by classical calls. -/
noncomputable section
namespace Graupel.Gyre.Online
open Classical Finset Common Common.Regularity
open scoped BigOperators ENNReal

/-! ## The attempt after `D` -/

/-- The wide values given `D`: `y₀` and `u` are uniform, and `R = x - D`. -/
def after (A : Mat) (b d : Vec 6 Fq) : PMF Wide := wide.map fun a => { a with r := opened A b { a with r := 0 } - d }

/-! ## The reductions -/

section Reductions
variable (P : Wrapped.Prep) (κ : ℝ) {Q : Type} {R : Q → Type}
/-- The coin `_root_.Gyre.Online.asks` with the factor `κ`: it is true with chance about `κ/S(1 - a)`, where `a` is the chance that a
simulated stock pass signs and `S(x) = 1 + x + ⋯ + x^(L-1)`. -/
def asks (hash : Bytes → Prog Q R Out) (L : ℕ) (t : Vec 6 Fq) (mu : Bytes) : Prog Q R Prop := do
  let first ← firstSome (do _root_.Gyre.Online.failures hash t mu (← sample (unif (Fin (L - 1 + 1))))) (208 * L)
  pure (first = some True ∧ (← sample (Ladder.coin (.ofReal (κ / ∑ i ∈ range L, (1 - _root_.Gyre.Online.normRate) ^ i)))))
variable (H : Bytes → Out)
/-- An attempt with no key. It asks `signer` at most once, shows the outcome that Fit rebuilds from the answer if it passes,
and else shows a failing view. The second part is the signer's answer, shown or not. -/
def simulated (L : ℕ) (A : Mat) (t : Vec 6 Fq) (k : P.Kn) (g : P.Pub) (a : P.Arg) (signer : Prog Q R (Option Sig))
    (mu : Bytes) : Prog Q R ((P.View × Option P.Rel) × Option Sig) := do
  let σ ← if ← asks κ (fun x => pure (H x)) L t mu then signer else pure none
  let shown ← σ.elim (pure none) fun σ => sample (P.fit H A t k g a σ)
  pure (← shown.elim ((·, none) <$> P.failing H k g t mu 128) pure, σ)
variable (expandA : Rho → Mat) (L : ℕ) (B : P.Forger H expandA)
/-- The forger of the stock signer. It knows no key, and answers each attempt by `simulated` with at most one call of the
signing oracle on the attempt's message. -/
def toStock : ((World.plain H expandA).mldsa true Stock.key L 55).Forger (Bytes × Sig) := fun pk =>
  let W : World := .plain H expandA
  let up (y : W.Q) := call (R := Two W.R fun _ => Option Sig) (Sum.inl y)
  let hash (x : Bytes) := LowerBounds.Exact.up W (W.hash x)
  Prod.fst <$> (B pk).serve (P.parties up hash (.of pk.1 pk.2) fun _ k g a msg mu => do
    let r ← simulated P κ H L pk.1.2 pk.2 k g a (call (R := Two W.R fun _ => Option Sig) (Sum.inr msg)) mu
    pure (r.1, r.2, false)) Wrapped.Prep.State.empty
/-- The distinguisher for attempt `τ`. It makes its own key and signs for itself. Earlier attempts are simulated, and later ones
are true. Attempt `τ` reads the sample, and shows a failing view in place of a passing one. -/
def test (τ : ℕ) : (World.plain H expandA).Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  P.play H expandA B a s fun j k g x msg mu =>
    if j < τ then do
      let r ← simulated P κ H L a.2 (image a.2 s) k g x (Stock.sign (World.plain H expandA).hash 55 L a s msg) mu
      pure (r.1, r.2, false)
    else if j = τ then P.probe H a.2 s k g x mu b
    else P.trueAnswer H a.2 s j k g x msg mu
end Reductions

/-! The file states no claim. -/

end Graupel.Gyre.Online
