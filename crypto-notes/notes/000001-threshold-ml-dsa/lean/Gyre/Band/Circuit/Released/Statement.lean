import Gyre.Band.Circuit.Statement
import Gyre.Band.Released.Statement
import Gyre.Circuit.Released.Statement
/-! # Wide masks: the strong box game in which a signature counts as given at its last opening

This is the game of `Gyre.Circuit.Released` with the preparation and the completion of `Gyre.Band.Circuit`. A signature counts as
given only once the adversary has stepped to the fourth opening, the mask `m`. The added loss is `2^-2000` an attempt, by a
count that holds for every matrix.

The count needs the last opening to be one step. Each value of `m` that leaves early takes 15 bits from it, so a protocol must
count a signature as given from the first honest share of that round. There is one key generation, which the adversary cannot
stop and start again, and a choice among `G` keys multiplies each bound by `G`. No party appears here.
`Gyre.Engine.BandStrong` carries the rule to parties, and reduces to `Gyre.Band.Released` directly. -/
noncomputable section
namespace Gyre.Band.Circuit.Released
open Common Classical Finset
open Gyre.Circuit (Adversary KeyTape keyPrepare keyFinish respond)
open Gyre.Circuit.Released (place Log Given relay)
open scoped BigOperators

variable (H : Bytes → Out) (E : Rho → Mat)
/-- The adversary wins with a valid pair that no finished attempt gave. It loses if key generation is void. -/
def game (𝒜 : Adversary) : (World.plain H E).Prog Prop := do
  let (opened, some k) := (keyPrepare (← sample (unif (KeyTape Fq)))).run | pure False
  let (rho, t) := (keyFinish E k).run.2
  let pk := PK.of (rho, E rho) t
  let ((m, s), as, log) ← (𝒜 ((rho, E rho), t) opened).serve (fun x => respond (σ := Log) (prepare (E rho)) (fun r m log => do
    let c := (finish H (E rho) t k.s1 r (← digest (World.plain H E).hash pk m)).run
    pure (c.1, (place x, m, c.2) :: log)) x) ([], [])
  pure ((← accepts (World.plain H E).hash 55 pk m s) ∧ ¬ Given as log m s)
/-- The last opening, from the mask. -/
def masked (m : Vec 5 (Fin 32768)) : List Fq := List.ofFn fun i => ((m i).val : Fq)
/-- The forger of `Gyre.Band.Released`. It asks for a mask only when the adversary steps to that opening. It runs each
preparation in the clear on a tape of its own, and no premise bounds the starts, steps and disclosures. -/
def toReleased (𝒜 : Adversary) : Band.Released.Forger (.plain H E) := fun pk => do
  let (opened, some _) := (keyPrepare (← sample (unif (KeyTape Fq)))).run | pure ([], ⟨[], 0, fun _ => true⟩)
  Prod.fst <$> (𝒜 pk opened).serve (relay (prepare pk.1.2)
    (fun r m => (fun v => openings r.d (v.1, v.2, none)) <$> call (R := Two _ Band.Released.Call.Reply) (.inr (.inl (r.d, m))))
    fun j => (·.elim [] masked) <$> call (R := Two _ Band.Released.Call.Reply) (.inr (.inr j))) ([], [])

/-- A forger here wins the game of `Gyre.Band.Released` at least as often. It starts one attempt there for each
attempt that is given a message here. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary),
  (World.plain H E).Pr (game H E 𝒜) ≤ (World.plain H E).Pr (Band.Released.game _ (toReleased H E 𝒜)) ∧
  ∀ N, (∀ pk v, (𝒜 pk v).Calls (· matches .message ..) N) → Band.Released.Starts _ (toReleased H E 𝒜) N
/-- Each win in the strong box game is a win here. -/
def Covers : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary),
  (World.plain H E).Pr (Circuit.game H E true 𝒜) ≤ (World.plain H E).Pr (game H E 𝒜)
/-- Down to the strong unforgeability of the stock signer (ideal draws, `L ≥ 6` passes, all of `t` public), with no lattice term.
`N` counts the attempts that are given a message, rejected ones and retries among them. Each costs `2^-299` for capped loops,
`L 2^-25600` for a discarded signature and `2^-2000` for a guessed mask. The term in `irregular` and `fine` is 1 for some matrices
and small in the mean for a uniform one, and for a fixed ExpandA its smallness is a premise. The stock forger asks for at most
`N` signatures, and simulates at most `208 L^2` passes for each. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (N L : ℕ) (𝒜 : Adversary),
  (∀ pk v, (𝒜 pk v).Calls (· matches .message ..) N) → 6 ≤ L →
  let W : World := .plain H E
  W.Pr (game H E 𝒜) ≤ W.suf65 true L (toStock W L (Band.Released.toBand W (toReleased H E 𝒜))) +
    (𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 +
    N / 2 ^ 2000 ∧
  ∀ pk, (toStock W L (Band.Released.toBand W (toReleased H E 𝒜)) pk).Calls Sum.isRight N
end Gyre.Band.Circuit.Released
