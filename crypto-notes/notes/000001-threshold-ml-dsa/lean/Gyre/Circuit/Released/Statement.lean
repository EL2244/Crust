import Gyre.Circuit.Statement
import Gyre.Online.Released.Statement
/-! # The strong box game in which a signature counts as given at its last opening

The strong box game of `Gyre.Circuit` counts the signature of an accepted attempt as given from its message on. Here it counts
only once the adversary has stepped to the attempt's last opening, the mask `m`. So the signature of an accepted attempt that
was left unfinished is a forgery. The calls, the answers and the key are those of the box game, and `Covers` ties the two.

The last opening is one step that shows all of `m`. A protocol must count a signature as given from the first honest share of
that round, as `Gyre.Engine.Strong` does, whose reduction goes to `Gyre.Online.Released` directly. There is one key generation,
which the adversary cannot stop and start again once it has seen `ρ` or `t`. A choice among `G` keys multiplies each bound by `G`. -/
noncomputable section
namespace Gyre.Circuit.Released
open Common Classical Finset
open scoped BigOperators

/-- The attempt that a call names. -/
def place : Call → ℕ | .start => 0 | .step i => i | .message i _ => i | .disclose i => i
/-- Each attempt that took a message, with the message and its signature. -/
abbrev Log := List (ℕ × Bytes × Option Sig)
/-- An attempt gave this pair, and all of its openings are out. -/
def Given {len : ℕ} (as : List (Attempt len)) (log : Log) (m : Bytes) (s : Sig) : Prop :=
  ∃ i, (i, m, some s) ∈ log ∧ as[i]? = some (.after [])
/-- The answers of a reduction that gets the openings of an attempt in two parts. `early r m` gives all but the mask. The list
`ix` holds the attempts that took a message, in order, and `last j` gives the mask's opening for entry `j` of it, or nothing if
that attempt was rejected. So here `.after []` means that only the mask is left, and `.over` follows it. -/
def relay {Q : Type} {R : Q → Type} {ρ : Type} {len : ℕ} (prep : (Fin len → Fq) → Circ Fq (Option ρ))
    (early : ρ → Bytes → Prog Q R (List (List Fq))) (last : ℕ → Prog Q R (List Fq)) (x : Call)
    (s : List (Attempt len) × List ℕ) : Prog Q R (List Fq × List (Attempt len) × List ℕ) :=
  if x = .step (place x) ∧ s.1[place x]? = some (.after []) then
    (·, s.1.set (place x) .over, s.2) <$> last (s.2.idxOf (place x))
  else respond prep (fun r m ix => (·, ix ++ [place x]) <$> early r m) x s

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
def masked (m : Vec 5 ℤ) : List Fq := (List.range 640).map (pack 2 1024 (modq m + const 288))
/-- The forger of `Gyre.Online.Released`. It asks for a mask only when the adversary steps to that opening. It runs each
preparation in the clear on a tape of its own, and no premise bounds the starts, steps and disclosures. -/
def toReleased (𝒜 : Adversary) : Online.Released.Forger (.plain H E) := fun pk => do
  let (opened, some _) := (keyPrepare (← sample (unif (KeyTape Fq)))).run | pure ([], ⟨[], 0, fun _ => true⟩)
  Prod.fst <$> (𝒜 pk opened).serve (relay (prepare pk.1.2)
    (fun r m => (fun v => openings r.d (v, none)) <$> call (R := Two _ Online.Released.Call.Reply) (.inr (.inl (r.d, m))))
    fun j => (·.elim [] masked) <$> call (R := Two _ Online.Released.Call.Reply) (.inr (.inr j))) ([], [])

/-- A forger here wins the game of `Gyre.Online.Released` at least as often. It starts one attempt there for each
attempt that is given a message here. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary),
  (World.plain H E).Pr (game H E 𝒜) ≤ (World.plain H E).Pr (Online.Released.game _ (toReleased H E 𝒜)) ∧
  ∀ N, (∀ pk v, (𝒜 pk v).Calls (· matches .message ..) N) → Online.Released.Starts _ (toReleased H E 𝒜) N
/-- Each win in the strong box game is a win here. -/
def Covers : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary),
  (World.plain H E).Pr (Circuit.game H E true 𝒜) ≤ (World.plain H E).Pr (game H E 𝒜)
/-- Down to the strong unforgeability of the stock signer (ideal draws, `L ≥ 6` passes, all of `t` public), for every function in
place of the hash and of ExpandA. `N` counts the attempts that are given a message, rejected ones and retries among them. Each
costs two terms of ML-DSA-65's own MLWE instance, `2^-299` for capped loops, `L 2^-25600` for a discarded signature, `2^-13000`
for a guessed mask, and the term in `fine`. That term is 1 for some matrices and small in the mean for a uniform one, and for a
fixed ExpandA its smallness is a premise. The stock forger asks for at most `N` signatures, and simulates at most `208 L^2`
passes for each. Each of the `2N + 1` solvers also runs all preparations. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (N L : ℕ) (𝒜 : Adversary),
  (∀ pk v, (𝒜 pk v).Calls (· matches .message ..) N) → 6 ≤ L →
  let W : World := .plain H E
  let B := toReleased H E 𝒜
  let B' := Online.Released.toOnline W B
  W.Pr (game H E 𝒜) ≤ W.suf65 true L (Online.toStock W L B') +
    ∑ i ∈ range N, (W.mlwe65 (Online.toMlwe W true L B' i) + W.mlwe65 (Online.Released.toSearch W B i)) +
    N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 13000 ∧
  ∀ pk, (Online.toStock W L B' pk).Calls Sum.isRight N
end Gyre.Circuit.Released
