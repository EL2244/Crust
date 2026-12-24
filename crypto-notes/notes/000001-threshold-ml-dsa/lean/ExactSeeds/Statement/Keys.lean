import ExactSeeds.Statement.Simulator
/-! # Many runs of key generation

Key generation is ideal. A run draws a seed and a key with the standard's distribution, and shows the seed and all of `t`.
The adversary then lets honest holders store the key, or spoils the run and sees the key. Each key has its own batches, runs and
approvals. The reduction guesses the run of the winning key, so the number of runs is a factor. It runs all other keys itself, with
the sampler of the rule.

The theorem leaves out the terms that pay for the ideal steps: the error of the engine, the terms for pair keys and seeds (ML-KEM
and a PRF), `2^-256` for each tested sum of approvals, and the terms for streams from AES. It assumes that memory is never copied or
rolled back. Sizes are claimed for `f ≤ 12` and the design's slots only. `Statement.Approvals` gives the games on approvals alone and
counts hash calls. -/
noncomputable section
namespace ExactSeeds.Keys
open Classical Finset Common Common.Regularity Protocol
open scoped BigOperators

variable (W : World) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ)
/-- A new run of key generation, a spoil, the first store of key `k`, or an ask under key `k`. -/
inductive KeyAsk | generate | spoil (k : ℕ) | store (k : ℕ) | under (k : ℕ) (x : Ask Γ.N ρ)
inductive KeyAnswer | refused | done | key (pk : Online.Key) | secret (s : Pair) | inner (x : Answer ρ)
/-- A run of key generation: its seed, matrix and key, whether it is stored (`true`) or spoiled (`false`), and the state of its parties. -/
structure KeyRec where (a : Rho × Mat) (s : Pair) (fate : Option Bool) (st : State Γ.N (Held ρ))
abbrev Forger := Prog (W.Q ⊕ KeyAsk Γ ρ) (Two W.R fun _ => KeyAnswer ρ) (ℕ × Bytes × Sig)
/-- The forger starts at most `n` runs of key generation. -/
def Generates (B : Forger W Γ ρ) (n : ℕ) : Prop := B.Calls (fun | .inr .generate => true | _ => false) n
/-- The answers for keys that the host holds itself. -/
def own : (x : W.Q ⊕ KeyAsk Γ ρ) → List (KeyRec Γ ρ) → W.Prog (Two W.R (fun _ => KeyAnswer ρ) x × List (KeyRec Γ ρ))
  | .inl y, ks => (·, ks) <$> call y
  | .inr .generate, ks => do
    let a ← W.matrix; let s ← sample Stock.key
    pure (.key (a, image a.2 s), ks ++ [⟨a, s, none, State.start (Held.empty ρ)⟩])
  | .inr (.spoil k), ks => match ks[k]? with
    | some ⟨a, s, none, st⟩ => pure (.secret s, ks.set k ⟨a, s, some false, st⟩)
    | _ => pure (.refused, ks)
  | .inr (.store k), ks => match ks[k]? with
    | some ⟨a, s, none, st⟩ => pure (.done, ks.set k ⟨a, s, some true, st⟩)
    | _ => pure (.refused, ks)
  | .inr (.under k x), ks => match ks[k]? with
    | some ⟨a, s, some true, st⟩ => do
      let (y, st) ← host Γ ρ C cap (fun y => call y) W.hash (a, image a.2 s) (trueValues Γ.N ρ Γ.σ a.2 s) (.inr x) st
      pure (.inner y, ks.set k ⟨a, s, some true, st⟩)
    | _ => pure (.refused, ks)
/-- The forger names a key that was stored, and wins under it. At most `cap` attempts go on under each key. -/
def game (strong : Bool) (B : Forger W Γ ρ) : W.Prog Prop := do
  let ((k, m, σ), ks) ← B.serve (own W Γ ρ C cap) []
  match ks[k]? with
  | some ⟨a, s, some true, st⟩ => pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧
      if strong then (m, σ) ∉ st.given else m ∉ st.signed)
  | _ => pure False
/-- The forger for one key. It draws `k` among `n + 1` runs, plants the given key in run `k`, passes the asks under it on, and
makes all other keys itself. It refuses a spoil of run `k`, which loses nothing, since a spoiled key cannot win. -/
def guess (n : ℕ) (B : Forger W Γ ρ) : Protocol.Forger W Γ ρ := fun pk => do
  let k ← sample (unif (Fin (n + 1)))
  let up {α : Type} (p : W.Prog α) := p.via fun y => call (R := Two W.R fun _ : Ask Γ.N ρ => Answer ρ) (Sum.inl y)
  let r ← B.serve (fun
    | .inr .generate, ks => if ks.length = k then
        pure (.key pk, ks ++ [⟨pk.1, 0, none, State.start (Held.empty ρ)⟩]) else up (own W Γ ρ C cap (.inr .generate) ks)
    | .inr (.spoil j), ks => if j = k then pure (.refused, ks) else up (own W Γ ρ C cap (.inr (.spoil j)) ks)
    | .inr (.under j x), ks => if j = k ∧ ∃ y ∈ ks[j]?, y.fate = some true then
        (.inner ·, ks) <$> call (R := Two W.R fun _ : Ask Γ.N ρ => Answer ρ) (Sum.inr x)
      else up (own W Γ ρ C cap (.inr (.under j x)) ks)
    | x, ks => up (own W Γ ρ C cap x ks)) []
  pure r.1.2

/-- Many keys reduce to one, at a factor. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap n : ℕ)
    (strong : Bool) (B : Forger (.plain H expandA) Γ ρ), Generates _ Γ ρ B (n + 1) →
  let W : World := .plain H expandA
  W.Pr (game W Γ ρ C cap strong B) ≤ (n + 1) * W.Pr (Protocol.game W Γ ρ C cap strong (guess W Γ ρ C cap n B))
/-- **The theorem.** Over the ideal engine and an ideal key generation, for every function in place of the hash and of ExpandA,
every valid profile and rule, at most `f` corrupt holders with the coordinator, `n + 1` runs of key generation and `Q` attempts under
each key, a forger gives a forger of the stock signer with `L + 1` passes and all of `t` given. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N))
    (Q n L : ℕ) (B : Forger (.plain H expandA) Γ ρ), Γ.Valid → #C ≤ Γ.f → Γ.σ.delta < 1 → Generates _ Γ ρ B (n + 1) →
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (toOnline W Γ ρ C Q (guess W Γ ρ C Q n B))
  W.Pr (game W Γ ρ C Q false B) ≤ (n + 1) * (S.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299)) ∧
  W.Pr (game W Γ ρ C Q true B) ≤ (n + 1) * (S.theta ^ Q * (W.suf65 true (L + 1) B' +
    (𝔼 rho, min 1 (Q * (S.term (expandA rho) + ((L + 1) / 2 ^ 3600 + fine (expandA rho) / 2 + wide S.B (expandA rho))))) +
    Q / 2 ^ 299))
/-- The reduction asks for at most one signature for each attempt under the planted key. -/
def Asks : Prop := ∀ (W : World) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (Q n L : ℕ) (B : Forger W Γ ρ) pk,
  (Online.toStock W Γ.setting L (toOnline W Γ ρ C Q (guess W Γ ρ C Q n B)) pk).Calls Sum.isRight Q
end ExactSeeds.Keys
