import ExactSeeds.Robust.Statement.Simulator
import ExactSeeds.Statement.Standard
/-! # The robust form: many keys, and the step down to FIPS 204 as written

Key generation is ideal, as in `ExactSeeds/Statement/Keys`. A run draws a seed and a key with the standard's distribution, and shows the
seed and all of `t`. The adversary then lets the honest holders store the key, or spoils the run and sees the key. Each key has its own
batches, runs, audits and approvals. One corrupt set and one profile serve all keys. The reduction guesses the run of the winning key,
so the number of runs is a factor. It runs all other keys itself, with the sampler of the rule, and no cap bounds these draws. All reductions
decide the profile's predicate for messages, which is free here.

These are steps 2 to 6 in the proof of Theorem 3 of `proofs/exact-robust.md`. The claims leave out the terms that pay for the ideal steps:
the error of the engine, the terms for keys and seeds, signatures on claims, guesses of salts and locks, and streams from AES. Some of
these are far larger than the terms of the claims: by section 6 of `proofs/yedoma.md` (the base) about `2^-121` for the engine at `2^128` calls, and `2^-36` to `2^-33` for AES over
`2^64` signatures. Points of the key do not appear. A message counts as signed under a key once `2f + 1 - |C ∩ O|` honest members of an online set
`O` have started one request on it, and one approval serves any number of runs. `Approved` ties this to approvals. Lemma 11 of the base, the clause that the reduction asks on signed messages only and the hash calls of `guess` are not claimed here.
`ExactSeeds/Statement/Standard` and `ExactSeeds/Statement/Whole` say what the terms of
`AsWritten` and `AtDesign` are, which costs are not counted, and when the bound is void. -/
noncomputable section
namespace ExactSeeds.Robust.Keys
open Classical Finset Common Common.Regularity
open scoped BigOperators

section Game
variable (W : World) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ)
/-- A new run of key generation, a spoil, the first store of key `k`, or an ask under key `k`. -/
inductive KeyAsk | generate | spoil (k : ℕ) | store (k : ℕ) | under (k : ℕ) (x : Ask Γ ρ)
inductive KeyAnswer | refused | done | key (pk : Online.Key) | secret (s : Pair) | inner (x : Answer ρ)
/-- A run of key generation: its seed, matrix and key, whether it is stored (`true`) or spoiled (`false`), and the state of its parties. -/
structure KeyRec where (a : Rho × Mat) (s : Pair) (fate : Option Bool) (st : State Γ (Held ρ))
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
/-- The forger for one key. It draws `k` among `n + 1` runs, plants the given key in run `k`, passes the asks under it on, and makes all
other keys itself. It refuses a spoil of run `k`, which loses nothing, since a spoiled key cannot win. -/
def guess (n : ℕ) (B : Forger W Γ ρ) : Robust.Forger W Γ ρ := fun pk => do
  let k ← sample (unif (Fin (n + 1)))
  let up {α : Type} (p : W.Prog α) := p.via fun y => call (R := Two W.R fun _ : Ask Γ ρ => Answer ρ) (Sum.inl y)
  let r ← B.serve (fun
    | .inr .generate, ks => if ks.length = k then
        pure (.key pk, ks ++ [⟨pk.1, 0, none, State.start (Held.empty ρ)⟩]) else up (own W Γ ρ C cap (.inr .generate) ks)
    | .inr (.spoil j), ks => if j = k then pure (.refused, ks) else up (own W Γ ρ C cap (.inr (.spoil j)) ks)
    | .inr (.under j x), ks => if j = k ∧ ∃ y ∈ ks[j]?, y.fate = some true then
        (.inner ·, ks) <$> call (R := Two W.R fun _ : Ask Γ ρ => Answer ρ) (Sum.inr x)
      else up (own W Γ ρ C cap (.inr (.under j x)) ks)
    | x, ks => up (own W Γ ρ C cap x ks)) []
  pure r.1.2
end Game

/-- Many keys reduce to one, at a factor. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap n : ℕ)
    (strong : Bool) (B : Forger (.plain H expandA) Γ ρ), Generates _ Γ ρ B (n + 1) →
  let W : World := .plain H expandA
  W.Pr (game W Γ ρ C cap strong B) ≤ (n + 1) * W.Pr (Robust.game W Γ ρ C cap strong (guess W Γ ρ C cap n B))
/-- **Under each key a signed message** is admitted by the profile, and `2f + 1 - |C|` or more honest holders approve it under this key. -/
def Approved : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (α : Type) (B : Prog (Empty ⊕ KeyAsk Γ ρ) (Two (fun _ => Unit) fun _ => KeyAnswer ρ) α), Γ.Valid → #C ≤ Γ.f →
  Leaves (fun r : α × List (KeyRec Γ ρ) => ∀ y ∈ r.2, ∀ m ∈ y.st.signed,
      Γ.admits m ∧ 2 * Γ.f + 1 ≤ #C + #{j ∉ C | m ∈ (y.st.party j).approves})
    (B.serve (own (.plain H expandA) Γ ρ C cap) [])
/-- **Many keys, to the stock signer.** Over the ideal engine and an ideal key generation, for every function in place of the hash and of
ExpandA, at most `f` corrupt among `3f + 1` holders with the coordinator, `n + 1` runs of key generation and `Q` attempts under each key, a
forger gives a forger of the stock signer with `L + 1` passes and all of `t` given, which asks for at most `Q` signatures. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N))
    (Q n L : ℕ) (B : Forger (.plain H expandA) Γ ρ), Γ.Valid → #C ≤ Γ.f → Γ.σ.delta < 1 → Generates _ Γ ρ B (n + 1) →
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (toOnline W Γ ρ C Q (guess W Γ ρ C Q n B))
  W.Pr (game W Γ ρ C Q false B) ≤ (n + 1) * (S.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299)) ∧
  W.Pr (game W Γ ρ C Q true B) ≤ (n + 1) * (S.theta ^ Q * (W.suf65 true (L + 1) B' +
    (𝔼 rho, min 1 (Q * (S.term (expandA rho) + ((L + 1) / 2 ^ 3600 + fine (expandA rho) / 2 + wide S.B (expandA rho))))) +
    Q / 2 ^ 299)) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q

open Online Fips204
open Fips204.Fixed (plain toReal advantage runsOut)
/-- **Down to FIPS 204 as written.** The same forger gives a forger of the standard with at most `Q + M` requests. -/
def AsWritten : Prop := ∀ (X : Xof) (b : Bound) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (strong : Bool) (Q n L M : ℕ)
    (B : Forger (plain X b) Γ ρ) (pre : Bytes) (solver : LowBits.Solver), Γ.Valid → #C ≤ Γ.f → Γ.σ.delta < 1 →
    Generates _ Γ ρ B (n + 1) → b.tries = L + 1 → b.ball ≤ 256 →
  let W := plain X b
  let S := Γ.setting
  let B' := toOnline W Γ ρ C Q (guess W Γ ρ C Q n B)
  let F : Fixed.Forger := toReal X b (LowBits.reduce W pre solver M (toStock W S L B'))
  let derived : ℝ :=
    - advantage X b strong false F (Q + M) + (Q + M) ^ 2 / 2 ^ 256 + matrixFails X.G b + runsOut X b strong false F
  let hidden : ℝ := LowBits.atypical W pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512
  W.Pr (game W Γ ρ C Q strong B) ≤ (n + 1) * (S.theta ^ Q * (Fixed.chance X b strong false F + derived + hidden +
    (𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S L else S.term) (matrixOf X.G b rho))) + Q / 2 ^ 299)) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + M)
/-- **At the design.** The least bounds of the standard, 814 passes, `2^38` further signatures, the design's test slots, `f ≤ 12` and
`5.14 · 2^64` attempts under each key. The forger of the standard may make more than `2^64` requests. -/
def AtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (strong : Bool) (Q n : ℕ)
    (B : Forger (plain X .least) Γ ρ) (pre : Bytes) (solver : LowBits.Solver), Γ.Valid → #C ≤ Γ.f → Γ.σ = design → Γ.f ≤ 12 →
    (Q : ℝ) ≤ 5.14 * 2 ^ 64 → Generates _ Γ ρ B (n + 1) →
  let W := plain X .least
  let S := Γ.setting
  let B' := toOnline W Γ ρ C Q (guess W Γ ρ C Q n B)
  let F : Fixed.Forger := toReal X .least (LowBits.reduce W pre solver (2 ^ 38) (toStock W S 813 B'))
  let hard : ℝ := Fixed.chance X .least strong false F - advantage X .least strong false F (Q + 2 ^ 38) + runsOut X .least strong false F
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S 813 else S.term) (matrixOf X.G .least rho))
  W.Pr (game W Γ ρ C Q strong B) ≤ 1.07 * (n + 1) * (hard + premises + 1 / 2 ^ 123)
end ExactSeeds.Robust.Keys
