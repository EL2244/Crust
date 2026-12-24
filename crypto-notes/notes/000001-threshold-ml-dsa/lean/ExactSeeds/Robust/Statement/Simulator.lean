import ExactSeeds.Robust.Statement.Protocol
import ExactSeeds.Statement.Approvals
/-! # The robust form: from the parties to the online game, and to the stock signer

The reduction runs the same parties and rules, and takes the values behind the engine from the online game, by `Protocol.simValues`. It
loses nothing. The proof of `Reduces` follows Lemma 4 of `proofs/yedoma.md` for these runs, and no claim states it on views. What an
audit tells is defined from values that have shown, and that the real audit shows no more is not claimed here.
`OneRequest`, `OneReader` and `Spent` state further parts of Lemma 2 of `proofs/exact-robust.md` as facts on each state that the game reaches.
`Robust/Statement/Completes` has the part on honest runs.

The cost of the reduction is that of the forger, of the host's tests on finite replies, of the sampler of the rule and the draws of
a batch at each spoil (no bound on the size of a batch is stated), of the predicate for messages, and of the hash calls
that `Hashes` counts. The step to the stock signer adds at most `600 L + 1442` calls of the hash for each attempt (`ExactSeeds/Statement/Carried`). The engine, tallies and
accounts are ideal, and their terms are outside the claims, as `Robust/Statement/Protocol` lists. -/
noncomputable section
namespace ExactSeeds.Robust
open Classical Finset Function Common Common.Regularity
open Protocol (simValues Sim)
open LowerBounds.Exact (fixedHash)
open scoped BigOperators

/-- The forger of the online game. It runs the forger of the protocol once, under the same parties and rules. -/
def toOnline (W : World) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (B : Forger W Γ ρ) : Online.Forger W := fun pk =>
  let up (y : W.Q) := call (R := Two W.R Online.Ask.Reply) (Sum.inl y)
  Prod.fst <$> (B pk).serve (host Γ ρ C cap up (fun x => (W.hash x).via up) pk (simValues W Γ.N ρ Γ.σ)) (State.start (Sim.empty ρ))
/-- A fact holds in each state that a program reaches against the parties, under a valid profile, a fixed hash `H`, any matrix and key,
and at most `f` corrupt holders. -/
def Always (P : (H : Bytes → Out) → (Γ : Profile) → (ρ : Rule) → Finset (Fin Γ.N) → Online.Key → State Γ (Held ρ) → Prop) : Prop :=
  ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair) (α : Type)
    (B : Prog (Empty ⊕ Ask Γ ρ) (Two (fun _ => Unit) fun _ => Answer ρ) α), Γ.Valid → #C ≤ Γ.f →
  Leaves (fun r : α × State Γ (Held ρ) => P H Γ ρ C (a, image a.2 s) r.2)
    (B.serve (host Γ ρ C cap (fun y => call (R := fun _ : Empty => Unit) y) (fixedHash H) (a, image a.2 s)
      (trueValues Γ.N ρ Γ.σ a.2 s)) (State.start (Held.empty ρ)))
/-- An honest party has entered the round of Low for the attempt `x` under the gate `y`. -/
def ReadsGate (H : Bytes → Out) {Γ : Profile} {τ : Type} (C : Finset (Fin Γ.N)) (pk : Online.Key) (st : State Γ τ) (x y : Name) : Prop :=
  ∃ j ∉ C, ∃ z ∈ (st.party j).runs, ∃ v c a g, v <+: z.view ∧ challenges (fixedHash H) pk z.req v = pure c ∧
    z.req.step (fun a => scale (c a).2 (low pk.2)) v = .low a g ∧ z.req.attempts[a]? = some x ∧ z.req.gates[g]? = some y

/-! ## The claims -/

/-- **The protocol reduces to the online game,** with no loss, for every valid profile, rule and corrupt set. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (strong : Bool) (B : Forger (.plain H expandA) Γ ρ), Γ.Valid → #C ≤ Γ.f →
  let W : World := .plain H expandA
  W.Pr (game W Γ ρ C cap strong B) ≤ W.Pr (Online.game W Γ.setting strong (toOnline W Γ ρ C cap B))
/-- The online forger starts one attempt for each attempt of a batch that goes on. -/
def Bounded : Prop := ∀ (W : World) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (B : Forger W Γ ρ),
  Online.Starts W (toOnline W Γ ρ C cap B) cap
/-- **A signed message** is admitted by the profile, and `2f + 1 - |C|` honest holders have approved it, so `f + 1` or more. -/
def Approved : Prop := Always fun _ Γ _ C _ st => ∀ m ∈ st.signed, Γ.admits m ∧ 2 * Γ.f + 1 ≤ #C + #{j ∉ C | m ∈ (st.party j).approves}
/-- **Top runs on one request only.** Two requests on which Top has run share no attempt. An attempt is settled exactly if Top has run on
a request that names it, and then on the message of this request. -/
def OneRequest : Prop := Always fun _ _ _ C _ st =>
  (∀ r r' a, Quorum C st r → Quorum C st r' → a ∈ r.attempts → a ∈ r'.attempts → r = r') ∧
    ∀ a m, st.settled a = some m ↔ ∃ r, Quorum C st r ∧ a ∈ r.attempts ∧ r.msg = m
/-- **One reader.** A gate is read for one attempt at most, and an attempt reads one gate at most. Once Shift has been read on the nonce
of an attempt, this attempt stays the newest on a kept part. Two batches that have gone on name no fresh part in
common. An honest party audits an attempt once at most. -/
def OneReader : Prop := Always fun H _ _ C pk st =>
  (∀ x y x' y', ReadsGate H C pk st x y → ReadsGate H C pk st x' y' → (x = x' ↔ y = y')) ∧
  (∀ x, st.errors x true ≠ none → ∃ y, st.owner y = some x) ∧
  (∀ (b b' : ℕ), ∀ B ∈ st.batches[b]?, ∀ B' ∈ st.batches[b']?, B.going → B'.going →
    ∀ x ∈ Protocol.partsOf B.req .fresh, x ∈ Protocol.partsOf B'.req .fresh → b = b') ∧
  ∀ j, (((st.party j).audits.flatten).map (·.name)).Nodup
/-- **What is spent stays spent, with no exception.** Once all honest online parties have sent Shift on the nonce of an attempt, no later
batch that carries its kept part has gone on. Once such a batch has gone on, each honest preparer has closed the attempt, so no place of
it runs any more. A gate that is read is spent at all honest members of a set of `2f + 1` or more. Two lists that all honest members of
their online sets have audited are equal or share no attempt. -/
def Spent : Prop := Always fun H Γ _ C pk st =>
  (∀ r w s φ a, 2 * Γ.f + 1 ≤ #r.O → Sent C st r [.tops w, .shifts s, .marks φ] → a < r.attempts.length → φ a = 0 →
    ∀ B ∈ st.batches[(r.name a).1]?, ∀ p ∈ B.req.attempts[(r.name a).2]?, st.owner p.1 = some (r.name a)) ∧
  (∀ x, ∀ B ∈ st.batches[x.1]?, B.going → x.2 < B.req.attempts.length → (∀ y, st.owner y ≠ some x) → ∀ j ∈ B.req.prep, j ∉ C →
    (st.party j).ready x = false ∧ (st.party j).joined x.1 = some false ∧ ∀ z ∈ (st.party j).runs, ∀ a : ℕ, z.req.attempts[a]? = some x →
      z.live = false ∨ ∃ φ, z.view[2]? = some (.marks φ) ∧ φ a ≠ 0) ∧
  (∀ x y, ReadsGate H C pk st x y → ∃ O : Finset (Fin Γ.N), 2 * Γ.f + 1 ≤ #O ∧ ∀ j ∈ O, j ∉ C → (st.party j).hold .gate y = .gone) ∧
  ∀ (O O' : Finset (Fin Γ.N)) l l', 2 * Γ.f + 1 ≤ #O → 2 * Γ.f + 1 ≤ #O' → (∀ j ∈ O, j ∉ C → l ∈ (st.party j).audits) →
    (∀ j ∈ O', j ∉ C → l' ∈ (st.party j).audits) → l = l' ∨ ∀ y ∈ l, ∀ y' ∈ l', y.name ≠ y'.name
/-- **Unforgeability over the ideal engine.** For every function in place of the hash and of ExpandA, a forger that corrupts at most `f`
of `3f + 1` holders and the coordinator, while `Q` attempts go on, gives a forger of the stock signer. `Q` counts all attempts of batches
that go on, also those that are spoiled or never run. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (Q L : ℕ)
    (B : Forger (.plain H expandA) Γ ρ), Γ.Valid → #C ≤ Γ.f → Γ.σ.delta < 1 →
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (toOnline W Γ ρ C Q B)
  W.Pr (game W Γ ρ C Q false B) ≤ S.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299) ∧
  W.Pr (game W Γ ρ C Q true B) ≤ S.theta ^ Q * (W.suf65 true (L + 1) B' +
    (𝔼 rho, min 1 (Q * (S.term (expandA rho) + ((L + 1) / 2 ^ 3600 + fine (expandA rho) / 2 + wide S.B (expandA rho))))) +
    Q / 2 ^ 299)
/-- The ask names a request with more than `k` attempts. -/
def long {Γ : Profile} {ρ : Rule} (k : ℕ) : Ask Γ ρ → Bool
  | .start _ r | .look r .. => k < r.attempts.length
  | _ => false
/-- Where one hash value costs one call, the reduction to the online game adds at most `2 + 2k` oracle calls for each ask, if requests name
at most `k` attempts. Under a fixed hash, where the bounds are stated, no call is counted. -/
def Hashes : Prop := ∀ (W : World) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap h n k : ℕ) (B : Forger W Γ ρ) pk,
  (∀ x, (W.hash x).Calls (fun _ => true) 1) → Approvals.Budget (long k) (B pk) h n →
  (toOnline W Γ ρ C cap B pk).Calls Sum.isLeft (h + n * (2 + 2 * k))
end ExactSeeds.Robust
