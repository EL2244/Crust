import Resets.Statement.Padded
/-! # Digests in the place of transcripts

In `Statement/Keyed` and `Statement/Padded` a party gives whole transcripts to the hashes for coins, tags and pads. Here
it first hashes the transcript to a digest, and gives the digest to these hashes. The hash for digests is one more
random oracle, which the adversary calls too. This costs a birthday term, for two transcripts with one digest and for a
digest that was named before it was drawn.

*What is hashed.* A digest is the hash of the whole transcript in one call: the header, and the input of each machine in
each round. So a party gets all inputs of a round in full, and it keeps the rounds that it has seen, which are public.
Two shorter forms are left out: a chain of hashes from round to round, and digests of the other parties' inputs in the
place of these inputs. The hash takes the transcript itself, which stands for an encoding of headers and rounds with no
collisions. The number of a session is no digest here. The protocol still gets the number of the header, which encodes
the whole header, and `Statement/Named` hashes it.

*Lengths.* The set `D` of digests is a parameter, and the term is `(q + s)^2 / |D|`, with no factor of one half. Take
digests of 48 bytes, keys and tags of 32 bytes, `q = 2^128` calls and `s = 2^70` steps. Then the whole loss is below
`2.001 / 2^128` in the keyed form and below `3.001 / 2^128` in the padded form. The term reaches 1 at `q = 2^192`. With
digests of 32 bytes it is above 1 at the same counts, and the claims say nothing. `Witness/Digests` checks these numbers.

The other limits are those of the two forms. `Witness/Digests` shows that each form needs a term for digests. It does
not show that the term must be a square. -/
noncomputable section
namespace Resets
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O α Z N : Type} {RO : O → Type} {W : Z → Type} (D : Type)

/-- The new oracles: the same one at digests, and the hash that gives digests. -/
abbrev Short (W : Z → Type) (N D : Type) := Two (At W D) fun _ : N => D
/-- A call at a transcript becomes a call at its digest. -/
def shorten : (x : O ⊕ Z × N) → Prog (O ⊕ (Z × D ⊕ N)) (Two RO (Short W N D)) (Two RO (At W N) x)
  | .inl o => call (R := Two RO (Short W N D)) (.inl o)
  | .inr (z, n) => do
    let d ← call (R := Two RO (Short W N D)) (.inr (.inr n))
    call (R := Two RO (Short W N D)) (.inr (.inl (z, d)))
/-- The scheme with digests. -/
abbrev digested (S : Scheme τ (O ⊕ Z × N) (Two RO (At W N))) : Scheme τ (O ⊕ (Z × D ⊕ N)) (Two RO (Short W N D)) := { S with
  setup := S.setup.via (shorten D)
  step := fun i run x c s => (S.step i run x c s).via fun
    | .inl y => onOracles (shorten D y)
    | .inr a => call (R := Two (Two RO (Short W N D)) S.Ans) (.inr a)
  ideal := fun bad c x z => (S.ideal bad c x z).via (shorten D)
  verify := fun p k m s => (S.verify p k m s).via (shorten D) }

variable {D} {S : Scheme τ (O ⊕ Z × N) (Two RO (At W N))}
/-- The same log, in the words of the scheme with transcripts. -/
def long (w : Log (digested D S)) : Log S := ⟨w.pub, w.events.map fun
  | .step i r x a n => .step i r x a n
  | .corrupt i => .corrupt i⟩
/-- The goal, reached within the budget, which `read` finds in the log. -/
def withinDigests {P : Sessions τ O RO} {U : Headers τ} (read : Log S → Log (P.guarded U)) (win : Goal (digested D S) α) :
    Goal (digested D S) α := fun a g => do pure ((← win a g) ∧ Budget (read (long g.log)))
/-- The adversary makes at most `q` calls of the new oracles together (digests, coins, tags and pads), and at most `s`
steps of machines. Each order counts as a step. A round of one party among `m` signers takes up to `2 m + 2` steps in
the keyed form (offer, `m` tags sent, `m` tags shown, run) and `m + 1` in the padded form. -/
def Capped (A : Adversary (digested D S) α) (q s : ℕ) : Prop := ∀ x,
  (A x).Calls (fun | .oracle (.inr _) => true | _ => false) q ∧ (A x).Calls isStep s
variable [Fintype D] [Nonempty D] (μ : (z : Z) → PMF (W z))
/-- The values of the new oracles: those of the old oracle at a digest, and uniform digests. -/
def short : (x : Z × D ⊕ N) → PMF (Short W N D x) | .inl p => μ p.1 | .inr _ => unif D
/-- The chance of a goal when `E` answers the protocol's oracles and the new oracles are random. -/
def shortAdv (M : Model (digested D S)) (E : Env O RO) (C : Finset τ.Id) (win : Goal (digested D S) α)
    (A : Adversary (digested D S) α) : ℝ := E.Pr (aside (short μ) (M.game C win A))

/-! ## The reduction to the form with transcripts -/
/-- What the reduction keeps: the digests that it gave, and its answers at digests that it did not give. -/
structure Names (W : Z → Type) (N D : Type) where (shown : N → Option D) (table : (p : Z × D) → Option (W p.1))
/-- The reduction draws digests itself. At a digest that it gave it calls the oracle at the transcript, which it finds
in its own table of at most `q` digests. -/
def namer : (x : Move (digested D S)) → Names W N D → Prog (Move S) Move.Reply (x.Reply × Names W N D)
  | .oracle (.inl o), b => (·, b) <$> call (R := Move.Reply) (Move.oracle (S := S) (.inl o))
  | .oracle (.inr (.inr n)), b => (fun r => (r.1, { b with shown := r.2 })) <$> fetch (fun _ => unif D) n b.shown
  | .oracle (.inr (.inl (z, d))), b => if h : ∃ n, b.shown n = some d then
      (·, b) <$> call (R := Move.Reply) (Move.oracle (S := S) (.inr (z, h.choose)))
    else (fun r => (r.1, { b with table := r.2 })) <$> fetch (fun p => μ p.1) (z, d) b.table
  | .step i run x, b => (·, b) <$> call (R := Move.Reply) (Move.step (S := S) i run x)
  | .corrupt i, b => (·, b) <$> call (R := Move.Reply) (Move.corrupt (S := S) i)
  | .ideal c x, b => (·, b) <$> call (R := Move.Reply) (Move.ideal (S := S) c x)
/-- The reduction runs the adversary once, and starts with empty tables. -/
def lengthen (A : Adversary (digested D S) α) : Adversary S α := fun x =>
  Prod.fst <$> (A x).serve (namer μ) ⟨fun _ => none, fun _ => none⟩

/-- The claim of `Keyed` holds with digests, at the price of the birthday term: forgery at each level and for each way
of counting, and recovery of a secret that the stores fix. Here `q` counts the adversary's calls of the hash for digests
and of the keyed oracle, and `s` counts all steps of machines, so it bounds the number of tags that the adversary shows. -/
def KeyedDigests : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (K T D : Type)
  [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Nonempty T] [Fintype D] [Nonempty D]
  (f : Committee τ → ℕ) (E : Env O RO) (C : Finset τ.Id) (q s : ℕ), Repeats E →
  let S := digested D (P.keyed U K T); let G : Model S := .static f; let M : Model P.plain := .static f
  let μ (z : Slot τ × K) := P.val T z.1
  let ε : ℝ := q / Fintype.card K + s / Fintype.card T + (q + s) ^ 2 / Fintype.card D
  (∀ (A : Adversary S (Forgery τ)) (l : Fin 5), Capped A q s → let B := unguard C (unkey C (lengthen μ A))
    shortAdv μ G E C (withinDigests untagged (G.unapproved l)) A ≤ M.adv E C (M.unapproved l) B + ε ∧
    shortAdv μ G E C (withinDigests untagged (G.unanswered l)) A ≤ M.adv E C (M.unanswered l) B + ε ∧
    shortAdv μ G E C (withinDigests untagged (G.unreleased l)) A ≤ M.adv E C (M.unreleased l) B + ε) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop) (A : Adversary S (Holding τ × β)), Capped A q s →
    shortAdv μ G E C (withinDigests untagged (G.recovered fun g => secret fun i => (g.state i).1.store)) A ≤
      M.adv E C (M.recovered fun g => secret fun i => (g.state i).1) (unguard C (unkey C (lengthen μ A))) + ε) ∧
  ∀ (α : Type) (A : Adversary S α), Cheap A (unguard C (unkey C (lengthen μ A)))

/-- The claim of `Padded` holds with digests, at the price of the birthday term: forgery counted at approval at each
level, forgery counted at release at levels 0 to 2 alone, and recovery of a secret that the stores fix. Here `q` counts
the adversary's calls of the hash for digests, of the keyed oracle and of the hash for pads, and `s` counts all steps of
machines. -/
def PaddedDigests : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (K T D : Type)
  [AddCommGroup P.Out] [AddCommGroup T] [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
  [Fintype D] [Nonempty D] (lead : U.Head → Option P.Round) (tell : τ.Id → P.Node U → List τ.Mark) (f : Committee τ → ℕ)
  (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id) (q s : ℕ), (∀ H, U.quorum H ≤ #(U.signers H)) → Tells tell →
  let S := digested D (P.padded U K T lead tell); let G : Model S := .static f; let M : Model P.plain := .static f
  let μ := P.value K T; let E := Env.random ν
  let ε : ℝ := q / Fintype.card K + q / Fintype.card T + (q + s) ^ 2 / Fintype.card D
  (∀ (A : Adversary S (Forgery τ)) (l : Fin 5), Capped A q s → let B := unwrap C (unpad C (lengthen μ A))
    shortAdv μ G E C (withinDigests unpadded (G.unapproved l)) A ≤ M.adv E C (M.unapproved l) B + ε ∧
    (l ≤ 2 → shortAdv μ G E C (withinDigests unpadded (G.unanswered l)) A ≤ M.adv E C (M.unanswered l) B + ε ∧
      shortAdv μ G E C (withinDigests unpadded (G.unreleased l)) A ≤ M.adv E C (M.unreleased l) B + ε)) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop) (A : Adversary S (Holding τ × β)), Capped A q s →
    shortAdv μ G E C (withinDigests unpadded (G.recovered fun g => secret fun i => (g.state i).1.store)) A ≤
      M.adv E C (M.recovered fun g => secret fun i => (g.state i).1) (unwrap C (unpad C (lengthen μ A))) + ε) ∧
  ∀ (α : Type) (A : Adversary S α), Cheap A (unwrap C (unpad C (lengthen μ A)))
end Resets
