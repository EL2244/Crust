import Resets.Statement.Digests
/-! # A digest of the header as the identifier of a session

In the other forms the protocol gets the number of a header, which encodes the whole header, as the number of its session.
Here it first hashes that number to a short identifier, and works under the identifier. The hash for identifiers is one
more random oracle, apart from the hash for digests of transcripts, and the adversary calls it too. Two headers with one
identifier give two sessions under one name, and this costs a second birthday term, `(q + s)^2 / |I|`. With identifiers
and digests of one length it doubles the term of `Statement/Digests`: at the lengths and counts of that file the whole
loss is below `3.001 / 2^128` in the keyed form and below `4.001 / 2^128` in the padded form. Digests of transcripts
still hash the whole header, and the other limits are those of that file. `Witness/Named` shows that the protocol gets
the identifier, that the padded form needs a term for identifiers, and these numbers. -/
noncomputable section
namespace Resets
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O α I : Type} {RO : O → Type}

/-- The protocol's oracles, and the hash that gives identifiers. -/
abbrev Ids (RO : O → Type) (I : Type) := Two RO fun _ : ℕ => I
/-- The protocol that hashes the number of its session to an identifier, which `code` writes as a number. -/
abbrev Sessions.named (P : Sessions τ O RO) (code : I ↪ ℕ) : Sessions τ (O ⊕ ℕ) (Ids RO I) := { P with
  setup := onOracles P.setup
  next := fun i s m n x c => do
    let d ← call (R := Ids RO I) (.inr n)
    onOracles (P.next i s m (code d) x c)
  tossed := fun i s m _ x c d => by
    have := P.tossed i s m (code d) x c
    change NoDraw (onOracles (P.next i s m (code d) x c))
    generalize P.next i s m (code d) x c = p at this
    induction p with
    | ret => trivial
    | draw => exact this
    | ask _ _ ih => exact fun v => ih v (this v)
  verify := fun p k m s => onOracles (P.verify p k m s) }
variable [Fintype I] [Nonempty I]
/-- `E` answers the protocol's oracles, and the hash for identifiers is random. -/
def beside (I : Type) [Fintype I] [Nonempty I] (E : Env O RO) : Env (O ⊕ ℕ) (Ids RO I) where
  σ := (ℕ → Option I) × E.σ
  start := E.start.map (fun _ => none, ·)
  answer
    | .inl o, u => (E.answer o u.2).map fun r => (r.1, u.1, r.2)
    | .inr n, u => ((Env.random fun _ : ℕ => unif I).answer n u.1).map fun r => (r.1, r.2, u.2)
/-- The adversary makes at most `q` calls of all oracles together, and at most `s` steps of machines. -/
def Counted {S : Scheme τ O RO} (A : Adversary S α) (q s : ℕ) : Prop := ∀ x, (A x).Calls Move.isOracle q ∧ (A x).Calls isStep s

/-! ## The reduction to the protocol with exact numbers -/
variable {P : Sessions τ O RO} {code : I ↪ ℕ} (C : Finset τ.Id)
/-- The reduction draws identifiers itself. It passes a step of session `n` to the session whose number is the identifier
of `n`. -/
def renamer : (x : Move (P.named code).plain) → (ℕ → Option I) → Prog (Move P.plain) Move.Reply (x.Reply × (ℕ → Option I))
  | .oracle (.inl o), t => (·, t) <$> call (R := Move.Reply) (Move.oracle (S := P.plain) o)
  | .oracle (.inr n), t => fetch (fun _ => unif I) n t
  | .step i run x, t => if i ∈ C then pure (none, t) else do
      let r ← fetch (fun _ => unif I) run.unpair.1 t
      (·, r.2) <$> call (R := Move.Reply) (Move.step (S := P.plain) i (Nat.pair (code r.1) run.unpair.2) x)
  | .corrupt _, t => pure (none, t)
  | .ideal _ x, _ => x.elim
/-- The reduction runs the adversary once, and starts with no identifier drawn. -/
def rename (A : Adversary (P.named code).plain α) : Adversary P.plain α := fun x =>
  Prod.fst <$> (A x).serve (renamer C) fun _ => none

/-- The claim of `KeyedDigests` holds when the protocol works under identifiers from `I`, at the price of one more
birthday term. Here `q` counts the adversary's calls of all oracles, those of the protocol among them, and `s` counts
all steps of machines. The reduction attacks the plain protocol, where the network names each session. -/
def KeyedNamed : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (K T D I : Type)
  [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Nonempty T] [Fintype D] [Nonempty D] [Fintype I] [Nonempty I]
  (code : I ↪ ℕ) (f : Committee τ → ℕ) (E : Env O RO) (C : Finset τ.Id) (q s : ℕ), Repeats E →
  let S := digested D ((P.named code).keyed U K T); let G : Model S := .static f; let M : Model P.plain := .static f
  let μ (z : Slot τ × K) := (P.named code).val T z.1; let E' := beside I E
  let ε : ℝ := q / Fintype.card K + s / Fintype.card T + (q + s) ^ 2 / Fintype.card D + (q + s) ^ 2 / Fintype.card I
  (∀ (A : Adversary S (Forgery τ)) (l : Fin 5), Counted A q s → let B := rename C (unguard C (unkey C (lengthen μ A)))
    shortAdv μ G E' C (withinDigests untagged (G.unapproved l)) A ≤ M.adv E C (M.unapproved l) B + ε ∧
    shortAdv μ G E' C (withinDigests untagged (G.unanswered l)) A ≤ M.adv E C (M.unanswered l) B + ε ∧
    shortAdv μ G E' C (withinDigests untagged (G.unreleased l)) A ≤ M.adv E C (M.unreleased l) B + ε) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop) (A : Adversary S (Holding τ × β)), Counted A q s →
    shortAdv μ G E' C (withinDigests untagged (G.recovered fun g => secret fun i => (g.state i).1.store)) A ≤
      M.adv E C (M.recovered fun g => secret fun i => (g.state i).1) (rename C (unguard C (unkey C (lengthen μ A)))) + ε) ∧
  ∀ (α : Type) (A : Adversary S α), Cheap A (rename C (unguard C (unkey C (lengthen μ A))))

/-- The same for `PaddedDigests`, with the same counts: each level at approval, levels 0 to 2 at release, and recovery of
a secret that the stores fix. The rule `tell` reads the transcript and not the identifier, so it must list the releases
that a step can note under any identifier. -/
def PaddedNamed : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (K T D I : Type)
  [AddCommGroup P.Out] [AddCommGroup T] [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
  [Fintype D] [Nonempty D] [Fintype I] [Nonempty I] (code : I ↪ ℕ) (lead : U.Head → Option P.Round)
  (tell : τ.Id → P.Node U → List τ.Mark) (f : Committee τ → ℕ) (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id) (q s : ℕ),
  (∀ H, U.quorum H ≤ #(U.signers H)) → Tells (P := P.named code) tell →
  let S := digested D ((P.named code).padded U K T lead tell); let G : Model S := .static f; let M : Model P.plain := .static f
  let μ := (P.named code).value K T; let E := Env.random ν; let E' := beside I E
  let ε : ℝ := q / Fintype.card K + q / Fintype.card T + (q + s) ^ 2 / Fintype.card D + (q + s) ^ 2 / Fintype.card I
  (∀ (A : Adversary S (Forgery τ)) (l : Fin 5), Counted A q s → let B := rename C (unwrap C (unpad C (lengthen μ A)))
    shortAdv μ G E' C (withinDigests unpadded (G.unapproved l)) A ≤ M.adv E C (M.unapproved l) B + ε ∧
    (l ≤ 2 → shortAdv μ G E' C (withinDigests unpadded (G.unanswered l)) A ≤ M.adv E C (M.unanswered l) B + ε ∧
      shortAdv μ G E' C (withinDigests unpadded (G.unreleased l)) A ≤ M.adv E C (M.unreleased l) B + ε)) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop) (A : Adversary S (Holding τ × β)), Counted A q s →
    shortAdv μ G E' C (withinDigests unpadded (G.recovered fun g => secret fun i => (g.state i).1.store)) A ≤
      M.adv E C (M.recovered fun g => secret fun i => (g.state i).1) (rename C (unwrap C (unpad C (lengthen μ A)))) + ε) ∧
  ∀ (α : Type) (A : Adversary S α), Cheap A (rename C (unwrap C (unpad C (lengthen μ A))))
end Resets
