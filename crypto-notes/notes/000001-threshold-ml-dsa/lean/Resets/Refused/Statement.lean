import Resets.Statement.Named
import Common.Threshold.Refused.Statement.Deaf
/-! # Copies and bad sources: commands to reshare that a protocol does not read

The claims of Resets/Statement carry a goal from a compiled form to the plain protocol, and both goals count only while the
key is protected. A command to reshare is logged, so the adversary can end the protection by commands: one to one member
at level 0 and for recovery, and above level 0 commands to members that reach the threshold with the corrupt ones. The
compiled forms read such a command (it is armed and enters transcripts), so the swap of
Common/Threshold/Refused/Statement/Deaf does not apply to them. Here each goal is read, on both sides, on the log in
which each command to reshare names a void committee. On that log a key is protected exactly if it was born and the model
bears the corrupt parties of its first committee, and its line is that committee (SwapPlain). The reductions, the terms,
the budgets and the premises are those of the claims as they stand (static corruption, classical adversaries, no rule on
steps). The clauses on the cost of the reductions stand in Resets/Statement and are not repeated.

Two routes tie a right side to the game as it stands. If the steps of the plain protocol do not read the threshold or the
parties of the old committee (Unread), the swap goes below the reduction (Below, and Composed for the guarded form). If no
header fits a command to reshare, the reduction of the guarded form passes none on, whatever the protocol reads
(Unfitted, which also serves the keyed forms whose reductions end in unguard, and is not stated for the others). Outside these routes no claim here ties the right sides. Cheap counts
steps and calls alone, and other caps need Refused.swap_counts. Majority Moulin in sessions meets Unread
(MoulinMajority/Sessions/Refused/Compiled).

The claims suit protocols with no resharing. For a protocol that moves keys, if a header fits the command, an honest move
counts as a forgery on this log, both sides can be 1, and no bound follows. A key is still lost if its committee has more
corrupt parties than the model bears. The budgets read the log as it is, so a command that a copied process runs in a
session still counts against the budget (in the sealed form once a seal of the session opens), also if the protocol ignores it, and can end the count in this way
(Refused/Witness). Containment is not restated. -/
noncomputable section
namespace Resets.Refused
open Classical Finset Function Common Common.Threshold

/-- Resets.Guarded, with each goal read on the log with voided commands on both sides. -/
def Guarded : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ)
  (f : Committee τ → ℕ) (E : Env O RO) (C : Finset τ.Id), Repeats E →
  let G : Model (P.guarded U) := .static f; let M : Model P.plain := .static f
  (∀ (A : Adversary (P.guarded U) (Forgery τ)) (l : Fin 5),
    G.adv E C (within (G.unapproved l).voided) A ≤ M.adv E C (M.unapproved l).voided (unguard C A) ∧
    G.adv E C (within (G.unanswered l).voided) A ≤ M.adv E C (M.unanswered l).voided (unguard C A) ∧
    G.adv E C (within (G.unreleased l).voided) A ≤ M.adv E C (M.unreleased l).voided (unguard C A)) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop) (A : Adversary (P.guarded U) (Holding τ × β)),
    G.adv E C (within (G.recovered fun g => secret fun i => (g.state i).store).voided) A ≤
      M.adv E C (M.recovered fun g => secret fun i => (g.state i).1).voided (unguard C A))
/-- Resets.Keyed, with each goal read on the log with voided commands on both sides. -/
def Keyed : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (K T : Type) [Fintype τ.Id]
  [Fintype K] [Inhabited K] [Fintype T] [Nonempty T]
  (f : Committee τ → ℕ) (E : Env O RO) (C : Finset τ.Id) (q Q : ℕ), Repeats E →
  let G : Model (P.keyed U K T) := .static f; let M : Model P.plain := .static f
  let ε : ℝ := q / Fintype.card K + Q / Fintype.card T
  (∀ (A : Adversary (P.keyed U K T) (Forgery τ)) (l : Fin 5), Limited A q Q → let B := unguard C (unkey C A)
    keyedAdv C G E (withinTags (G.unapproved l).voided) A ≤ M.adv E C (M.unapproved l).voided B + ε ∧
    keyedAdv C G E (withinTags (G.unanswered l).voided) A ≤ M.adv E C (M.unanswered l).voided B + ε ∧
    keyedAdv C G E (withinTags (G.unreleased l).voided) A ≤ M.adv E C (M.unreleased l).voided B + ε) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop) (A : Adversary (P.keyed U K T) (Holding τ × β)),
    Limited A q Q → keyedAdv C G E (withinTags (G.recovered fun g => secret fun i => (g.state i).1.store).voided) A ≤
      M.adv E C (M.recovered fun g => secret fun i => (g.state i).1).voided (unguard C (unkey C A)) + ε)
/-- Resets.Sealed, with each goal read on the log with voided commands on both sides. -/
def Sealed : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ)
  (lead : U.Head → Option P.Round) (f : Committee τ → ℕ) (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id),
  let G : Model (P.sealed U lead) := .static f; let M : Model P.plain := .static f
  let E : Env _ (P.Wide U) := .random fun | .inl x => ν x | .inr _ => P.coins
  (∀ (A : Adversary (P.sealed U lead) (Forgery τ)) (l : Fin 5), Blind C A →
    G.adv E C (withinSeals (G.unapproved l).voided) A ≤ M.adv (.random ν) C (M.unapproved l).voided (unwrap C A) ∧
    G.adv E C (withinSeals (G.unanswered l).voided) A ≤ M.adv (.random ν) C (M.unanswered l).voided (unwrap C A) ∧
    G.adv E C (withinSeals (G.unreleased l).voided) A ≤ M.adv (.random ν) C (M.unreleased l).voided (unwrap C A)) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop) (A : Adversary (P.sealed U lead) (Holding τ × β)),
    Blind C A → G.adv E C (withinSeals (G.recovered fun g => secret fun i => (g.state i).store).voided) A ≤
      M.adv (.random ν) C (M.recovered fun g => secret fun i => (g.state i).1).voided (unwrap C A))
/-- Resets.Padded, with each goal read on the log with voided commands on both sides. -/
def Padded : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (K T : Type)
  [AddCommGroup P.Out] [AddCommGroup T] [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
  (lead : U.Head → Option P.Round) (tell : τ.Id → P.Node U → List τ.Mark) (f : Committee τ → ℕ)
  (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id) (q q' : ℕ), (∀ H, U.quorum H ≤ #(U.signers H)) → Tells tell →
  let G : Model (P.padded U K T lead tell) := .static f; let M : Model P.plain := .static f
  let ε : ℝ := q / Fintype.card K + q' / Fintype.card T
  (∀ (A : Adversary (P.padded U K T lead tell) (Forgery τ)) (l : Fin 5), Bounded A q q' → let B := unwrap C (unpad C A)
    paddedAdv C G ν (withinPads (G.unapproved l).voided) A ≤ M.adv (.random ν) C (M.unapproved l).voided B + ε ∧
    (l ≤ 2 → paddedAdv C G ν (withinPads (G.unanswered l).voided) A ≤ M.adv (.random ν) C (M.unanswered l).voided B + ε ∧
      paddedAdv C G ν (withinPads (G.unreleased l).voided) A ≤ M.adv (.random ν) C (M.unreleased l).voided B + ε)) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop)
    (A : Adversary (P.padded U K T lead tell) (Holding τ × β)), Bounded A q q' →
    paddedAdv C G ν (withinPads (G.recovered fun g => secret fun i => (g.state i).1.store).voided) A ≤
      M.adv (.random ν) C (M.recovered fun g => secret fun i => (g.state i).1).voided (unwrap C (unpad C A)) + ε)
/-- Resets.KeyedDigests, with each goal read on the log with voided commands on both sides. -/
def KeyedDigests : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (K T D : Type)
  [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Nonempty T] [Fintype D] [Nonempty D]
  (f : Committee τ → ℕ) (E : Env O RO) (C : Finset τ.Id) (q s : ℕ), Repeats E →
  let S := digested D (P.keyed U K T); let G : Model S := .static f; let M : Model P.plain := .static f
  let μ (z : Slot τ × K) := P.val T z.1
  let ε : ℝ := q / Fintype.card K + s / Fintype.card T + (q + s) ^ 2 / Fintype.card D
  (∀ (A : Adversary S (Forgery τ)) (l : Fin 5), Capped A q s → let B := unguard C (unkey C (lengthen μ A))
    shortAdv μ G E C (withinDigests untagged (G.unapproved l).voided) A ≤ M.adv E C (M.unapproved l).voided B + ε ∧
    shortAdv μ G E C (withinDigests untagged (G.unanswered l).voided) A ≤ M.adv E C (M.unanswered l).voided B + ε ∧
    shortAdv μ G E C (withinDigests untagged (G.unreleased l).voided) A ≤ M.adv E C (M.unreleased l).voided B + ε) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop) (A : Adversary S (Holding τ × β)), Capped A q s →
    shortAdv μ G E C (withinDigests untagged (G.recovered fun g => secret fun i => (g.state i).1.store).voided) A ≤
      M.adv E C (M.recovered fun g => secret fun i => (g.state i).1).voided (unguard C (unkey C (lengthen μ A))) + ε)
/-- Resets.PaddedDigests, with each goal read on the log with voided commands on both sides. -/
def PaddedDigests : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (K T D : Type)
  [AddCommGroup P.Out] [AddCommGroup T] [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
  [Fintype D] [Nonempty D] (lead : U.Head → Option P.Round) (tell : τ.Id → P.Node U → List τ.Mark) (f : Committee τ → ℕ)
  (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id) (q s : ℕ), (∀ H, U.quorum H ≤ #(U.signers H)) → Tells tell →
  let S := digested D (P.padded U K T lead tell); let G : Model S := .static f; let M : Model P.plain := .static f
  let μ := P.value K T; let E := Env.random ν
  let ε : ℝ := q / Fintype.card K + q / Fintype.card T + (q + s) ^ 2 / Fintype.card D
  (∀ (A : Adversary S (Forgery τ)) (l : Fin 5), Capped A q s → let B := unwrap C (unpad C (lengthen μ A))
    shortAdv μ G E C (withinDigests unpadded (G.unapproved l).voided) A ≤ M.adv E C (M.unapproved l).voided B + ε ∧
    (l ≤ 2 → shortAdv μ G E C (withinDigests unpadded (G.unanswered l).voided) A ≤ M.adv E C (M.unanswered l).voided B + ε ∧
      shortAdv μ G E C (withinDigests unpadded (G.unreleased l).voided) A ≤ M.adv E C (M.unreleased l).voided B + ε)) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop) (A : Adversary S (Holding τ × β)), Capped A q s →
    shortAdv μ G E C (withinDigests unpadded (G.recovered fun g => secret fun i => (g.state i).1.store).voided) A ≤
      M.adv E C (M.recovered fun g => secret fun i => (g.state i).1).voided (unwrap C (unpad C (lengthen μ A))) + ε)
/-- Resets.KeyedNamed, with each goal read on the log with voided commands on both sides. -/
def KeyedNamed : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (K T D I : Type)
  [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Nonempty T] [Fintype D] [Nonempty D] [Fintype I] [Nonempty I]
  (code : I ↪ ℕ) (f : Committee τ → ℕ) (E : Env O RO) (C : Finset τ.Id) (q s : ℕ), Repeats E →
  let S := digested D ((P.named code).keyed U K T); let G : Model S := .static f; let M : Model P.plain := .static f
  let μ (z : Slot τ × K) := (P.named code).val T z.1; let E' := beside I E
  let ε : ℝ := q / Fintype.card K + s / Fintype.card T + (q + s) ^ 2 / Fintype.card D + (q + s) ^ 2 / Fintype.card I
  (∀ (A : Adversary S (Forgery τ)) (l : Fin 5), Counted A q s → let B := rename C (unguard C (unkey C (lengthen μ A)))
    shortAdv μ G E' C (withinDigests untagged (G.unapproved l).voided) A ≤ M.adv E C (M.unapproved l).voided B + ε ∧
    shortAdv μ G E' C (withinDigests untagged (G.unanswered l).voided) A ≤ M.adv E C (M.unanswered l).voided B + ε ∧
    shortAdv μ G E' C (withinDigests untagged (G.unreleased l).voided) A ≤ M.adv E C (M.unreleased l).voided B + ε) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop) (A : Adversary S (Holding τ × β)), Counted A q s →
    shortAdv μ G E' C (withinDigests untagged (G.recovered fun g => secret fun i => (g.state i).1.store).voided) A ≤
      M.adv E C (M.recovered fun g => secret fun i => (g.state i).1).voided (rename C (unguard C (unkey C (lengthen μ A)))) + ε)
/-- Resets.PaddedNamed, with each goal read on the log with voided commands on both sides. -/
def PaddedNamed : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (K T D I : Type)
  [AddCommGroup P.Out] [AddCommGroup T] [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
  [Fintype D] [Nonempty D] [Fintype I] [Nonempty I] (code : I ↪ ℕ) (lead : U.Head → Option P.Round)
  (tell : τ.Id → P.Node U → List τ.Mark) (f : Committee τ → ℕ) (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id) (q s : ℕ),
  (∀ H, U.quorum H ≤ #(U.signers H)) → Tells (P := P.named code) tell →
  let S := digested D ((P.named code).padded U K T lead tell); let G : Model S := .static f; let M : Model P.plain := .static f
  let μ := (P.named code).value K T; let E := Env.random ν; let E' := beside I E
  let ε : ℝ := q / Fintype.card K + q / Fintype.card T + (q + s) ^ 2 / Fintype.card D + (q + s) ^ 2 / Fintype.card I
  (∀ (A : Adversary S (Forgery τ)) (l : Fin 5), Counted A q s → let B := rename C (unwrap C (unpad C (lengthen μ A)))
    shortAdv μ G E' C (withinDigests unpadded (G.unapproved l).voided) A ≤ M.adv E C (M.unapproved l).voided B + ε ∧
    (l ≤ 2 → shortAdv μ G E' C (withinDigests unpadded (G.unanswered l).voided) A ≤ M.adv E C (M.unanswered l).voided B + ε ∧
      shortAdv μ G E' C (withinDigests unpadded (G.unreleased l).voided) A ≤ M.adv E C (M.unreleased l).voided B + ε)) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop) (A : Adversary S (Holding τ × β)), Counted A q s →
    shortAdv μ G E' C (withinDigests unpadded (G.recovered fun g => secret fun i => (g.state i).1.store).voided) A ≤
      M.adv E C (M.recovered fun g => secret fun i => (g.state i).1).voided (rename C (unwrap C (unpad C (lengthen μ A)))) + ε)

/-- The steps do not read the threshold or the parties of the old committee of a command to reshare. They may still act on
the command, and a protocol that hands its key over on it meets this condition and has no bound in the game as it stands
at the adversary behind the swap. -/
def Unread {τ : Types} {O : Type} {RO : O → Type} (P : Sessions τ O RO) : Prop :=
  ∀ i s m n k x c, P.next i s m n (k, voided (S := P.plain) x) c = P.next i s m n (k, x) c
/-- **The swap goes below the reductions.** For such a protocol, each right side above is the chance in the game as it
stands of the same reduction behind the swap, which adds no step and no call. -/
def Below : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (P : Sessions τ O RO) (f : Committee τ → ℕ) (E : Env O RO) C
  (win : Goal P.plain α) (B : Adversary P.plain α), Unread P → let M : Model P.plain := .static f
  M.adv E C win.voided B = M.adv E C win (P.plain.swap.run B) ∧ Cheap B (P.plain.swap.run B)
/-- **The two steps joined**, for the guarded form and forgery counted at approval. -/
def Composed : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (f : Committee τ → ℕ)
  (E : Env O RO) (C : Finset τ.Id) (A : Adversary (P.guarded U) (Forgery τ)) (l : Fin 5), Repeats E → Unread P →
  let G : Model (P.guarded U) := .static f; let M : Model P.plain := .static f; let B := P.plain.swap.run (unguard C A)
  G.adv E C (within (G.unapproved l).voided) A ≤ M.adv E C (M.unapproved l) B ∧ Cheap A B
/-- **If no header fits a command to reshare**, each right side of Guarded is the chance in the game as it stands of the
reduction itself. -/
def Unfitted : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (f : Committee τ → ℕ)
  (E : Env O RO) C (win : Goal P.plain α) (A : Adversary (P.guarded U) α), (∀ H h new aux, ¬ U.fits H (.reshare h new aux)) →
  let M : Model P.plain := .static f
  M.adv E C win.voided (unguard C A) = M.adv E C win (unguard C A)
/-- The chance of each goal is at most the chance of the goal on the log with voided commands. -/
def Above {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S)
    (chance : {α : Type} → Goal S α → Adversary S α → ℝ) : Prop :=
  (∀ A l, chance (M.unapproved l) A ≤ chance (M.unapproved l).voided A ∧
    chance (M.unanswered l) A ≤ chance (M.unanswered l).voided A ∧ chance (M.unreleased l) A ≤ chance (M.unreleased l).voided A) ∧
  ∀ (β : Type) (secret : (τ.Id → S.State) → Holding τ → β → Prop) A,
    chance (M.recovered fun g => secret g.state) A ≤ chance (M.recovered fun g => secret g.state).voided A
/-- **The left sides are stricter**: in each compiled form, within its budget, each adversary wins them at least as often
as the goals of the claims as they stand. -/
def Stricter : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (f : Committee τ → ℕ)
  (C : Finset τ.Id),
  (∀ E, Above (.static f) fun win A => (Model.static f : Model (P.guarded U)).adv E C (within win) A) ∧
  (∀ lead E, Above (.static f) fun win A => (Model.static f : Model (P.sealed U lead)).adv E C (withinSeals win) A) ∧
  (∀ (K T : Type) [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Nonempty T] E,
    Above (.static f) fun win A => keyedAdv (P := P) (U := U) (K := K) (T := T) C (.static f) E (withinTags win) A) ∧
  (∀ (K T : Type) [AddCommGroup P.Out] [AddCommGroup T] [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
    lead tell ν, Above (.static f) fun win A =>
      paddedAdv (P := P) (U := U) (K := K) (T := T) (lead := lead) (tell := tell) C (.static f) ν (withinPads win) A) ∧
  ∀ (Z N D : Type) (W : Z → Type) [Fintype D] [Nonempty D] (S : Scheme τ (O ⊕ Z × N) (Two RO (At W N))) μ E
    (read : Log S → Log (P.guarded U)),
    Above (.static f) fun win A => shortAdv (D := D) μ (.static f) E C (withinDigests read win) A
end Resets.Refused
