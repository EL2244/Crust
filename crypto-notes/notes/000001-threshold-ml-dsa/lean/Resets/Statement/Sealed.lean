import Resets.Statement.Guarded
/-! # The guarded form with seals

A party need not wait for the echoes. It runs a round at once and sends its message under a seal, which opens when a
quorum has echoed the transcript. A copied process can so run on many false transcripts, and nobody sees what it
computes there. The claim is that of the waiting form: forgery and recovery of a secret succeed no more often than
against the plain protocol.

*The seal is ideal.* The message stays with its sender, and the sender's own step opens it. The message and the notes of
the round appear at that step, so a release counts when the message can be read. To realize this form, a seal must hide
the message until a quorum of the signers has echoed that exact transcript, and must open the rounds of a party in
order. The order costs the adversary nothing: an honest party that echoed a round has echoed the round before, and a
corrupt party echoes at will. Nothing in this tree realizes this seal for each quorum. `Statement/Padded` makes a
different one from keys: it opens for whoever holds the tags of all other signers, and a release counts when the sealed
message leaves. So opening on a smaller quorum, and counting at the opening, rest on the ideal seal alone.

The oracles are random, which covers fixed functions as point masses, and a party's private random function is a part of
one more oracle that the adversary calls for corrupt parties alone. The other limits are those of the waiting form.
`Witness/Sealing` shows that the claim fails without its budget, and with a seal that opens on no echo. -/
noncomputable section
namespace Resets
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O α : Type} {RO : O → Type} (P : Sessions τ O RO) (U : Headers τ)

/-- A machine keeps what it has sealed, and the game marks what was opened. -/
structure Sessions.Sealer where
  (store : P.Store) (desk : P.Desk U) (mem : ℕ → P.Mem) (vault : P.Node U → Option (P.Out × List (Note τ)))
  (opened : Set (P.Node U))
/-- The protocol's oracles, and the coins of each party at each transcript. -/
abbrev Sessions.Wide := Two RO fun _ : τ.Id × P.Node U => P.Coins
/-- A seal opens on a quorum of echoes, after the seal of the round before. A header may fix the inputs of the first round
(`lead`): that round then opens with no echo, whatever the quorum, and no other first round opens. So a header that
parties refuse has a quorum above its number of signers and fixes no first round. -/
def Ready (lead : U.Head → Option P.Round) (H : U.Head) (X : P.Round) (past : List P.Round) (heard : ℕ) (before : Prop) : Prop :=
  past = [] ∧ lead H = some X ∨ U.quorum H ≤ heard ∧ (past = [] ∧ lead H = none ∨ before)
variable (lead : U.Head → Option P.Round)
abbrev Sessions.sealed : Scheme τ (O ⊕ τ.Id × P.Node U) (P.Wide U) where
  In := P.Order U ⊕ P.Node U
  Out := P.Said U
  State := P.Sealer U
  Shared := Set (τ.Id × P.Node U)
  Ask := P.Echo U
  Ans := Echo.Ans
  setup := (fun r => (r.1, fun i => ⟨r.2 i, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none, ∅⟩, ∅)) <$>
    onOracles P.setup
  card := P.card
  given := P.given
  coins := .pure ()
  step i run x _ s :=
    let desk (x : Command τ ⊕ P.Order U) : Prog _ (Two (P.Wide U) Echo.Ans) _ :=
      let (d, a, deed) := s.desk.take i run x
      match deed with
      | .none => pure ((a, []), { s with desk := d })
      | .fresh p => pure ((a, []), { s with desk := d, mem := update s.mem p P.fresh })
      | .clone p p' => pure ((a, []), { s with desk := d, mem := update s.mem p' (s.mem p) })
      | .post n => do
        let _ ← call (R := Two (P.Wide U) Echo.Ans) (.inr (.post n))
        pure ((a, []), { s with desk := d })
      | .run p H past X => onOracles do
        let c ← call (R := P.Wide U) (.inr (i, H, X :: past))
        let r ← onOracles (P.next i s.store (s.mem p) (U.number H) (X i) c)
        pure ((a, []), { s with desk := d, mem := update s.mem p r.2, vault := update s.vault (H, X :: past) (some r.1) })
    match x with
    | .inl t => desk (.inl t)
    | .inr (.inl o) => desk (.inr o)
    | .inr (.inr (_, [])) => pure ((.refused, []), s)
    | .inr (.inr (H, X :: past)) => do
      let k ← call (R := Two (P.Wide U) Echo.Ans) (.inr (.heard (H, X :: past)))
      pure <| match s.vault (H, X :: past) with
        | some y => if (X i).1 = run ∧ Ready P U lead H X past k ((H, past) ∈ s.opened) then
            ((.ran H y.1, y.2), { s with opened := insert (H, X :: past) s.opened }) else ((.refused, []), s)
        | none => ((.refused, []), s)
  ideal _ caller x z := pure (x.serve caller z)
  verify p k m s := onOracles (P.verify p k m s)
  echo := P.echo

variable {P U lead}
/-- The log in the words of the waiting form, on which the budget is read: an opening stands for the run of a round. -/
def unsealed (w : Log (P.sealed U lead)) : Log (P.guarded U) := ⟨w.pub, w.events.map fun
  | .step i r x a n => .step i r (x.map id (·.elim id fun _ => .go 0)) a n
  | .corrupt i => .corrupt i⟩
/-- The goal, reached within the budget. -/
def withinSeals (win : Goal (P.sealed U lead) α) : Goal (P.sealed U lead) α := fun a g => do
  pure ((← win a g) ∧ Budget (unsealed g.log))

/-- What the reduction keeps: the books of the waiting form, the transcripts at which a party has sealed a message, those
of them that wait for the plain protocol, and the coins of corrupt parties. -/
structure Seals (P : Sessions τ O RO) (U : Headers τ) extends Books P U where
  (done : Set (τ.Id × P.Node U)) (waiting : List (τ.Id × P.Node U)) (coins : τ.Id × P.Node U → Option P.Coins)
/-- An order to the desk of party `i`. -/
def Seals.take (b : Seals P U) (i : τ.Id) (run : ℕ) (y : Command τ ⊕ P.Order U) : P.Said U × Seals P U :=
  let (d, a, deed) := (b.desk i).take i run y
  let b' := { b with desk := update b.desk i d, begun := if y.isLeft then (i, run) :: b.begun else b.begun }
  (a, match deed with
    | .post n => { b' with echoed := insert (i, n) b.echoed }
    | .run _ H past X => { b' with done := insert (i, H, X :: past) b.done, waiting := (i, H, X :: past) :: b.waiting }
    | _ => b')
variable (C : Finset τ.Id)
/-- The reduction computes nothing when a message is sealed. When a seal opens for the first time, it passes the input
to the plain protocol. -/
def opener : (x : Move (P.sealed U lead)) → Seals P U → Prog (Move P.plain) Move.Reply (x.Reply × Seals P U)
  | .oracle (.inl o), b => (·, b) <$> call (R := Move.Reply) (Move.oracle o)
  | .oracle (.inr z), b => match b.coins z with
    | some c => pure (c, b)
    | none => (fun c => (c, { b with coins := update b.coins z (some c) })) <$> sample P.coins
  | .corrupt _, b => pure (none, b)
  | .ideal c x, b => pure <| if ∀ i ∈ c, i ∈ C then
      (some (x.serve c b.echoed).1, { b with echoed := (x.serve c b.echoed).2 }) else (none, b)
  | .step i run x, b =>
    if i ∈ C ∨ x.isLeft ∧ (i, run) ∈ b.begun then pure (none, b) else match x with
    | .inl t => pure ((b.take i run (.inl t)).map (fun a => some (a, [])) id)
    | .inr (.inl o) => pure ((b.take i run (.inr o)).map (fun a => some (a, [])) id)
    | .inr (.inr (_, [])) => pure (some (.refused, []), b)
    | .inr (.inr (H, X :: past)) =>
      if (i, H, X :: past) ∈ b.done ∧ (X i).1 = run ∧
          Ready P U lead H X past #{j ∈ U.signers H | (j, H, X :: past) ∈ b.echoed} (b.sent (i, H, past) ≠ none) then
        match b.sent (i, H, X :: past) with
        | some y => pure (some (.ran H y.1, y.2), b)
        | none => if (i, H, X :: past) ∈ b.waiting then (fun r => (r.map fun y => (.ran H y.1, y.2),
            { b with sent := update b.sent (i, H, X :: past) r, waiting := b.waiting.erase (i, H, X :: past) })) <$>
            call (R := Move.Reply) (Move.step i (Nat.pair (U.number H) (X i).1) (X i).2) else pure (some (.refused, []), b)
      else pure (some (.refused, []), b)
def unwrap (A : Adversary (P.sealed U lead) α) : Adversary P.plain α := fun (pub, st) =>
  Prod.fst <$> (A (pub, fun i => (st i).map fun s => ⟨s.1, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none, ∅⟩)).serve
    (opener C) ⟨⟨fun _ => ⟨[], fun _ => none⟩, [], ∅, fun _ => none⟩, ∅, [], fun _ => none⟩

/-- The adversary reads the coins of corrupt parties alone. -/
def Blind (A : Adversary (P.sealed U lead) α) : Prop :=
  ∀ x, (A x).Calls (fun | .oracle (.inr z) => z.1 ∉ C | _ => false) 0

/-- Within the budget, an attack on the sealed form with chosen strings and copies succeeds no more often than the
reduction's attack on the plain protocol with neither: forgery at each level and for each way of counting, and recovery
of a secret that the stores fix. The reduction costs no more than the adversary, and openings do not count among its
steps. -/
def Sealed : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ)
  (lead : U.Head → Option P.Round) (f : Committee τ → ℕ) (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id),
  let G : Model (P.sealed U lead) := .static f; let M : Model P.plain := .static f
  let E : Env _ (P.Wide U) := .random fun | .inl x => ν x | .inr _ => P.coins
  (∀ (A : Adversary (P.sealed U lead) (Forgery τ)) (l : Fin 5), Blind C A →
    G.adv E C (withinSeals (G.unapproved l)) A ≤ M.adv (.random ν) C (M.unapproved l) (unwrap C A) ∧
    G.adv E C (withinSeals (G.unanswered l)) A ≤ M.adv (.random ν) C (M.unanswered l) (unwrap C A) ∧
    G.adv E C (withinSeals (G.unreleased l)) A ≤ M.adv (.random ν) C (M.unreleased l) (unwrap C A)) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop) (A : Adversary (P.sealed U lead) (Holding τ × β)),
    Blind C A → G.adv E C (withinSeals (G.recovered fun g => secret fun i => (g.state i).store)) A ≤
      M.adv (.random ν) C (M.recovered fun g => secret fun i => (g.state i).1) (unwrap C A)) ∧
  ∀ (α : Type) (A : Adversary (P.sealed U lead) α), Cheap A (unwrap C A) ∧
    ∀ n, (∀ x, (A x).Calls (fun | .step _ _ (.inr (.inl _)) => true | _ => false) n) → ∀ x, (unwrap C A x).Calls isStep n
end Resets
