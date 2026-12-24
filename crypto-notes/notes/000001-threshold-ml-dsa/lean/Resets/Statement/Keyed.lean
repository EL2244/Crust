import Resets.Statement.Guarded
/-! # The guarded form with keys and tags

The private random functions and the echoes of `Statement/Guarded` are now made from one more random oracle. A party
hashes a secret key with the transcript to get its coins. It echoes a transcript to each other party by a tag, the hash
of a key that the two share with the transcript. The adversary calls the oracle too, and may show any tag. This costs
the chance of guessing a key or a tag. The adversary is classical. A transcript still stands where a real party holds
its hash (`Statement/Digests` hashes it), coins come from a lasting key with no seed for each session, the machines are
finitely many, and the keys come from a sound set-up. The other limits are those of the ideal form. -/
noncomputable section
namespace Resets
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O α : Type} {RO : O → Type} (P : Sessions τ O RO) (U : Headers τ) (K T : Type)

/-- The answers of an oracle whose calls end in a transcript. -/
abbrev At {Z : Type} (W : Z → Type) (N : Type) (p : Z × N) : Type := W p.1
/-- The name of a key: `(i, none)` for the coins of `i`, and `(i, some j)` for tags from `i` to `j`. -/
abbrev Slot (τ : Types) := τ.Id × Option τ.Id
/-- What the oracle gives under a key: coins or a tag. -/
abbrev Sessions.Val : Slot τ → Type | (_, none) => P.Coins | (_, some _) => T
def Sessions.val [Fintype T] [Nonempty T] : (t : Slot τ) → PMF (P.Val T t) | (_, none) => P.coins | (_, some _) => unif T
/-- A machine without its keys. It keeps the transcripts that it has echoed and the valid tags that it was shown. -/
structure Sessions.Core where
  (store : P.Store) (desk : P.Desk U) (mem : ℕ → P.Mem) (posted : Set (P.Node U)) (heard : Set (τ.Id × P.Node U))
/-- The uses of a party's keys: its coins, its tag for `j`, and the test of a tag from `j`. -/
inductive Sessions.Use | coins (n : P.Node U) | give (j : τ.Id) (n : P.Node U) | test (j : τ.Id) (n : P.Node U) (a : T)
/-- Two more orders: send the tag for `j` on a transcript that was echoed, and take a tag from `j`. -/
abbrev Sessions.Order' := P.Order U ⊕ τ.Id × P.Node U × Option T
variable {P U K T}
abbrev Sessions.Use.Ans : P.Use U T → Type | .coins _ => P.Coins | .give .. => T | .test .. => Prop
/-- One step of machine `i`. The desk works as before, and a round runs on a quorum of valid tags. -/
def Sessions.Core.act (i : τ.Id) (run : ℕ) (s : P.Core U) : Command τ ⊕ P.Order' U T →
    Prog (O ⊕ P.Use U T) (Two RO Use.Ans) (((P.Said U ⊕ T) × List (Note τ)) × P.Core U) :=
  let desk (x : Command τ ⊕ P.Order U) : Prog (O ⊕ P.Use U T) (Two RO Use.Ans) _ :=
    let (d, a, deed) := s.desk.take i run x
    match deed with
    | .none => pure ((.inl a, []), { s with desk := d })
    | .fresh p => pure ((.inl a, []), { s with desk := d, mem := update s.mem p P.fresh })
    | .clone p p' => pure ((.inl a, []), { s with desk := d, mem := update s.mem p' (s.mem p) })
    | .post n => pure ((.inl a, []), { s with desk := d, posted := insert n s.posted })
    | .run p H past X =>
      if U.quorum H ≤ #{j ∈ U.signers H | (j, H, X :: past) ∈ s.heard} then do
        let c ← call (R := Two RO Use.Ans) (.inr (.coins (H, X :: past)))
        let r ← onOracles (P.next i s.store (s.mem p) (U.number H) (X i) c)
        pure ((.inl (.ran H r.1.1), r.1.2), { s with desk := d, mem := update s.mem p r.2 })
      else pure ((.inl .refused, []), s)
  fun
  | .inl t => desk (.inl t)
  | .inr (.inl o) => desk (.inr o)
  | .inr (.inr (j, n, none)) => if n ∈ s.posted then
      (fun a => ((.inr a, []), s)) <$> call (R := Two RO Use.Ans) (.inr (.give j n)) else pure ((.inl .refused, []), s)
  | .inr (.inr (j, n, some a)) => do
    if ← call (R := Two RO Use.Ans) (.inr (.test j n a)) then
      pure ((.inl .done, []), { s with heard := insert (j, n) s.heard })
    else pure ((.inl .refused, []), s)
variable (P U K T) [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Nonempty T]
/-- The calls of the new oracle: the name of a key with a value for it, and a transcript. -/
abbrev Sessions.Point := (Slot τ × K) × P.Node U
abbrev Sessions.Both := Two RO (At (fun z : Slot τ × K => P.Val T z.1) (P.Node U))
/-- Machine `i` holds the keys that name it. -/
def holds (key : Slot τ → K) (i : τ.Id) (t : Slot τ) : K := if t.1 = i ∨ t.2 = some i then key t else default
def Sessions.first (s : P.Store) : P.Core U := ⟨s, ⟨[], fun _ => none⟩, fun _ => P.fresh, ∅, ∅⟩
/-- The keyed form. The set-up draws all keys uniformly, and no step draws anything. -/
abbrev Sessions.keyed : Scheme τ (O ⊕ P.Point U K) (P.Both U K T) where
  In := P.Order' U T
  Out := P.Said U ⊕ T
  State := P.Core U × (Slot τ → K)
  setup := do
    let r ← onOracles P.setup; let key ← sample (unif (Slot τ → K))
    pure (r.1, fun i => (P.first U (r.2 i), holds K key i), ())
  card := P.card
  given := P.given
  coins := .pure ()
  step i run x _ s := onOracles <| (fun r => (r.1, r.2, s.2)) <$> (s.1.act i run x).via fun
    | .inl o => call (R := P.Both U K T) (.inl o)
    | .inr (.coins n) => call (R := P.Both U K T) (.inr (((i, none), s.2 (i, none)), n))
    | .inr (.give j n) => call (R := P.Both U K T) (.inr (((i, some j), s.2 (i, some j)), n))
    | .inr (.test j n a) => (· = a) <$> call (R := P.Both U K T) (.inr (((j, some i), s.2 (j, some i)), n))
  ideal _ _ x := x.elim
  verify p k m s := onOracles (P.verify p k m s)
  echo := P.echo

variable {P U K T}
/-- The log without the steps on tags, on which the budget is read. -/
def untagged (w : Log (P.keyed U K T)) : Log (P.guarded U) := ⟨w.pub, w.events.filterMap fun
  | .step i r (.inl t) (.inl a) n => some (.step i r (.inl t) a n)
  | .step i r (.inr (.inl o)) (.inl a) n => some (.step i r (.inr o) a n)
  | .corrupt i => some (.corrupt i)
  | _ => none⟩
/-- The goal, reached within the budget. -/
def withinTags (win : Goal (P.keyed U K T) α) : Goal (P.keyed U K T) α := fun a g => do
  pure ((← win a g) ∧ Budget (untagged g.log))

/-! ## The reduction to the form with ideal echoes -/
/-- What the reduction keeps: desks, begun runs, echoed transcripts, valid tags, and a table for the new oracle, in which
`none` stands for a key between honest parties, which the reduction never uses. -/
structure Tags (P : Sessions τ O RO) (U : Headers τ) (K T : Type) where
  (desk : τ.Id → P.Desk U) (begun : List (τ.Id × ℕ)) (posted : Set (τ.Id × P.Node U))
  (heard : τ.Id → Set (τ.Id × P.Node U)) (table : (z : Slot τ × Option K × P.Node U) → Option (P.Val T z.1))
/-- Reads the table, and draws a value for a new point. -/
def Tags.look {Q : Type} {R : Q → Type} (b : Tags P U K T) (z : Slot τ × Option K × P.Node U) :
    Prog Q R (P.Val T z.1 × Tags P U K T) := match b.table z with
  | some v => pure (v, b)
  | none => (fun v => (v, { b with table := update b.table z (some v) })) <$> sample (P.val T z.1)
variable (C : Finset τ.Id) (key : Slot τ → K)
/-- The reduction makes the tags itself. It takes a tag between honest parties only if it gave that tag, echoes for a
corrupt party whose tag is valid, refuses a round that lacks a quorum of valid tags, and passes the other orders on. -/
def tagger : (x : Move (P.keyed U K T)) → Tags P U K T →
    Prog (Move (P.guarded U)) Move.Reply (x.Reply × Tags P U K T)
  | .oracle (.inl o), b => (·, b) <$> call (R := Move.Reply) (Move.oracle o)
  | .oracle (.inr z), b => b.look (z.1.1, some z.1.2, z.2)
  | .corrupt _, b => pure (none, b)
  | .ideal _ x, _ => x.elim
  | .step i run x, b =>
    let no : Prog (Move (P.guarded U)) Move.Reply _ := pure (some (.inl .refused, []), b)
    let pass (y : Command τ ⊕ P.Order U) (b' : Tags P U K T) := (fun r => (r.map fun a => (.inl a.1, a.2),
      { b' with desk := update b.desk i ((b.desk i).take i run y).1,
                begun := if x.isLeft then (i, run) :: b.begun else b.begun })) <$>
      call (R := Move.Reply) (Move.step (S := P.guarded U) i run y)
    let hear (j n) : Tags P U K T → Tags P U K T := fun b => { b with heard := update b.heard i (insert (j, n) (b.heard i)) }
    if i ∈ C ∨ x.isLeft ∧ (i, run) ∈ b.begun then pure (none, b) else match x with
    | .inl t => pass (.inl t) b
    | .inr (.inl o) => match ((b.desk i).take i run (.inr o)).2.2 with
      | .post n => pass (.inr o) { b with posted := insert (i, n) b.posted }
      | .run _ H past X => if U.quorum H ≤ #{j ∈ U.signers H | (j, H, X :: past) ∈ b.heard i} then pass (.inr o) b else no
      | _ => pass (.inr o) b
    | .inr (.inr (j, n, none)) => if (i, n) ∈ b.posted then
        (fun r => (some (.inr r.1, []), r.2)) <$> b.look ((i, some j), if j ∈ C then some (key (i, some j)) else none, n)
      else no
    | .inr (.inr (j, n, some a)) => if j ∈ C then do
        let r ← b.look ((j, some i), some (key (j, some i)), n)
        if r.1 = a then do
          let _ ← call (R := Move.Reply) (Move.ideal (S := P.guarded U) (some j) (.post n))
          pure (some (.inl .done, []), hear j n r.2)
        else pure (some (.inl .refused, []), r.2)
      else if b.table ((j, some i), none, n) = some a then pure (some (.inl .done, []), hear j n b) else no
def unkey (A : Adversary (P.keyed U K T) α) : Adversary (P.guarded U) α := fun (pub, st) => do
  let key ← sample (unif (Slot τ → K))
  Prod.fst <$> (A (pub, fun i => (st i).map fun s => (P.first U s.store, holds K key i))).serve (tagger C key)
    ⟨fun _ => ⟨[], fun _ => none⟩, [], ∅, fun _ => ∅, fun _ => none⟩
/-- The chance of a goal when `E` answers the protocol's oracles and the new oracle is random. -/
def keyedAdv (M : Model (P.keyed U K T)) (E : Env O RO) (win : Goal (P.keyed U K T) α)
    (A : Adversary (P.keyed U K T) α) : ℝ := E.Pr (aside (fun z : P.Point U K => P.val T z.1.1) (M.game C win A))
/-- The adversary makes at most `q` calls of the new oracle and shows at most `Q` tags. -/
def Limited (A : Adversary (P.keyed U K T) α) (q Q : ℕ) : Prop := ∀ x,
  (A x).Calls (fun | .oracle (.inr _) => true | _ => false) q ∧
  (A x).Calls (fun | .step _ _ (.inr (.inr (_, _, some _))) => true | _ => false) Q

/-- Within the budget, an attack on the keyed form with chosen strings and copies succeeds at most as often as the
reduction's attack on the plain protocol, plus the chances of guessing a key and a tag: forgery at each level and for
each way of counting, and recovery of a secret that the stores fix. The reduction costs no more than the adversary. -/
def Keyed : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (K T : Type) [Fintype τ.Id]
  [Fintype K] [Inhabited K] [Fintype T] [Nonempty T]
  (f : Committee τ → ℕ) (E : Env O RO) (C : Finset τ.Id) (q Q : ℕ), Repeats E →
  let G : Model (P.keyed U K T) := .static f; let M : Model P.plain := .static f
  let ε : ℝ := q / Fintype.card K + Q / Fintype.card T
  (∀ (A : Adversary (P.keyed U K T) (Forgery τ)) (l : Fin 5), Limited A q Q → let B := unguard C (unkey C A)
    keyedAdv C G E (withinTags (G.unapproved l)) A ≤ M.adv E C (M.unapproved l) B + ε ∧
    keyedAdv C G E (withinTags (G.unanswered l)) A ≤ M.adv E C (M.unanswered l) B + ε ∧
    keyedAdv C G E (withinTags (G.unreleased l)) A ≤ M.adv E C (M.unreleased l) B + ε) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop) (A : Adversary (P.keyed U K T) (Holding τ × β)),
    Limited A q Q → keyedAdv C G E (withinTags (G.recovered fun g => secret fun i => (g.state i).1.store)) A ≤
      M.adv E C (M.recovered fun g => secret fun i => (g.state i).1) (unguard C (unkey C A)) + ε) ∧
  ∀ (α : Type) (A : Adversary (P.keyed U K T) α), Cheap A (unguard C (unkey C A))
end Resets
