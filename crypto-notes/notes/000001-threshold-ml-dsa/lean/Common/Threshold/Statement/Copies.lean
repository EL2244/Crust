import Common.Threshold
/-! # One key to many

Independent copies of a scheme compose. Run `n` copies side by side, each with its own set-up, machines and ideal
resources, on shared hash oracles, and let the adversary attack all of them at once. A forgery under a key of one copy
gives a forgery against that copy alone, for a reduction that runs the other copies itself. So the advantage against
the copies is at most the sum of the advantages against each copy.

This covers keys whose machines share nothing. Machines that use one set of long-term keys for many shared keys are not
independent copies, and each design shows for itself what its keys cost. -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} (n : ℕ)

/-- The vocabulary of `n` copies: machines, cards, keys and tokens carry the number of their copy. -/
abbrev Types.copies (τ : Types) : Types where
  Id := Fin n × τ.Id
  Card := Fin n × τ.Card
  Pub := Fin n → τ.Pub
  Key := Fin n × τ.Key
  Msg := τ.Msg
  Sig := τ.Sig
  Label := τ.Label
  Aux := τ.Aux
  Token := Fin n × τ.Token
  Mark := τ.Mark
  Proof := τ.Proof

variable {n}
/-- A committee of copy `j`: all its parties belong to copy `j`. -/
def Committee.part (j : Fin n) (c : Committee (τ.copies n)) : Option (Committee τ) :=
  if ∀ x ∈ c.parties, x.1 = j then some ⟨c.T, c.parties.image Prod.snd, c.label⟩ else none
def Holding.part (j : Fin n) (h : Holding (τ.copies n)) : Option (Holding τ) :=
  if h.key.1 = j then (h.com.part j).map (⟨h.key.2, ·⟩) else none
def Request.part (j : Fin n) (r : Request (τ.copies n)) : Option (Request τ) := do
  let h ← r.share.part j
  if ∀ x ∈ r.signers, x.1 = j then some ⟨h, r.signers.image Prod.snd, r.msg, r.aux⟩ else none
/-- The command as copy `j` reads it, if it speaks of copy `j` alone. -/
def Command.part (j : Fin n) : Command (τ.copies n) → Option (Command τ)
  | .keygen c aux => (c.part j).map (.keygen · aux)
  | .reshare h c aux => do pure (.reshare (← h.part j) (← c.part j) aux)
  | .sign r => (r.part j).map .sign
  | .coordinate r => (r.part j).map .coordinate
  | .other aux => some (.other aux)
def Committee.tag (j : Fin n) (c : Committee τ) : Committee (τ.copies n) := ⟨c.T, c.parties.image (j, ·), c.label⟩
/-- What a machine of copy `j` announces, with the number of its copy. -/
def Note.tag (j : Fin n) : Note τ → Note (τ.copies n)
  | .key k => .key (j, k) | .erased h => .erased ⟨(j, h.key), h.com.tag j⟩ | .token x => .token (j, x)
  | .release y => .release y | .signature s => .signature s | .blame c p => .blame (j, c) p | .abort => .abort

variable (S : Scheme τ O RO)
/-- How a call of a machine of copy `j` reaches the oracles and the resources of its copy. -/
def Scheme.route (j : Fin n) : (x : O ⊕ S.Ask) → Prog (O ⊕ Fin n × S.Ask) (Two RO fun a : Fin n × S.Ask => S.Ans a.2) (Two RO S.Ans x)
  | .inl o => call (R := Two RO fun a : Fin n × S.Ask => S.Ans a.2) (.inl o)
  | .inr a => call (R := Two RO fun a : Fin n × S.Ask => S.Ans a.2) (.inr (j, a))
variable (n) in
/-- `n` independent copies of the scheme on shared oracles. A command that mixes copies is refused. -/
abbrev Scheme.copies : Scheme (τ.copies n) O RO where
  In := S.In
  Out := Option S.Out
  State := S.State
  Coins := S.Coins
  Shared := Fin n → S.Shared
  Ask := Fin n × S.Ask
  Ans x := S.Ans x.2
  setup := do
    let r ← each n fun _ => S.setup
    pure (fun j => (r j).1, fun x => (r x.1).2.1 x.2, fun j => (r j).2.2)
  card p x := (x.1, S.card (p x.1) x.2)
  given p h := ∃ h' ∈ h.part h.key.1, S.given (p h.key.1) h'
  coins := S.coins
  step x run y c s :=
    let go (y : Command τ ⊕ S.In) := (fun r => ((some r.1.1, r.1.2.map (Note.tag x.1)), r.2)) <$>
      (S.step x.2 run y c s).via (S.route x.1)
    match y with
    | .inl t => (t.part x.1).elim (pure ((none, []), s)) (go ∘ .inl)
    | .inr m => go (.inr m)
  ideal bad caller a z := (fun r => (r.1, update z a.1 r.2)) <$>
    S.ideal (fun i => bad (a.1, i)) (caller.bind fun x => if x.1 = a.1 then some x.2 else none) a.2 (z a.1)
  verify p k m s := S.verify (p k.1) k.2 m s
  echo aux c := (S.echo aux c.2).map (c.1, ·)

/-- The holding of copy `j` that a holding of the copies names, with the numbers of copies dropped. -/
def Holding.strip (h : Holding (τ.copies n)) : Holding τ := ⟨h.key.2, ⟨h.com.T, h.com.parties.image Prod.snd, h.com.label⟩⟩
def Committee.strip (c : Committee (τ.copies n)) : Committee τ := ⟨c.T, c.parties.image Prod.snd, c.label⟩

/-- What the reduction for copy `j` keeps: the set-ups, states and resources of the other copies, which it runs, the
runs that have started in all copies, and who is corrupt. -/
structure Others (S : Scheme τ O RO) (n : ℕ) where
  (pub : Fin n → τ.Pub) (state : Fin n × τ.Id → S.State) (shared : Fin n → S.Shared) (begun : List ((Fin n × τ.Id) × ℕ))
  (bad : Fin n × τ.Id → Prop)
/-- One step of a machine of another copy, run by the reduction, with its calls of resources answered on its copy. -/
def Scheme.stepAside (x : Fin n × τ.Id) (run : ℕ) (y : Command τ ⊕ S.In) (k : Others S n) :
    Prog (Move S) Move.Reply ((S.Out × List (Note τ)) × Others S n) := do
  let c ← sample S.coins
  let ((r, s), z) ← (S.step x.2 run y c (k.state x)).serve (fun
    | .inl o, z => (·, z) <$> call (R := Move.Reply) (Move.oracle o)
    | .inr a, z => (S.ideal (fun i => k.bad (x.1, i)) (some x.2) a z).via fun o => call (R := Move.Reply) (Move.oracle o))
    (k.shared x.1)
  pure (r, { k with state := update k.state x s, shared := update k.shared x.1 z })
/-- How the reduction for copy `j` answers the adversary of the copies. -/
def copyHost (j : Fin n) : (x : Move (S.copies n)) → Others S n →
    Prog (Move S) Move.Reply (x.Reply × Others S n)
  | .oracle o, k => (·, k) <$> call (R := Move.Reply) (Move.oracle o)
  | .corrupt _, k => pure (none, k)
  | .step x run y, k =>
    let tagged (r : Option (S.Out × List (Note τ))) : Option (Option S.Out × List (Note (τ.copies n))) :=
      r.map fun o => (some o.1, o.2.map (Note.tag x.1))
    let begin (c : Bool) (k : Others S n) := if c then { k with begun := (x, run) :: k.begun } else k
    if k.bad x ∨ (y.isLeft ∧ (x, run) ∈ k.begun) then pure (none, k) else
    match y, (y.getLeft?.map (Command.part x.1)) with
    | .inl _, some none => pure (none, k)
    | .inl t, _ => if x.1 = j then
        (fun r => (tagged r, begin r.isSome k)) <$> (match t.part j with
          | some t' => call (R := Move.Reply) (Move.step x.2 run (.inl t'))
          | none => pure none)
      else match t.part x.1 with
        | some t' => (fun r => (tagged (some r.1), begin true r.2)) <$> S.stepAside x run (.inl t') k
        | none => pure (none, k)
    | .inr m, _ => if x.1 = j then (fun r => (tagged r, k)) <$> call (R := Move.Reply) (Move.step x.2 run (.inr m))
      else (fun r => (tagged (some r.1), r.2)) <$> S.stepAside x run (.inr m) k
  | .ideal c a, k =>
    if ∀ x ∈ c, k.bad x then
      if a.1 = j then call (R := Move.Reply) (Move.ideal (c.bind fun x => if x.1 = j then some x.2 else none) a.2) >>=
        fun r => pure (r, k)
      else (fun r => (some r.1, { k with shared := update k.shared a.1 r.2 })) <$>
        (S.ideal (fun i => k.bad (a.1, i)) (c.bind fun x => if x.1 = a.1 then some x.2 else none) a.2 (k.shared a.1)).via
          fun o => call (R := Move.Reply) (Move.oracle o)
    else pure (none, k)
/-- The reduction for copy `j`: it sets up the other copies, gives the adversary all public parts and the states of
`C`, runs the other copies, and passes the moves of copy `j` on. -/
def single (j : Fin n) (C : Finset (Fin n × τ.Id)) (A : Adversary (S.copies n) (Forgery (τ.copies n))) :
    Adversary S (Forgery τ) := fun (p, st) => do
  let r ← (each n fun _ => S.setup).via fun o => call (R := Move.Reply) (Move.oracle o)
  let pub := update (fun i => (r i).1) j p
  let state (x : Fin n × τ.Id) := (r x.1).2.1 x.2
  let k : Others S n := ⟨pub, state, fun i => (r i).2.2, [], (· ∈ C)⟩
  let (f, _) ← (A (pub, fun x => if x ∈ C then (if x.1 = j then st x.2 else some (state x)) else none)).serve
    (copyHost S j) k
  pure ⟨f.origin.strip, f.msg, f.sig⟩

/-- The model of the copies: static corruption of `f` parties of each committee, and operators who give each machine commands
of its own copy alone. -/
def Model.ofCopies (f : Committee τ → ℕ) : Model (S.copies n) :=
  { Model.static (f ∘ Committee.strip) with allows := fun _ y _ x => ∀ t, x = .inl t → (t.part y.1).isSome }

/-- Independent copies compose: an attack on `n` copies is at most the sum of the attacks on each copy, for each level and
each way of counting, under static corruption of `f` parties of each committee. The set-up makes no oracle call, so the
reduction may run the set-ups of the copies in another order under any environment. A set-up that
hashes needs another form on random oracles, where calls in another order have the same law. This file does not state it. -/
def Copies : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (n : ℕ) (f : Committee τ → ℕ)
  (E : Env O RO) (C : Finset (Fin n × τ.Id)) (A : Adversary (S.copies n) (Forgery (τ.copies n))) (l : Fin 5),
  S.setup.Calls (fun _ => true) 0 →
  let Mn : Model (S.copies n) := Model.ofCopies S f; let M : Model S := .static f
  let Cj (j : Fin n) := (C.filter (·.1 = j)).image Prod.snd
  Mn.adv E C (Mn.unapproved l) A ≤ ∑ j, M.adv E (Cj j) (M.unapproved l) (single S j C A) ∧
  Mn.adv E C (Mn.unanswered l) A ≤ ∑ j, M.adv E (Cj j) (M.unanswered l) (single S j C A) ∧
  Mn.adv E C (Mn.unreleased l) A ≤ ∑ j, M.adv E (Cj j) (M.unreleased l) (single S j C A)
end Common.Threshold
