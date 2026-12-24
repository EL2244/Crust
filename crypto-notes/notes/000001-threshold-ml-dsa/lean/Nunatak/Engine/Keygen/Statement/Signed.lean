import Nunatak.Engine.Keygen.Statement.Bind
/-! # Key generation with signed broadcasts

The game of `Statement.Bind` takes the signature on a broadcast of round 1 as ideal: an instance is given only a broadcast that
the other honest party sent. This file states the game with a real signature scheme, and reduces it to that game.

**The game.** Each honest party draws one lasting pair of keys before all runs, and the adversary reads both public keys. Runs
and instances are those of `Statement.Bind`. In round 1 an instance forms its digest of the three public keys, the roles and the
three broadcasts of round 0 as it heard them. It signs the digest and its ciphertexts, and sends them. The adversary names the
corrupt party's public key anew for each instance. In round 2 it gives an instance any digest, ciphertexts and signature in the
other honest party's name. The instance goes on only if the signature verifies under that party's key and both digests that
it is given equal its own. An opening shows an instance's state and coins of ML-KEM, and neither the signing key nor the signer's coins.

**The keys serve other ends.** An honest party signs any string that has not the form of one of its messages of round 1. It also
signs such messages *abroad*, which means for an import or for a list of keys that lacks an honest party's key at that party's number. The adversary
plays these runs itself: it picks the list, the roles, the broadcasts and the ciphertexts, and the party forms the digest and signs.

**The notes.** When a check passes, the game notes the first run in which the other honest party had signed the message that
the instance took. If there is none, it notes the message as *forged*, and the message is *lent* if it bears a digest that was
signed abroad. The notes also hold the inputs of all digests. The adversary could keep them itself, no party reads them, and each
event below reads the notes and the adversary's result alone.

**The reductions.** `strip` is an adversary of `Statement.Bind`'s game that draws the signing keys, and forms, signs and checks
the digests itself. It names the run that signed a message in place of the message. The game below it takes the constant digest
`flat`, so that it adds no check of its own and no call. `toEuf j` is a forger against the scheme that plays the whole game with
the challenge key as party `j`'s, and outputs the first message that was forged in `j`'s name. It asks its signer nothing after it.

**The claims.** `Gated`: an instance forms pair keys or keeps a share only after its check passed. `Strips`: an event with no
forged message is at most as likely as in `Statement.Bind`'s game with `strip`. `Forges`: a forged message, with no lent one, costs one
term of EUF-CMA for each honest key. `Binds`: an instance passes its check only on the message of the one instance with which it
is paired, and that instance holds the same three keys, up to these two terms, a collision of the digest and `n² / 2^255`. How recent
the message is, `Statement.Signed.Order` says. `Birthday` bounds the collision when the digest is a random oracle that reads the keys and
the mark of an import. A digest that ignores either collides at once. For a fixed hash, no finder of collisions is written here. `Counts` counts the asks of both reductions. `Near`: each event has the same chance in both
games, up to the two terms and a collision. `Reduces` and `Realizes` are the claims of these names in `Statement.Bind`, for this game.

**Assumptions and cost.** EUF-CMA of the scheme under one key, twice, for any number of runs. The scheme is any triple of programs
that call no oracle of the game, with a verifier that draws nothing. ML-DSA-65 on fixed hash functions is one (`Witness.PlainMet`), and
the two terms are then those of its own unforgeability. `Whole.Signed.mldsa` has its keys as the bytes that the design's digest reads. A signer may give up, and the message then counts as signed. The code of the
signed messages is one to one for each sender, and need not hold the sender's number. Each forger calls its signer at most once
for each delivery and each other ask to sign. By reading, a party signs once in a run, so `n` starts would do in place of the
deliveries. At `q = 2^128` calls, `d = 2^64` and `n = 2^20` the two numbers of `Binds` and `Birthday` sum to less than `2^-214`. Each
reduction runs the adversary once and the honest code beside it. Both test whether a string has the form of a message, which is
a parse for a code with a label and an inversion for another. No claim counts steps.

**What a win means.** The guess in `Wins` is the adversary's own, and it may read the shares, so an adversary that opens nothing wins
whenever a run completes. `Reduces` is one-sided, and no claim of this file bounds a win below 1. `Whole.Signed` puts a forgery in the place of
the guess. The factor `n²` stands on every term of the byte game, and is a loss of this proof.

**Modelling choices.** An instance takes any broadcast and digest in the corrupt party's name, with no check of a signature under
the key that the adversary named, and it goes on if two of the three public keys are equal. A party that tests these stops more
often, so both choices give the adversary more. An instance stops at a signature that fails, where a caller that checks first could
wait for another message. The adversary can run the verifier itself, so this takes nothing from it. The honest parties hold
each other's true public keys. Broadcasts travel as values, and the signed bytes are any code of them that is one to one. One party is corrupt from the start. Each fresh string and
each coin of ML-KEM is a new uniform draw, and no state is copied or restored. The other choices of `Statement.Bind` hold here too.

**What is left out.** A leak of a signing key, MACs in place of signatures, and any guarantee for the runs abroad. All that
`Statement.Bind` leaves out, but for the ideal signature and the use of the signing keys abroad. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed
open Classical Finset Function Common Nunatak.Protocol
open Bind (Sent helloOf)

/-- A signature scheme whose algorithms call no oracle of the game. -/
abbrev Scheme := SigScheme Empty fun _ => Unit
variable {G : FieldQ} {κ : Kem} {Γ : Scheme} {Yb Y α : Type} {L : ℕ}

/-! ## The game -/

/-- What a party signs in round 1: its digest of the run and its ciphertexts. -/
abbrev Said (κ : Kem) := Str64 × Cts κ
/-- What heads the input of a digest: whether the run is an import, and the three public keys. -/
abbrev Head (Γ : Scheme) := Bool × (Party → Γ.PK)
/-- The input of a digest: the head, the roles and the three broadcasts of round 0. -/
abbrev Input (κ : Kem) (Γ : Scheme) := Head Γ × Roles × (Party → Hello κ)
/-- The asks of the adversary to the honest parties. -/
inductive Ask (G : FieldQ) (κ : Kem) (Γ : Scheme) (Yb : Type)
  /-- Reads the public key of honest party `i`. -/
  | key (i : Party)
  /-- Asks honest party `i` to sign a string that has not the form of one of its messages of round 1, or to sign abroad the digest
  of an input with ciphertexts. The note of run `k`, which is any run that has started, logs the input. -/
  | other (i : Party) (m : Bytes ⊕ ℕ × Input κ Γ × Cts κ)
  /-- Starts a run in the given roles: one instance of each honest party. -/
  | start (roles : Roles)
  /-- Gives the instance of honest party `i` in run `k` the input of its next round. In round 1 the input is the corrupt party's
  broadcast `bad` and public key `ik`, and `peer` in the other honest party's place. In round 2 it is `bad` with the digest `d`, and
  any message with a signature, `msg`, in the other honest party's name. In the later rounds it is the bytes `xs j` from each other
  party `j`. -/
  | deliver (k : ℕ) (i : Party) (bad : Option (Msg G κ)) (peer : Option (Hello κ)) (ik : Γ.PK) (d : Str64)
      (msg : Option (Said κ × Γ.Sig)) (xs : Party → Option Bytes)
  /-- Reads the share that the instance kept. -/
  | share (k : ℕ) (i : Party)
  /-- Reads, once the instance has kept its share, the record of the batches under its pair key `K_p` at the name `x`. -/
  | batch (k : ℕ) (i p : Party) (x : Str64)
  /-- Reads the instance's `sid` and pair key with the corrupt party, once it has formed them. -/
  | link (k : ℕ) (i : Party)
  /-- Opens the instance: shows its state and its coins of ML-KEM. -/
  | opens (k : ℕ) (i : Party)
/-- The answers: a public key; a signature; what the instance sends, with its digest and signature in round 1, or `none` if it
stops or has nothing to take; a share; a record; a `sid` with a pair key; a state with coins. -/
abbrev Ask.Reply : Ask G κ Γ Yb → Type
  | .key _ => Option Γ.PK
  | .other .. => Option Γ.Sig
  | .start _ => Unit
  | .deliver .. => Option (Sent G κ × Option (Str64 × Option Γ.Sig))
  | .share .. => Option Share
  | .batch .. => Option Yb
  | .link .. => Option (Str64 × Str32)
  | .opens .. => Option (PState G κ × (Party → κ.Coins))
/-- An adversary with a result of type `α`. -/
abbrev Adversary (G : FieldQ) (κ : Kem) (Γ : Scheme) (Yb α : Type) :=
  Prog (Call G κ ⊕ Ask G κ Γ Yb) (Two Call.Reply Ask.Reply) α
/-- The digest of the head, the roles and the three broadcasts of round 0: a program that may call the oracles. -/
abbrev Digest (G : FieldQ) (κ : Kem) (Γ : Scheme) := Head Γ → Bind.Digest G κ
/-- The digest as a random oracle: SHA3-512 at the roles and the broadcasts of round 0, with the head, written by `pt`, in the
place of party 0's broadcast of round 1. No name of a run is read at such a point, since party 1 sends one ciphertext. -/
def byOracle (pt : Head Γ → Cts κ) : Digest G κ Γ := fun ik ρ hs =>
  call (R := Call.Reply) (.sha ρ hs fun j => if j = 0 then pt ik else [])
/-- A program of the honest parties: it calls the oracles, and asks for a party's signature on a string. -/
abbrev SProg (G : FieldQ) (κ : Kem) (Γ : Scheme) := GProg G κ (Party × Bytes) fun _ => Option Γ.Sig
/-- An algorithm of the scheme, inside a program with other calls. -/
def shut {Q : Type} {R : Q → Type} (p : Prog Empty (fun _ => Unit) α) : Prog Q R α := p.via fun e => e.elim

/-- The note of a run: that of `Statement.Bind`, in which `passed` is the first run that had signed the message on which the check
passed; for each honest party, the message and signature on which its check passed if no run had signed the message, and the head
of its digest; and the inputs that were signed abroad, with their digests. -/
structure Note (κ : Kem) (Γ : Scheme) extends Bind.Note κ where
  (forged : Party → Option (Said κ × Γ.Sig)) (head : Party → Option (Head Γ)) (abroad : List (Input κ Γ × Str64))
/-- A run: the two instances, as the byte game keeps them, and the note. -/
structure Run (G : FieldQ) (κ : Kem) (Γ : Scheme) (Y : Type) where (run : Keygen.Run G κ Y) (note : Note κ Γ)
/-- The run without its forged messages. -/
def Run.base (r : Run G κ Γ Y) : Bind.Run G κ Y := ⟨r.run, r.note.toNote⟩

variable (c : Party) (code : Party → Said κ → Bytes)
/-- A value for each honest party. -/
def two {β : Type} (a b : β) : Party → β := fun i => if i = c + 1 then a else b
/-- The head is that of an import, or its list lacks the key `pk j` of an honest party `j`. -/
def Foreign (pk : Party → Γ.PK) (h : Head Γ) : Prop := h.1 ∨ ∃ j ≠ c, h.2 j ≠ pk j
/-- The ciphertexts that a message holds. -/
def ctsOf : Option (Msg G κ) → Option (Cts κ)
  | some (.cts x) => some x
  | _ => none
/-- What party `j` of the run signed in round 1. -/
def said (r : Bind.Run G κ Y) (j : Party) : Option (Said κ) :=
  (r.note.digest j).bind fun g => (ctsOf (r.run.sent 1 j (third j c))).map (g, ·)
/-- The first run in which party `j` signed the message `w`. -/
def source (s : List (Run G κ Γ Y)) (j : Party) (w : Said κ) : Option ℕ := s.findIdx? fun r => said c r.base j = some w
/-- **The check of round 2** by party `i` with the digest `own`: the corrupt party's digest `d` and the digest in `msg` both equal
its own, and the signature verifies under the other honest party's key. -/
def check (pk : Party → Γ.PK) (own : Option Str64) (i : Party) (d : Str64) :
    Option (Said κ × Γ.Sig) → Prog Empty (fun _ => Unit) Prop
  | none => pure False
  | some m => (fun v => own = some d ∧ m.1.1 = d ∧ v) <$> Γ.verify (pk (third i c)) (code (third i c) m.1) m.2
/-- The input of party `i` in round 1 or 2, or `none` if the check of round 2 fails. -/
def given (round : ℕ) (i : Party) (bad : Option (Msg G κ)) (peer : Option (Hello κ)) (msg : Option (Said κ × Γ.Sig)) (ok : Prop) :
    Option (Outbox G κ) :=
  if round = 1 then some (Wire.pairUp c i bad (peer.map .hello))
  else if ok then some (Wire.pairUp c i bad (msg.map fun m => .cts m.1.2)) else none

variable [Fintype Yb] [Nonempty Yb] (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ Γ)
/-- One delivery. In round 1 the party takes what it is given, forms its digest (`Bind.mark`, which also keeps the note) and signs.
In round 2 it takes what it is given if its check passes. The other rounds are those of the byte game. -/
def deliver (pk : Party → Γ.PK) (s : List (Run G κ Γ (Yb × Wire.Link L))) (r : Run G κ Γ (Yb × Wire.Link L)) (i : Party)
    (bad : Option (Msg G κ)) (peer : Option (Hello κ)) (ik : Γ.PK) (d : Str64) (msg : Option (Said κ × Γ.Sig))
    (xs : Party → Option Bytes) :
    SProg G κ Γ (Option (Sent G κ × Option (Str64 × Option Γ.Sig)) × Run G κ Γ (Yb × Wire.Link L)) := do
  let round := (r.run.party i).stage
  let ok ← if round = 2 then shut (check c code pk (r.note.digest i) i d msg) else pure False
  let (o, u) ← if round = 1 ∨ round = 2 then Bind.take c C nm Mac F expandA r.run i (given c round i bad peer msg ok)
    else Wire.deliver C nm Mac F c expandA .real .byRecord r.run i bad false xs
  let src := if ok then msg.bind fun m => source c s (third i c) m.1 else none
  let (o, v) ← (Bind.mark c (dg (false, update pk c ik)) (s.map Run.base) r.base i bad peer d src o u).via oracle
  let σ ← if round = 1 then (said c v i).elim (pure none) fun w => outerCall (i, code i w) else pure none
  pure (o.map fun y => (y.1, y.2.map (·, σ)),
    ⟨v.run, v.note, if ok ∧ src = none then update r.note.forged i msg else r.note.forged,
      if round = 1 then update r.note.head i (some (false, update pk c ik)) else r.note.head, r.note.abroad⟩)
/-- A read that the byte game answers. -/
def read (x : Wire.Ask G κ Yb) (s : List (Run G κ Γ (Yb × Wire.Link L))) :
    SProg G κ Γ (x.Reply × List (Run G κ Γ (Yb × Wire.Link L))) :=
  (fun y => (y.1, s)) <$> Bind.read c C nm Mac F expandA x (s.map Run.base)
/-- **The honest parties**, with the public keys `pk`. Their signatures are outer calls. -/
def host (pk : Party → Γ.PK) : (x : Call G κ ⊕ Ask G κ Γ Yb) → List (Run G κ Γ (Yb × Wire.Link L)) →
    SProg G κ Γ (Two Call.Reply Ask.Reply x × List (Run G κ Γ (Yb × Wire.Link L)))
  | .inl x, s => (·, s) <$> oracle x
  | .inr (.key i), s => pure (if i = c then none else some (pk i), s)
  | .inr (.other i (.inl m)), s => if i = c ∨ m ∈ Set.range (code i) then pure (none, s) else (·, s) <$> outerCall (i, m)
  | .inr (.other i (.inr (k, x, cts))), s => match s[k]? with
    | none => pure (none, s)
    | some r => if i = c ∨ ¬ Foreign c pk x.1 then pure (none, s) else do
      let g ← (dg x.1 x.2.1 x.2.2).via oracle
      (·, s.set k { r with note := { r.note with abroad := (x, g) :: r.note.abroad } }) <$> outerCall (i, code i (g, cts))
  | .inr (.start ρ), s => do
    pure ((), s ++ [⟨← Keygen.Run.draw ρ, ⟨ρ, fun _ => none, fun _ => none, fun _ _ => default, fun _ => none, fun _ => none,
      fun _ => false⟩, fun _ => none, fun _ => none, []⟩])
  | .inr (.deliver k i bad peer ik d msg xs), s => match s[k]? with
    | none => pure (none, s)
    | some r => if i = c ∨ (r.run.party i).done then pure (none, s) else
      (fun y => (y.1, s.set k y.2)) <$> deliver c code C nm Mac F expandA dg pk s r i bad peer ik d msg xs
  | .inr (.share k i), s => read c C nm Mac F expandA (.share k i) s
  | .inr (.batch k i p x), s => read c C nm Mac F expandA (.batch k i p x) s
  | .inr (.link k i), s => read c C nm Mac F expandA (.link k i) s
  | .inr (.opens k i), s => match s[k]? with
    | none => pure (none, s)
    | some r => if i = c then pure (none, s) else pure (some (r.run.party i, r.run.coins i),
      s.set k { r with note := { r.note with opened := update r.note.opened i true } })
/-- The honest parties' lasting pairs of keys. -/
def keys {Q : Type} {R : Q → Type} : Prog Q R (Party → Γ.PK × Γ.SK) := do pure (two c (← shut Γ.keygen) (← shut Γ.keygen))
/-- The game over the oracles: the keys are drawn, and each party signs under its own. It gives the adversary's result and
the last runs. -/
def play (B : Adversary G κ Γ Yb α) : Prog (Call G κ) Call.Reply (α × List (Run G κ Γ (Yb × Wire.Link L))) := do
  let ks ← keys c
  (B.serve (host c code C nm Mac F expandA dg fun i => (ks i).1) []).via fun
    | .inl x => call x
    | .inr (i, m) => shut (Γ.sign (ks i).2 m)
/-- **The chance of an event** of the adversary's result and the last notes, with random oracles. -/
def chance (E : α → List (Note κ Γ) → Prop) (B : Adversary G κ Γ Yb α) : ℝ :=
  (Env.random Call.law).Pr ((fun y => E y.1 (y.2.map Run.note)) <$> play c code C nm Mac F expandA dg B)

/-! ## Events -/

/-- The check of party `i` passed. -/
def Note.Passed (n : Note κ Γ) (i : Party) : Prop := (n.passed i).isSome ∨ (n.forged i).isSome
/-- Some instance passed its check on a message that the other honest party had not signed in a run of the game. -/
def Forged (N : List (Note κ Γ)) : Prop := ∃ n ∈ N, ∃ i, (n.forged i).isSome
/-- Such a message bears a digest that was signed abroad. -/
def Lent (N : List (Note κ Γ)) : Prop := ∃ n ∈ N, ∃ i f, n.forged i = some f ∧ ∃ n' ∈ N, ∃ x ∈ n'.abroad, x.2 = f.1.1
/-- An instance holds a digest that another input also has: that of an instance with another head, other roles or other
broadcasts, or an input with another head that was signed abroad. -/
def Collides (N : List (Note κ Γ)) : Prop := ∃ n ∈ N, ∃ i d, n.digest i = some d ∧ ∃ n' ∈ N,
  (∃ i', n'.digest i' = some d ∧ (n.head i, n.roles, n.heard i) ≠ (n'.head i', n'.roles, n'.heard i')) ∨
    ∃ x ∈ n'.abroad, x.2 = d ∧ n.head i ≠ some x.1.1
/-- Some instance passed its check on the message of an instance that holds another list of keys. -/
def Split (N : List (Note κ Γ)) : Prop :=
  ∃ n ∈ N, ∃ i a n', n.passed i = some a ∧ N[a]? = some n' ∧ n'.head (third i c) ≠ n.head i
/-- The notes without their forged messages, which the events of `Statement.Bind` read. -/
def bases (N : List (Note κ Γ)) : List (Bind.Note κ) := N.map Note.toNote
/-- The adversary names an instance, by its run and party, and guesses. It wins if its guess is true, the instance passed its
check, on a forged message or not, and was not opened, and no opened instance is paired with it. -/
def Wins (y : (ℕ × Party) × Prop) (N : List (Note κ Γ)) : Prop := y.2 ∧ ∃ n, N[y.1.1]? = some n ∧ n.Passed y.1.2 ∧
  ¬ n.opened y.1.2 ∧ ∀ a n', Bind.Paired c (bases N) y.1.1 y.1.2 a → N[a]? = some n' → ¬ n'.opened (third y.1.2 c)

/-! ## The reductions -/

/-- The constant digest. With it, and with `0` as the corrupt party's digest, the check of `Statement.Bind` tests only that the other honest party of the run named has answered round 1. -/
def flat : Bind.Digest G κ := Bind.byFunction fun _ _ => 0
/-- A note with each digest replaced by that constant. -/
def level (n : Bind.Note κ) : Bind.Note κ := { n with digest := fun i => (n.digest i).map fun _ => 0 }
/-- What `strip` keeps of a run: the roles, and each honest party's broadcast of round 0, digest and signed message. -/
structure Kept (κ : Kem) where
  (roles : Roles) (own : Party → Option (Hello κ)) (digest : Party → Option Str64) (said : Party → Option (Said κ))
/-- One ask of `Statement.Bind`'s game. -/
def askBind (x : Bind.Ask G κ Yb) : Bind.Adversary G κ Yb x.Reply := call (R := Two Call.Reply Bind.Ask.Reply) (.inr x)
/-- Answers the asks of this game by those of `Statement.Bind`'s, with the keys `ks`. At a delivery it runs the check, and names the
first run that signed the message, or no run. An answer with a digest is one of round 1, so it then forms the true digest and signs. -/
def layer (ks : Party → Γ.PK × Γ.SK) : (x : Call G κ ⊕ Ask G κ Γ Yb) → List (Kept κ) →
    Bind.Adversary G κ Yb (Two Call.Reply Ask.Reply x × List (Kept κ))
  | .inl x, t => (·, t) <$> call (R := Two Call.Reply Bind.Ask.Reply) (.inl x)
  | .inr (.key i), t => pure (if i = c then none else some (ks i).1, t)
  | .inr (.other i (.inl m)), t => if i = c ∨ m ∈ Set.range (code i) then pure (none, t) else (·, t) <$> shut (Γ.sign (ks i).2 m)
  | .inr (.other i (.inr (k, x, cts))), t => if t[k]?.isNone ∨ i = c ∨ ¬ Foreign c (fun j => (ks j).1) x.1 then pure (none, t) else do
    let g ← (dg x.1 x.2.1 x.2.2).via fun y => call (R := Two Call.Reply Bind.Ask.Reply) (.inl y)
    (·, t) <$> shut (Γ.sign (ks i).2 (code i (g, cts)))
  | .inr (.start ρ), t => (·, t ++ [⟨ρ, fun _ => none, fun _ => none, fun _ => none⟩]) <$> askBind (.start ρ)
  | .inr (.deliver k i bad peer ik d msg xs), t => match t[k]? with
    | none => pure (none, t)
    | some n => do
      let pk (j : Party) := (ks j).1
      let ok ← shut (check c code pk (n.digest i) i d msg)
      let src := if ok then msg.bind fun m => t.findIdx? fun n' => n'.said (third i c) = some m.1 else none
      match ← askBind (.deliver k i bad peer 0 src xs) with
      | none => pure (none, t)
      | some (o, none) =>
        pure (some (o, none), t.set k { n with own := update n.own i ((n.own i).or (helloOf ((o c).bind Sum.getLeft?))) })
      | some (o, some _) => do
        let hs (j : Party) := (if j = i then n.own i else if j = c then helloOf bad else peer).getD default
        let g ← (dg (false, update pk c ik) n.roles hs).via fun y => call (R := Two Call.Reply Bind.Ask.Reply) (.inl y)
        let w := (ctsOf ((o (third i c)).bind Sum.getLeft?)).map (g, ·)
        let σ ← w.elim (pure none) fun w => shut (Γ.sign (ks i).2 (code i w))
        pure (some (o, some (g, σ)), t.set k { n with digest := update n.digest i (some g), said := update n.said i w })
  | .inr (.share k i), t => (·, t) <$> askBind (.share k i)
  | .inr (.batch k i p x), t => (·, t) <$> askBind (.batch k i p x)
  | .inr (.link k i), t => (·, t) <$> askBind (.link k i)
  | .inr (.opens k i), t => (·, t) <$> askBind (.opens k i)
/-- **The adversary of `Statement.Bind`'s game.** It draws the signing keys and runs `B` once over `layer`. -/
def strip (B : Adversary G κ Γ Yb α) : Bind.Adversary G κ Yb α := do
  Prod.fst <$> B.serve (layer c code dg (← keys c)) []
/-- The first message in the list of runs that was forged in party `j`'s name, with its signature. -/
def forgery (j : Party) (s : List (Run G κ Γ Y)) : Option (Said κ × Γ.Sig) := s.findSome? fun r => r.note.forged (third j c)
/-- **The forger against the scheme for party `j`.** It draws the other honest party's keys and the oracles, runs `B` once, asks its
signer for party `j`'s signatures until a message is forged in `j`'s name, and outputs that message. If none is, it outputs a fixed
pair that does not depend on the key. -/
def toEuf [Nonempty Γ.Sig] (j : Party) (B : Adversary G κ Γ Yb α) : Γ.Forger (Bytes × Γ.Sig) := fun pk =>
  let R := Two (Two (fun _ : Empty => Unit) fun _ : Bytes => Option Γ.Sig) (Call.Reply (G := G) (κ := κ))
  aside Call.law do
    let k ← shut Γ.keygen
    let pks := if j = c + 1 then two c pk k.1 else two c k.1 pk
    let y ← B.serve (fun x (u : _ × Option (Said κ × Γ.Sig)) => (fun z => (z.1, z.2, u.2.or (forgery c j z.2))) <$>
      (host c code C nm Mac F expandA dg pks x u.1).via fun
        | .inl z => call (R := R) (.inr z)
        | .inr (i, m) => if i ≠ j then shut (Γ.sign k.2 m) else if u.2.isSome then pure none
          else call (R := R) (.inl (.inr m))) ([], none)
    pure (y.2.2.elim ([], Classical.arbitrary _) fun f => (code j f.1, f.2))
/-- The two terms of EUF-CMA, one for each honest party's key. -/
def forgeries [Nonempty Γ.Sig] (B : Adversary G κ Γ Yb α) : ℝ :=
  Γ.euf .closed (toEuf c code C nm Mac F expandA dg (c + 1) B) + Γ.euf .closed (toEuf c code C nm Mac F expandA dg (c + 2) B)
/-- The premises on the scheme and the code: the verifier draws nothing, and the code is one to one for each sender. -/
def Plain (Γ : Scheme) (code : Party → Said κ → Bytes) : Prop :=
  (∀ pk m σ, NoDraw (Γ.verify pk m σ)) ∧ ∀ j, Injective (code j)

/-! ## The claims -/

/-- **Keys come after the check.** On all draws and answers, an instance that has answered round 2, and so holds pair keys, or
that keeps a share has passed its check. -/
def Gated : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (α : Type) (B : Adversary G κ Γ Yb α),
    Plain Γ code → Leaves (fun y => ∀ r ∈ y.2, ∀ i, 3 ≤ (r.run.party i).stage ∨ (r.run.party i).kept.isSome → r.note.Passed i)
      (play c code C nm Mac F expandA dg B)
/-- **Without a forged message, the game is that of `Statement.Bind`.** For every digest, adversary and event `E` that reads no value
of a digest, the chance of `E` with no forged message is at most the chance of `E` for `strip` in that game with the constant
digest. The claim rests on no assumption of hardness. -/
def Strips : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (α : Type)
    (E : α → List (Bind.Note κ) → Prop) (B : Adversary G κ Γ Yb α), Plain Γ code →
    chance c code C nm Mac F expandA dg (fun y N => E y ((bases N).map level) ∧ ¬ Forged N) B ≤
      Bind.chance c C nm Mac F expandA flat E (strip c code dg B)
/-- **A forged message is a forgery.** For every digest and adversary, an instance passes its check on a message that the other
honest party had not signed, with no such message lent, with chance at most the sum of the advantages of `toEuf` against the two
honest keys. -/
def Forges : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) [Nonempty Γ.Sig] (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (α : Type) (B : Adversary G κ Γ Yb α),
    Plain Γ code → chance c code C nm Mac F expandA dg (fun _ N => Forged N ∧ ¬ Lent N) B ≤ forgeries c code C nm Mac F expandA dg B
/-- **The check binds.** For every digest and every adversary that starts at most `n` runs and opens any instances, an instance
passes its check on a forged message, on the message of an instance other than its one and only pair, or on that of an instance
with another list of keys, at most as often as the two forgers win, plus the chance of a collision of the digest, plus `n² / 2^255`. -/
def Binds : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) [Nonempty Γ.Sig] (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (α : Type) (B : Adversary G κ Γ Yb α)
    (n : ℕ), Plain Γ code → B.Calls (fun x => x matches .inr (.start _)) n →
    chance c code C nm Mac F expandA dg (fun _ N => Forged N ∨ Bind.Unbound c (bases N) ∨ Split c N) B ≤
      forgeries c code C nm Mac F expandA dg B + chance c code C nm Mac F expandA dg (fun _ => Collides) B +
        n ^ 2 / 2 ^ 255
/-- **Collisions are rare under a random oracle**: at most `(q + 301 d)² / 2^512` for an adversary with at most `d` deliveries and other
asks to sign, and `q` classical calls of the oracles, if the heads are written one to one. -/
def Birthday : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes) (pt : Head Γ → Cts κ) (α : Type)
    (B : Adversary G κ Γ Yb α) (d q : ℕ), Plain Γ code → Injective pt →
    B.Calls (fun x => x matches .inr (.deliver ..) | .inr (.other ..)) d → B.Calls Sum.isLeft q →
    chance c code C nm Mac F expandA (byOracle pt) (fun _ => Collides) B ≤ (q + 301 * d) ^ 2 / 2 ^ 512
/-- **The counts.** If the digest makes at most one call, `strip` makes no more starts than the adversary, and for `d` deliveries
and other asks to sign it makes at most `d` deliveries and `d` more calls of the oracles. Each forger calls its signer at most `d`
times. It leaves out the reads, and steps. -/
def Counts : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) [Nonempty Γ.Sig] (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (α : Type) (B : Adversary G κ Γ Yb α),
    (∀ n, B.Calls (fun x => x matches .inr (.start _)) n → (strip c code dg B).Calls (fun x => x matches .inr (.start _)) n) ∧
    (∀ d q, (∀ ik ρ hs, (dg ik ρ hs).Calls (fun _ => true) 1) →
      B.Calls (fun x => x matches .inr (.deliver ..) | .inr (.other ..)) d → B.Calls Sum.isLeft q → (strip c code dg B).Calls (fun x => x matches .inr (.deliver ..)) d ∧
        (strip c code dg B).Calls Sum.isLeft (q + d)) ∧
    ∀ m j pk, B.Calls (fun x => x matches .inr (.deliver ..) | .inr (.other ..)) m →
      (toEuf c code C nm Mac F expandA dg j B pk).Calls Sum.isRight m
/-- **A win on a named instance is a win in the byte game.** For every digest and every adversary that starts at most `n` runs, the
chance of `Wins` is at most the sum, over the `n²` pairs, of the chance of `Bind.onePair` on `strip` in the byte game, plus the terms
of `Binds`. It leaves out what the guess means: that is the adversary's, which may hold the batches, signing and the test of a
forgery. -/
def Reduces : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) [Nonempty Γ.Sig] (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ)
    (B : Adversary G κ Γ Yb ((ℕ × Party) × Prop)) (n : ℕ), Plain Γ code → B.Calls (fun x => x matches .inr (.start _)) n →
    chance c code C nm Mac F expandA dg (Wins c) B ≤
      ∑ k₁ ∈ range n, ∑ k₂ ∈ range n, Wire.realPr C nm Mac F c expandA
        (Bind.onePair c C nm Mac F expandA flat (Bind.pair c k₁ k₂) (Bind.within (Bind.pair c k₁ k₂) (strip c code dg B))) +
      forgeries c code C nm Mac F expandA dg B + chance c code C nm Mac F expandA dg (fun _ => Collides) B +
        n ^ 2 / 2 ^ 255
/-- **The two games are near.** For every digest, adversary and event `E` that reads no value of a digest, the chance of `E` differs
from its chance for `strip` in `Statement.Bind`'s game by at most the two terms of EUF-CMA and the chance of a collision. -/
def Near : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) [Nonempty Γ.Sig] (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (α : Type)
    (E : α → List (Bind.Note κ) → Prop) (B : Adversary G κ Γ Yb α), Plain Γ code →
    |chance c code C nm Mac F expandA dg (fun y N => E y ((bases N).map level)) B -
        Bind.chance c C nm Mac F expandA flat E (strip c code dg B)| ≤
      forgeries c code C nm Mac F expandA dg B + chance c code C nm Mac F expandA dg (fun _ => Collides) B
/-- **A clean pair realizes the ideal key generation.** This is `Bind.Realizes` for this game. For every digest of at most one call, pair
`K` and adversary with at most `d` deliveries and other asks to sign and `q` calls of the oracles, the chance that the guess is true and
the pair is clean differs from the chance of `Bind.onePair` on `strip` in the ideal game by at most the terms of one run, the two terms
of EUF-CMA and the chance of a collision. It leaves out what `Bind.Realizes` leaves out. -/
def Realizes : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) [Nonempty Γ.Sig] (Yr Yb : Type) [Fintype Yr] [Nonempty Yr] [Fintype Yb] [Nonempty Yb]
    (rd : Yr → Yb) (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
    (F : Str32 → Name → (Yr × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes)
    (dg : Digest G κ Γ) (B : Adversary G κ Γ Yb Prop) (K : Party → ℕ) (d q : ℕ), 2 ^ 16 < Fintype.card G.E → Plain Γ code →
    (∀ ik ρ hs, (dg ik ρ hs).Calls (fun _ => true) 1) → B.Calls (fun x => x matches .inr (.deliver ..) | .inr (.other ..)) d →
    B.Calls Sum.isLeft q →
    let F' := Wire.readBy rd F
    let A := Wire.through rd (Bind.onePair c C nm Mac F' expandA flat K (strip c code dg B))
    |chance c code C nm Mac F' expandA dg (fun g N => g ∧ Bind.Clean c (bases N) K) B -
        idealPr F c expandA (Wire.toLink C nm Mac F c A)| ≤ Bind.loss c C nm Mac F expandA A (d + 2) (q + 302 * d) +
      forgeries c code C nm Mac F' expandA dg B + chance c code C nm Mac F' expandA dg (fun _ => Collides) B

end Nunatak.Engine.Keygen.Signed
