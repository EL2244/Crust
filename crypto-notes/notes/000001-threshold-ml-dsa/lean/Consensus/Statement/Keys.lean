import Consensus.Statement.Format
/-! # Many keys under adaptive corruption

The secret keys of all honest validators lie in one store. It draws keys, signs and hands a key out on request. The
reduction `forger` plants the key of a single-key unforgeability game at one place of the store. -/
noncomputable section
namespace Consensus
open Common Classical

/-- A program that calls nothing. -/
abbrev Closed := Prog Empty fun _ => Unit
/-- The probability of an event in a closed game. -/
abbrev chance (p : Closed Prop) : ℝ := Env.closed.Pr p

variable (S : Suite) (n : ℕ) {α : Type}
/-- The suite's signature scheme, for the games of `Common.Hardness`. -/
def Suite.scheme : SigScheme Empty fun _ => Unit where
  PK := Bytes
  SK := Bytes
  Sig := Bytes
  keygen := sample S.keygen
  sign sk m := sample (S.sign sk m)
  verify pk m sig := pure (S.verify pk m sig)
abbrev Suite.Forger := S.scheme.Forger (Bytes × Bytes)
/-- The advantage of a forger against one key (EUF-CMA). -/
abbrev Suite.euf (B : S.Forger) : ℝ := S.scheme.euf .closed B
/-- The success of a finder of collisions of the hash. -/
abbrev Suite.coll (C : Closed ((Bytes × Bytes) × (Bytes × Bytes))) : ℝ := collision .closed (fun x => pure (S.hash x.1 x.2)) C

/-- Calls to the store. `shown` tells it of a signature that an honest party checks. It changes nothing in the game and
lets the reduction see a forgery when it comes. -/
inductive KeyCall
  | draw | sign (i : ℕ) (msg : Bytes) | leak (i : ℕ) | shown (pk msg sig : Bytes)
abbrev Keyed := Prog KeyCall fun _ => Option Bytes
/-- The key pairs in the order of their drawing, and the calls so far, the newest first. -/
abbrev Store := List (Bytes × Bytes) × List KeyCall

/-- The store, which draws at most n keys. -/
def store : (c : KeyCall) → Store → Closed (Option Bytes × Store)
  | .draw, (ks, log) =>
    if ks.length < n then (fun k => (some k.1, ks ++ [k], .draw :: log)) <$> sample S.keygen else pure (none, ks, log)
  | .sign i m, (ks, log) => match ks[i]? with
    | some k => (·, ks, .sign i m :: log) <$> sample (S.sign k.2 m)
    | none => pure (none, ks, log)
  | .leak i, (ks, log) => match ks[i]? with
    | some k => pure (some k.2, ks, .leak i :: log)
    | none => pure (none, ks, log)
  | .shown pk m sig, (ks, log) => pure (none, ks, .shown pk m sig :: log)
/-- A signature was shown that verifies under key i, before that key had signed the message or had leaked. -/
def Forged (i : ℕ) (s : Store) : Prop := ∃ pk sk m sig before, s.1[i]? = some (pk, sk) ∧
  .shown pk m sig :: before <:+ s.2 ∧ S.verify pk m sig ∧ .sign i m ∉ before ∧ .leak i ∉ before

/-- The state of the reduction: the key pairs, the messages sent to its own signer, and the forgery once it is found. -/
abbrev Planted := List (Bytes × Bytes) × List Bytes × Option (Bytes × Bytes)
/-- The store with the challenge key pk at place i. It keeps the first forgery under pk and asks its signer nothing
after that. -/
def planted (i : ℕ) (pk : Bytes) :
    (c : KeyCall) → Planted → Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Option Bytes) (Option Bytes × Planted)
  | .draw, (ks, asked, found) =>
    if ks.length < n then
      (fun k => (some k.1, ks ++ [k], asked, found)) <$> if ks.length = i then pure (pk, []) else sample S.keygen
    else pure (none, ks, asked, found)
  | .sign j m, (ks, asked, found) => match ks[j]? with
    | some k =>
      if j ≠ i then (·, ks, asked, found) <$> sample (S.sign k.2 m)
      else if found = none then (·, ks, m :: asked, found) <$> call (Sum.inr m) else pure (none, ks, asked, found)
    | none => pure (none, ks, asked, found)
  | .leak j, (ks, asked, found) => pure (ks[j]?.map (·.2), ks, asked, found)
  | .shown pk' m sig, (ks, asked, found) =>
    pure (none, ks, asked, if found = none ∧ pk' = pk ∧ S.verify pk m sig ∧ m ∉ asked then some (m, sig) else found)
/-- The forger runs p once on the store with the planted key, and outputs what it found. -/
def forger (i : ℕ) (p : Keyed α) : S.Forger := fun pk =>
  (fun r => r.2.2.2.getD ([], [])) <$> p.serve (planted S n i pk) ([], [], none)

/-- A forgery under key i of the store is a forgery in the single-key game. So a forgery under any of n keys, with
adaptive corruption, costs a factor n at most. -/
def ManyKeys : Prop := ∀ (S : Suite) (n i : ℕ) (α : Type) (p : Keyed α),
  chance ((fun r => Forged S i r.2) <$> p.serve (store S n) ([], [])) ≤ S.euf (forger S n i p)

end Consensus
