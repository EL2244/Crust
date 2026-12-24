import Gyre.Keyed.Statement.Provider
/-! # Signatures and link keys for many records, as one service

A party has one identity key and draws a link key for each purpose. Link keys lie in *slots*, which honest parties take in turn. Each
slot has two *links* from each *seat*, a place in a committee: one for dealings and one for gifts. Any other encapsulation is made at its first use
and kept. The real service answers with a signature scheme and a KEM. In the ideal service a signature of an honest party passes only on a text
that it signed, and a link carries a uniform key. The claim holds for every program over these calls.

One refusal is ideal in both services: `wrap` refuses the key of a slot that is not yet shown. No party can make that test, and no term prices a
guess of such a key. The claim does not count calls. A forger asks for a signature, and a distinguisher for a decapsulation, at most as often as the
program calls `sign` or `decaps`. -/
noncomputable section
namespace Gyre.Records
open Common Classical Finset
open Gyre.Keyed (Key Nil closed)
open scoped BigOperators

/-- The primitives, the number of link keys that honest parties draw in all, and the number of seats in a committee. -/
structure Primitives extends Keyed.Primitives where (slots seats : ℕ)
abbrev Slot (π : Primitives) := Fin π.slots
/-- The chance that two link keys are equal. -/
def Primitives.clash (π : Primitives) : ℝ := Env.closed.Pr do
  let a ← π.kem.keygen; let b ← π.kem.keygen
  pure (a.1 = b.1)
/-- A sender of a link: one of `n` seats, for dealings or for gifts. -/
abbrev Tag (n : ℕ) := Fin (n * 2)
def tag {n : ℕ} (i : Fin n) (gift : Bool) : Tag n := finProdFinEquiv (i, if gift then 1 else 0)

variable {n : ℕ} (π : Primitives) (C : Finset (Fin n))
/-- `key` shows the key of a slot. `link t b` gives the one encapsulation of the sender `t` to slot `b`, and `wrap a ek` that of the holder of slot
`a` to any other key. A key that is not yet shown cannot be named there. -/
inductive Service (n : ℕ) (π : Primitives)
  | enrol (i : Fin n) (vk : π.sig.PK) | sign (i : Fin n) (m : Bytes) | verify (i : Fin n) (m : Bytes) (s : π.sig.Sig)
  | key (b : Slot π) | link (t : Tag π.seats) (b : Slot π) | wrap (a : Slot π) (ek : π.kem.EK) | decaps (b : Slot π) (c : π.kem.CT)
abbrev Service.Reply {π : Primitives} : Service n π → Type
  | .enrol .. => Unit | .sign .. => Option π.sig.Sig | .verify .. => Prop | .key .. => π.kem.EK
  | .link .. | .wrap .. => Option (π.kem.CT × Key) | .decaps .. => Key
/-- The identity keys, the keys of the slots, the links and one uniform key for each link. Identity keys of corrupt parties are not used. -/
structure Seeds (n : ℕ) (π : Primitives) where
  (id : Fin n → π.sig.PK × π.sig.SK) (kem : Slot π → π.kem.EK × π.kem.DK)
  (link : Tag π.seats → Slot π → π.kem.CT × Key) (uniform : Tag π.seats → Slot π → Key)
def seeds : Prog Empty Nil (Seeds n π) := do
  let id ← each n fun _ => π.sig.keygen; let kem ← each π.slots fun _ => π.kem.keygen
  let link ← each (π.seats * 2) fun _ => each π.slots fun b => π.kem.encaps (kem b).1
  pure ⟨id, kem, link, ← sample (unif _)⟩
abbrev Public (n : ℕ) (π : Primitives) := Fin n → π.sig.PK
def Seeds.public {π : Primitives} (z : Seeds n π) : Public n π := fun i => (z.id i).1
/-- The enrolled keys, the signed texts, the slots that are shown and the other encapsulations. -/
structure Book (n : ℕ) (π : Primitives) where
  (enrolled : Fin n → Option π.sig.PK) (signed : List (Fin n × Bytes)) (shown : List (Slot π))
  (wraps : List ((Slot π × π.kem.EK) × π.kem.CT × Key))
variable {π}
/-- The uniform key for the ciphertext of a link to slot `b`, if links are ideal. -/
def uniformKey (S : Prop) (z : Seeds n π) (b : Slot π) (c : π.kem.CT) : Option Key :=
  ((List.finRange (π.seats * 2)).find? fun t => S ∧ (z.link t b).1 = c).map (z.uniform · b)
/-- The service. `logs` makes signatures ideal, and `S` gives links uniform keys. `signer` and `opener` stand for the secret keys. -/
def serveWith {Q : Type} {R : Q → Type} (logs S : Prop) (z : Seeds n π)
    (signer : Fin n → Bytes → Prog Q R (Option π.sig.Sig)) (opener : Slot π → π.kem.CT → Prog Q R Key) :
    (x : Service n π) → Book n π → Prog Q R (x.Reply × Book n π)
  | .enrol i vk, b => pure ((), if i ∈ C ∧ b.enrolled i = none then { b with enrolled := Function.update b.enrolled i (some vk) } else b)
  | .sign i m, b => if i ∈ C then pure (none, b) else (·, { b with signed := (i, m) :: b.signed }) <$> signer i m
  | .verify i m s, b => pure (if i ∈ C then ∃ k ∈ b.enrolled i, π.checks k m s
      else π.checks (z.id i).1 m s ∧ (logs → (i, m) ∈ b.signed), b)
  | .key a, b => pure ((z.kem a).1, { b with shown := a :: b.shown })
  | .link t a, b => pure (some ((z.link t a).1, (uniformKey S z a (z.link t a).1).getD (z.link t a).2), b)
  | .wrap a ek, b => if ∃ c ∉ b.shown, (z.kem c).1 = ek then pure (none, b) else match b.wraps.find? (·.1 = (a, ek)) with
    | some y => pure (some y.2, b)
    | none => (fun y => (some y, { b with wraps := ((a, ek), y) :: b.wraps })) <$> closed (π.kem.encaps ek)
  | .decaps a c, b => (·, b) <$> (uniformKey S z a c).elim (opener a c) pure
/-- The service on its own secret keys. -/
def service {Q : Type} {R : Q → Type} (logs S : Prop) (z : Seeds n π) :=
  serveWith (Q := Q) (R := R) C logs S z (fun i m => closed (π.sig.sign (z.id i).2 m)) fun b c => pure (π.opens (z.kem b).2 c)
def Book.empty : Book n π := ⟨fun _ => none, [], [], []⟩
/-- A program over the service, which gets the identity keys. -/
abbrev Client (n : ℕ) (π : Primitives) := Public n π → Prog (Service n π) Service.Reply Prop
/-- The chance that the client returns true, with the real or the ideal service. -/
def chance (ideal : Prop) (B : Client n π) : ℝ := Env.closed.Pr do
  let z ← seeds π
  Prod.fst <$> (B z.public).serve (service C ideal ideal z) .empty

/-! ## The solvers -/
/-- The forger for party `i`. It plants the key, and returns the first valid signature on a text that was not signed.
From then on it asks for no signature. -/
def forger [Inhabited π.sig.Sig] (B : Client n π) (i : Fin n) : π.sig.Forger (Bytes × π.sig.Sig) := fun vk => do
  let z₀ ← closed (seeds π)
  let z := { z₀ with id := Function.update z₀.id i (vk, (z₀.id i).2) }
  let ask (m : Bytes) := call (R := Two Nil fun _ => Option π.sig.Sig) (Sum.inr m)
  let h (done : Bool) := serveWith C True False z
    (fun j m => if j ≠ i then closed (π.sig.sign (z.id j).2 m) else if done then pure none else ask m)
    fun b c => pure (π.opens (z.kem b).2 c)
  let r ← (B z.public).serve (fun x (s : Book n π × Option (Bytes × π.sig.Sig)) => (fun y => (y.1, y.2, s.2 <|> match x with
    | .verify j m t => if j = i ∧ π.checks vk m t ∧ (i, m) ∉ s.1.signed then some (m, t) else none
    | _ => none)) <$> h s.2.isSome x s.1) (.empty, none)
  pure (r.2.2.getD ([], default))
/-- The distinguisher for the link from `t` to slot `l`. Earlier links carry uniform keys, and this one the challenge. -/
def distinguisher (B : Client n π) (t : Tag π.seats) (l : Slot π) (x : π.kem.EK × π.kem.CT × Key) :
    Prog (Empty ⊕ π.kem.CT) (Two Nil fun _ => Option Key) Prop := do
  let z₀ ← closed (seeds π)
  let fresh ← closed (each (π.seats * 2) fun _ => π.kem.encaps x.1)
  let z : Seeds n π := { z₀ with
    kem := Function.update z₀.kem l (x.1, (z₀.kem l).2)
    link := fun a b => if b ≠ l then z₀.link a b else if a = t then x.2 else fresh a
    uniform := fun a b => if (a, b) = (t, l) then x.2.2 else if toLex (a, b) < toLex (t, l) then z₀.uniform a b
      else if b = l then (fresh a).2 else (z₀.link a b).2 }
  let ask (c : π.kem.CT) := (·.getD 0) <$> call (R := Two Nil fun _ => Option Key) (Sum.inr c)
  Prod.fst <$> (B z.public).serve (serveWith C True True z (fun j m => closed (π.sig.sign (z.id j).2 m))
    fun b c => if b = l then ask c else pure (π.opens (z.kem b).2 c)) .empty
/-- One term of unforgeability for each honest party, and one of IND-CCA security and one failure for each link. -/
def Provides : Prop := ∀ (n : ℕ) (π : Primitives) [Inhabited π.sig.Sig] (C : Finset (Fin n)) (B : Client n π),
  chance C False B ≤ chance C True B + ∑ i ∈ Cᶜ, π.sig.euf Env.closed (forger C B i) +
    ∑ x : Tag π.seats × Slot π, π.kem.cca Env.closed (distinguisher C B x.1 x.2) + 2 * π.seats * π.slots * π.failure
end Gyre.Records
