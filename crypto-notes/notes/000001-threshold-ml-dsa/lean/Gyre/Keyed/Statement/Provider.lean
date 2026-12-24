import Common.Hardness
/-! # Signatures and lasting encapsulations, as one service

The parties of Gyre's engine use their identity keys and link keys through five calls. The real service answers with a
signature scheme and a KEM. In the ideal service a signature of an honest party passes only on a text that it signed, and a
link to an honest key carries a uniform key. The claim holds for every program over these calls. -/
noncomputable section
namespace Gyre.Keyed
open Common Classical Finset
open scoped BigOperators

/-- A key or tag of 256 bits. A sum is an exclusive or. -/
abbrev Key := Fin 256 → ZMod 2
abbrev Nil : Empty → Type := fun _ => Unit
/-- A signature scheme and a KEM with no oracle, such as ML-DSA-87 and ML-KEM-1024. Verification and decapsulation draw nothing,
and encapsulation is a function `wrap` of 256 uniform bits. -/
structure Primitives where
  (sig : SigScheme Empty Nil) (kem : Kem Empty Nil Key)
  (checks : sig.PK → Bytes → sig.Sig → Prop) (opens : kem.DK → kem.CT → Key) (wrap : kem.EK → Key → kem.CT × Key)
  verify_eq : ∀ k m s, sig.verify k m s = pure (checks k m s)
  decaps_eq : ∀ k c, kem.decaps k c = pure (opens k c)
  encaps_eq : ∀ k, kem.encaps k = wrap k <$> sample (unif Key)
/-- The chance that a ciphertext decapsulates to another key. -/
def Primitives.failure (π : Primitives) : ℝ := Env.closed.Pr do
  let k ← π.kem.keygen; let c ← π.kem.encaps k.1
  pure (π.opens k.2 c.1 ≠ c.2)
/-- A program with no calls, inside any program. -/
def closed {Q α : Type} {R : Q → Type} (c : Prog Empty Nil α) : Prog Q R α := c.via (·.elim)

variable {n : ℕ} (π : Primitives) (C : Finset (Fin n))
/-- A corrupt party enrols its keys once, and a copy of an honest link key is refused. `link i l` gives the one encapsulation of `i` to the key of `l`. -/
inductive Service (n : ℕ) (π : Primitives)
  | enrol (i : Fin n) (vk : π.sig.PK) (ek : π.kem.EK) | sign (i : Fin n) (m : Bytes) | verify (i : Fin n) (m : Bytes) (s : π.sig.Sig)
  | link (i l : Fin n) | decaps (l : Fin n) (c : π.kem.CT)
abbrev Service.Reply {π : Primitives} : Service n π → Type
  | .enrol .. => Unit | .sign .. => Option π.sig.Sig | .verify .. => Prop
  | .link .. => Option (π.kem.CT × Key) | .decaps .. => Key
/-- The keys of all parties, the links between them, and one uniform key for each link. Those of corrupt parties are not used. -/
structure Seeds (n : ℕ) (π : Primitives) where
  (id : Fin n → π.sig.PK × π.sig.SK) (kem : Fin n → π.kem.EK × π.kem.DK)
  (link : Fin n → Fin n → π.kem.CT × Key) (uniform : Fin n → Fin n → Key)
def seeds : Prog Empty Nil (Seeds n π) := do
  let id ← each n fun _ => π.sig.keygen; let kem ← each n fun _ => π.kem.keygen
  let link ← each n fun _ => each n fun l => π.kem.encaps (kem l).1
  pure ⟨id, kem, link, ← sample (unif _)⟩
abbrev Public (n : ℕ) (π : Primitives) := Fin n → π.sig.PK × π.kem.EK
def Seeds.public {π : Primitives} (z : Seeds n π) : Public n π := fun i => ((z.id i).1, (z.kem i).1)
/-- The enrolled keys, the signed texts, and the links to keys of the adversary. -/
structure Book (n : ℕ) (π : Primitives) where
  (enrolled : Fin n → Option (π.sig.PK × π.kem.EK)) (signed : List (Fin n × Bytes))
  (links : Fin n → Option (Fin n → π.kem.CT × Key))
variable {π}
/-- The uniform key for a ciphertext of an honest link to `l`, if links are ideal. -/
def uniformKey (S : Prop) (z : Seeds n π) (l : Fin n) (c : π.kem.CT) : Option Key :=
  ((List.finRange n).find? fun i => i ∉ C ∧ S ∧ (z.link i l).1 = c).map (z.uniform · l)
/-- The service. `logs` makes signatures ideal, and `S` gives honest links uniform keys. `signer` and `opener` stand for the secret keys. -/
def serveWith {Q : Type} {R : Q → Type} (logs S : Prop) (z : Seeds n π)
    (signer : Fin n → Bytes → Prog Q R (Option π.sig.Sig)) (opener : Fin n → π.kem.CT → Prog Q R Key) :
    (x : Service n π) → Book n π → Prog Q R (x.Reply × Book n π)
  | .enrol i vk ek, b => if i ∈ C ∧ b.enrolled i = none ∧ ∀ j ∉ C, (z.kem j).1 ≠ ek then
      (fun c => ((), { b with enrolled := Function.update b.enrolled i (some (vk, ek)), links := Function.update b.links i (some c) })) <$>
        closed (each n fun _ => π.kem.encaps ek)
    else pure ((), b)
  | .sign i m, b => if i ∈ C then pure (none, b) else (·, { b with signed := (i, m) :: b.signed }) <$> signer i m
  | .verify i m s, b => pure (if i ∈ C then ∃ k ∈ b.enrolled i, π.checks k.1 m s
      else π.checks (z.id i).1 m s ∧ (logs → (i, m) ∈ b.signed), b)
  | .link i l, b => if i ∈ C then pure (none, b)
    else if l ∉ C then pure (some ((z.link i l).1, (uniformKey C S z l (z.link i l).1).getD (z.link i l).2), b)
    else pure ((b.links l).map (· i), b)
  | .decaps l c, b => if l ∈ C then pure (0, b) else (·, b) <$> (uniformKey C S z l c).elim (opener l c) pure
/-- The service on its own secret keys. -/
def service {Q : Type} {R : Q → Type} (logs S : Prop) (z : Seeds n π) :=
  serveWith (Q := Q) (R := R) C logs S z (fun i m => closed (π.sig.sign (z.id i).2 m)) fun l c => pure (π.opens (z.kem l).2 c)
def Book.empty : Book n π := ⟨fun _ => none, [], fun _ => none⟩
/-- A program over the service, which gets the public keys. -/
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
    fun l c => pure (π.opens (z.kem l).2 c)
  let r ← (B z.public).serve (fun x (s : Book n π × Option (Bytes × π.sig.Sig)) => (fun y => (y.1, y.2, s.2 <|> match x with
    | .verify j m t => if j = i ∧ π.checks vk m t ∧ (i, m) ∉ s.1.signed then some (m, t) else none
    | _ => none)) <$> h s.2.isSome x s.1) (.empty, none)
  pure (r.2.2.getD ([], default))
/-- The distinguisher for the link from `i` to `l`. Earlier links carry uniform keys, and this one the challenge. -/
def distinguisher (B : Client n π) (i l : Fin n) (x : π.kem.EK × π.kem.CT × Key) :
    Prog (Empty ⊕ π.kem.CT) (Two Nil fun _ => Option Key) Prop := do
  let z₀ ← closed (seeds π)
  let fresh ← closed (each n fun _ => π.kem.encaps x.1)
  let z : Seeds n π := { z₀ with
    kem := Function.update z₀.kem l (x.1, (z₀.kem l).2)
    link := fun a b => if b ≠ l then z₀.link a b else if a = i then x.2 else fresh a
    uniform := fun a b => if (a, b) = (i, l) then x.2.2 else if toLex (a, b) < toLex (i, l) then z₀.uniform a b
      else if b = l then (fresh a).2 else (z₀.link a b).2 }
  let ask (c : π.kem.CT) := (·.getD 0) <$> call (R := Two Nil fun _ => Option Key) (Sum.inr c)
  Prod.fst <$> (B z.public).serve (serveWith C True True z (fun j m => closed (π.sig.sign (z.id j).2 m))
    fun j c => if j = l then ask c else pure (π.opens (z.kem j).2 c)) .empty
/-- One term of unforgeability for each honest party, and one of IND-CCA security and one failure for each honest link. -/
def Provides : Prop := ∀ (n : ℕ) (π : Primitives) [Inhabited π.sig.Sig] (C : Finset (Fin n)) (B : Client n π),
  chance C False B ≤ chance C True B + ∑ i ∈ Cᶜ, π.sig.euf Env.closed (forger C B i) +
    ∑ x ∈ Cᶜ ×ˢ Cᶜ, π.kem.cca Env.closed (distinguisher C B x.1 x.2) + #(Cᶜ ×ˢ Cᶜ) * π.failure
end Gyre.Keyed

