import Common.Channels.Statement.Keys
/-! # Encapsulations between honest parties, as one service

The parties of helped Gyre make their pair keys from encapsulations of a KEM such as ML-KEM-1024 (`Common.Channels.Capsule`).
Each party has a lasting key pair, makes a fresh key pair in each key generation, and in each key generation sends one
encapsulation under each peer's lasting key and one under each peer's fresh key. This file states the KEM's part for any
finite family of honest key pairs and any finite family of *links*, where a link is one encapsulation of an honest party under
an honest key. Keys and links are drawn at the start, which changes nothing, since the KEM calls no oracle and a link goes
under a key that no adversary chose. An encapsulation under any other key is the client's own work.

A client makes two calls: it reads a link (the sender's ciphertext and secret), or it decapsulates a ciphertext of its choice
under an honest key. In the ideal service the secret of a link is uniform, and a ciphertext of a link decapsulates to that
uniform secret, also when it is delivered before its sender has sent it, or in another pair or run. The claim holds for every
program over these calls, and costs one term of IND-CCA security and one failure of decapsulation for each link. Each
distinguisher makes all keys and links of the family before the client starts, since it tests each ciphertext against all links
under its key. So its work grows with the number of links. -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels
open scoped BigOperators

/-- A key, seed or MAC of 32 bytes, as 256 bits. Their sum is the XOR of the bytes. -/
abbrev Key := Fin 256 → ZMod 2
/-- A digest or nonce of 64 bytes, as 512 bits. -/
abbrev Digest := Fin 512 → ZMod 2
/-- The number whose binary digits are the bits of a digest. -/
def Digest.value : Digest ≃ Fin (2 ^ 512) := finFunctionFinEquiv (m := 2) (n := 512)
/-- No calls. -/
abbrev Nil : Empty → Type := fun _ => Unit
/-- Runs one action for each member of a finite type, in a fixed order, and collects their values. -/
def eachOf {M : Type → Type _} [Monad M] {ι β : Type} [Fintype ι] (f : ι → M β) : M (ι → β) :=
  (fun v i => v (Fintype.equivFin ι i)) <$> each (Fintype.card ι) fun k => f ((Fintype.equivFin ι).symm k)

namespace Kem
variable (κ : Capsule Key) {K X : Type} [Fintype K] [Fintype X] (host : X → K)
/-- The honest key pairs, the links, and one uniform secret for each link. -/
structure Seeds (κ : Capsule Key) (K X : Type) where
  (keys : K → κ.EK × κ.DK) (links : X → κ.CT × Key) (uniform : X → Key)
/-- Link `x` is an encapsulation under the key `host x`. -/
def seeds : PMF (Seeds κ K X) := do
  let keys ← eachOf fun _ => κ.keygen
  let links ← eachOf fun x => κ.encaps (keys (host x)).1
  let uniform ← unif (X → Key)
  pure ⟨keys, links, uniform⟩
/-- A call: read a link, or decapsulate a ciphertext under an honest key. -/
inductive Ask (κ : Capsule Key) (K X : Type) | link (x : X) | «open» (k : K) (c : κ.CT)
abbrev Ask.Reply {κ : Capsule Key} {K X : Type} : Ask κ K X → Type | .link _ => κ.CT × Key | .open .. => Key
variable {κ}
/-- The first link under key `k` whose ciphertext is `c`, if any. -/
def owner (ct : X → κ.CT) (k : K) (c : κ.CT) : Option X := (univ : Finset X).toList.find? fun x => host x = k ∧ ct x = c
/-- The answers, where a ciphertext of a link stands for the secret `sec` of its owner, and `opener` decapsulates the others. -/
def spared {Q : Type} {R : Q → Type} (ct : X → κ.CT) (sec : X → Key) (opener : K → κ.CT → Prog Q R Key) :
    (q : Ask κ K X) → Prog Q R q.Reply
  | .link x => pure (ct x, sec ((owner host ct (host x) (ct x)).getD x))
  | .open k c => (owner host ct k c).elim (opener k c) fun x => pure (sec x)
/-- The real service: a link's own secret, and decapsulation under the secret key. -/
def real (z : Seeds κ K X) : (q : Ask κ K X) → Prog Empty Nil q.Reply
  | .link x => pure (z.links x)
  | .open k c => pure (κ.decaps (z.keys k).2 c)
/-- The ideal service: uniform secrets for the links. -/
def ideal (z : Seeds κ K X) : (q : Ask κ K X) → Prog Empty Nil q.Reply :=
  spared host (fun x => (z.links x).1) z.uniform fun k c => pure (κ.decaps (z.keys k).2 c)
/-- A program over the service, which gets the public keys. -/
abbrev Client (κ : Capsule Key) (K X : Type) := (K → κ.EK) → Prog (Ask κ K X) Ask.Reply Prop
/-- The chance that the client returns true, with the real or the ideal service. -/
def chance (isIdeal : Bool) (B : Client κ K X) : ℝ := Env.closed.Pr do
  let z ← sample (seeds κ host)
  (B fun k => (z.keys k).1).via (if isIdeal then ideal host z else real z)

/-- The distinguisher for link `m`. It plants the challenge key at `host m` and the challenge at `m`, gives earlier links
uniform secrets and later ones their own, and asks the game to decapsulate under the planted key. -/
def opener (B : Client κ K X) (m : X) (w : κ.EK × κ.CT × Key) :
    Prog (Empty ⊕ κ.CT) (Two Nil fun _ => Option Key) Prop := do
  let keys ← sample (eachOf fun _ : K => κ.keygen)
  let ek := update (fun k => (keys k).1) (host m) w.1
  let links ← sample (eachOf fun x => κ.encaps (ek (host x)))
  let u ← sample (unif (X → Key))
  let sec (x : X) : Key :=
    if Fintype.equivFin X x < Fintype.equivFin X m then u x else if x = m then w.2.2 else (links x).2
  (B ek).via (spared host (update (fun x => (links x).1) m w.2.1) sec fun k c =>
    if k = host m then (·.getD 0) <$> call (R := Two Nil fun _ => Option Key) (.inr c) else pure (κ.decaps (keys k).2 c))
/-- **The KEM provides uniform secrets.** One term of IND-CCA security and one failure of decapsulation for each link. -/
def Provides : Prop := ∀ (κ : Capsule Key) (K X : Type) [Fintype K] [Fintype X] (host : X → K) (B : Client κ K X),
  chance host false B ≤ chance host true B + ∑ m, κ.kem.cca Env.closed (opener host B m) + Fintype.card X * κ.failure
end Kem
end GyreHelped.Links
