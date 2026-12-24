import Common.Hardness
/-! # Identity signatures as a service, with keys that may be shown

n parties hold keys of one signature scheme. A program may ask for the public keys, for a signature of a party on any
text, for the test of a signature, and for a secret key. In the logged service a test under a key that has not been
shown passes only on a text that the party was asked to sign. The claim holds for every program, which picks in the run whose key
it wants to see: the loss is one term of EUF-CMA for each party. -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function
variable {G : Type} {RG : G → Type}

/-- A signature scheme on fixed functions, such as ML-DSA-87. A signer may give up. -/
structure Scheme : Type 1 where
  (PK SK Sig : Type) (keygen : PMF (PK × SK)) (sign : SK → Bytes → PMF (Option Sig)) (checks : PK → Bytes → Sig → Prop)
  [filled : Inhabited Sig]
attribute [instance] Scheme.filled
variable (Γ : Scheme) (n : ℕ)
namespace Scheme
abbrev scheme (RG : G → Type) : SigScheme G RG :=
  ⟨Γ.PK, Γ.SK, Γ.Sig, sample Γ.keygen, fun k m => sample (Γ.sign k m), fun k m s => pure (Γ.checks k m s)⟩
inductive Call | keys | sign (j : Fin n) (m : Bytes) | check (j : Fin n) (m : Bytes) (s : Γ.Sig) | «show» (j : Fin n)
abbrev Call.Reply : Γ.Call n → Type | .keys => Fin n → Γ.PK | .sign .. => Option Γ.Sig | .check .. => Prop | .show _ => Γ.SK
/-- All keys, the texts that each party was asked to sign, and the parties whose secret keys were shown. -/
structure Book where
  (key : Fin n → Γ.PK × Γ.SK) (signed : List (Fin n × Bytes)) (shown : Set (Fin n))
variable {Γ n} {X : Type} {RX : X → Type}
/-- A valid signature of j on a text that it was not asked to sign, while its key is hidden. -/
def Book.Forged (b : Γ.Book n) (j : Fin n) (m : Bytes) (s : Γ.Sig) : Prop := Γ.checks (b.key j).1 m s ∧ j ∉ b.shown ∧ (j, m) ∉ b.signed
/-- The service. logs refuses forgeries, and signer stands for the secret keys. -/
def serveBy (logs : Prop) (signer : Fin n → Bytes → Prog X RX (Option Γ.Sig)) :
    (x : Γ.Call n) → Γ.Book n → Prog X RX (x.Reply × Γ.Book n)
  | .keys, b => pure (fun j => (b.key j).1, b)
  | .sign j m, b => (·, { b with signed := (j, m) :: b.signed }) <$> signer j m
  | .check j m s, b => pure (Γ.checks (b.key j).1 m s ∧ ¬ (logs ∧ b.Forged j m s), b)
  | .show j, b => pure ((b.key j).2, { b with shown := insert j b.shown })
def serve (logs : Prop) (x : Γ.Call n) (b : Γ.Book n) : Prog X RX (x.Reply × Γ.Book n) :=
  serveBy logs (fun j m => sample (Γ.sign (b.key j).2 m)) x b
variable (Γ n) in
def start : PMF (Γ.Book n) := (fun k => ⟨k, [], ∅⟩) <$> each n fun _ => Γ.keygen
variable (Γ n) in
/-- The environment E beside the service. -/
def beside (logs : Prop) (E : Env G RG) : Env (G ⊕ Γ.Call n) (Two RG (Call.Reply Γ n)) where
  σ := Γ.Book n × E.σ
  start := (Γ.start n).bind fun b => E.start.map (b, ·)
  answer
    | .inl y, u => (E.answer y u.2).map fun r => (r.1, u.1, r.2)
    | .inr x, u => (lawWith E.answer (serve logs x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
/-- The forgery under the key of j that a call shows, if any. -/
def Book.spot (b : Γ.Book n) (j : Fin n) : Γ.Call n → Option (Bytes × Γ.Sig)
  | .check i m t => if i = j ∧ b.Forged j m t then some (m, t) else none
  | _ => none
/-- How the forger for j answers. It keeps the first forgery under the planted key, and then asks for no signature. -/
def planted (j : Fin n) : (x : G ⊕ Γ.Call n) → Γ.Book n × Option (Bytes × Γ.Sig) →
    Prog (G ⊕ Bytes) (Two RG fun _ => Option Γ.Sig) (Two RG (Call.Reply Γ n) x × Γ.Book n × Option (Bytes × Γ.Sig))
  | .inl y, s => (·, s) <$> call (Sum.inl y)
  | .inr x, s => (fun y => (y.1, y.2, s.2 <|> s.1.spot j x)) <$> serveBy True (fun i m =>
      if i ≠ j then sample (Γ.sign (s.1.key i).2 m) else if s.2.isSome then pure none else call (Sum.inr m)) x s.1
/-- The forger for j runs B once, with the challenge as the key of j. If B asks for that secret key, it gets another. -/
def forger (B : Prog (G ⊕ Γ.Call n) (Two RG (Call.Reply Γ n)) Prop) (j : Fin n) : (Γ.scheme RG).Forger (Bytes × Γ.Sig) := fun vk => do
  let b ← sample (Γ.start n)
  let r ← B.serve (planted j) ({ b with key := update b.key j (vk, (b.key j).2) }, none)
  pure (r.2.2.getD ([], default))
end Scheme
/-- **Logged signatures.** One term for each party. The forgers pass each call of G on as it is. -/
def Logged : Prop := ∀ (G : Type) (RG : G → Type) (Γ : Scheme) (n : ℕ) (E : Env G RG),
  (∀ B, (Γ.beside n False E).Pr B ≤ (Γ.beside n True E).Pr B + ∑ j, (Γ.scheme RG).euf E (Scheme.forger B j)) ∧
  ∀ (a : G → Bool) (j : Fin n), Law.Pointwise (Sum.elim a fun _ => false) (Sum.elim a fun _ => false) 1
    (Scheme.planted (Γ := Γ) (RG := RG) j)
end Adaptive.Records
