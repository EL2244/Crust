import Consensus.Statement.Claimed
import Consensus.Statement.Start
import Aggregate.Statement
/-! # A client on aggregate proofs

The client takes a header on one aggregate proof that members of the term have signed. It is a layer in front of the
game with claims: it keeps the hash of the proofs as a random oracle, registers key lists, checks each proof, and passes
the claim on if the proof is accepted. A false claim is then a forgery of the aggregate, for an explicit adversary. The
table of the digest is drawn whole, so the reductions count no cost for it; a real one draws its entries on demand. -/
noncomputable section
namespace Consensus.Proved
open Common Classical Finset Claimed Aggregate

variable (G : Setting) (n : ℕ) {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form (S G).scheme D)

/-- The adversary drives the chain, registers key lists, calls the hash of the proofs, and submits a proof for a claim. -/
inductive Ask
  | chain (c : Call) | register (l : F.List') | hash (x : F.proof.In) | submit (c : Claim) (o : F.Sub) (π : F.proof.Pf)
variable {G F} in
abbrev Ask.Reply : Ask G F → Type
  | .chain _ => Option Bytes | .register _ => F.Salt | .hash _ => F.proof.Out | .submit .. => Unit
/-- The adversary gets the table of the digest and the salt of the set-up. -/
abbrev Adversary := D.Table → F.Salt → Prog (Ask G F) Ask.Reply Unit
abbrev Lists := List (F.List' × F.Salt)
abbrev Table := F.proof.In → Option F.proof.Out

variable {F}
/-- The submission asserts the message of each member of the claim under that member's key. A client that holds the
identifier of the committee's key list, and no key, makes this test if the identifier is the true one. -/
def Covers (c : Claim) (o : F.Sub) : Prop := ∀ j ∈ c.members, ∀ m, c.term.seats[j]? = some m →
  (m.key, message (S G) c.term j (c.subject G)) ∈ F.asserts o
/-- The salt of a key list that has one already, where salts are hashes of the list. -/
def known (lists : Lists G F) (l : F.List') : Option F.Salt := if F.hashed l then lists.lookup l else none

variable (T : D.Table) (s₀ : F.Salt)
/-- The client, with the registered lists and the random oracle. -/
def client : (x : Ask G F) → Lists G F × Table G F → Prog Move (fun _ => Option Bytes) (x.Reply × Lists G F × Table G F)
  | .chain c, s => (·, s) <$> call (.inl c)
  | .register l, (lists, t) => match known G lists l with
    | some s => pure (s, lists, t)
    | none => (fun s => (s, (l, s) :: lists, t)) <$> sample (unif F.Salt)
  | .hash x, (lists, t) => (fun r => (r.1, lists, r.2)) <$> F.proof.oracle x t
  | .submit c o π, (lists, t) => do
    let (ok, t) ← (F.proof.verify (F.stmt T s₀ o) π).serve F.proof.oracle t
    if ok ∧ F.admitted T lists o ∧ Covers G c o then (fun _ => ((), lists, t)) <$> call (.inr c) else pure ((), lists, t)
/-- The adversary behind the client, as an adversary of the game with claims. -/
def behind (A : Adversary G F) : Claimed.Adversary := do
  let T ← sample (unif D.Table)
  let s₀ ← sample (unif F.Salt)
  Prod.fst <$> (A T s₀).serve (client G T s₀) ([], fun _ => none)

/-! ## The reduction -/

/-- Programs in the aggregate's game with n honest keys. -/
abbrev Outer := Prog (F.Call n ⊕ F.proof.In) (Two Form.Call.Answer fun _ => F.proof.Out)
variable {n} (pk : Fin n → Bytes)
/-- The store of keys on the challenger's keys. Its state counts the keys handed out. -/
def relay : (c : KeyCall) → ℕ → Outer G n (F := F) (Option Bytes × ℕ)
  | .draw, k => if h : k < n then pure (some (pk ⟨k, h⟩), k + 1) else pure (none, k)
  | .sign i m, k => if h : i < k ∧ i < n then (·, k) <$> call (Sum.inl (Form.Call.sign ⟨i, h.2⟩ m)) else pure (none, k)
  | .leak i, k => if h : i < k ∧ i < n then (fun sk => (some sk, k)) <$> call (Sum.inl (Form.Call.corrupt ⟨i, h.2⟩))
    else pure (none, k)
  | .shown .., k => pure (none, k)
/-- The claim names a member with one of the challenger's keys, which has not leaked and has not signed the message. -/
def Fresh (log : Moves) (c : Claim) : Prop := ∃ j ∈ c.members, ∃ m, ∃ u : Fin n, c.term.seats[j]? = some m ∧
  m.key = pk u ∧ ¬ Did (view log) (.corrupt u) ∧
  ∀ T k s g, Did (view log) (.vote u T k s g) → message (S G) T k s ≠ message (S G) c.term j (c.subject G)
/-- The state of the reduction: lists, the log, the count of keys, and the first accepted proof of a false claim. -/
structure Watch where (lists : Lists G F) (log : Moves) (count : ℕ) (found : Option (F.Sub × F.proof.Pf))
variable {G} in
def Ask.idle : (x : Ask G F) → x.Reply
  | .chain _ => none | .register _ => Classical.arbitrary _ | .hash _ => Classical.arbitrary _ | .submit .. => ()
/-- The reduction plays the chain and the client. It calls nothing after it has found a false claim. -/
def watch (x : Ask G F) (w : Watch G (F := F)) : Outer G n (F := F) (x.Reply × Watch G (F := F)) :=
  if w.found.isSome then pure (x.idle, w) else match x with
  | .chain c => (fun r => (r.1.1, { w with log := r.1.2, count := r.2 })) <$>
      (Claimed.answer G (.inl c) w.log).serve (relay G pk) w.count
  | .register l => match known G w.lists l with
    | some s => pure (s, w)
    | none => (fun s => (s, { w with lists := (l, s) :: w.lists })) <$> call (Sum.inl (Form.Call.register l))
  | .hash x => (·, w) <$> call (Sum.inr x)
  | .submit c o π => do
    let ok ← (F.proof.verify (F.stmt T s₀ o) π).via fun x => call (Sum.inr x)
    pure ((), if (ok ∧ F.admitted T w.lists o ∧ Covers G c o) ∧ Claimed.Allowed G w.log (.inr c) then
      if Fresh G pk w.log c then { w with found := some (o, π) } else { w with log := (.inr c, none) :: w.log }
      else w)
variable (n) in
/-- The forger of the aggregate runs the adversary once and outputs what it found, or the fixed value d. -/
def aggregateForger (d : F.Sub × F.proof.Pf) (A : Adversary G F) : F.Adversary n := fun pk T s₀ =>
  (fun r => r.2.found.getD d) <$> (A T s₀).serve (watch G T s₀ pk) ⟨[], [], 0, none⟩

/-- **Safety on aggregate proofs.** If the verifier of proofs draws nothing, a fork among trusted headers, or evidence
against an innocent member, needs a forgery under one of the n honest keys, a collision of the hash, or a forgery of the
aggregate, which the general theorems of `Aggregate` bound in turn. -/
def Safety : Prop := ∀ (G : Setting) (n : ℕ) (Place : Type) [Fintype Place] (D : DigestScheme Place)
    (F : Form (S G).scheme D) (d : F.Sub × F.proof.Pf) (A : Adversary G F),
  2 ≤ G.length → (∀ x π, NoDraw (F.proof.verify x π)) →
  Consensus.chance ((fun log => Forked G (view log) ∨ Framed (view log)) <$> Claimed.play G n (behind G A)) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (Claimed.run G (behind G A))) +
      (S G).coll (Claimed.finder G n (behind G A)) + Form.advantage (aggregateForger G n d A).machine
/-- **The same from a checkpoint.** Two headers that are trusted from one start, on proofs or on lists, lie on one chain
outside the same bound. -/
def StartSafety : Prop := ∀ (G : Setting) (n : ℕ) (Place : Type) [Fintype Place] (D : DigestScheme Place)
    (F : Form (S G).scheme D) (d : F.Sub × F.proof.Pf) (A : Adversary G F),
  2 ≤ G.length → (∀ x π, NoDraw (F.proof.verify x π)) →
  Consensus.chance ((fun log => ∃ z x y, From (view log) z x ∧ From (view log) z y ∧ ¬ Above G (view log) x y ∧
      ¬ Above G (view log) y x) <$> Claimed.play G n (behind G A)) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (Claimed.run G (behind G A))) +
      (S G).coll (Claimed.finder G n (behind G A)) + Form.advantage (aggregateForger G n d A).machine
/-- **Cost.** If the adversary calls the hash a times and submits b proofs, and the verifier calls the hash c times, the
forger of the aggregate calls the hash at most a + c b times. It asks for no more signatures than the adversary makes
calls to the chain. -/
def FewCalls : Prop := ∀ (G : Setting) (n : ℕ) (Place : Type) [Fintype Place] (D : DigestScheme Place)
    (F : Form (S G).scheme D) (d : F.Sub × F.proof.Pf) (A : Adversary G F) (a b c m : ℕ),
  ((∀ T s, (A T s).Calls (· matches .hash _) a) → (∀ T s, (A T s).Calls (· matches .submit ..) b) →
    (∀ x π, (F.proof.verify x π).Calls (fun _ => true) c) → Form.Hashes (aggregateForger G n d A) (a + c * b)) ∧
  ((∀ T s, (A T s).Calls (· matches .chain _) m) →
    ∀ pk T s, (aggregateForger G n d A pk T s).Calls (· matches .inl (.sign ..)) m)

end Consensus.Proved
