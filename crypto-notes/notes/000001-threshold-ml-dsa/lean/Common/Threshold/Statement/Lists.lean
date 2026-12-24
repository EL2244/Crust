import Common.Threshold
import Common.Hardness
/-! # The game is not empty: a list of ordinary signatures, and a control that loses

In a *list* signature, each party signs with its own key, and a signature is one
signature of each signer. The list has a key with no key generation: the committee itself. Here it is a scheme of the
game. Under static corruption of at most `T - 1` parties of each committee, the chance of a forgery at the highest level,
counted at release, is at most the sum over the honest parties of the advantages of forging the underlying signatures.
`Statement/Gather` adds that the list reaches a signature, except where a signer gives up. A *careless* list, whose parties
sign whatever the network sends them, loses at every level except where its one signature fails. So the notions can be
met and can fail. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function

variable {Q : Type} {R : Q → Type}

/-- The vocabulary of a list over the signature scheme `Γ`. A key is a threshold and a set of members. A signature is the
key, the signers, the message and one signature of each signer. -/
abbrev ListTypes (N : ℕ) (Γ : SigScheme Q R) : Types where
  Id := Fin N
  Card := Fin N
  Pub := Fin N → Γ.PK
  Key := ℕ × Finset (Fin N)
  Msg := Bytes
  Sig := (ℕ × Finset (Fin N)) × Finset (Fin N) × Bytes × (Fin N → Option Γ.Sig)
  Label := Unit
variable {N : ℕ} {Γ : SigScheme Q R}

/-- What each signer of a list signature signs: the key, the signers and the message. -/
abbrev Statement (N : ℕ) := (ℕ × Finset (Fin N)) × Finset (Fin N) × Bytes
/-- The committee that a list key names. -/
def committeeOf (k : ℕ × Finset (Fin N)) : Committee (ListTypes N Γ) := ⟨k.1, k.2, ()⟩
/-- The statement of a request, if its committee is the one that its key names. -/
def statementOf (r : Request (ListTypes N Γ)) : Option (Statement N) :=
  if r.share.com = committeeOf r.share.key then some (r.share.key, r.signers, r.msg) else none
/-- What party `i` signs for a request: its statement, if the request names `i` among the signers. -/
def statementFor (i : Fin N) (r : Request (ListTypes N Γ)) : Option (Statement N) :=
  if i ∈ r.signers then statementOf r else none

/-- The list, built on a set-up that gives each party a public key and perhaps its secret key, on a way for each party to
sign a string, and on a verifier of one signature. `code` writes a statement as a string. A signature is public data that
anyone can assemble, so a coordinator keeps no state and notes the signature that the network hands it. A party notes its
release also when its signer gave up and it sent nothing. -/
abbrev listOver {O : Type} {RO : O → Type} (code : Statement N → Bytes)
    (setup : Prog O RO ((Fin N → Γ.PK) × (Fin N → Option Γ.SK)))
    (signer : Fin N → Option Γ.SK → Bytes → Prog O RO (Option Γ.Sig))
    (check : Γ.PK → Bytes → Γ.Sig → Prog O RO Prop) : Scheme (ListTypes N Γ) O RO where
  In := (ListTypes N Γ).Sig
  Out := Option Γ.Sig
  State := Option Γ.SK
  setup := (fun k => (k.1, k.2, ())) <$> setup
  card _ i := i
  given _ h := h.com = committeeOf h.key
  coins := .pure ()
  step i _ x _ sk := match x with
    | .inl (.sign r) => match statementFor i r with
      | some st => (fun s => ((s, [.release ()]), sk)) <$> onOracles (signer i sk (code st))
      | none => pure ((none, []), sk)
    | .inr s => pure ((none, [.signature s]), sk)
    | _ => pure ((none, []), sk)
  ideal _ _ x _ := x.elim
  verify pub k m sig := do
    let ok ← each N fun c => if c ∈ sig.2.1 then (sig.2.2.2 c).elim (pure False) (check (pub c) (code (k, sig.2.1, m)))
      else pure True
    pure (sig.1 = k ∧ sig.2.2.1 = m ∧ sig.2.1 ⊆ k.2 ∧ k.1 ≤ #sig.2.1 ∧ ∀ c, ok c)

/-- The list over `Γ`: each party holds its own secret key and signs with it. -/
abbrev list (code : Statement N → Bytes) : Scheme (ListTypes N Γ) Q R :=
  listOver code (do let ks ← each N fun _ => Γ.keygen; pure (fun i => (ks i).1, fun i => some (ks i).2))
    (fun _ sk m => sk.elim (pure none) (Γ.sign · m)) Γ.verify

/-- The static model in which each committee bears at most `T - 1` corrupt parties. -/
def listModel (code : Statement N → Bytes) : Model (list (Γ := Γ) code) := .static fun c => c.T - 1

/-- The list in the reduction to the unforgeability of `Γ` at party `j`: party `j` signs through the signing oracle,
under the public key `pk` of the challenge, and the other parties hold keys of their own. -/
abbrev listAt (code : Statement N → Bytes) (j : Fin N) (pk : Γ.PK) :
    Scheme (ListTypes N Γ) (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) :=
  let up {α : Type} (p : Prog Q R α) : Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) α :=
    p.via fun x => call (R := Two R fun _ => Option Γ.Sig) (.inl x)
  listOver code
    (do let ks ← each N fun i => if i = j then pure none else some <$> up Γ.keygen
        pure (fun i => ((ks i).map (·.1)).getD pk, fun i => (ks i).map (·.2)))
    (fun i sk m => if i = j then call (R := Two R fun _ => Option Γ.Sig) (.inr m) else sk.elim (pure none) (up <| Γ.sign · m))
    (fun pk m s => up (Γ.verify pk m s))

/-- A move against the list, as a move against the list in the reduction: a call of a hash oracle stays one. -/
def atMove (code : Statement N → Bytes) (j : Fin N) (pk : Γ.PK) :
    (x : Move (list (Γ := Γ) code)) → Prog (Move (listAt code j pk)) Move.Reply (Move.Reply x)
  | .oracle y => call (R := Move.Reply) (Move.oracle (S := listAt code j pk) (.inl y))
  | .step i run y => call (R := Move.Reply) (Move.step (S := listAt code j pk) i run y)
  | .corrupt i => call (R := Move.Reply) (Move.corrupt (S := listAt code j pk) i)
  | .ideal _ y => y.elim
/-- An adversary against the list, as one against the list in the reduction. -/
def Adversary.at (code : Statement N → Bytes) (j : Fin N) (pk : Γ.PK) {α : Type}
    (A : Adversary (list (Γ := Γ) code) α) : Adversary (listAt code j pk) α := fun x => (A x).via (atMove code j pk)

/-- The reduction: it runs the adversary once in the game of the list, with party `j` on the challenge key, and forges on
the statement of the adversary's signature with party `j`'s part of it. -/
def toEuf [Nonempty Γ.Sig] (code : Statement N → Bytes) (C : Finset (Fin N)) (A : Adversary (list (Γ := Γ) code) (Forgery (ListTypes N Γ)))
    (j : Fin N) : Γ.Forger (Bytes × Γ.Sig) := fun pk => do
  let (f, _) ← (Model.static (S := listAt code j pk) fun c => c.T - 1).play C (Adversary.at code j pk A)
  pure (code (f.sig.1, f.sig.2.1, f.msg), (f.sig.2.2.2 j).getD (Classical.arbitrary _))

/-- **The list meets the highest level.** At each fixed oracle, under static corruption of at most `T - 1` parties of each
committee, the chance of a forgery at level 4 counted at release is at most the sum over the honest parties of the
advantages of forging `Γ`. This needs a one-to-one code for statements, a verifier of `Γ` that draws nothing, and a type
of signatures that is not empty. Since a party that gave up notes a release, the count is at the call of the signer, as in
EUF-CMA. Bellare, Tessaro and Zhu count only partial signatures that were sent, and the gap is the event that an honest
signer gives up. -/
def ListUnforgeable : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) [Nonempty Γ.Sig]
  (code : Statement N → Bytes) (g : (x : Q) → R x) (C : Finset (Fin N)) (A : Adversary (list (Γ := Γ) code) (Forgery (ListTypes N Γ))),
  Injective code → (∀ pk m s, NoDraw (Γ.verify pk m s)) →
  (listModel code).adv (.fixed g) C ((listModel code).unanswered 4) A ≤
    ∑ j ∈ univ \ C, Γ.euf (.fixed g) (toEuf code C A j)

/-- **The bound of `ListUnforgeable` holds in the random oracle model**, for oracles whose answers range over countable
types. -/
def ListUnforgeableRandom : Prop := ∀ (Q : Type) (R : Q → Type) [∀ x, Countable (R x)] (N : ℕ) (Γ : SigScheme Q R)
  [Nonempty Γ.Sig] (code : Statement N → Bytes) (ν : (x : Q) → PMF (R x)) (C : Finset (Fin N))
  (A : Adversary (list (Γ := Γ) code) (Forgery (ListTypes N Γ))),
  Injective code → (∀ pk m s, NoDraw (Γ.verify pk m s)) →
  (listModel code).adv (.random ν) C ((listModel code).unanswered 4) A ≤
    ∑ j ∈ univ \ C, Γ.euf (.random ν) (toEuf code C A j)

/-- A *careless* list, whose parties sign any statement that the network sends them, with no approval. -/
abbrev careless (code : Statement N → Bytes) : Scheme (ListTypes N Γ) Q R :=
  { list (Γ := Γ) code with
    In := Statement N
    step := fun _ _ x _ sk => match x with
      | .inr st => (fun s => ((s, []), sk)) <$> onOracles (sk.elim (pure none) (Γ.sign · (code st)))
      | .inl _ => pure ((none, []), sk) }
/-- The verdict on a signature that a signer may have refused to give. -/
def verifyOpt (Γ : SigScheme Q R) (k : Γ.PK × Γ.SK) (m : Bytes) : Option Γ.Sig → Prog Q R Prop
  | some s => Γ.verify k.1 m s
  | none => pure False
/-- At the fixed oracle `g`, the signer of `Γ` always gives a signature, and the verifier accepts it. ML-DSA never meets
this under a loop bound, since its signer can then give up; `SignsExcept` allows for that. -/
def Signs (Γ : SigScheme Q R) (g : (x : Q) → R x) : Prop := ∀ m,
  fixed g (Γ.keygen >>= fun k => Γ.sign k.2 m >>= verifyOpt Γ k m) True = 1
/-- At the fixed oracle `g`, under a fresh key, the signer of `Γ` gives a signature on `m` that the verifier accepts,
except with chance `δ`. A signer that may give up, such as ML-DSA's, meets this with some `δ > 0`. -/
def SignsExcept (Γ : SigScheme Q R) (g : (x : Q) → R x) (m : Bytes) (δ : ℝ) : Prop :=
  1 - δ ≤ (fixed g (Γ.keygen >>= fun k => Γ.sign k.2 m >>= verifyOpt Γ k m) True).toReal
/-- The same, with the oracles answered by the environment `E`, such as the random oracle model. -/
def SignsExceptIn (Γ : SigScheme Q R) (E : Env Q R) (m : Bytes) (δ : ℝ) : Prop :=
  1 - δ ≤ E.Pr (Γ.keygen >>= fun k => Γ.sign k.2 m >>= verifyOpt Γ k m)
/-- The adversary that has party 0 sign a statement for the committee whose only member is party 0, and outputs that
signature. -/
def grab (code : Statement N → Bytes) (hN : 0 < N) (m : Bytes) : Adversary (careless (Γ := Γ) code) (Forgery (ListTypes N Γ)) :=
  fun _ => do
    let k : ℕ × Finset (Fin N) := (1, {⟨0, hN⟩})
    let y ← call (R := Move.Reply) (Move.step (S := careless (Γ := Γ) code) ⟨0, hN⟩ 0 (.inr (k, {⟨0, hN⟩}, m)))
    pure ⟨⟨k, committeeOf k⟩, m, (k, {⟨0, hN⟩}, m, fun _ => y.bind (·.1))⟩
/-- **A control.** At a fixed oracle, with no corrupt party, the careless list loses at each level, counted at approval or
at release, with chance at least `1 - δ`, where `δ` bounds the chance that one signature on the grabbed statement under a
fresh key fails (`SignsExcept`). A signer that always signs has `δ = 0`. -/
def CarelessLoses : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (hN : 0 < N) (Γ : SigScheme Q R) (code : Statement N → Bytes)
  (g : (x : Q) → R x) (m : Bytes) (δ : ℝ), SignsExcept Γ g (code ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) δ → ∀ level,
  let M := Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1
  1 - δ ≤ M.adv (.fixed g) ∅ (M.unapproved level) (grab code hN m) ∧ 1 - δ ≤ M.adv (.fixed g) ∅ (M.unanswered level) (grab code hN m)
/-- **The same control in the random oracle model**, for oracles whose answers range over countable types. -/
def CarelessLosesRandom : Prop := ∀ (Q : Type) (R : Q → Type) [∀ x, Countable (R x)] (N : ℕ) (hN : 0 < N)
  (Γ : SigScheme Q R) (code : Statement N → Bytes) (ν : (x : Q) → PMF (R x)) (m : Bytes) (δ : ℝ),
  SignsExceptIn Γ (.random ν) (code ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) δ → ∀ level,
  let M := Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1
  1 - δ ≤ M.adv (.random ν) ∅ (M.unapproved level) (grab code hN m) ∧
    1 - δ ≤ M.adv (.random ν) ∅ (M.unanswered level) (grab code hN m)
end Common.Threshold.Witness
