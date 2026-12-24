import Common.Hardness
/-! # Aggregating stock signatures by proofs: games and bounds

An aggregator proves that many signatures verify, and the verifier sees the proof alone. A security proof must turn an
accepted aggregate that names an unsigned message into a forged signature. This file states how, for four forms.

* `Flat`: one proof, whose witness holds the signatures. The extractor reads them from the log of the proof's hash.
* `FlatDigest`: one proof, whose statement shows an extractable digest of the signatures. Soundness is enough.
* `TwoLayer`: an outer proof that inner proofs verify. The extractor gives their digests, and a trapdoor decodes one.
* `ByPosition`: the same for keys that were never registered, with the trapdoor at a position of an inner proof.

The adversary picks keys, lists and messages, and corrupts honest keys at any time.

**The model.** The hash of the (outer) proof is a random oracle, whose calls the reductions log. The hash that gives the
digest's table is a second random oracle, which the reductions program: the adversary gets its whole table, drawn
uniformly. (Unregistered keys read the table as a common random string.) A reduction here draws the whole table, with
2^64 entries for addresses. For classical adversaries `Statement.Lazy` gives the same bounds with reductions that make
only the entries that are read. `Statement.QuantumTables` does so for reads in superposition. SHAKE
and the hash of the inner proofs are fixed functions inside the fields below, and the oracles are independent of them.
For oracles built on Keccak that is a heuristic.

The bounds hold for any `Machine`: an adversary together with the first oracle, the verifier and the extractor. This
file builds machines from classical adversaries, and `Extraction` and `Soundness` bound the proof system's term.
`Statement.Quantum` builds them from adversaries that call the first oracle in superposition. -/
noncomputable section
namespace Aggregate
open Classical Common Function
variable {Q : Type} {R : Q → Type}

/-- A program with no calls left, and the probability that it returns a true proposition. -/
abbrev Closed := Prog Empty fun _ => Unit
@[inherit_doc Closed] abbrev chance (p : Closed Prop) : ℝ := Env.closed.Pr p
/-- A signature scheme on fixed hash functions. -/
abbrev Scheme := SigScheme Empty fun _ => Unit
/-- The verifier accepts. -/
def Valid (Γ : Scheme) (pk : Γ.PK) (m : Bytes) (s : Γ.Sig) : Prop := Leaves id (Γ.verify pk m s)
/-- A closed program, run inside another program. -/
def inside {α : Type} (p : Closed α) : Prog Q R α := p.via (·.elim)

/-! ## Proof systems in the random oracle model -/
/-- A non-interactive proof system whose verifier calls a hash from `In` to `Out`. The relation does not call it. The
extractor reads the log of all calls, and does not rewind. Each reduction below runs verifier, extractor and relation
at most once, beside fields of its form and digest, so their cost is part of its cost, and a bound has content only where the parts that its reductions run are efficient. -/
structure ProofSystem (Stmt : Type) where
  (In Out Wit Pf : Type) [finite : Fintype Out] [inhabited : Nonempty Out]
  rel : Stmt → Wit → Prop
  verify : Stmt → Pf → Prog In (fun _ => Out) Prop
  extract : (In → Option Out) → Stmt → Pf → Wit
namespace ProofSystem
variable {Stmt : Type} (S : ProofSystem Stmt)
attribute [instance] finite inhabited
/-- The random oracle, drawn as it is called, with its log. -/
def oracle (c : S.In) (log : S.In → Option S.Out) : Prog Q R (S.Out × (S.In → Option S.Out)) :=
  keeps (fun _ => unif S.Out) (.inr c) log
/-- The probability that the prover's proof is accepted, while `bad` holds of its statement and extracted witness. -/
def cheats (bad : Stmt → S.Wit → Prop) (P : Prog S.In (fun _ => S.Out) (Stmt × S.Pf)) : ℝ := chance do
  let ((x, π), log) ← P.serve S.oracle fun _ => none
  let (ok, log) ← (S.verify x π).serve S.oracle log
  pure (ok ∧ bad x (S.extract log x π))
/-- Straight-line extraction fails with probability at most `ε n` for provers that call the hash `n` times. Lean counts no
time, so an extractor that searches for a witness meets this at the soundness error. -/
def Extracts (ε : ℕ → ℝ) : Prop := ∀ n P, P.Calls (fun _ => true) n → S.cheats (fun x w => ¬ S.rel x w) P ≤ ε n
/-- A false statement is accepted with probability at most `ε n`. -/
def Sound (ε : ℕ → ℝ) : Prop := ∀ n P, P.Calls (fun _ => true) n → S.cheats (fun x _ => ∀ w, ¬ S.rel x w) P ≤ ε n
end ProofSystem

/-! ## Extractable digests -/
/-- A digest of many signatures under a public table with one entry for each place. Honest tables are uniform. `world`
gives a trapdoor with a table, which should look uniform (`gap`), and `shift α` points the trapdoor at the place `α`. -/
structure DigestScheme (Place : Type) where
  (Entry Value Digits Trapdoor : Type) [finite : Fintype Entry] [inhabited : Nonempty Entry]
  limit : ℕ
  Opens : (Place → Entry) → Finset Place → Value → (Place → Digits) → Prop
  world : PMF (Trapdoor × (Place → Entry))
  shift : Place → Equiv.Perm (Place → Entry)
  decode : Trapdoor → (Place → Entry) → Finset Place → Value → Digits
namespace DigestScheme
variable {Place : Type} [Fintype Place] (D : DigestScheme Place)
attribute [instance] finite inhabited
abbrev Table := Place → D.Entry
/-- The advantage of a test that tells the table of `world` from a uniform one. -/
def gap (test : D.Table → Closed Prop) : ℝ :=
  |chance (do test (← sample D.world).2) - chance (do test (← sample (unif D.Table)))|
/-- Under a trapdoor at `α` whose noise is `narrow`, each opening of a digest over at most `limit` places has the decoded
digits at `α`. `wide` is the probability of the other trapdoors. -/
def Binds (narrow : D.Trapdoor → D.Table → Prop) : Prop := ∀ K T α s d X, (K, T) ∈ D.world.support → narrow K T → α ∈ s →
  s.card ≤ D.limit → D.Opens (D.shift α T) s d X → D.decode K (D.shift α T) s d = X α
@[inherit_doc Binds]
def wide (narrow : D.Trapdoor → D.Table → Prop) : ℝ := chance do let z ← sample D.world; pure (¬ narrow z.1 z.2)
end DigestScheme

/-! ## Aggregate schemes and the unforgeability game -/
/-- What the theorems read of a scheme. The verifier gets a submission (a key list or its salt, messages, public parts
of the aggregate) with a proof. It writes the statement from the table, the salt of the set-up and the submission. If
the proof passes and `admitted` accepts the submission on the table and the registered lists, the verifier holds each pair of `asserts` as signed. For such a
pair, `digest` is the digest that covers it,
`cover` the places that this digest sums, and `place` its own place. A key list is registered under a salt that is
drawn afresh, or that a random oracle gives if `hashed` holds of the list. -/
structure Form (Γ : Scheme) {Place : Type} (D : DigestScheme Place) where
  (Stmt Sub List' Salt : Type) [finite : Fintype Salt] [inhabited : Nonempty Salt]
  proof : ProofSystem Stmt
  hashed : List' → Prop
  admitted : (Place → D.Entry) → List (List' × Salt) → Sub → Prop
  stmt : (Place → D.Entry) → Salt → Sub → Stmt
  asserts : Sub → List (Γ.PK × Bytes)
  place : Sub → Γ.PK × Bytes → Place
  cover : Sub → Γ.PK × Bytes → Finset Place
  digest : Sub → proof.Wit → Γ.PK × Bytes → D.Value
  unpack : Γ.PK → Bytes → D.Digits → Γ.Sig
namespace Form
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) (U : ℕ)
attribute [instance] finite inhabited

/-- The calls to honest parties, among `U` honest keys. -/
inductive Call | sign (u : Fin U) (m : Bytes) | corrupt (u : Fin U) | register (l : F.List')
variable {F U} in
def Call.Answer : F.Call U → Type | .sign .. => Option Γ.Sig | .corrupt _ => Γ.SK | .register _ => F.Salt
/-- A classical adversary gets the honest keys, the whole table and the salt of the set-up, which forms with registration
may ignore. It calls the honest parties and the hash, and ends with a submission and a proof. -/
abbrev Adversary := (Fin U → Γ.PK) → D.Table → F.Salt →
  Prog (F.Call U ⊕ F.proof.In) (Two Call.Answer fun _ => F.proof.Out) (F.Sub × F.proof.Pf)
/-- A machine calls the honest parties alone. It ends with a submission, the verdict on the proof and a witness. The
game below is the game of unforgeability for the machine of an adversary. -/
abbrev Machine := (Fin U → Γ.PK) → D.Table → F.Salt → Prog (F.Call U) Call.Answer (F.Sub × Prop × F.proof.Wit)
/-- The record of the calls to honest parties. -/
structure View where (signed : List (Fin U × Bytes)) (corrupt : List (Fin U)) (lists : List (F.List' × F.Salt))
/-- The end of a run. -/
structure Run where (sub : F.Sub) (accepted : Prop) (wit : F.proof.Wit) (view : F.View U)
variable {F U}

/-- The adversary with a random oracle, then the verifier and the extractor on the oracle's log. -/
def Adversary.machine (A : F.Adversary U) : F.Machine U := fun pk T s₀ => do
  let ((o, π), log) ← (A pk T s₀).serve (keeps fun _ => unif F.proof.Out) fun _ => none
  let (ok, log) ← (F.proof.verify (F.stmt T s₀ o) π).serve F.proof.oracle log
  pure (o, ok, F.proof.extract log (F.stmt T s₀ o) π)
/-- The honest parties. Signatures come from `sign` and salts from `salt`. -/
def host (sk : Fin U → Γ.SK) (sign : Fin U → Bytes → Prog Q R (Option Γ.Sig)) (salt : F.List' → Prog Q R F.Salt) :
    (c : F.Call U) → F.View U → Prog Q R (c.Answer × F.View U)
  | .sign u m, v => do pure (← sign u m, { v with signed := (u, m) :: v.signed })
  | .corrupt u, v => pure (sk u, { v with corrupt := u :: v.corrupt })
  | .register l, v => match (if F.hashed l then v.lists.lookup l else none) with
    | some s => pure (s, v)
    | none => do let s ← salt l; pure (s, { v with lists := (l, s) :: v.lists })
/-- The public halves of the honest key pairs. -/
abbrev pub (keys : Fin U → Γ.PK × Γ.SK) (u : Fin U) : Γ.PK := (keys u).1
/-- One run of the machine among the honest parties. -/
def play (M : F.Machine U) (keys : Fin U → Γ.PK × Γ.SK) (T : D.Table) (s₀ : F.Salt)
    (sign : Fin U → Bytes → Prog Q R (Option Γ.Sig) := fun u m => inside (Γ.sign (keys u).2 m))
    (salt : F.List' → Prog Q R F.Salt := fun _ => sample (unif F.Salt)) : Prog Q R (F.Run U) := do
  let ((o, ok, w), v) ← (M (pub keys) T s₀).serve (host (fun u => (keys u).2) sign salt) ⟨[], [], []⟩
  pure ⟨o, ok ∧ F.admitted T v.lists o, w, v⟩
/-- The run forges the pair `e` under honest key `u`, which is not corrupt and was never asked to sign that message. -/
def Run.Forges (r : F.Run U) (pk : Fin U → Γ.PK) (u : Fin U) (e : Γ.PK × Bytes) : Prop :=
  r.accepted ∧ e ∈ F.asserts r.sub ∧ e.1 = pk u ∧ u ∉ r.view.corrupt ∧ (u, e.2) ∉ r.view.signed
/-- Unforgeability of the aggregate, with chosen keys and adaptive corruption. -/
def advantage (M : F.Machine U) : ℝ := chance do
  let keys ← each U fun _ => Γ.keygen
  let r ← play M keys (← sample (unif D.Table)) (← sample (unif F.Salt))
  pure (∃ u e, r.Forges (pub keys) u e)
/-- The probability that the verifier accepts while `bad` holds, on tables drawn from `table`. -/
def failure (M : F.Machine U) (table : (Fin U → Γ.PK) → PMF D.Table) (bad : F.Stmt → F.proof.Wit → Prop) : ℝ :=
  chance do
    let keys ← each U fun _ => Γ.keygen
    let T ← sample (table (pub keys))
    let s₀ ← sample (unif F.Salt)
    let r ← play M keys T s₀
    pure (r.accepted ∧ bad (F.stmt T s₀ r.sub) r.wit)
/-- In the game, the verifier accepts and the extractor finds no witness. -/
def unextracted (M : F.Machine U) : ℝ := failure M (fun _ => unif D.Table) fun x w => ¬ F.proof.rel x w
/-- With the trapdoor at the place `aim`, the verifier accepts a false statement. -/
def unsound (M : F.Machine U) (aim : (Fin U → Γ.PK) → Place) : ℝ :=
  failure M (fun pk => D.world.map fun z => D.shift (aim pk) z.2) fun x _ => ∀ w, ¬ F.proof.rel x w

/-! ## The inner game -/
/-- The signature that the trapdoor decodes for the pair `e`. -/
def decoded (K : D.Trapdoor) (T : D.Table) (o : F.Sub) (w : F.proof.Wit) (e : Γ.PK × Bytes) : Γ.Sig :=
  F.unpack e.1 e.2 (D.decode K T (F.cover o e) (F.digest o w e))
variable (F) in
/-- A player names a place. It then gets the trapdoor, the table and the salt of the set-up, and may ask for salts. Since
it knows the trapdoor, the hardness of its game does not lean on a lattice problem. -/
structure Player (Out : Type) where
  State : Type
  names : Closed (Place × State)
  plays : State → D.Trapdoor → D.Table → F.Salt → Prog F.List' (fun _ => F.Salt) Out
variable (F) in
/-- What the challenger holds at the end. -/
structure Held where
  (place : Place) (trapdoor : D.Trapdoor) (table : D.Table) (salt : F.Salt) (lists : List (F.List' × F.Salt))
/-- The probability that the player gives an output that meets `win`. All salts are drawn after the table. -/
def Player.wins {Out : Type} (Z : F.Player (Option Out)) (win : F.Held → Out → Prop) : ℝ := chance do
  let (α, z) ← Z.names
  let (K, T₀) ← sample D.world
  let T := D.shift α T₀
  let s₀ ← sample (unif F.Salt)
  let (out, lists) ← (Z.plays z K T s₀).serve (fun l lists => (fun s => (s, (l, s) :: lists)) <$> sample (unif F.Salt)) []
  pure (∃ y ∈ out, win ⟨α, K, T, s₀, lists⟩ y)
/-- The same player, with `f` applied to its output. -/
def Player.map {Out Out' : Type} (Z : F.Player (Option Out)) (f : D.Trapdoor → D.Table → Out → Out') :
    F.Player (Option Out') := ⟨Z.State, Z.names, fun z K T s₀ => Option.map (f K T) <$> Z.plays z K T s₀⟩
variable (F) in
/-- A submission, a witness for the outer relation and a pair. -/
structure Candidate where (sub : F.Sub) (wit : F.proof.Wit) (pair : Γ.PK × Bytes)
/-- The outer relation holds on an admitted submission that asserts the pair. All tests of registration and of the check
that call no oracle, the test of deferred claims among them, count here only where a form puts them in `admitted` or in the relation. -/
def Candidate.Passes (y : F.Candidate) (h : F.Held) : Prop :=
  F.admitted h.table h.lists y.sub ∧ F.proof.rel (F.stmt h.table h.salt y.sub) y.wit ∧ y.pair ∈ F.asserts y.sub
/-- **The inner game** is this construction's own assumption, a heuristic on a fixed hash with no known reduction. The
player wins if the outer relation holds while the digest decodes to no valid signature at the named place. No oracle and
no secret key enters, and the challenger can decide each win. For a faithful outer relation and a digest that binds, `Statement.Inner` bounds it by a wide
trapdoor, soundness of the inner proofs, collisions of the inner hash and false folds. -/
def inner (Z : F.Player (Option F.Candidate)) : ℝ := Z.wins fun h y => y.Passes h ∧ F.place y.sub y.pair = h.place ∧
  ¬ Valid Γ y.pair.1 y.pair.2 (decoded h.trapdoor h.table y.sub y.wit y.pair)

/-! ## The reductions

Each runs the machine once. `aim` says where the trapdoor goes, given the honest keys, and `users` which honest keys
count. A reduction looks at one forged pair at that place, its target. -/
variable (M : F.Machine U) (aim : (Fin U → Γ.PK) → Place) (users : Fin U → Prop)
def Run.target (r : F.Run U) (pk : Fin U → Γ.PK) : Option (Fin U × Γ.PK × Bytes) :=
  (List.finRange U ×ˢ F.asserts r.sub).find? fun y =>
    users y.1 ∧ r.Forges pk y.1 y.2 ∧ F.place r.sub y.2 = aim pk
/-- The test on tables. It makes all keys, shifts the table, and says whether a target exists and `good` holds. -/
def tester (good : F.Stmt → F.proof.Wit → Prop) (T₀ : D.Table) : Closed Prop := do
  let keys ← each U fun _ => Γ.keygen
  let T := D.shift (aim (pub keys)) T₀
  let s₀ ← sample (unif F.Salt)
  let r ← play M keys T s₀
  pure ((r.target aim users (pub keys)).isSome ∧ good (F.stmt T s₀ r.sub) r.wit)
/-- The forger puts its key at `u`, passes on the calls to sign under `u`, and decodes the target with its own trapdoor.
It answers a corruption of `u` with a key of its own making, and has then lost. -/
def forger [Inhabited Γ.Sig] (u : Fin U) : Γ.Forger (Bytes × Γ.Sig) := fun pk => do
  let made ← inside (each U fun _ => Γ.keygen)
  let keys := update made u (pk, (made u).2)
  let (K, T₀) ← sample D.world
  let T := D.shift (aim (pub keys)) T₀
  let r ← play M keys T (← sample (unif F.Salt)) (sign := fun i m =>
    if i = u then call (Sum.inr m) else inside (Γ.sign (keys i).2 m))
  pure ((r.target aim users (pub keys)).elim default fun y => (y.2.2, decoded K T r.sub r.wit y.2))
/-- The player makes all keys, takes its salts from the challenger, and hands over the extracted witness. It does not
read the trapdoor. -/
def player : F.Player (Option F.Candidate) where
  State := Fin U → Γ.PK × Γ.SK
  names := do let keys ← each U fun _ => Γ.keygen; pure (aim (pub keys), keys)
  plays keys _ T s₀ := do
    let r ← play M keys T s₀ (salt := call)
    pure ((r.target aim users (pub keys)).map fun y => ⟨r.sub, r.wit, y.2⟩)
end Form

/-! ## The theorems -/
open Form
/-- The adversary calls the hash at most `n` times. -/
def Form.Hashes {Γ : Scheme} {Place : Type} {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} (A : F.Adversary U) (n : ℕ) :
    Prop := ∀ pk T s, (A pk T s).Calls (·.isRight) n
/-- A true statement has an opening of each digest, with a valid signature at the pair's place. -/
def Form.Faithful {Γ : Scheme} {Place : Type} {D : DigestScheme Place} (F : Form Γ D) : Prop :=
  ∀ T s₀ lists o w e, F.admitted T lists o → F.proof.rel (F.stmt T s₀ o) w → e ∈ F.asserts o →
    F.place o e ∈ F.cover o e ∧ (F.cover o e).card ≤ D.limit ∧ ∃ X, D.Opens T (F.cover o e) (F.digest o w e) X ∧
      Valid Γ e.1 e.2 (F.unpack e.1 e.2 (X (F.place o e)))

section
variable (Γ : Scheme) [Inhabited Γ.Sig] (Place : Type) [Fintype Place] (D : DigestScheme Place) (F : Form Γ D) (U : ℕ)
  (M : F.Machine U)
/-- **Two layers, registered keys.** A pair's place is the address of its key. The theorem asks nothing of the outer
relation, the inner proofs or their hash: they enter through the inner game alone. It loses a factor `U`, as a list of
signatures does. For a tree of proofs it holds too, and `Tree` says what the inner game then needs. -/
def TwoLayer : Prop := ∀ addr : Γ.PK → Place, (∀ o e, F.place o e = addr e.1) →
  let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
  advantage M ≤ unextracted M + ∑ u, (D.gap (tester M (aim u) (· = u) F.proof.rel) +
    Γ.euf .closed (forger M (aim u) (· = u) u) + inner (player M (aim u) (· = u)))
/-- **Planting by position.** The reductions guess the place, and the forger guesses the key as well. So the forgers
number `U` times the count of places. -/
def ByPosition : Prop :=
  advantage M ≤ unextracted M + ∑ α, (D.gap (tester M (fun _ => α) ⊤ F.proof.rel) +
    ∑ u, Γ.euf .closed (forger M (fun _ => α) ⊤ u) + inner (player M (fun _ => α) ⊤))
/-- **One proof that shows the digest.** The digest does not depend on the witness, and no term depends on the extractor,
which may be taken constant. Soundness is paid once for each honest key. -/
def FlatDigest : Prop := ∀ addr : Γ.PK → Place, (∀ o e, F.place o e = addr e.1) →
  (∀ o w w' e, F.digest o w e = F.digest o w' e) → ∀ narrow, D.Binds narrow → F.Faithful →
  let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
  advantage M ≤ ∑ u, (D.gap (tester M (aim u) (· = u) ⊤) + Γ.euf .closed (forger M (aim u) (· = u) u) +
    (unsound M (aim u) + D.wide narrow))
/-- **The proof system's terms,** for a classical adversary that calls the hash at most `n` times. -/
def Extraction : Prop := ∀ (A : F.Adversary U) n ε, F.proof.Extracts ε → Hashes A n → unextracted A.machine ≤ ε n
@[inherit_doc Extraction]
def Soundness : Prop := ∀ (A : F.Adversary U) n ε aim, F.proof.Sound ε → Hashes A n → unsound A.machine aim ≤ ε n
/-- **Counts.** A forger asks for no more signatures than the machine, and a player for no more salts. -/
def Counts : Prop := ∀ aim users n,
  ((∀ pk T s, (M pk T s).Calls (· matches .sign ..) n) → ∀ u pk, (forger M aim users u pk).Calls (·.isRight) n) ∧
  ((∀ pk T s, (M pk T s).Calls (· matches .register _) n) →
    ∀ z K T s, ((player M aim users).plays z K T s).Calls (fun _ => true) n)
end

/-- No digest at all: the witness holds the signature itself. -/
def noDigest (Sig : Type) : DigestScheme Unit where
  Entry := Unit
  Value := Sig
  Digits := Sig
  Trapdoor := Unit
  limit := 1
  Opens _ _ d X := X () = d
  world := pure ((), fun _ => ())
  shift _ := 1
  decode _ _ _ d := d
/-- **One proof, no digest.** The bound names the proof's extraction error and the signature scheme, and nothing else. -/
def Flat (Γ : Scheme) [Inhabited Γ.Sig] (F : Form Γ (noDigest Γ.Sig)) (U : ℕ) (M : F.Machine U) : Prop :=
  F.Faithful → advantage M ≤ unextracted M + ∑ u, Γ.euf .closed (forger M (fun _ => ()) (· = u) u)
end Aggregate
