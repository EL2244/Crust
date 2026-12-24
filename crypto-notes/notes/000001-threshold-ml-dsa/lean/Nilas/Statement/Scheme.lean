import Nilas.Statement.RowsU
import Common.Threshold.Abort
/-! # Nilas in the common game for threshold signatures

Nilas as a scheme of `Common.Threshold`, built from the steps of `Nilas.Statement.Game`. A machine is a party, and its card
is its identity key. The key that a verifier trusts is the committee's list, which is given and needs no key generation. The
statement of a certificate (signer set, short-lived key, terms) is part of the message, and its vouches are part of the
signature. So an application approves a message under one short-lived key.

**The notion.** `short` is the one-more form for each named signer: `m` distinct signatures pass under one certificate,
and an honest party of its signer set approved the message and passed a Reveal on it in fewer than `m` runs. It contains
`Model.unapproved 4`, the highest level that is counted at approval, and levels 0 to 3 where no committee bears `T` corrupt
parties (`LevelFour`). These are not the notions of Bellare, Tessaro and Zhu, which count at release and whose requests hold
preprocessing tokens. No request here echoes a token, so levels 3 and 4 agree. The claims cover lists of distinct keys,
since a committee of the common game is a set of cards.

**Models.** The claims hold in each model of corruption. `adv` has no machine corrupt at the start, and `Starts` carries the
classical claims to any set of such machines. No claim does so for the rule and quantum forms, so under `Model.static` they
have no corrupt machine, and only cards that no machine carries are the adversary's. No step notes an erasure, so mobile corruption gives no more than adaptive
corruption: a corruption voids the claim for all keys of that party, earlier ones too.

**Not claimed.** The forms counted at release (`unanswered`, `unreleased`, `strong`), at any level: the proof counts a Reveal as
consent, also if the Answer never comes. One session for all signers: a request names the list, the signers and the
message, and the salt, digests and sum of a session come in a later message. `Model.oneMore` as it stands: it counts two
signatures as distinct if their vouches differ, and a second vouch on one statement is no forgery of an identity key.
Consent to a certificate: Open is a message of the network here, so after a command to generate a key a party vouches for
any signer set and terms, which only helps the adversary. Faults of machines: steps draw their own coins, so the scheme is
not `Tossed`, no fault of `Common.Threshold.Faults` is claimed, and the Leak of `Nilas.Statement.Leak` is not carried over.
A machine restored to a state before a Reveal could answer twice on one nonce, which the specification forbids.
Robustness, and blame, which `Nilas.Statement.Blame` states step by step for fixed hash functions, with no game. The limits of Nilas's game hold here too:
one threshold, one deployment, and a verifier with no clock, which tests the dates at the first time that the terms allow.
`Book` and `Fits` tie an approved request to a Reveal; they are an adapter to the common game, not a part of the specification.

**Assumptions.** All hashes are random oracles. Beside that, those of `Nilas.Bound` (its premise `Fit`, the identity scheme,
and ML-DSA-65's MSIS, MLWE and SelfTargetMSIS, the last two once for each Offer) and, for Theorem B's side, `Many.Splits` and MLWE with a Gaussian secret, an assumption of its own. The
quantum form is in `Nilas.Statement.SchemeQuantum`.

**That it signs.** `Nilas.Witness.Shared` prints a network that reaches a signature (`Model.Reaches`) in a toy setting, and
says how little that shows. A coordinator's run notes the signature that the network hands it, and the goal tests it.

**The reduction.** `toGame` plays the common game's host over the moves of Nilas's game. It makes one move for each move
of the adversary at most, and it follows the public part of each run by at most `T + 2` calls of the oracles for a move.
Nilas's game counts approvals by the hash of a list and the common game by the list, so a collision of that hash is paid
once more. `toGame` also tests the rules of the model, so the bounds say something only where those rules are cheap to test. -/
noncomputable section
namespace Nilas.Shared
open Common ShortLived Classical Function
variable (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.PK] (n : ℕ)

/-! ## The vocabulary -/
/-- A message: the statement of a certificate, and the context and text of FIPS 204. -/
structure Message where (S : List ℕ) (pk : PK) (terms : Terms) (ctx M : Bytes)
/-- The rest of a command: the party's place for an Offer, the string of another use of an identity key, or nothing. -/
inductive Aux | place (j : ℕ) | text (ctx M : Bytes) | nothing
abbrev types : Threshold.Types :=
  { Id := Fin n, Card := I.PK, Pub := (Rho × Mat) × List I.PK, Key := Committee I.PK, Msg := Message,
    Sig := List I.Sig × Sig, Label := Committee I.PK, Aux := Aux }
/-- The committee of a list: its threshold, the set of its keys, and the list itself as label. -/
def committee (L : Committee I.PK) : Threshold.Committee (types I n) := ⟨L.t, L.keys.toFinset, L⟩
def holding (L : Committee I.PK) : Threshold.Holding (types I n) := ⟨L, committee I n L⟩
variable {I} in
/-- The keys at the places of a signer set. -/
def signers (L : Committee I.PK) (S : List ℕ) : Finset I.PK := (S.filterMap L.key).toFinset
/-- The request to sign `m` under the list `L`. It names the signers of `m`'s statement. -/
def request (L : Committee I.PK) (m : Message) : Threshold.Request (types I n) := ⟨holding I n L, signers L m.S, m, .nothing⟩

/-! ## A machine -/
/-- The protocol messages. A party's keys are numbered in the order of its Offers. A Reveal goes to the run of an approved
request and names a key and a nonce, and the Answer goes to the same run. A coordinator holds no secret, so the network
does its work and hands it the result. -/
inductive Input
  | «open» (k : ℕ) (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Vec 6 Fq) (terms : Terms)
  | commit (k : ℕ) | finish (k : ℕ) (ops : List Seed)
  | reveal (k nonce : ℕ) (salt : Salt) (ds : List Dig) (sum : Pad P.b) | answer (ops : List Seed)
  | result (s : List I.Sig × Sig)
/-- What a step sends. -/
inductive Said
  | refused (e : Abort) | share (x : Dig × Vec 6 Fq) | opening (op : Seed) | nonce (x : Dig × Pad P.b) | vouch (σ : I.Sig)
  | response (z : Vec 5 ℤ) | signed (σ : Option I.Sig) | nothing
/-- The public book of a machine, by run: the approved requests that wait for their Reveal, and the key and nonce that a
Reveal bound. -/
structure Book where (asked : ℕ → Option (Threshold.Request (types I n))) (bound : ℕ → Option (ℕ × ℕ))
/-- A machine: the seed and matrix, its identity key, its runs of Nilas in the order of its Offers, and its book. -/
structure Machine where (a : Rho × Mat) (key : I.PK × I.SK) (runs : List (Run I.PK P.b)) (book : Book I n)
/-- What a step sends, with its notes. -/
abbrev Spoken := Said P I × List (Threshold.Note (types I n))
variable {P I n}
def say {α : Type} (f : α → Said P I) : Except Abort α → Said P I | .ok x => f x | .error e => .refused e
/-- The request is the one for its message under the list and the vouch of this run. -/
def Fits (a : Rho × Mat) (r : Run I.PK P.b) (q : Threshold.Request (types I n)) : Prop :=
  q = request I n r.L q.msg ∧ r.vouch a = some ⟨r.h, q.msg.S, q.msg.pk, q.msg.terms⟩
/-- The book after a Reveal: if it passed, the request is used up and the run holds the key and the nonce. -/
def Book.revealed (b : Book I n) (run k nonce : ℕ) : Except Abort Seed → Book I n
  | .ok _ => ⟨update b.asked run none, update b.bound run (some (k, nonce))⟩
  | .error _ => b
/-- An Answer that passed is the party's last message. -/
def released : Except Abort (Vec 5 ℤ) → List (Threshold.Note (types I n)) | .ok _ => [.release ()] | .error _ => []
/-- A step of Nilas on the machine's key number `k`. -/
def onKey {α : Type} (m : Machine P I n) (k : ℕ) (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) :
    Code I.PK P.b (Except Abort α × Machine P I n) := match m.runs[k]? with
  | some r => (fun x => (x.1, { m with runs := m.runs.set k x.2 })) <$> f r
  | none => pure (.error .state, m)
/-- One step of machine `i` in the run `run`. -/
def act (i : Fin n) (run : ℕ) : Threshold.Command (types I n) ⊕ Input P I → Machine P I n →
    Code I.PK P.b (Spoken P I n × Machine P I n)
  | .inl (.keygen c (.place j)), m =>
    if c = committee I n c.label ∧ c.label.Ok ∧ c.label.t = P.T ∧ c.label.key j = some m.key.1 then do
      let s ← sample P.share; let op ← sample (unif Seed)
      let x ← offer P m.a i c.label j s op
      pure ((.share x.2, []), { m with runs := m.runs ++ [x.1] })
    else pure ((.refused .malformed, []), m)
  | .inl (.sign q), m => pure ((.nothing, []), { m with book := ⟨update m.book.asked run (some q), m.book.bound⟩ })
  | .inl (.other (.text ctx M)), m => if ctx.length ≤ 255 ∧ ¬ Reserved P.T ctx M then
      (fun σ => ((.signed σ, []), m)) <$> onH P I (I.sign m.key.2 (formatted ctx M))
    else pure ((.signed none, []), m)
  | .inl _, m => pure ((.nothing, []), m)
  | .inr (.open k S ds salt sum terms), m =>
    (fun x => ((say .opening x.1, []), x.2)) <$> onKey m k («open» P S ds salt sum terms)
  | .inr (.commit k), m => do
    let y ← sample P.nonce; let op ← sample (unif Seed)
    (fun x => ((say .nonce x.1, []), x.2)) <$> onKey m k (commit P m.a y op)
  | .inr (.finish k ops), m => do
    let x ← onKey m k (finish P m.a ops)
    match x.1 with
    | .ok v => (fun σ => ((σ.elim (.refused .identity) .vouch, []), x.2)) <$> onH P I (I.sign m.key.2 v)
    | .error e => pure ((.refused e, []), x.2)
  | .inr (.reveal k nonce salt ds sum), m => match m.book.asked run with
    | some q => if ∃ r ∈ m.runs[k]?, Fits m.a r q then
        (fun x => ((say .opening x.1, []), { x.2 with book := m.book.revealed run k nonce x.1 })) <$>
          onKey m k (reveal P m.a nonce salt ds sum q.msg.ctx q.msg.M)
      else pure ((.refused .state, []), m)
    | none => pure ((.refused .state, []), m)
  | .inr (.answer ops), m => match m.book.bound run with
    | some b => (fun x => ((say .response x.1, released x.1), x.2)) <$> onKey m b.1 (answer P m.a b.2 ops)
    | none => pure ((.refused .state, []), m)
  | .inr (.result s), m => pure ((.nothing, [.signature s]), m)

/-! ## The scheme and the notion -/
/-- The output of Nilas's game for a list, a message, vouches and signatures, at the first time that the terms allow. -/
def output (L : Committee I.PK) (m : Message) (vouches : List I.Sig) (sigs : List Sig) : Output I :=
  ⟨L, ⟨m.S, m.pk.rho, m.pk.A, m.pk.t1, m.terms, vouches⟩, m.terms.notBefore, m.ctx, m.M, sigs⟩
variable (P) in
/-- Nilas's verifier, on one certificate and any number of signatures. A key with the game's seed has the game's matrix. -/
def check (a : Rho × Mat) (L : Committee I.PK) (m : Message) (vouches : List I.Sig) (sigs : List Sig) : Code I.PK P.b Prop :=
  (fun ok => ok ∧ (m.pk.rho = a.1 → m.pk.A = a.2)) <$> verifier P I a (output L m vouches sigs)
variable (P I n)
abbrev scheme : Threshold.Scheme (types I n) (Point I.PK P.b) Point.Ans where
  In := Input P I
  Out := Said P I
  State := Machine P I n
  setup := do
    let a ← sample (unif (Rho × Mat))
    let keys ← each n fun _ => onH P I I.keygen
    pure ((a, (List.ofFn keys).map (·.1)), fun i => ⟨a, keys i, [], ⟨fun _ => none, fun _ => none⟩⟩, ())
  card pub i := pub.2.getD i default
  given _ h := h = holding I n h.key ∧ h.key.keys.Nodup
  coins := pure ()
  step i run x _ m := Threshold.onOracles (act i run x m)
  ideal _ _ x := x.elim
  verify pub L m s := check P pub.1 L m s.1 [s.2]
/-- The adversary names a holding, a message, the vouches of its certificate and signatures. -/
structure Claim where (origin : Threshold.Holding (types I n)) (msg : Message) (vouches : List I.Sig) (sigs : List Sig)
abbrev Forger (α : Type) := Threshold.Adversary (scheme P I n) α
variable {P I n} (M : Threshold.Model (scheme P I n))
/-- A Reveal passed in this run of machine `i`. -/
def Revealed (w : Threshold.Log (scheme P I n)) (i : Fin n) (run : ℕ) : Prop :=
  ∃ k nonce salt ds sum op notes, .step i run (.inr (.reveal k nonce salt ds sum)) (.opening op) notes ∈ w.events
/-- The runs in which the party `x` approved the request `q` and then passed a Reveal. This is at most `Model.times`, which counts
approvals alone. -/
def approvals (w : Threshold.Log (scheme P I n)) (x : I.PK) (q : Threshold.Request (types I n)) : ℕ :=
  Set.ncard {u : Fin n × ℕ | (scheme P I n).card w.pub u.1 = x ∧ w.Started u.1 u.2 (.sign q) ∧ Revealed w u.1 u.2}
/-- **The one-more form for each named signer.** The verifier passes `m` distinct signatures under one certificate of a given
list, and an honest party of the signer set approved the request for the message and passed a Reveal on it
in fewer than `m` runs. -/
def short : Threshold.Goal (scheme P I n) (Claim I n) := fun c g => do
  let ok ← check P g.log.pub.1 c.origin.key c.msg c.vouches c.sigs
  pure (ok ∧ c.sigs.Nodup ∧ (scheme P I n).given g.log.pub c.origin ∧ ∃ x ∈ signers c.origin.key c.msg.S,
    M.Honest g.log c.origin x ∧ approvals g.log x (request I n c.origin.key c.msg) < c.sigs.length)
/-- The chance of a goal, with all hashes random oracles and no machine corrupt at the start. -/
def adv {α : Type} (win : Threshold.Goal (scheme P I n) α) (A : Forger P I n α) : ℝ := M.adv (.random Point.law) ∅ win A
/-- A forgery of the hierarchy, as a claim with one signature. -/
def single (A : Forger P I n (Threshold.Forgery (types I n))) : Forger P I n (Claim I n) :=
  fun i => (fun f => ⟨f.origin, f.msg, f.sig.1, [f.sig.2]⟩) <$> A i

/-! ## The reduction -/
variable (P I n) in
/-- What the reduction keeps: the common game's log, the books, the number of runs, and each run with its secrets left out. -/
structure Relay where
  (log : Threshold.Log (scheme P I n)) (books : Fin n → Book I n) (next : ℕ) (shown : ℕ → Option (Run I.PK P.b))
variable (P I) in
abbrev Below := Prog (Move P I) Move.Reply
def move (x : Move P I) : Below P I x.Reply := call x
/-- A program on the oracles, through the moves of Nilas's game. -/
def onPoints {α : Type} (p : Code I.PK P.b α) : Below P I α := p.via fun x => move (.point x)
/-- The number in Nilas's game of key number `k` of machine `i`. -/
def Relay.number (s : Relay P I n) (i : Fin n) (k : ℕ) : Option ℕ :=
  ((List.range s.next).filter fun ℓ => ∃ r ∈ s.shown ℓ, r.p = i)[k]?
/-- Repeats a step that reads public values alone on the public part of run `ℓ`. -/
def Relay.follow {α : Type} (s : Relay P I n) (ℓ : ℕ) (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) :
    Below P I (Relay P I n) := match s.shown ℓ with
  | some r => (fun x => { s with shown := update s.shown ℓ (some x.2) }) <$> onPoints (f r)
  | none => pure s
/-- A step of machine `i`, by one move of Nilas's game at most. -/
def pass (i : Fin n) (run : ℕ) : Threshold.Command (types I n) ⊕ Input P I → Relay P I n →
    Below P I (Spoken P I n × Relay P I n)
  | .inl (.keygen c (.place j)), s => if c = committee I n c.label then do
      match ← move (.offer i c.label j) with
      | .ok x => do
        let h ← move (.point (.list c.label))
        let r : Run I.PK P.b := ⟨i, c.label, h, j, 0, 0, x.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩
        pure ((.share x, []), { s with next := s.next + 1, shown := update s.shown s.next (some r) })
      | .error e => pure ((.refused e, []), s)
    else pure ((.refused .malformed, []), s)
  | .inl (.sign q), s =>
    pure ((.nothing, []), { s with books := update s.books i ⟨update (s.books i).asked run (some q), (s.books i).bound⟩ })
  | .inl (.other (.text ctx M)), s => (fun σ => ((.signed σ, []), s)) <$> move (.other i ctx M)
  | .inl _, s => pure ((.nothing, []), s)
  | .inr (.open k S ds salt sum terms), s => match s.number i k with
    | some ℓ => do
      let x ← move (Move.«open» ℓ S ds salt sum terms)
      (fun s' => ((say .opening x, []), s')) <$> s.follow ℓ («open» P S ds salt sum terms)
    | none => pure ((.refused .state, []), s)
  | .inr (.commit k), s => match s.number i k with
    | some ℓ => (fun x => ((say .nonce x, []), s)) <$> move (.commit ℓ)
    | none => pure ((.refused .state, []), s)
  | .inr (.finish k ops), s => match s.number i k with
    | some ℓ => do
      let x ← move (.finish ℓ ops)
      (fun s' => ((say .vouch x, []), s')) <$> s.follow ℓ (finish P s.log.pub.1 ops)
    | none => pure ((.refused .state, []), s)
  | .inr (.reveal k nonce salt ds sum), s => match (s.books i).asked run, s.number i k with
    | some q, some ℓ => if ∃ r ∈ s.shown ℓ, Fits s.log.pub.1 r q then
        (fun x => ((say .opening x, []), { s with books := update s.books i ((s.books i).revealed run k nonce x) })) <$>
          move (.reveal ℓ nonce salt ds sum q.msg.ctx q.msg.M)
      else pure ((.refused .state, []), s)
    | _, _ => pure ((.refused .state, []), s)
  | .inr (.answer ops), s => match (s.books i).bound run with
    | some b => match s.number i b.1 with
      | some ℓ => (fun x => ((say .response x, released x), s)) <$> move (.answer ℓ b.2 ops)
      | none => pure ((.refused .state, []), s)
    | none => pure ((.refused .state, []), s)
  | .inr (.result x), s => pure ((.nothing, [.signature x]), s)
/-- The common game's host, over Nilas's game. -/
def relay : (x : Threshold.Move (scheme P I n)) → Relay P I n → Below P I (x.Reply × Relay P I n)
  | .oracle x, s => (·, s) <$> move (.point x)
  | .step i run x, s => if ¬ s.log.Corrupt i ∧ M.allows s.log i run x ∧ (x.isLeft → ∀ t, ¬ s.log.Started i run t) then
      (fun y => (some y.1, { y.2 with log := s.log.add (.step i run x y.1.1 y.1.2) })) <$> pass i run x s
    else pure (none, s)
  | .corrupt i, s => if M.corruptible s.log i ∧ ¬ s.log.Corrupt i then
      (fun y => (y.map fun z => ⟨s.log.pub.1, (s.log.pub.2.getD i default, z.1), z.2, s.books i⟩,
        { s with log := s.log.add (.corrupt i) })) <$> move (.corrupt i)
    else pure (none, s)
  | .ideal _ x, _ => x.elim
/-- The adversary of Nilas's game. -/
def toGame (A : Forger P I n (Claim I n)) : Adversary P I := fun pub =>
  (fun r => output r.1.origin.key r.1.msg r.1.vouches r.1.sigs) <$>
    (A (pub, fun _ => none)).serve (relay M) ⟨⟨pub, []⟩, fun _ => ⟨fun _ => none, fun _ => none⟩, 0, fun _ => none⟩

/-! ## Machines that are corrupt from the start -/
/-- The model `M`, in which the machines of `C` may be corrupted as well. -/
def early (C : Finset (Fin n)) : Threshold.Model (scheme P I n) := { M with corruptible := fun w i => i ∈ C ∨ M.corruptible w i }
/-- Corrupts the machines of a list, the last one first, and returns their states. -/
def taking : List (Fin n) → Prog (Threshold.Move (scheme P I n)) Threshold.Move.Reply (Fin n → Option (Machine P I n))
  | [] => pure fun _ => none
  | i :: l => do
    let f ← taking l
    update f i <$> call (R := Threshold.Move.Reply) (Threshold.Move.corrupt (S := scheme P I n) i)
/-- The adversary that corrupts the machines of `C` by its first moves. -/
def seizing {α : Type} (C : Finset (Fin n)) (A : Forger P I n α) : Forger P I n α := fun i => do
  A (i.1, ← taking C.toList)

/-! ## The claims -/
/-- Commands to generate a key, which are the Offers. -/
def isKeygen : Threshold.Move (scheme P I n) → Bool | .step _ _ (.inl (.keygen ..)) => true | _ => false
/-- At most `qS` moves other than oracle calls, `U` commands to generate a key, and `w` signatures in the output. -/
def Moved (A : Forger P I n (Claim I n)) (qS U w : ℕ) : Prop := ∀ i,
  (A i).Calls (fun x => !x.isOracle) qS ∧ (A i).Calls isKeygen U ∧ Leaves (fun c => c.sigs.length ≤ w) (A i)
/-- **The common game is carried to Nilas's.** The reduction keeps the counts of moves and passes the rules on oracles on,
with `(T + 2) qS` calls of its own, and it wins Nilas's game as often, but for a collision of the hash of lists. -/
def Carries : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.PK] (n qS U w qI : ℕ)
  (M : Threshold.Model (scheme P I n)) (A : Forger P I n (Claim I n)) (v : Rules), Bounded I qI → Moved A qS U w →
  v.Bounds Threshold.Move.isOracle A →
  let v' := v.under id ((P.T + 2) * qS)
  Moves P I (toGame M A) qS U w ∧ v'.Bounds Move.isOracle (toGame M A) ∧
    adv M (short M) A ≤ chance P I n (toGame M A) + v'.collide 1 (own P n qS w qI) (1 / 2 ^ 512)
/-- The same for a classical adversary with `q` calls of the oracles. -/
def CarriesCounted : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.PK] (n q qS U w qI : ℕ)
  (M : Threshold.Model (scheme P I n)) (A : Forger P I n (Claim I n)), Bounded I qI → Moved A qS U w →
  (∀ i, (A i).Calls Threshold.Move.isOracle q) →
  let q' := q + (P.T + 2) * qS
  Counted P I (toGame M A) q' qS U w ∧
    adv M (short M) A ≤ chance P I n (toGame M A) + (calls P n q' qS w qI : ℝ) ^ 2 / 2 ^ 513
/-- Machines that are corrupt from the start cost one move each: the game with them is the game with none, for the adversary
that corrupts them first, in the model `early M C` that allows it. So the classical claims cover static corruption. -/
def Starts : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.PK] (n : ℕ)
  (M : Threshold.Model (scheme P I n)) (C : Finset (Fin n)) (A : Forger P I n (Claim I n)),
  M.adv (.random Point.law) C (short M) A = adv (early M C) (short (early M C)) (seizing C A) ∧
  (∀ qS U w, Moved A qS U w → Moved (seizing C A) (qS + C.card) U w) ∧
  ∀ q, (∀ i, (A i).Calls Threshold.Move.isOracle q) → ∀ i, (seizing C A i).Calls Threshold.Move.isOracle q
/-- A forgery at level 4, counted at approval, is a win of `short` with one signature. So is a forgery at a lower level, in a
model in which no committee bears `T` corrupt parties. -/
def LevelFour : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.PK] (n : ℕ)
  (M : Threshold.Model (scheme P I n)) (C : Finset (Fin n)) (A : Forger P I n (Threshold.Forgery (types I n))),
  M.adv (.random Point.law) C (M.unapproved 4) A ≤ M.adv (.random Point.law) C (short M) (single A) ∧
  ((∀ c B, M.tolerates c B → B.card < c.T) →
    ∀ l, M.adv (.random Point.law) C (M.unapproved l) A ≤ M.adv (.random Point.law) C (short M) (single A))
/-- **Nilas in the common game, against classical adversaries**: the right sides of Theorems A and B at the reduction,
and one more collision. Theorem B's side has one term of SelfTargetMSIS for each party. It asks that each output names a
list of distinct keys. An output that wins does, but no claim replaces the other outputs. -/
def Bound : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.PK] [Inhabited I.Sig] (W : Widths)
  (eS μ : ℝ) (n q qS U w qI : ℕ) (M : Threshold.Model (scheme P I n)) (A : Forger P I n (Claim I n)),
  (signer P).Fit W eS μ → Bounded I qI → Moved A qS U w → (∀ i, (A i).Calls Threshold.Move.isOracle q) →
  let q' := q + (P.T + 2) * qS
  let twins : ℝ := (calls P n q' qS w qI : ℝ) ^ 2 / 2 ^ 513
  adv M (short M) A ≤ classicalSide P I W eS μ n q' qS U w qI (toGame M A) + twins ∧
    ∀ σ0, Many.Splits (signer P) W σ0 → (∀ i, Leaves (fun c => c.origin.key.keys.Nodup) (A i)) →
      adv M (short M) A ≤ Nilas.U.classicalSide P I U W σ0 eS μ n 1 q' qS w qI (toGame M A) + twins
/-- **Nilas in the common game, under the rules on oracles.** -/
def BoundRules : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.PK] [Inhabited I.Sig] (W : Widths)
  (eS μ : ℝ) (n qS U w qI : ℕ) (M : Threshold.Model (scheme P I n)) (A : Forger P I n (Claim I n)) (v : Rules),
  (signer P).Fit W eS μ → Bounded I qI → Moved A qS U w → v.Bounds Threshold.Move.isOracle A →
  let v' := v.under id ((P.T + 2) * qS)
  adv M (short M) A ≤ rulesSide P I W eS μ n qS U w qI (toGame M A) v' + v'.collide 1 (own P n qS w qI) (1 / 2 ^ 512)
instance (L : ℕ) : Inhabited (stock L).PK := ⟨(((0, 0), 0) : (Rho × Mat) × Vec 6 Fq)⟩
/-- **At the rows**, with ML-DSA-65 identity keys, against classical adversaries, with any machines `C` corrupt from the start: the
figures of `Nilas.AtRows` and of `Nilas.U.AtRows` at `R = 1`, and `2^-257` for the collision. -/
def AtRows : Prop := ∀ w ∈ rows, ∀ (T L n q qS U m : ℕ) (M : Threshold.Model (scheme (rowParams w T) (stock L) n))
  (C : Finset (Fin n)) (A : Forger (rowParams w T) (stock L) n (Claim (stock L) n)), Moved A qS U m →
  (∀ i, (A i).Calls Threshold.Move.isOracle q) →
  calls (rowParams w T) n (q + (T + 2) * (qS + C.card)) (qS + C.card) m (2 * L + 4) ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  let 𝒜 := toGame (early M C) (seizing C A)
  M.adv (.random Point.law) C (short M) A ≤ outer w T L n 𝒜 m + 1.004 * lattice w T L n U 𝒜 + 1 / 2 ^ 203 + 1 / 2 ^ 257 ∧
    ((∀ i, Leaves (fun c => c.origin.key.keys.Nodup) (A i)) → M.adv (.random Point.law) C (short M) A ≤ outer w T L n 𝒜 m +
      (1 + 1 / 2 ^ 23) * Nilas.U.lattice w T L n 1 U 𝒜 + 1 / 2 ^ 203 + n / 2 ^ 149 + n / 2 ^ 240 + 1 / 2 ^ 257)
/-- The same figures for the notions of the common game counted at approval, at each level, where no committee bears `T`
corrupt parties. -/
def LevelsAtRows : Prop := ∀ w ∈ rows, ∀ (T L n q qS U : ℕ) (M : Threshold.Model (scheme (rowParams w T) (stock L) n))
  (C : Finset (Fin n)) (A : Forger (rowParams w T) (stock L) n (Threshold.Forgery (types (stock L) n))),
  (∀ c B, M.tolerates c B → B.card < c.T) → Moved (single A) qS U 1 → (∀ i, (single A i).Calls Threshold.Move.isOracle q) →
  calls (rowParams w T) n (q + (T + 2) * (qS + C.card)) (qS + C.card) 1 (2 * L + 4) ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  let 𝒜 := toGame (early M C) (seizing C (single A))
  ∀ l, M.adv (.random Point.law) C (M.unapproved l) A ≤
    outer w T L n 𝒜 1 + 1.004 * lattice w T L n U 𝒜 + 1 / 2 ^ 203 + 1 / 2 ^ 257
end Nilas.Shared
