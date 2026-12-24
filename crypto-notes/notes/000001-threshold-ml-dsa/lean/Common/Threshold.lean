import Common.Oracle
/-! # The security game for threshold signatures

One game serves every design. The adversary is the network and the coordinator. It starts runs at honest parties, feeds
them messages in any order, calls the hash oracles and corrupts parties. The game keeps a log of what honest parties were
told to do and what they announced, and each security notion is a predicate on that log.

* A *scheme* gives each party a state machine for key generation, preprocessing, signing and resharing.
* A *model* says which parties of a committee may be corrupt, when they may be corrupted, and which steps may run.
* Committees are named during the game, so one game covers many keys, many committees and resharing.
* The levels of unforgeability are those of Bellare, Tessaro and Zhu (ePrint 2022/833, Figures 2 and 3), read for interactive signing. A command to reshare
  counts as consent also if the party refuses it or takes it as a new party, so the adversary can make a key count as lost by commands. `Threshold/Refused`
  states wins without this loss, and when a bound carries over to them.

Three rules keep a claim honest.
* A scheme that never makes a key, never erases or never blames meets the notions that read those notes. So a claim
  states beside them that a network that it prints, with the most corrupt parties that it bears, reaches a signature
  (`Model.Reaches` in `Threshold/Abort`), and a claim under mobile corruption states when a party notes `erased`.
* The run number is the network's label for a run. This game never starts a run twice, but a scheme may not rely on that
  for fresh values: under `Scheme.restoring` the network starts one run again.
* An ideal resource must give a corrupt caller all that its machine could get, tell honest parties nothing about who is
  corrupt, and leave the network its power to delay; a claim prints its resources.
  `Threshold/Resources` has channels, a log (which departs from the rule on delay) and a computation with abort.

`Threshold/Faults` has the faults of machines (no erasure, leaks, restored backups, repeated or chosen coins),
`Threshold/Network` a network that delivers, and `Threshold/Abort` correctness, robustness and identifiable abort of
one signing session. -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function

/-! ## What an operator tells a party, and what a party announces -/

/-- The public vocabulary of a scheme. `Id` numbers the machines that the game runs. `Card` is the name under which a
committee lists a party: an index, or its long-term public keys. `Pub` is the public output of the set-up. `Key` is what a
verifier trusts: a public key, a root key or a list of members. With certified keys, the certificate's statement is part
of `Msg` and its signatures are part of `Sig`. `Aux` is the rest of a command, such as a session name or preprocessing
tokens. An instance should be an `abbrev`. -/
structure Types where
  (Id Card Pub Key Msg Sig : Type) (Label : Type := ℕ) (Aux Token Mark Proof : Type := Unit)
variable {τ : Types} {O α : Type} {RO : O → Type}

/-- Any `T` of the parties sign. The label holds the rest: an epoch, the parameters, the order of the parties. -/
structure Committee (τ : Types) where (T : ℕ) (parties : Finset τ.Card) (label : τ.Label)
/-- A key as one committee holds it. -/
structure Holding (τ : Types) where (key : τ.Key) (com : Committee τ)
/-- A request to sign, the leader request of Bellare, Tessaro and Zhu. -/
structure Request (τ : Types) where (share : Holding τ) (signers : Finset τ.Card) (msg : τ.Msg) (aux : τ.Aux)

/-- A command starts a run. It stands for the consent of the party's operator or application, and the game logs it. -/
inductive Command (τ : Types)
  /-- Take part in key generation for the committee. -/
  | keygen (c : Committee τ) (aux : τ.Aux)
  /-- Take part in moving a key to a new committee, as an old party or a new one. -/
  | reshare (old : Holding τ) (new : Committee τ) (aux : τ.Aux)
  /-- Approve the message, and take part in signing it. -/
  | sign (r : Request τ)
  /-- Act as an honest coordinator that gathers the signature of one request. -/
  | coordinate (r : Request τ)
  /-- Any work that needs no approval: preprocessing, recovery, other uses of long-term keys. -/
  | other (aux : τ.Aux)

/-- What a step announces beside its protocol message. The adversary sees it. The notions read these notes, so they are
part of what a claim says: a scheme that notes a release early claims less. -/
inductive Note (τ : Types)
  /-- Key generation or resharing has ended, and the party holds a share of this key. -/
  | key (k : τ.Key)
  /-- The party has erased its share of this holding, and will not take it again. -/
  | erased (h : Holding τ)
  /-- The party issues a preprocessing token. -/
  | token (x : τ.Token)
  /-- The party releases its last message toward the signature with this mark, such as its commitment hash. -/
  | release (y : τ.Mark)
  /-- A coordinator outputs a signature. -/
  | signature (s : τ.Sig)
  /-- A coordinator blames a party. -/
  | blame (c : τ.Card) (p : τ.Proof)
  /-- A coordinator gives up. -/
  | abort

/-- A threshold signature scheme. Parties call the oracles `O`, which the adversary shares, and ideal resources through
`Ask`: private channels, an ordered log, an ideal computation. A protocol with no ideal resource keeps the defaults. -/
structure Scheme (τ : Types) (O : Type) (RO : O → Type) where
  (In Out State : Type) (Coins Shared : Type := Unit) (Ask : Type := Empty) (Ans : Ask → Type := fun _ => Unit)
  /-- The trusted set-up: public parameters, the machines' long-term keys and, with a dealer, keys and shares. -/
  setup : Prog O RO (τ.Pub × (τ.Id → State) × Shared)
  card : τ.Pub → τ.Id → τ.Card
  /-- The keys that need no key generation: a dealer's key, or a key that is the list of members itself. -/
  given : τ.Pub → Holding τ → Prop := fun _ _ => False
  /-- The fresh coins that each step gets. -/
  coins : PMF Coins
  /-- One atomic step of a machine in one of its runs, on a command or a protocol message. -/
  step : τ.Id → ℕ → Command τ ⊕ In → Coins → State → Prog (O ⊕ Ask) (Two RO Ans) ((Out × List (Note τ)) × State)
  /-- The ideal resources. They know who is corrupt and who calls, where `none` is the adversary in its own name. A
  resource must give a corrupt caller all that its machine could get, and must not tell honest parties who is corrupt. -/
  ideal : (τ.Id → Prop) → Option τ.Id → (x : Ask) → Shared → Prog O RO (Ans x × Shared)
  verify : τ.Pub → τ.Key → τ.Msg → τ.Sig → Prog O RO Prop
  /-- The token that a request echoes for a party. Level 3 and the goals on sessions in `Threshold/Abort` read it. -/
  echo : τ.Aux → τ.Card → Option τ.Token := fun _ _ => none
/-- A program on the oracles alone, as part of a step. -/
def onOracles {Ask : Type} {Ans : Ask → Type} (p : Prog O RO α) : Prog (O ⊕ Ask) (Two RO Ans) α :=
  p.via fun x => call (R := Two RO Ans) (.inl x)

/-! ## The game -/
variable {S : Scheme τ O RO}

inductive Event (S : Scheme τ O RO)
  | step (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (out : S.Out) (notes : List (Note τ))
  | corrupt (i : τ.Id)
/-- The public record of the game, newest event first. The adversary knows all of it. -/
structure Log (S : Scheme τ O RO) where (pub : τ.Pub) (events : List (Event S))
def Log.add (w : Log S) (e : Event S) : Log S := ⟨w.pub, e :: w.events⟩
def Log.Corrupt (w : Log S) (i : τ.Id) : Prop := .corrupt i ∈ w.events
/-- Machine `i` started the run on the command. A corrupt machine takes no step, so it was honest then. -/
def Log.Started (w : Log S) (i : τ.Id) (run : ℕ) (t : Command τ) : Prop := ∃ o n, .step i run (.inl t) o n ∈ w.events
def Log.Noted (w : Log S) (i : τ.Id) (run : ℕ) (y : Note τ) : Prop := ∃ x o n, .step i run x o n ∈ w.events ∧ y ∈ n
/-- The state of the game. -/
structure Config (S : Scheme τ O RO) where (log : Log S) (state : τ.Id → S.State) (shared : S.Shared)

/-- The corruption and network model. Its rules read the log alone. -/
structure Model (S : Scheme τ O RO) where
  /-- The sets of corrupt parties that a committee bears. -/
  tolerates : Committee τ → Finset τ.Card → Prop
  /-- The machines that the adversary may corrupt now, beside those that are corrupt from the start. -/
  corruptible : Log S → τ.Id → Prop := fun _ _ => False
  /-- A corruption does not count against a holding that the machine has erased before. A claim under it states when a
  party notes `erased`. -/
  mobile : Prop := False
  /-- The steps that may run: caps on honest work, duties of operators, what the network may deliver. A rule that forbids
  concurrent sessions rules out the concurrent attacks on Schnorr-like schemes, so each claim states its rule. -/
  allows : Log S → τ.Id → ℕ → Command τ ⊕ S.In → Prop := fun _ _ _ _ => True
/-- Static corruption of at most `f c` parties of each committee `c`, and always fewer than its threshold: `f` is `T - 1`
for all but one, or less for an honest majority. -/
def Model.static (f : Committee τ → ℕ) : Model S := { tolerates c B := #B < c.T ∧ #B ≤ f c }
def Model.adaptive (f : Committee τ → ℕ) : Model S := { static f with corruptible _ _ := True }
/-- Adaptive corruption across epochs. A machine that is set free comes back as a new machine with a new card. -/
def Model.roaming (f : Committee τ → ℕ) : Model S := { adaptive f with mobile := True }

inductive Move (S : Scheme τ O RO)
  | oracle (x : O) | step (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) | corrupt (i : τ.Id)
  | ideal (caller : Option τ.Id) (x : S.Ask)
abbrev Move.Reply : Move S → Type
  | oracle x => RO x | step .. => Option (S.Out × List (Note τ)) | corrupt _ => Option S.State
  | ideal _ x => Option (S.Ans x)
/-- Marks the calls that a quantum adversary may make in superposition. -/
def Move.isOracle : Move S → Bool | oracle _ => true | _ => false
/-- The adversary gets the public output of the set-up and the states of the machines that are corrupt from the start. -/
abbrev Adversary (S : Scheme τ O RO) (α : Type) := τ.Pub × (τ.Id → Option S.State) → Prog (Move S) Move.Reply α

/-- How the calls of machine `i` reach the oracles and the ideal resources. -/
def Scheme.link (S : Scheme τ O RO) (bad : τ.Id → Prop) (i : τ.Id) :
    (x : O ⊕ S.Ask) → S.Shared → Prog O RO (Two RO S.Ans x × S.Shared)
  | .inl x, z => (·, z) <$> call x
  | .inr x, z => S.ideal bad (some i) x z
variable (M : Model S)
/-- How the game answers a move. A refused move gets `none` and changes nothing. Each run starts once, and each machine is
corrupted once. -/
def Model.answer : (x : Move S) → Config S → Prog O RO (x.Reply × Config S)
  | .oracle x, g => (·, g) <$> call x
  | .step i run x, g =>
    if ¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then do
      let ((y, s), z) ← (S.step i run x (← sample S.coins) (g.state i)).serve (S.link g.log.Corrupt i) g.shared
      pure (some y, ⟨g.log.add (.step i run x y.1 y.2), update g.state i s, z⟩)
    else pure (none, g)
  | .corrupt i, g =>
    pure (if M.corruptible g.log i ∧ ¬ g.log.Corrupt i then (some (g.state i), { g with log := g.log.add (.corrupt i) })
      else (none, g))
  | .ideal c x, g => if ∀ i ∈ c, g.log.Corrupt i then
      (fun r => (some r.1, { g with shared := r.2 })) <$> S.ideal g.log.Corrupt c x g.shared
    else pure (none, g)
/-- Runs the adversary, with the machines of `C` corrupt from the start. -/
def Model.play (C : Finset τ.Id) (A : Adversary S α) : Prog O RO (α × Config S) := do
  let (pub, state, shared) ← S.setup
  (A (pub, fun i => if i ∈ C then some (state i) else none)).serve M.answer
    ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩
/-- A winning condition reads the adversary's output and the last state, and may call the oracles to verify. -/
abbrev Goal (S : Scheme τ O RO) (α : Type) := α → Config S → Prog O RO Prop
def Model.game (C : Finset τ.Id) (win : Goal S α) (A : Adversary S α) : Prog O RO Prop := do
  let (a, g) ← M.play C A; win a g
/-- The chance that the adversary reaches the goal, when `E` answers the oracles. -/
def Model.adv (E : Env O RO) (C : Finset τ.Id) (win : Goal S α) (A : Adversary S α) : ℝ := E.Pr (M.game C win A)

/-! ## Which keys are protected -/
variable (w : Log S)
/-- A machine with the card `c` meets `P`. -/
def Log.Party (c : τ.Card) (P : τ.Id → Prop) : Prop := ∃ i, S.card w.pub i = c ∧ P i
/-- The party counts as honest for the holding. A card that no machine of the game carries is the adversary's. -/
def Model.Honest (h : Holding τ) (c : τ.Card) : Prop := w.Party c (fun _ => True) ∧
  ¬ w.Party c fun i => w.Corrupt i ∧ ¬ (M.mobile ∧ ∃ run, w.Noted i run (.erased h))
/-- The parties that meet `P` and the corrupt parties together reach the threshold. -/
def Model.Enough (h : Holding τ) (P : τ.Card → Prop) : Prop :=
  h.com.T ≤ #{c ∈ h.com.parties | P c ∨ ¬ M.Honest w h c}
def Model.Fit (h : Holding τ) : Prop := M.tolerates h.com {c ∈ h.com.parties | ¬ M.Honest w h c}
/-- The key is given, or a party of the committee ended key generation with it while it was honest. A key counts from
then on, even if that party is corrupted later. -/
def Log.Born (h : Holding τ) : Prop := S.given w.pub h ∨ ∃ c ∈ h.com.parties,
  w.Party c fun i => ∃ run aux, w.Started i run (.keygen h.com aux) ∧ w.Noted i run (.key h.key)
/-- Parties of `h` agreed to move its key to `new`, in one session. At level 0 one honest party is enough. Above level 0,
`strict` holds, and they and the corrupt parties must reach the threshold in that one session: so above level 0 an old
party releases nothing of its share until it has seen the threshold of consents to this session, which costs a round.
A session is read as the value `aux`: consents under different values do not add up, and consents under one value add up over all runs, also where `aux` names only the request. -/
def Model.Agreed (strict : Bool) (h : Holding τ) (new : Committee τ) : Prop := ∃ aux,
  let P (c : τ.Card) := w.Party c fun i => ∃ run, w.Started i run (.reshare h new aux)
  if strict then M.Enough w h P else ∃ c ∈ h.com.parties, P c
/-- The holdings to which the key of `h₀` was agreed to move, step by step. The claim asks each of them to stay within
the bound, whether or not the move ended. -/
inductive Model.Reach (strict : Bool) (h₀ : Holding τ) : Holding τ → Prop
  | first : Reach strict h₀ h₀
  | next {h new} : Reach strict h₀ h → M.Agreed w strict h new → Reach strict h₀ ⟨h.key, new⟩
/-- The holdings that honest parties took: the move was agreed, and an honest new party ended it with the key.
Approvals are read on these holdings alone. -/
inductive Model.Line (strict : Bool) (h₀ : Holding τ) : Holding τ → Prop
  | first : Line strict h₀ h₀
  | next {h new c'} : Line strict h₀ h → M.Agreed w strict h new → c' ∈ new.parties →
      w.Party c' (fun i => ∃ run aux, w.Started i run (.reshare h new aux) ∧ w.Noted i run (.key h.key)) →
      Line strict h₀ ⟨h.key, new⟩
/-- The claims cover a key that was born and whose agreed committees all stay within the model's bound. -/
def Model.Protects (strict : Bool) (h₀ : Holding τ) : Prop := w.Born h₀ ∧ ∀ h, M.Reach w strict h₀ h → M.Fit w h

/-! ## Unforgeability -/
/-- The party's application approved the request, whether or not the party went on. -/
def Log.Approved (c : τ.Card) (r : Request τ) : Prop := w.Party c fun i => ∃ run, w.Started i run (.sign r)
/-- The party went on to release its last message for the mark `y`. -/
def Log.Released (y : τ.Mark) (c : τ.Card) (r : Request τ) : Prop :=
  w.Party c fun i => ∃ run, w.Started i run (.sign r) ∧ w.Noted i run (.release y)
def Log.Answered (c : τ.Card) (r : Request τ) : Prop := ∃ y, w.Released y c r
/-- The request echoes a token that the party issued, or echoes none for it, as in a scheme with no tokens. As the set
`S3` of Bellare, Tessaro and Zhu, it is read at the end of the game. It differs from `S3` in one corner: a signer for which
the request echoes nothing counts here, so its release is excused and its silence blocks the excuse, while `S3` leaves it
out. So a scheme with tokens should echo a value for each signer. A scheme notes each token when it issues it, in a run
of its own, since a token noted only at the answer would make level 3 read as level 2. -/
def Log.Echoed (c : τ.Card) (r : Request τ) : Prop :=
  ∀ x ∈ S.echo r.aux c, w.Party c fun i => ∃ run, w.Noted i run (.token x)
/-- When a signature on `m` is no forgery, at each level of the hierarchy, where `did c r` says that party `c` took part
in the request `r`. Level 0: one honest party took part. Level 1: enough parties did. Level 2: enough parties did, in one
request. Level 3: these include each honest signer whose token the request echoes (each honest signer, for a scheme with
no tokens). Level 4: these include each honest signer. With `exact`, at levels 3 and 4 alone, as Bellare, Tessaro and Zhu ask at release, an
honest party that answered the request must also be a signer, whose token the request echoes at level 3. Levels 1 to 4
count within one holding, and consents to different committees do not add up. An honest party must refuse a request that
names another holding, does not name it or echoes a token that is not its own, or it may give the adversary a win. A
scheme with tokens notes each token that it issues, since level 3 reads those notes. -/
def Model.Trivial (did : τ.Card → Request τ → Prop) (exact : Bool) (h : Holding τ) (m : τ.Msg) : Fin 5 → Prop :=
  let For (r : Request τ) := r.share = h ∧ r.msg = m
  let Exact (r : Request τ) (third : Bool) := exact → ∀ c, M.Honest w h c → w.Answered c r →
    c ∈ r.signers ∧ (third → w.Echoed c r)
  ![∃ r, For r ∧ ∃ c ∈ h.com.parties, did c r,
    M.Enough w h fun c => ∃ r, For r ∧ did c r,
    ∃ r, For r ∧ M.Enough w h (did · r),
    ∃ r, For r ∧ M.Enough w h (did · r) ∧ (∀ c ∈ r.signers, M.Honest w h c → w.Echoed c r → did c r) ∧ Exact r true,
    ∃ r, For r ∧ M.Enough w h (did · r) ∧ (∀ c ∈ r.signers, M.Honest w h c → did c r) ∧ Exact r false]
/-- The adversary names the holding in which the key was born, a message and a signature. -/
structure Forgery (τ : Types) where (origin : Holding τ) (msg : τ.Msg) (sig : τ.Sig)
/-- Level 0 reads one consent, and the others enough consents. -/
def strictAt (level : Fin 5) : Bool := level ≠ 0
/-- No holding of the key's line excuses the message. -/
def Model.New (did : τ.Card → Request τ → Prop) (exact : Bool) (level : Fin 5) (f : Forgery τ) : Prop :=
  ∀ h, M.Line w (strictAt level) f.origin h → ¬ M.Trivial w did exact h f.msg level
/-- The signature is valid under a protected key. -/
def Model.valid (level : Fin 5) (f : Forgery τ) : Prog O RO Prop := do
  pure ((← S.verify w.pub f.origin.key f.msg f.sig) ∧ M.Protects w (strictAt level) f.origin)
def Model.forged (level : Fin 5) (P : Log S → Forgery τ → Prop) : Goal S (Forgery τ) := fun f g => do
  pure ((← M.valid g.log level f) ∧ P g.log f)
/-- TS-UF-`level`, counted at the approval of a request. -/
def Model.unapproved (level : Fin 5) := M.forged level fun w => M.New w w.Approved false level
/-- TS-UF-`level`, counted at the release of the last message. For a scheme with one round this is the notion of Bellare,
Tessaro and Zhu, if the scheme notes a release exactly where it sends a partial signature and, at level 3, echoes a token
for each signer. -/
def Model.unanswered (level : Fin 5) := M.forged level fun w => M.New w w.Answered true level
/-- The same, where only parties that released for one and the same mark count together. -/
def Model.unreleased (level : Fin 5) := M.forged level fun w f => ∀ y, M.New w (w.Released y) true level f

/-! ## Strong forms and secrecy -/
/-- `mark` reads the part of a signature that its session fixes: `R` in Schnorr, the commitment hash in ML-DSA. `same`
relates signatures that count as one, such as two certificates for one statement. Both are the claim's own choice, so a
claim of the strong form states them. -/
structure Marking (S : Scheme τ O RO) where
  mark : τ.Pub → τ.Key → τ.Msg → τ.Sig → Prog O RO τ.Mark
  same : τ.Sig → τ.Sig → Prop := Eq
/-- The strong form at `level`, which counts by marks and is not TS-SUF of Bellare, Tessaro and Zhu (levels 2 to 4, at most one excused signature for each
request): a valid signature whose mark was not released, or two different valid signatures with one mark. It
says more than the forms above if each step notes few releases. -/
def Model.strong (K : Marking S) (level : Fin 5) : Goal S (Forgery τ × τ.Sig) := fun (f, s) g => do
  let w := g.log; let k := f.origin.key
  let ok ← M.valid w level f; let y ← K.mark w.pub k f.msg f.sig
  let ok' ← S.verify w.pub k f.msg s; let y' ← K.mark w.pub k f.msg s
  pure (ok ∧ (M.New w (w.Released y) true level f ∨ ok' ∧ y = y' ∧ ¬ K.same f.sig s))
/-- The one-more form: more distinct valid signatures on a message than a budget that the log fixes, such as the most or
the fewest runs in which one honest signer approved it (`Model.times`). -/
def Model.oneMore (budget : Log S → Holding τ → τ.Msg → ℕ) : Goal S (Holding τ × τ.Msg × List τ.Sig) :=
  fun (h, m, l) g => do
    let ok ← l.mapM (S.verify g.log.pub h.key m)
    pure ((∀ v ∈ ok, v) ∧ l.Nodup ∧ M.Protects g.log true h ∧ budget g.log h m < l.length)
/-- The number of runs in which party `c` approved `m` under the key of `h₀`, for the signers `D`. -/
def Model.times (h₀ : Holding τ) (m : τ.Msg) (D : Finset τ.Card) (c : τ.Card) : ℕ :=
  Set.ncard {x : τ.Id × ℕ | S.card w.pub x.1 = c ∧
    ∃ r, w.Started x.1 x.2 (.sign r) ∧ M.Line w true h₀ r.share ∧ r.msg = m ∧ r.signers = D}
/-- Key secrecy: the adversary outputs a value that counts as a secret of a protected key. -/
def Model.recovered {β : Type} (secret : Config S → Holding τ → β → Prop) : Goal S (Holding τ × β) := fun (h, x) g =>
  pure (M.Protects g.log false h ∧ secret g h x)
end Common.Threshold
