import Consensus.Statement.Keys
/-! # Lists of votes: the game and the claims

The adversary is the network, every leader, the clock and all corrupt validators. It drives the honest parties by calls,
in any order and number. A call passes if it meets the rule that an honest party keeps, and is refused otherwise. The
rules are those of Simplex with one view for each leader and a full test of each block before the notarize vote; the
pipelined handoff, in which an incoming leader votes before its parent is notarized, is not in this game. A leader's own
proposal is held to the same rules, which rests on the premise that propose builds only blocks that follow their parent
and pass the application's test. An honest party may wait or refuse at will, so rules that only refuse more are left
out. An honest key may attest a header accepted in the term, or any header of another domain, as the aggregation engine
does after a change of epoch. The adversary corrupts keys at any
time, and it decides when the run ends. -/
noncomputable section
namespace Consensus
open Common Classical Finset

/-- A chain: its suite, the length of an epoch, and the application's test of a block on its parent, which an honest
party runs. Genesis is not part of it: the adversary launches the chain after honest keys are drawn. -/
structure Setting extends Suite where
  (length : ℕ) (valid : (parent child : Header) → Bool)
/-- What a voter has at hand: the block, its parent, and lists of votes that it has checked. -/
structure Grounds where
  (block parent : Header) (lists : List (Subject × Cert))
/-- Why a node or client accepts a header in a term. -/
inductive Reason
  | finalized (epoch view parent : U64) (c : Cert) | attested (c : Cert) | below (child : Header)
inductive Call
  /-- An honest validator draws a vote key. Keys are numbered from 0, and the reply is the public key. -/
  | draw
  /-- The adversary launches the chain on a genesis header, which names the first committee. It does so once, at a time
  of its choice, so genesis may list keys that honest validators drew before. -/
  | launch (g : Header)
  /-- Key i signs a vote or an attestation as member j of a term. -/
  | vote (i : ℕ) (T : Term) (j : ℕ) (s : Subject) (g : Grounds)
  /-- Key i signs anything else, such as the post of a next key or the approval of a change. -/
  | other (i : ℕ) (msg : Bytes)
  | erase (i : ℕ)
  /-- The adversary reads key i, if it has not been erased. -/
  | corrupt (i : ℕ)
  | accept (T : Term) (h : Header) (why : Reason)
  /-- A party takes a header as the parent of another, by its digest. -/
  | fetch (child parent : Header)
  | accuse (T : Term) (j : ℕ) (s : Subject) (sig : Bytes) (s' : Subject) (sig' : Bytes)
/-- The calls that have passed, the newest first, with their replies. An earlier state of the run is a suffix. -/
abbrev Log := List (Call × Option Bytes)

variable (G : Setting) (n : ℕ) (log : Log) (T : Term)
abbrev S := G.toSuite
def Did (c : Call) : Prop := ∃ r, (c, r) ∈ log
/-- The honest public keys, in the order of their drawing. -/
def keys : List Bytes := (log.filterMap fun | (.draw, pk) => pk | _ => none).reverse
def Accepted (h : Header) : Prop := ∃ why, Did log (.accept T h why)
/-- Key i is drawn and not erased. -/
def Live (i : ℕ) : Prop := i < (keys log).length ∧ ¬ Did log (.erase i)
/-- Member j of the term lists the honest key i. -/
def Holds (j i : ℕ) : Prop := ∃ m, T.seats[j]? = some m ∧ (keys log)[i]? = some m.key

/-! ## The rules of honest parties -/

/-- A valid link of the chain: the header x stands on y and passes the application's test, and its domain is y's, or y's
digest if y is a turn. -/
def Link (y x : Header) : Prop :=
  Follows (S G) G.length y x ∧ G.valid y x ∧ x.domain = if y.IsTurn then digest (S G) y else y.domain
/-- The header on which the epoch e starts: the height above it lies in e, it is the last of an epoch or has height 0, and it seated the term, or was accepted in the term and is no turn. -/
def Origin (e : ℕ) (y : Header) : Prop :=
  (y = T.turn ∨ Accepted log T y ∧ ¬ y.IsTurn) ∧ epochOf G.length (y.height + 1) = e ∧
    (IsLast G.length y.height ∨ y.height = 0)
/-- The rule for each subject. A validator notarizes a block of the epoch if each view since the parent view is
nullified, the parent is the origin or is notarized or finalized in the parent view, and the block passes its test or
repeats the last block of the epoch. It finalizes what it has seen notarized, and attests what it has accepted. The rule
against conflicting votes is not enforced: a key that breaks it, as after a lost journal, counts as faulty. -/
def Rule (g : Grounds) : Subject → Prop
  | .notarize p =>
    let seen := g.lists.map (·.1)
    p.payload = (digest (S G) g.block).1 ∧ epochOf G.length g.block.height = p.epoch ∧ p.parent < p.view ∧
    (∀ w, p.parent < w → w < p.view → .nullify p.epoch w ∈ seen) ∧
    (if p.parent = 0 then Origin G log T p.epoch g.parent else ∃ u,
      let r := ⟨p.epoch, p.parent, u, (digest (S G) g.parent).1⟩; .notarize r ∈ seen ∨ .finalize r ∈ seen) ∧
    (Link G g.parent g.block ∨ g.block = g.parent ∧ IsLast G.length g.block.height)
  | .nullify .. => True
  | .finalize p => .notarize p ∈ g.lists.map (·.1)
  | .attest k d => (Accepted log T g.block ∨ g.block.domain ≠ T.domain (S G)) ∧ k = g.block.height ∧
      d = (digest (S G) g.block).1
/-- The subject and the list on which a header is accepted. -/
def Reason.lists (h : Header) : Reason → List (Subject × Cert)
  | .finalized e v u c => [(.finalize ⟨e, v, u, (digest (S G) h).1⟩, c)]
  | .attested c => [(.attest h.height (digest (S G) h).1, c)]
  | .below _ => []
/-- A finalization takes a quorum, and its proposal names the epoch. The game asks for no test of the header's domain
or of the epoch of its height. Attestations take f + 1 members and the term's domain, as the
light client tests it. A parent within the term takes its digest. -/
def Reason.Enough (h : Header) : Reason → Prop
  | .finalized _ _ _ c => quorum T.size ≤ c.length
  | .attested c => faults T.size < c.length ∧ h.domain = T.domain (S G)
  | .below x => Accepted log T x ∧ x.parent = digest (S G) h ∧ ¬ h.IsTurn
def Allowed : Call → Prop
  | .draw => True
  | .vote i T j s g => Live log i ∧ T.Fits (S G) ∧ Holds log T j i ∧
      (∀ l ∈ g.lists, Passes (S G) T l.1 l.2 ∧ quorum T.size ≤ l.2.length) ∧ Rule G log T g s
  | .launch g => g.height = 0 ∧ ∀ g', ¬ Did log (.launch g')
  | .other i m => Live log i ∧ ¬ VoteShaped m
  | .erase i | .corrupt i => Live log i
  | .accept T h why => T.Fits (S G) ∧ (Did log (.launch T.turn) ∨ ∃ T', Accepted log T' T.turn) ∧
      (∀ l ∈ why.lists G h, Passes (S G) T l.1 l.2) ∧ why.Enough G log T h
  | .fetch x y => x.parent = digest (S G) y ∧ x.height ≠ 0
  | .accuse T j s sig s' sig' => T.Fits (S G) ∧ Evidence (S G) T j s sig s' sig'

/-! ## The game -/

/-- The signatures that a call shows, each with its key and message. -/
def Call.shows : Call → List KeyCall :=
  let one (T : Term) (s : Subject) (x : ℕ × Bytes) : KeyCall :=
    .shown ((T.seats[x.1]?.map (·.key)).getD []) (message (S G) T x.1 s) x.2
  fun
  | .vote _ T _ _ g => g.lists.flatMap fun l => l.2.map (one T l.1)
  | .accept T h why => (why.lists G h).flatMap fun l => l.2.map (one T l.1)
  | .accuse T j s sig s' sig' => [one T s (j, sig), one T s' (j, sig')]
  | _ => []
/-- What a call asks of the store of keys. -/
def Call.act : Call → Keyed (Option Bytes)
  | .draw => call .draw
  | .vote i T j s _ => call (.sign i (message (S G) T j s))
  | .other i m => call (.sign i m)
  | .corrupt i => call (.leak i)
  | _ => pure none
/-- The honest parties. -/
def answer (c : Call) (log : Log) : Keyed (Option Bytes × Log) :=
  if Allowed G log c then do
    (c.shows G).forM fun k => (fun _ => ()) <$> call k
    let r ← c.act G
    pure (r, (c, r) :: log)
  else pure (none, log)
abbrev Adversary := Prog Call (fun _ => Option Bytes) Unit
/-- The adversary with the honest parties, as a user of the store. It returns the log. -/
def run (A : Adversary) : Keyed Log := Prod.snd <$> A.serve (answer G) []
/-- The whole game, with at most n honest keys. -/
def play (A : Adversary) : Closed Log := Prod.fst <$> (run G A).serve (store (S G) n) ([], [])

/-! ## Premises on a term -/

/-- Key i has signed two conflicting votes of the epoch e as member j of the term. -/
def Twice (e : U64) (j i : ℕ) : Prop :=
  ∃ s s' g g', Conflict e s s' ∧ Did log (.vote i T j s g) ∧ Did log (.vote i T j s' g')
/-- In each epoch all members but f list an honest key that has not leaked and has not voted twice. This is a premise
on the term, not a consequence of the rules: the application's rule for committees (who joins, and with which keys) is
what keeps it. -/
def Few : Prop := ∀ e, #{j ∈ range T.size | ¬ ∃ i, Holds log T j i ∧ ¬ Did log (.corrupt i) ∧ ¬ Twice log T e j i} ≤
  faults T.size
/-- At some earlier time the term had few faulty members, and f + 1 members had erased keys that had not leaked. After that
time any number of its other keys may leak. -/
def Settled : Prop := ∃ early, early <:+ log ∧ Few early T ∧
  faults T.size < #{j ∈ range T.size | ∃ i, Holds early T j i ∧ Did early (.erase i) ∧ ¬ Did early (.corrupt i)}

/-! ## What is claimed -/

/-- The headers for which the claim is made: the launched genesis, a header accepted in a term with a trusted turn and
few faulty members, a header accepted on attestations of a quorum in a settled term with a trusted turn, and the parent
of a trusted header. Nothing is assumed of other terms. -/
inductive Trusted : Header → Prop
  | genesis {g} : Did log (.launch g) → Trusted g
  | few {T h} : Trusted T.turn → Accepted log T h → Few log T → Trusted h
  | settled {T h c} : Trusted T.turn → Did log (.accept T h (.attested c)) → quorum T.size ≤ c.length → Settled log T →
      Trusted h
  | parent {x y} : Trusted x → Did log (.fetch x y) → Trusted y
def hd (h : Header) : Bytes × Bytes := (ascii "simplex-lists/header", h.input)
def cd (K : Committee) : Bytes × Bytes := (ascii "simplex-lists/committee", K.input)
/-- The inputs, with their labels, that honest parties hash in a call. -/
def Call.inputs : Call → List (Bytes × Bytes)
  | .launch g => [hd g]
  | .vote _ T _ _ g => [hd T.turn, cd T.seats, hd g.block, hd g.parent]
  | .accept T h _ => [hd T.turn, cd T.seats, hd h]
  | .fetch x y => [hd x, hd y]
  | .accuse T .. => [hd T.turn, cd T.seats]
  | _ => []
/-- An honest party has hashed the header in some call. -/
def Shown (h : Header) : Prop := hd h ∈ log.flatMap (·.1.inputs)
/-- The header x is y, or stands above it by valid links among headers that honest parties have hashed. Headers that
nobody has shown do not count, since a compressing hash has unseen preimages that link almost any two headers. -/
def Above (y x : Header) : Prop := Relation.ReflTransGen (fun a b => Link G a b ∧ Shown log a ∧ Shown log b) y x
/-- Two trusted headers do not lie on one valid chain. One of them may be genesis. -/
def Forked : Prop := ∃ x y, Trusted log x ∧ Trusted log y ∧ ¬ Above G log x y ∧ ¬ Above G log y x
/-- Evidence on votes of the epoch e passed against a member whose key is honest, has not leaked and has not voted twice
in that epoch. -/
def Framed : Prop := ∃ T j s sig s' sig' i e, Did log (.accuse T j s sig s' sig') ∧ Conflict e s s' ∧ Holds log T j i ∧
  ¬ Did log (.corrupt i) ∧ ¬ Twice log T e j i
/-- The headers that finality covers: the launched genesis, and each header at or under a shown header x whose proposal a
quorum A of a term's members finalized at a time when the term had few faulty members. The term fits, and its turn is
itself covered. Each member of A whose key was honest and had not leaked by then had cast the finalize vote. -/
inductive FinalUnder : Header → Prop
  | launch {g : Header} : Did log (.launch g) → FinalUnder g
  | under {K : Term} {early : Log} {x h : Header} {p : Proposal} {A : Finset ℕ} : FinalUnder K.turn → K.Fits (S G) →
      early <:+ log → Few early K → p.payload = (digest (S G) x).1 → quorum K.size ≤ A.card → (∀ j ∈ A, j < K.size) →
      (∀ j ∈ A, ∀ i, Holds log K j i → ¬ Did early (.corrupt i) → ∃ g, Did early (.vote i K j (.finalize p) g)) →
      Shown log x → Above G log h x → FinalUnder h

/-- The finder of collisions plays the game and compares the inputs that honest parties have hashed. -/
def finder (A : Adversary) : Closed ((Bytes × Bytes) × (Bytes × Bytes)) := do
  let xs := (← play G n A).flatMap (·.1.inputs)
  pure (((xs ×ˢ xs).find? fun x => x.1 ≠ x.2 ∧ G.hash x.1.1 x.1.2 = G.hash x.2.1 x.2.2).getD (([], []), ([], [])))

/-- **Safety.** A fork among trusted headers, or evidence against an innocent member, needs a forgery under one of the n
honest keys or a collision of the hash. The n keys are all those that honest validators draw in the run, over all terms,
so the sum grows with the number of terms. -/
def Safety : Prop := ∀ (G : Setting) (n : ℕ) (A : Adversary), 2 ≤ G.length →
  chance ((fun log => Forked G log ∨ Framed log) <$> play G n A) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (run G A)) + (S G).coll (finder G n A)

/-- **Finality.** A trusted header other than genesis that lies under no finalized header needs a forgery under one of the n honest keys or
a collision of the hash. -/
def Finality : Prop := ∀ (G : Setting) (n : ℕ) (A : Adversary), 2 ≤ G.length →
  chance ((fun log => ∃ h, Trusted log h ∧ ¬ FinalUnder G log h) <$> play G n A) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (run G A)) + (S G).coll (finder G n A)

/-- **Part 1.** If each term in which a header was accepted has few faulty members, every accepted header is trusted. -/
def AllTrusted : Prop := ∀ (G : Setting) (n : ℕ) (A : Adversary), ∀ log ∈ (Env.closed.law (play G n A)).support,
  (∀ T h, Accepted log T h → Few log T) → ∀ T h, Accepted log T h → Trusted log h

/-- The headers that a strict party enters: the launched genesis, then each header, turn or not, accepted on attestations of a quorum in a term whose turn it entered. -/
inductive Strict : Header → Prop
  | genesis {g} : Did log (.launch g) → Strict g
  | turn {T h c} : Strict T.turn → Did log (.accept T h (.attested c)) → quorum T.size ≤ c.length → Strict h
/-- **Part 2, the step.** If each term that a strict party has entered is settled or still has few faulty members,
all that it enters is trusted. StrictSafety turns this into a bound on forks. -/
def StrictTrusted : Prop := ∀ (log : Log),
  (∀ T h, Strict log T.turn → Accepted log T h → Few log T ∨ Settled log T) → ∀ h, Strict log h → Trusted log h

/-- **Part 2.** The chance that two headers entered by strict parties fork, while each term that they entered is settled
or has few faulty members, is at most Safety's bound. -/
def StrictSafety : Prop := ∀ (G : Setting) (n : ℕ) (A : Adversary), 2 ≤ G.length →
  chance ((fun log => (∀ T h, Strict log T.turn → Accepted log T h → Few log T ∨ Settled log T) ∧
      ∃ x y, Strict log x ∧ Strict log y ∧ ¬ Above G log x y ∧ ¬ Above G log y x) <$> play G n A) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (run G A)) + (S G).coll (finder G n A)

/-- **Accountability.** Two lists of a quorum of one term on conflicting votes of one view hold evidence against N - 2f
members. -/
def Accountable : Prop := ∀ (S : Suite) (T : Term) (e : U64) (s s' : Subject) (c c' : Cert), Conflict e s s' →
  Passes S T s c → Passes S T s' c' → quorum T.size ≤ c.length → quorum T.size ≤ c'.length →
  T.size - 2 * faults T.size ≤
    #{j ∈ range T.size | ∃ sig sig', (j, sig) ∈ c ∧ (j, sig') ∈ c' ∧ Evidence S T j s sig s' sig'}

end Consensus
