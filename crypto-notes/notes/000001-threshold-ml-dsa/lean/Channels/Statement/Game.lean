import Consensus.Statement.Keys
/-! # The handshake of peer links: the game and the claims

Both sides sign one body, which holds both names, the dialer's fresh KEM key and the listener's fresh ciphertext. The
adversary is the network. It starts sessions, delivers messages, has identity keys sign, reads identity keys, reads the
secrets of sessions, and tests one session key. Identity keys lie in the store of `Consensus.Statement.Keys`. Each session
draws its seed or coins from an ideal source. -/
noncomputable section
namespace Channels
open Common Consensus Classical Finset

abbrev Key := List.Vector (Fin 256) 32
instance : Nonempty Key := ⟨.replicate 32 0⟩
/-- The confirmation of the listener, the confirmation of the dialer and the session key. -/
abbrev Keys := Key × Key × Key

/-- A KEM on explicit randomness, with the distributions of its seeds and coins. -/
structure Kem where
  (seeds coins : PMF Bytes) (ekLen ctLen : ℕ)
  pub : (seed : Bytes) → Bytes
  /-- The input check on an encapsulation key. -/
  valid : (ek : Bytes) → Prop
  /-- The input check on a ciphertext. It reads no secret. -/
  opens : (ct : Bytes) → Prop
  enc : (ek coins : Bytes) → Bytes × Key
  dec : (seed ct : Bytes) → Key
  pub_len : ∀ seed, (pub seed).length = ekLen
  enc_len : ∀ ek c, (enc ek c).1.length = ctLen
/-- The primitives: hash and signatures, the KEM, the form of names and the key derivation. -/
structure Setting extends Suite, Kem where
  /-- Names are digests and signatures carry the key, or else names are whole keys. -/
  digests : Bool
  kdf : Key → Bytes → Keys

/-! ## Formats -/

/-- A length in groups of seven bits, the lowest first. -/
def varint (n : ℕ) : Bytes := if n < 128 then [.ofNat 256 n] else .ofNat 256 (n % 128 + 128) :: varint (n / 128)
/-- The signed string: the length of the namespace, the namespace and the message, after the two bytes by which FIPS 204
formats a message under the empty context string (Algorithm 2, line 10). -/
def frame (ns m : Bytes) : Bytes := 0 :: 0 :: (varint ns.length ++ ns ++ m)
def listenerLabel := ascii "pq-links/listener"
def dialerLabel := ascii "pq-links/dialer"
def nameLabel := ascii "pq-links/name"

variable (G : Setting)
def name (pk : Bytes) : Bytes := if G.digests then (G.hash nameLabel pk).1 else pk
/-- A signature as it travels, and the key and bare signature that a verifier reads from it. -/
def wrap (pk sig : Bytes) : Bytes := if G.digests then pk ++ sig else sig
def keyOf (peer s : Bytes) : Bytes := if G.digests then s.take G.keyLen else peer
def bare (s : Bytes) : Bytes := if G.digests then s.drop G.keyLen else s
def Verifies (peer msg s : Bytes) : Prop := name G (keyOf G peer s) = peer ∧ G.verify (keyOf G peer s) msg (bare G s)

/-! ## Sessions -/

structure Session where
  (owner : ℕ) (dialer : Bool) (ns me peer ek : Bytes)
  /-- The seed of a dialer, or the coins of a listener. -/
  secret : Bytes
  /-- A listener has both from its start, and a dialer once a signature has passed. -/
  (ct : Option Bytes) (keys : Option Keys)
  /-- The number of sessions that had started when this one read its last message. -/
  ended : Option ℕ := none
  accepted : Prop := False
  /-- The peer is no honest party, or its key was read before the end, or used between start and end. -/
  spoiled : Prop
  /-- The session key or the secret was revealed. -/
  shown : Prop := False
def Session.body (s : Session) (ct : Bytes) : Bytes :=
  (if s.dialer then s.peer ++ s.me else s.me ++ s.peer) ++ s.ek ++ ct
def Session.signed (s : Session) (label ct : Bytes) : Bytes := frame (s.ns ++ label) (s.body ct)

/-- Opposite roles, and one namespace, pair of names, key and ciphertext. -/
def Partner (s t : Session) : Prop :=
  s.dialer ≠ t.dialer ∧ s.ns = t.ns ∧ s.me = t.peer ∧ s.peer = t.me ∧ s.ek = t.ek ∧ s.ct = t.ct ∧ s.ct ≠ none

structure State where
  (pks : List Bytes) (corrupt : List ℕ) (used : List (ℕ × Bytes)) (sessions : List Session) (tested : Option ℕ)
  /-- A listener that was not spoiled has accepted before any partner had. -/
  rushed : Prop := False
def State.put (st : State) (a : ℕ) (s : Session) : State := { st with sessions := st.sessions.set a s }
def State.add (st : State) (s : Session) : State := { st with sessions := st.sessions ++ [s] }
/-- Party i bears the name P. -/
def Named (st : State) (i : ℕ) (P : Bytes) : Prop := ∃ pk, st.pks[i]? = some pk ∧ name G pk = P
def Unsafe (st : State) (P : Bytes) : Prop := (¬ ∃ i, Named G st i P) ∨ ∃ i ∈ st.corrupt, Named G st i P
/-- Each open session toward party i is spoiled. -/
def spoil (st : State) (i : ℕ) : State :=
  { st with sessions := st.sessions.map fun s =>
      { s with spoiled := s.spoiled ∨ s.ended = none ∧ Named G st i s.peer } }

/-! ## The game -/

inductive Call
  /-- An honest party draws its identity key. -/
  | draw
  | dial (i : ℕ) (ns peer : Bytes)
  | listen (i : ℕ) (ns peer ek : Bytes)
  | synAck (a : ℕ) (ct sig confirm : Bytes)
  | ack (a : ℕ) (sig confirm : Bytes)
  /-- A signature under a namespace of another use, such as a peer record. -/
  | other (i : ℕ) (ns msg : Bytes)
  /-- A signature on any string, as for an intruder who drives the signing module. -/
  | use (i : ℕ) (msg : Bytes)
  | corrupt (i : ℕ)
  | revealKey (a : ℕ)
  | revealState (a : ℕ)
  | test (a : ℕ)
abbrev Adversary := Prog Call (fun _ => Option Bytes) Prop

variable {Q : Type} {R : Q → Type}
/-- How session a gets its KEM values. The game uses `real`, and the reductions plant a challenge. -/
structure Box (Q : Type) (R : Q → Type) where
  /-- The seed and the encapsulation key. -/
  gen : (a : ℕ) → Prog Q R (Bytes × Bytes)
  /-- The coins, the ciphertext and the keys, where the input of the derivation is formed from the ciphertext. -/
  enc : (a : ℕ) → (ek : Bytes) → (input : Bytes → Bytes) → Prog Q R (Bytes × Bytes × Keys)
  dec : (a : ℕ) → State → (seed ct input : Bytes) → Keys
def real : Box Q R where
  gen _ := (fun seed => (seed, G.pub seed)) <$> sample G.seeds
  enc _ ek input := (fun c => (c, (G.enc ek c).1, G.kdf (G.enc ek c).2 (input (G.enc ek c).1))) <$> sample G.coins
  dec _ _ seed ct input := G.kdf (G.dec seed ct) input

variable (n m : ℕ) (ask : KeyCall → Prog Q R (Option Bytes)) (box : Box Q R)
/-- The honest parties, with at most n sessions and m uses. The reply none is a refusal. `test` returns the session key
if the last argument is none, and the given string otherwise. A session whose signer gives up counts as having signed,
as in the game of unforgeability, so the claims are silent on a signature that verifies on such a string. -/
def answer (fake : Option Key) : Call → State → Prog Q R (Option Bytes × State)
  | .draw, st => (fun pk => (pk, { st with pks := st.pks ++ pk.toList })) <$> ask .draw
  | .dial i ns peer, st => match st.pks[i]? with
    | some pk =>
      if st.sessions.length < n then do
        let x ← box.gen st.sessions.length
        pure (some x.2, st.add ⟨i, true, ns, name G pk, peer, x.2, x.1, none, none, none, False, Unsafe G st peer, False⟩)
      else pure (none, st)
    | none => pure (none, st)
  | .listen i ns peer ek, st => match st.pks[i]? with
    | some pk =>
      if st.sessions.length < n ∧ ek.length = G.ekLen ∧ peer.length = (name G pk).length ∧ G.valid ek then do
        let (c, ct, k) ← box.enc st.sessions.length ek fun ct => name G pk ++ peer ++ ek ++ ct ++ ns
        let s : Session := ⟨i, false, ns, name G pk, peer, ek, c, some ct, some k, none, False, Unsafe G st peer, False⟩
        let sig ← ask (.sign i (s.signed listenerLabel ct))
        pure (sig.map fun x => ct ++ wrap G pk x ++ k.1.1, st.add s)
      else pure (none, st)
    | none => pure (none, st)
  | .synAck a ct sig confirm, st => match st.sessions[a]? with
    | some s =>
      if s.dialer ∧ s.ended = none then do
        let s := { s with ended := some st.sessions.length }
        let _ ← ask (.shown (keyOf G s.peer sig) (s.signed listenerLabel ct) (bare G sig))
        if ct.length = G.ctLen ∧ s.peer.length = s.me.length ∧ Verifies G s.peer (s.signed listenerLabel ct) sig then
          let k := box.dec a st s.secret ct (s.body ct ++ s.ns)
          let s := { s with ct := some ct, keys := some k }
          if G.opens ct ∧ confirm = k.1.1 then do
            let own ← ask (.sign s.owner (s.signed dialerLabel ct))
            pure (own.map fun x => wrap G (st.pks.getD s.owner []) x ++ k.2.1.1, st.put a { s with accepted := True })
          else pure (none, st.put a s)
        else pure (none, st.put a s)
      else pure (none, st)
    | none => pure (none, st)
  | .ack a sig confirm, st => match st.sessions[a]? with
    | some s => match s.ct, s.keys with
      | some ct, some k =>
        if ¬ s.dialer ∧ s.ended = none then do
          let s := { s with ended := some st.sessions.length }
          let _ ← ask (.shown (keyOf G s.peer sig) (s.signed dialerLabel ct) (bare G sig))
          if Verifies G s.peer (s.signed dialerLabel ct) sig ∧ confirm = k.2.1.1 then
            pure (some [], { st.put a { s with accepted := True } with
              rushed := st.rushed ∨ ¬ s.spoiled ∧ ¬ ∃ t ∈ st.sessions, Partner t s ∧ t.accepted })
          else pure (none, st.put a s)
        else pure (none, st)
      | _, _ => pure (none, st)
    | none => pure (none, st)
  | .other i ns msg, st =>
    if listenerLabel <:+ ns ∨ dialerLabel <:+ ns then pure (none, st) else (·, st) <$> ask (.sign i (frame ns msg))
  | .use i msg, st =>
    if st.used.length < m then (·, { spoil G st i with used := (i, msg) :: st.used }) <$> ask (.sign i msg)
    else pure (none, st)
  | .corrupt i, st => (·, { spoil G st i with corrupt := i :: st.corrupt }) <$> ask (.leak i)
  | .revealKey a, st => match st.sessions[a]? with
    | some s => if s.accepted then pure (s.keys.map (·.2.2.1), st.put a { s with shown := True }) else pure (none, st)
    | none => pure (none, st)
  | .revealState a, st => match st.sessions[a]? with
    | some s => pure (some s.secret, st.put a { s with shown := True })
    | none => pure (none, st)
  | .test a, st => match st.sessions[a]? with
    | some s =>
      if s.accepted ∧ st.tested = none then
        pure (s.keys.map fun k => (fake.getD k.2.2).1, { st with tested := some a })
      else pure (none, st)
    | none => pure (none, st)

def start : State := ⟨[], [], [], [], none, False⟩
/-- The adversary with the honest parties, as a user of the store of identity keys. -/
def run (fake : Option Key) (A : Adversary) : Keyed (Prop × State) := A.serve (answer G n m call (real G) fake) start
/-- A user of the store, run with at most N honest keys. -/
def close {α : Type} (N : ℕ) (p : Keyed α) : Closed α := Prod.fst <$> p.serve (store G.toSuite N) ([], [])

/-! ## Authentication -/

/-- The dialer session d has accepted, and its partner l started after d and before the end of d. -/
def Link (st : State) (d l : ℕ) : Prop := ∃ s t e, st.sessions[d]? = some s ∧ st.sessions[l]? = some t ∧
  s.dialer ∧ Partner s t ∧ s.accepted ∧ d < l ∧ s.ended = some e ∧ l < e
/-- Session a is linked to b, and has no other partner. -/
def Matched (st : State) (a b : ℕ) : Prop := (Link st a b ∨ Link st b a) ∧
  ∀ b' s t, st.sessions[a]? = some s → st.sessions[b']? = some t → Partner s t → b' = b
def Clean (st : State) (a : ℕ) : Prop := ∃ s, st.sessions[a]? = some s ∧ s.accepted ∧ ¬ s.spoiled
def Broken (st : State) : Prop := st.rushed ∨ ∃ a, Clean st a ∧ ¬ ∃ b, Matched st a b

/-- No encapsulation key, and no ciphertext under any key, has a probability above γ. -/
def Kem.Spread (M : Kem) (γ : ℝ) : Prop := (∀ ek, chance ((M.pub · = ek) <$> sample M.seeds) ≤ γ) ∧
  ∀ ek ct, chance ((fun c => (M.enc ek c).1 = ct) <$> sample M.coins) ≤ γ
/-- The finder plays the game and looks for another key, drawn or shown, with the name of an honest key. -/
def finder (N : ℕ) {α : Type} (p : Keyed α) : Closed ((Bytes × Bytes) × (Bytes × Bytes)) := do
  let st := (← p.serve (store G.toSuite N) ([], [])).2
  let xs := st.1.map fun k => (nameLabel, k.1)
  let ys := xs ++ st.2.filterMap fun | .shown pk _ _ => some (nameLabel, pk) | _ => none
  pure (((xs ×ˢ ys).find? fun x => x.1 ≠ x.2 ∧ G.hash x.1.1 x.1.2 = G.hash x.2.1 x.2.2).getD (([], []), ([], [])))
def authBound (N : ℕ) (γ : ℝ) (fake : Option Key) (A : Adversary) : ℝ :=
  ∑ i ∈ range N, G.euf (forger G.toSuite N i (run G n m fake A)) +
    (if G.digests then G.coll (finder G N (run G n m fake A)) else 0) + n * (n + m) * γ

/-- **Authentication.** A clean session without exactly one partner, or a clean listener ahead of its partner, needs a
forgery under one of the N keys, a second key for an honest name, or the repeat of a fresh value. -/
def Authentication : Prop := ∀ (G : Setting) (N n m : ℕ) (γ : ℝ) (fake : Option Key) (A : Adversary), G.Spread γ →
  chance ((fun r => Broken r.2) <$> close G N (run G n m fake A)) ≤ authBound G n m N γ fake A

/-- The calls that may ask an identity key for a signature. -/
def Call.signs : Call → Bool
  | .listen .. | .synAck .. | .other .. | .use .. => true
  | _ => false
/-- The forger asks its signer no more often than the adversary makes such calls. -/
def FewQueries : Prop := ∀ (G : Setting) (N n m i q : ℕ) (fake : Option Key) (A : Adversary) (pk : Bytes),
  A.Calls Call.signs q → (forger G.toSuite N i (run G n m fake A) pk).Calls Sum.isRight q

/-! ## Secrecy -/

/-- Session l answers the Syn of session d. -/
def Answers (st : State) (d l : ℕ) : Prop := d < l ∧ ∃ s t, st.sessions[d]? = some s ∧ st.sessions[l]? = some t ∧
  t.dialer = false ∧ s.ns = t.ns ∧ s.me = t.peer ∧ s.peer = t.me ∧ s.ek = t.ek
/-- The number of answers to d before session l. -/
def rank (st : State) (d l : ℕ) : ℕ := ((range l).filter (Answers st d)).card
/-- The listener of the tested pair is among the first J answers to its dial. This stands for the deadline on a dial and
the rate of a listener, which the game does not enforce: a network that replays a Syn J times moves the pair out of the
claims. With J at the number n of sessions, the condition always holds. -/
def Timely (J : ℕ) (st : State) : Prop := ∀ d l, Link st d l → st.tested = some d ∨ st.tested = some l → rank st d l < J

/-- The tested session is clean, and nothing was revealed of it or of a partner. -/
def Fresh (st : State) : Prop := ∃ a s, st.tested = some a ∧ Clean st a ∧ st.sessions[a]? = some s ∧ ¬ s.shown ∧
  ∀ t ∈ st.sessions, Partner s t → ¬ t.shown
/-- The adversary outputs true, and the tested session is timely and fresh. -/
def Wins (J : ℕ) (x : Prop × State) : Prop := x.1 ∧ Timely J x.2 ∧ Fresh x.2
/-- The test returns the key if b holds, and a uniform string otherwise. -/
def wins (N J : ℕ) (b : Bool) (A : Adversary) : ℝ := chance do
  let r ← sample (unif Key)
  Wins J <$> close G N (run G n m (if b then none else some r) A)

/-- IND-CPA: tell the encapsulated key from a uniform one. -/
def Kem.cpa (M : Kem) (D : (ek ct : Bytes) → Key → Closed Prop) : ℝ :=
  let game (real : Bool) := chance do
    let seed ← sample M.seeds; let c ← sample M.coins; let u ← sample (unif Key)
    D (M.pub seed) (M.enc (M.pub seed) c).1 (if real then (M.enc (M.pub seed) c).2 else u)
  game true - game false
/-- The probability that decapsulation gives another key. -/
def Kem.failure (M : Kem) : ℝ := chance do
  let seed ← sample M.seeds; let c ← sample M.coins
  pure (M.dec seed (M.enc (M.pub seed) c).1 ≠ (M.enc (M.pub seed) c).2)
abbrev Asking (V : Type) := Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => V)
/-- A keyed function with values in V as a pseudorandom function (`Common.prf`). -/
abbrev prfOf {V : Type} [Fintype V] [Nonempty V] (F : Key → Bytes → V) (D : Asking V Prop) : ℝ :=
  prf .closed (fun k x => pure (F k x)) D

/-- The box with a challenge: the key ek at session d, and the ciphertext ct at session l, whose keys come from
`get`. The session key of this pair is replaced by `fake`, if that is given. -/
def planted (d l : ℕ) (ek ct : Bytes) (fake : Option Key) (get : Bytes → Prog Q R Keys) : Box Q R where
  gen a := if a = d then pure ([], ek) else (real G).gen a
  enc a ek' input :=
    if a = l ∧ ek' = ek then (fun k => ([], ct, k.1, k.2.1, fake.getD k.2.2)) <$> get (input ct)
    else (real G).enc a ek' input
  dec a st seed ct' input :=
    if a = d then (st.sessions[l]?.bind (·.keys)).getD (Classical.ofNonempty) else G.kdf (G.dec seed ct') input
/-- The tested session is fresh, and it is d with the partner l, or l with the partner d. -/
def Pair (d l : ℕ) (st : State) : Prop :=
  Fresh st ∧ Link st d l ∧ (st.tested = some d ∧ Matched st d l ∨ st.tested = some l ∧ Matched st l d)
/-- Session l is the answer to d with rank k. -/
def At (d k : ℕ) (st : State) (l : ℕ) : Prop := Answers st d l ∧ rank st d l = k
/-- The call would start an answer to d. -/
def Call.Answers (st : State) (d : ℕ) : Call → Prop
  | .listen i ns peer ek => ∃ s pk, st.sessions[d]? = some s ∧ st.pks[i]? = some pk ∧
      s.ns = ns ∧ s.me = peer ∧ s.peer = name G pk ∧ s.ek = ek
  | _ => False
/-- The place of the answer to d with rank k: its session, the next session if this call starts it, or else a place that
this call does not reach. -/
def target (d k : ℕ) (c : Call) (st : State) : ℕ :=
  if h : ∃ l, At d k st l then h.choose
  else if c.Answers G st d ∧ rank st d st.sessions.length = k then st.sessions.length
  else st.sessions.length + d + 1
/-- The tested pair is the session d with its answer of rank k. -/
def PairAt (d k : ℕ) (st : State) : Prop := ∃ l, Pair d l st ∧ rank st d l = k
/-- The adversary with the honest parties and a planted box. -/
def guess (A : Adversary) (b : Bool) (d k : ℕ) (ek ct : Bytes) (get : Bytes → Prog Q R Keys) : Prog Q R Prop := do
  let r ← sample (unif Key)
  (fun x => x.1 ∧ PairAt d k x.2) <$> A.serve (fun c st =>
    answer G n m ask (planted G d (target G d k c st) ek ct (if b then none else some r) get) none c st) start
/-- The solver of IND-CPA derives the keys of the pair from the challenge key. -/
def toCpa (N : ℕ) (A : Adversary) (b : Bool) (d k : ℕ) (ek ct : Bytes) (key : Key) : Closed Prop :=
  close G N (guess G n m call A b d k ek ct fun x => pure (G.kdf key x))
/-- The store below a program that also calls a function. -/
def pass {V : Type} (N : ℕ) : (c : KeyCall ⊕ Bytes) → Store → Asking V (Two (fun _ => Option Bytes) (fun _ => V) c × Store)
  | .inl c, st => (store G.toSuite N c st).via fun e => e.elim
  | .inr x, st => (·, st) <$> call (Sum.inr x)
/-- The solver against the derivation draws the KEM values, and asks its function for the keys of the pair. -/
def toPrf (N : ℕ) (A : Adversary) (b : Bool) (d k : ℕ) : Asking Keys Prop := do
  let seed ← sample G.seeds; let c ← sample G.coins
  Prod.fst <$> (guess G n m (R := Two (fun _ => Option Bytes) fun _ => Keys) (fun c => call (Sum.inl c)) A b d k
    (G.pub seed) (G.enc (G.pub seed) c).1 fun x => call (Sum.inr x)).serve (pass G N) ([], [])

def secrecyBound (N J : ℕ) (γ : ℝ) (A : Adversary) : ℝ :=
  authBound G n m N γ none A + (∑ r : Key, authBound G n m N γ (some r) A) / Fintype.card Key +
    ∑ d ∈ range n, ∑ k ∈ range J, ∑ b : Bool,
      (G.failure + |G.cpa (toCpa G n m N A b d k)| + |prfOf G.kdf (toPrf G n m N A b d k)|)
/-- **Secrecy.** The key of a fresh session looks uniform, at the loss of a guess of the dial and of its answer. -/
def Secrecy : Prop := ∀ (G : Setting) (N n m J : ℕ) (γ : ℝ) (A : Adversary), G.Spread γ →
  |wins G n m N J true A - wins G n m N J false A| ≤ secrecyBound G n m N J γ A

/-- A dial and one of its first J answers are linked and hold different keys. -/
def Split (J : ℕ) (r : Prop × State) : Prop := ∃ d l, rank r.2 d l < J ∧
  ∃ s t, Link r.2 d l ∧ r.2.sessions[d]? = some s ∧ r.2.sessions[l]? = some t ∧ s.keys ≠ t.keys
/-- **Agreement.** A dial and a linked session among its first J answers hold the same keys, unless a decapsulation
fails. -/
def Agreement : Prop := ∀ (G : Setting) (N n m J : ℕ) (fake : Option Key) (A : Adversary),
  chance (Split J <$> close G N (run G n m fake A)) ≤ n * J * G.failure

/-- The solver against the derivation calls its function once at most. -/
def OneCall : Prop := ∀ (G : Setting) (N n m : ℕ) (A : Adversary) (b : Bool) (d k : ℕ),
  (toPrf G n m N A b d k).Calls Sum.isRight 1

end Channels
