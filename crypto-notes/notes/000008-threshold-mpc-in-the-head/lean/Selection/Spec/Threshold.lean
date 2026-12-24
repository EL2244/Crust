import Selection.Spec.Protocol
/-!
# The threshold game (`fig:prot` and `sec:security` of the paper)

The adversary is the coordinator and the network. It starts sessions, chooses every input of the corrupt holders, sees
every output of the functionality, sends each honest signer what it likes in any order, and sees each refusal. A request
that reaches a signer counts as approved by its caller; `Callers.lean` puts callers in between. To stop an output of the
functionality to a holder, the adversary never calls that holder.
-/
namespace Selection.Protocol
open Faest
open Faest.Prog hiding pure bind
open Faest.Group (lazily)
variable (G : Protocol) {α : Type}

/-! ## The PRF under many keys -/

abbrev CoinsInput := G.S.PK × Sid G × G.Party
abbrev MaskInput := G.S.PK × Sid G × G.Quorum × G.Digest

/-- The PRF on its two kinds of input. -/
structure Prf (G : Protocol) where
  coins : BitVec G.keyBits → G.CoinsInput → Coins G
  mask : BitVec G.keyBits → G.MaskInput → G.Word

inductive KeyName (G : Protocol) where
  | seed (sid : Sid G) (i : G.Party)
  | pair (ij : G.Party × G.Party)
  deriving DecidableEq

inductive PrfQ (G : Protocol) where
  | fn (q : G.S.Query)
  | coins (key : KeyName G) (x : G.CoinsInput)
  | mask (key : KeyName G) (x : G.MaskInput)

abbrev PrfSig : Sig := ⟨PrfQ G, fun | .fn q => G.S.All.R q | .coins .. => Coins G | .mask .. => G.Word⟩

abbrev Keyring := List (KeyName G × BitVec G.keyBits)
abbrev Outputs := List ((KeyName G × G.CoinsInput) × Coins G) × List ((KeyName G × G.MaskInput) × G.Word)

/-- Each name stands for an independent uniform key, drawn at its first use. -/
def realPrf (f : Prf G) : (q : PrfQ G) → G.Keyring → Prog G.S.All (G.PrfSig.R q × G.Keyring)
  | .fn q, s => .query q fun a => pure (a, s)
  | .coins key x, s => do let r ← lazily (bits _) key s; pure (f.coins r.1 x, r.2)
  | .mask key x, s => do let r ← lazily (bits _) key s; pure (f.mask r.1 x, r.2)

/-- Each name stands for an independent random function. -/
def idealPrf : (q : PrfQ G) → G.Outputs → Prog G.S.All (G.PrfSig.R q × G.Outputs)
  | .fn q, s => .query q fun a => pure (a, s)
  | .coins key x, s => do let r ← lazily G.randomCoins (key, x) s.1; pure (r.1, r.2, s.2)
  | .mask key x, s => do let r ← lazily (vec GF.random _) (key, x) s.2; pure (r.1, s.1, r.2)

def withPrf (f : Prf G) (D : Prog G.PrfSig α) : Prog G.S.All α := do pure (← D.simulate (G.realPrf f) []).1
def withRandom (D : Prog G.PrfSig α) : Prog G.S.All α := do pure (← D.simulate G.idealPrf ([], [])).1

def advPrf (F : G.S.Functions) (f : Prf G) (D : Prog G.PrfSig Bool) : Rat :=
  G.S.probWith F (G.withPrf f D) - G.S.probWith F (G.withRandom D)

/-! ## Collisions of the two digests -/

def crGame (C : Prog G.S.All (G.S.PK × Bits × Bits)) : Prog G.S.All Bool := do
  let (pk, m, m') ← C
  let sameMu := (← G.S.others (G.mu m)) == (← G.S.others (G.mu m'))
  let sameDigest := (← G.S.others (G.digest pk m)) == (← G.S.others (G.digest pk m'))
  pure (m != m' && (sameMu || sameDigest))

/-! ## The functionality and the honest signers -/

inductive Call (G : Protocol) where
  | fn (q : G.S.Query)
  /-- a signature by an honest owner of the key, who runs `Fin(Pre'(sk), μ)` alone -/
  | sign (msg : Bits)
  /-- `given` holds the inputs of the corrupt signers; the entries of honest signers are ignored -/
  | presign (sid : Sid G) (given : Vector (Coins G) G.n)
  /-- `known` is the sum of the masks that `i` shares with corrupt members of `Q`, which covers any choice of those pair keys -/
  | round1 (sid : Sid G) (i : G.Party) (Q : G.Quorum) (msg : Bits) (known : G.Word)
  | round2 (sid : Sid G) (i : G.Party) (msg : Bits) (a : G.S.Hidden) (m : G.K)

/-- `none` is a refusal. -/
abbrev Api : Sig := ⟨Call G, fun
  | .fn q => G.S.All.R q
  | .sign .. => G.S.Signature
  | .presign .. => Option (Blob G)
  | .round1 .. => Option G.Word
  | .round2 .. => Option (List G.K)⟩

/-- An honest signer answered a request in round 1. -/
structure Vote (G : Protocol) where
  sid : Sid G
  Q : G.Quorum
  msg : Bits
  party : G.Party
  digest : G.Digest

structure State (G : Protocol) where
  sessions : List (Sid G × G.S.Presig × Vector (Coins G) G.n) := []
  votes : List (Vote G) := []
  /-- the messages that the owner signed -/
  owned : List Bits := []
  /-- the messages that honest parties hashed; only the collision finder reads this list -/
  hashed : List Bits := []

def call (p : Prog G.S.All α) : Prog G.PrfSig α := p.lift (S := G.S.All) fun q => ask (S := G.PrfSig) (.fn q)

/-- The listed signers expand their seeds. -/
def expandAll (pk : G.S.PK) (sid : Sid G) : List G.Party → Vector (Coins G) G.n → Prog G.PrfSig (Vector (Coins G) G.n)
  | [], coins => pure coins
  | i :: is, coins => .query (.coins (.seed sid i) (pk, sid, i)) fun c => expandAll pk sid is (coins.set i c)

/-- The set `{i, j}`. -/
def pair (i j : G.Party) : G.Party × G.Party := if i ≤ j then (i, j) else (j, i)

/-- The honest members of `Q` other than `i`. -/
def peers (Q : G.Quorum) (i : G.Party) : List G.Party := (G.members Q).filter fun j => j ∉ G.corrupt ∧ j ≠ i

/-- `Fin(Pre(sk), μ)` for the string `μ` of `msg`. -/
def sign (pk : G.S.PK) (w : G.S.Key) (msg : Bits) : Prog G.S.All G.S.Signature := do
  G.S.fin (← G.S.others (G.S.pre pk w)) (← G.S.others (G.mu msg))

/-- `Fin(Pre'(sk), μ)` -/
def ownerSign (pk : G.S.PK) (w : G.S.Key) (msg : Bits) : Prog G.S.All G.S.Signature := do
  G.S.fin (← G.S.others (G.S.preOwner pk w)) (← G.S.others (G.mu msg))

def oracles (pk : G.S.PK) (w : G.S.Key) : (q : Call G) → State G → Prog G.PrfSig (G.Api.R q × State G)
  | .fn q, s => .query (.fn q) fun a => pure (a, s)
  | .sign msg, s => do pure (← G.call (G.ownerSign pk w msg), { s with owned := msg :: s.owned, hashed := msg :: s.hashed })
  | .presign sid given, s =>
    if (s.sessions.lookup sid).isSome ∨ ¬ sid.wellFormed then pure (none, s) else do
    let coins ← G.expandAll pk sid (sid.signers.filter (· ∉ G.corrupt)) given
    let (pub, a, x) ← G.call (G.S.others (G.S.pre pk w))
    let sHat ← G.maskedShares sid (G.ticket a coins) (coins[·].s)
    let xHat ← G.maskedShares sid x (coins[·].p)
    pure (some ⟨pub, sHat, xHat⟩, { s with sessions := (sid, (pub, a, x), coins) :: s.sessions })
  | .round1 sid i Q msg known, s =>
    match s.sessions.lookup sid with
    | none => pure (none, s)
    | some (_, coins) =>
      if i ∈ G.corrupt ∨ ¬ Q[i] ∨ ¬ G.isQuorum sid Q then pure (none, s) else do
      let Y ← G.call (G.S.others (G.digest pk msg))
      let masks ← mapList (β := G.Word) (fun j => ask (S := G.PrfSig) (.mask (.pair (G.pair i j)) (pk, sid, Q, Y))) (G.peers Q i)
      pure (some (G.answer coins[i] i Q Y (known :: masks)),
        { s with votes := ⟨sid, Q, msg, i, Y⟩ :: s.votes, hashed := msg :: s.hashed })
  | .round2 sid i msg a m, s =>
    match s.sessions.lookup sid with
    | none => pure (none, s)
    | some ((pub, _), coins) =>
      if i ∈ G.corrupt ∨ i ∉ sid.signers then pure (none, s) else do
      let Y ← G.call (G.S.others (G.digest pk msg))
      let s := { s with hashed := msg :: s.hashed }
      if m ≠ G.mac coins[i] a Y then pure (none, s) else do
      let (_, ch) ← G.call (G.S.challenge pub a (← G.call (G.S.others (G.mu msg))))
      pure (some (G.S.phi ch coins[i].p), s)

/-! ## Winning -/

/-- All honest members of the quorum have answered the request `(sid, Q, msg)` of `v`. -/
def complete (votes : List (Vote G)) (v : Vote G) : Bool :=
  (G.members v.Q).all fun i => i ∈ G.corrupt || votes.any fun u => u.sid = v.sid ∧ u.Q = v.Q ∧ u.msg = v.msg ∧ u.party = i

def singleUse (votes : List (Vote G)) : Bool :=
  votes.all fun u => votes.all fun v => G.complete votes u ∧ G.complete votes v ∧ u.sid = v.sid → u.digest = v.digest

def signed (votes : List (Vote G)) (msg : Bits) : Bool := votes.any fun v => v.msg = msg ∧ G.complete votes v

abbrev Forger := G.S.PK → Prog G.Api (Bits × G.S.Signature)
abbrev Outcome := G.S.PK × (Bits × G.S.Signature) × State G

def play (A : G.Forger) : Prog G.PrfSig G.Outcome := do
  let (pk, w) ← G.call (G.S.others G.S.gen)
  pure (pk, ← (A pk).simulate (G.oracles pk w) {})

/-- A valid signature on a message with no complete request, which the owner did not sign. -/
def forged : G.Outcome → Prog G.S.All Bool
  | (pk, (msg, σ), s) => do
    let ok ← G.S.check pk (← G.S.others (G.mu msg)) σ
    pure (ok && !G.signed s.votes msg && !s.owned.contains msg)

def wins (o : G.Outcome) : Prog G.S.All Bool := do pure ((← G.forged o) && G.singleUse o.2.2.votes)

/-- The game, with the honest parties' keys by name. It is also the distinguisher against the PRF. -/
def experiment (A : G.Forger) : Prog G.PrfSig Bool := do G.call (G.wins (← G.play A))

def game (f : Prf G) (A : G.Forger) : Prog G.S.All Bool := G.withPrf f (G.experiment A)

/-! ## Counting calls, refused ones included -/

variable {G}
def Call.isFn (p : G.S.Query → Bool) : Call G → Bool | .fn q => p q | _ => false
def Call.isSign : Call G → Bool | .sign .. => true | _ => false
def Call.isPresign : Call G → Bool | .presign .. => true | _ => false
def Call.isRound1 : Call G → Bool | .round1 .. => true | _ => false
def Call.isRound2 : Call G → Bool | .round2 .. => true | _ => false

end Selection.Protocol
