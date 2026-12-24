import Ml87.Common.Hardness
import Ml87.ShortLived.Commit
import Ml87.ShortLived.Ledger
-- A copy of `Nilas.Statement.Game` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas: the parties, the game and the verifier

Exactly `T` of the `N` parties of a committee make a fresh key for themselves. Each draws a short share and commits to
its image; once all commitments are fixed the parties open them, and each adds the images, turned by public rotations,
to the key. Each then *vouches* for the key with its lasting identity key: it signs the committee's hash, the signers, the key
and the key's terms. A verifier that holds the list checks the `T` vouches once for each key, and then each signature as
a stock ML-DSA-87 signature under the key. Signing takes two rounds, Reveal and Answer, after the message, with a nonce
committed ahead. Nothing is rejected: each response shows a little of the share, so each party keeps a ledger of its
challenges (`ShortLived.Ledger`) and stops answering when the key's budget is spent.

This file holds the steps of one party, as the specification (`specs/nilas.md`) writes them, the game and the test of a
forgery. `Nilas.Statement.Bound` has the reductions and the claim.

**The model.** The hashes are random oracles: `H` of FIPS 204, and one oracle for each label of the protocol's hash,
each on typed fields. Parties draw their shares, openings and nonces fresh; the hedge of the specification, which keeps
nonces apart when a source of randomness repeats, is left out. The identity keys are any signature scheme whose programs
call `H`. The adversary is the network and every coordinator. It writes committees, starts runs of honest parties on
them, sends them any requests, plays their applications (giving terms and messages is the approval), has identity keys
sign strings that are no vouch of this threshold, and may corrupt a party at any time, which gives it the party's
identity key and all its states. Steps run whole and in turn.

**Requests and approvals.** In the specification a request repeats the terms or the message, and the party refuses if
they differ from what its application approved. Here the adversary gives both, so one value stands for both, and a refusal
on a disagreement is a step that the adversary did not take. (The code also drops that offer or nonce, which costs a fresh one.)

**The matrix.** The game draws the seed `ρ` and the matrix once, and all keys share them, as the specification's
`ρ = G(nilas-87/rho; domain)` does in the random oracle model: `domain` is drawn once for a deployment, not by the
adversary, and all committees of the deployment share it. The bounds are for that random matrix; a precomputation on it
serves against all keys of one deployment, and advice fixed before it is drawn is outside the model.

**Limits.** No move here leaks one run alone: a corruption, the only way to read a run's state, marks the whole party
corrupt. `Nilas.Statement.Leak` adds that move, and bounds its game in the form of `Nilas.Bound`. An identity key vouches in one
deployment here: its vouches under another seed are not among the strings that `other` signs, so the bounds of several
deployments are not joined. A run vouches once, at Finish; messages are in FIPS 204's pure format; and the dates of the
terms are signed and tested but do no work in the claims. -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Finset Function

/-! ## Parameters, lists and terms -/
/-- The threshold `T`, the most Reveals of a key, the budget (at each root, in whole units, where the ledger counts in units of `2^-32`), the bits `b` of a nonce's
commitment, the radius `R` of steering, and the distributions of a share and of a nonce. -/
structure Params where (T cap B b : ℕ) (R : ℤ) (share nonce : PMF Pair)
/-- The dates of a key, in the application's unit, and free bytes for the application. -/
structure Terms where (notBefore notAfter : ℕ) (free : Bytes)
/-- A committee: the threshold, the number of places, a last date, and one identity key for each place, from place 1. A key may stand at several places, which the specification refuses. -/
structure Committee (IK : Type) where (t n last : ℕ) (keys : List IK)
variable {IK : Type}
def Committee.Ok (L : Committee IK) : Prop := 2 ≤ L.t ∧ L.t ≤ L.n ∧ L.n ≤ 128 ∧ L.last < 2 ^ 64 ∧ L.keys.length = L.n
/-- The identity key at place `j`. -/
def Committee.key (L : Committee IK) (j : ℕ) : Option IK := if j = 0 then none else L.keys[j - 1]?
abbrev Salt := Fin 32 → Fin 256
/-- The signer set `S` lists `T` rising places of the list and holds the place `i`. -/
def SignerSet (T : ℕ) (L : Committee IK) (S : List ℕ) (i : ℕ) : Prop :=
  S.length = T ∧ S.Pairwise (· < ·) ∧ (∀ j ∈ S, 1 ≤ j ∧ j ≤ L.n) ∧ i ∈ S

/-! ## The oracles -/
/-- The points of the protocol's hash, one family for each label, and `H`. -/
inductive Point (IK : Type) (b : ℕ)
  | h (x : Bytes) | list (L : Committee IK) | share (h : Dig) (i : ℕ) (op : Seed)
  | key (h : Dig) (S : List ℕ) (ds : List Dig) (salt : Salt) (terms : Terms) | turn (kid : Dig)
  | nonce (kid : Dig) (i : ℕ) (op : Seed) | spin (kid : Dig) (mu : Bytes) (salt : Salt) (ds : List Dig)
variable {b : ℕ}
instance : NeZero (2 ^ b) := ⟨pow_ne_zero _ two_ne_zero⟩
/-- The answers: a digest and a pad for a commitment, a digest for a list or a key, and 128 rotations for turns and spins. -/
abbrev Point.Ans : Point IK b → Type
  | .h _ => Out | .list _ => Dig | .share .. => Dig × Vec 8 Fq | .key .. => Dig | .turn _ => Fin 128 → ZMod 512
  | .nonce .. => Dig × Pad b | .spin .. => Fin 128 → ZMod 512
/-- Each point has a uniform answer. -/
def Point.law : (x : Point IK b) → PMF x.Ans
  | .h _ => unif _ | .list _ => unif _ | .share .. => unif _ | .key .. => unif _ | .turn _ => unif _
  | .nonce .. => unif _ | .spin .. => unif _
/-- A program on these oracles. -/
abbrev Code (IK : Type) (b : ℕ) := Prog (Point IK b) Point.Ans
def G (x : Point IK b) : Code IK b x.Ans := call x
def hashH (x : Bytes) : Code IK b Out := call (Point.h x)

/-! ## Strings -/
/-- The first `k` bytes of `n`, low end first. -/
def le (k n : ℕ) : Bytes := List.ofFn fun j : Fin k => Fin.ofNat 256 (n / 256 ^ (j : ℕ))
def Terms.bytes (τ : Terms) : Bytes := le 8 τ.notBefore ++ le 8 τ.notAfter ++ le 1 τ.free.length ++ τ.free
/-- FIPS 204's formatted message `0 ‖ |ctx| ‖ ctx ‖ M`. -/
def formatted (ctx M : Bytes) : Bytes := 0 :: Fin.ofNat 256 ctx.length :: ctx ++ M
/-- The context of a vouch. -/
def vouchContext : Bytes := "nilas-87/vouch".toList.map fun ch => Fin.ofNat 256 ch.toNat
/-- What a party vouches for: the committee's hash, the signer set, the key and its terms. -/
structure Vouch where (h : Dig) (S : List ℕ) (pk : Common.PK) (terms : Terms)
def Vouch.bytes (v : Vouch) : Bytes :=
  List.ofFn v.h ++ le 1 v.S.length ++ v.S.map (Fin.ofNat 256) ++ v.pk.encode ++ v.terms.bytes
/-- The strings that identity keys sign only as vouches of threshold `T`. -/
def Reserved (T : ℕ) (ctx M : Bytes) : Prop := ctx = vouchContext ∧ ∃ v : Vouch, v.S.length = T ∧ v.bytes = M

/-! ## One party's run -/
/-- Why a step refuses, in the order in which the specification tests. -/
inductive Abort | state | malformed | signerSet | ownCommitment | terms | opening | budget | identity | vouch | response
/-- The opened key: signer set, digests, salt, sum, terms, key id and rotations. -/
structure Opened where
  (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Vec 8 Fq) (terms : Terms) (kid : Dig) (r : Fin 128 → ZMod 512)
/-- What Reveal binds a nonce to. -/
structure Binding (b : ℕ) where
  (mu : Bytes) (salt : Salt) (ds : List Dig) (sum : Pad b) (g : Fin 128 → ZMod 512)
structure Nonce (b : ℕ) where (y : Pair) (op : Seed) (cm : Dig) (bound : Option (Binding b))
/-- A run of one party on one list: the party, the list and its hash, the place, the share with its opening and digest, the
opened key, the key vector once finished, the nonces by number, the counts and ledger of the key, and the nonces already
used up, which no step reads again but a corruption shows. -/
structure Run (IK : Type) (b : ℕ) where
  (p : ℕ) (L : Committee IK) (h : Dig) (i : ℕ) (s : Pair) (op : Seed) (cm : Dig)
  (opened : Option Opened) (key : Option (Vec 8 Fq)) (nonces : ℕ → Option (Nonce b))
  (made count answered : ℕ) (ledger : Fin 128 → ℕ) (spent : List (Nonce b))
/-- The place of the party in the signer set, from 0. -/
def Run.place (r : Run IK b) (S : List ℕ) : ℕ := S.idxOf r.i
/-- Rotation number `j` of a list of 128. -/
def turn (g : Fin 128 → ZMod 512) (j : ℕ) : ZMod 512 := g (Fin.ofNat 128 j)
/-- The sum of the values of a list, each turned by its rotation. -/
def turned {S : Type} [CommRing S] (g : Fin 128 → ZMod 512) (l : List (Vec 8 S)) : Vec 8 S :=
  (l.zipIdx.map fun x => rot (turn g x.2) x.1).sum
/-- A step's reply or refusal, with the run afterwards. -/
abbrev Result (IK : Type) (b : ℕ) (α : Type) := Except Abort α × Run IK b

/-! ## The steps -/
section Steps
variable (P : Params) (a : Rho × Mat)
/-- **Offer.** Commit to the image of a fresh share under the committee's hash and the place. The game draws `s` and `op`. -/
def offer (p : ℕ) (L : Committee IK) (i : ℕ) (s : Pair) (op : Seed) : Code IK P.b (Run IK P.b × Dig × Vec 8 Fq) := do
  let h ← G (.list L)
  let x ← G (.share h i op)
  pure (⟨p, L, h, i, s, op, x.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩, x.1, image a.2 s + x.2)
/-- **Open.** Bind the signer set, the digests, a salt, the sum of the bodies and the terms (the application's approval),
and show the opening. The key id leaves the sum out; the party keeps it. -/
def «open» (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Vec 8 Fq) (terms : Terms) (r : Run IK P.b) :
    Code IK P.b (Result IK P.b Seed) :=
  if r.opened.isSome then pure (.error .state, r)
  else if ¬ (SignerSet P.T r.L S r.i ∧ ds.length = P.T) then pure (.error .signerSet, r)
  else if ds[r.place S]? ≠ some r.cm then pure (.error .ownCommitment, r)
  else if ¬ (terms.notBefore ≤ terms.notAfter ∧ terms.notAfter ≤ r.L.last ∧ terms.free.length ≤ 255) then
    pure (.error .terms, r)
  else do
    let kid ← G (.key r.h S ds salt terms)
    let g ← G (.turn kid)
    pure (.ok r.op, { r with opened := some ⟨S, ds, salt, sum, terms, kid, g⟩ })
/-- **Finish.** Test the openings and form the key `t = sum - ∑ X^(r_j) pad_j`. The reply is the string that the party's
identity key then signs, its vouch. -/
def finish (ops : List Seed) (r : Run IK P.b) : Code IK P.b (Result IK P.b Bytes) := match r.opened, r.key with
  | some o, none =>
    if ops.length ≠ P.T then pure (.error .malformed, r)
    else do
      let got ← (o.S.zip ops).mapM fun x => G (.share r.h x.1 x.2)
      if got.map (·.1) ≠ o.ds then pure (.error .opening, r) else
        let t := o.sum - turned o.r (got.map (·.2))
        let v : Vouch := ⟨r.h, o.S, PK.of a t, o.terms⟩
        pure (.ok (formatted vouchContext v.bytes), { r with key := some t })
  | _, _ => pure (.error .state, r)
/-- **Commit.** Commit to a fresh nonce under the key id, rounded to `b` bits a coefficient. The game draws `y` and `op`. The host's cap on unrevealed nonces is left out. -/
def commit (y : Pair) (op : Seed) (r : Run IK P.b) : Code IK P.b (Result IK P.b (Dig × Pad P.b)) := match r.opened with
  | some o => if r.made < P.cap then do
      let x ← G (.nonce o.kid r.i op)
      let r' : Run IK P.b := { r with nonces := update r.nonces r.made (some ⟨y, op, x.1, none⟩), made := r.made + 1 }
      pure (.ok (x.1, enc P.b (image a.2 y) + x.2), r')
    else pure (.error .budget, r)
  | none => pure (.error .state, r)
/-- **Reveal.** Bind the nonce that the application names to the message (the application's approval), the salt, the
digests and the sum, and show its opening. Its digest must stand at the party's place. -/
def reveal (n : ℕ) (salt : Salt) (ds : List Dig) (sum : Pad P.b) (ctx M : Bytes) (r : Run IK P.b) :
    Code IK P.b (Result IK P.b Seed) := match r.opened, r.key, r.nonces n with
  | some o, some t, some e =>
    if ds.length ≠ P.T then pure (.error .malformed, r)
    else if ¬ (e.bound = none ∧ ds[r.place o.S]? = some e.cm) then pure (.error .ownCommitment, r)
    else if P.cap ≤ r.count then pure (.error .budget, r)
    else if 255 < ctx.length then pure (.error .malformed, r)
    else do
      let mu ← digest hashH (PK.of a t) (formatted ctx M)
      let g ← G (.spin o.kid mu salt ds)
      let e' : Nonce P.b := { e with bound := some ⟨mu, salt, ds, sum, g⟩ }
      let r' : Run IK P.b := { r with nonces := update r.nonces n (some e'), count := r.count + 1 }
      pure (.ok e.op, r')
  | _, _, _ => pure (.error .state, r)
/-- **Answer.** Take the bound nonce that the application names (unlike the specification, a wrong number of openings leaves it in place; past the first two
tests it is used up, whatever follows), test the openings,
steer, compute the challenge, and answer `z = X^(g_i) y + c X^(r_i) s₁` only if the ledger allows: at every root, the
charges of the answered challenges, `worst` for each other Reveal with no answer, and this charge fit the budget. -/
def answer (n : ℕ) (ops : List Seed) (r : Run IK P.b) : Code IK P.b (Result IK P.b (Vec 7 ℤ)) :=
  match r.opened, r.nonces n with
  | some o, some ⟨y, op, cm, some β⟩ =>
    if ops.length ≠ P.T then pure (.error .malformed, r)
    else if ¬ r.answered < r.count then pure (.error .ownCommitment, r) else do
      let r := { r with nonces := update r.nonces n none, spent := ⟨y, op, cm, some β⟩ :: r.spent }
      let got ← (o.S.zip ops).mapM fun x => G (.nonce o.kid x.1 x.2)
      if got.map (·.1) ≠ β.ds then pure (.error .opening, r) else do
        let W := dec (β.sum - turned β.g (got.map (·.2)))
        let x ← challengeOf hashH β.mu (steered P.R a.2 W)
        if ¬ ∀ j, r.ledger j + worst * (r.count - r.answered - 1) + charge x.2 j ≤ P.B * 2 ^ 32 then
          pure (.error .budget, r)
        else
          let i := r.place o.S
          let r' : Run IK P.b := { r with ledger := fun j => r.ledger j + charge x.2 j, answered := r.answered + 1 }
          pure (.ok (rot (turn β.g i) y.1 + scale x.2 (rot (turn o.r i) r.s.1)), r')
  | _, _ => pure (.error .ownCommitment, r)
end Steps

/-! ## The game -/
section Game
variable (P : Params) (I : SigScheme Bytes fun _ => Out)
/-- The game's host calls the protocol's hash, and asks identity key number `p` to sign a string. -/
abbrev Full := Prog (Point I.PK P.b ⊕ ℕ × Bytes) (Two Point.Ans fun _ => Option I.Sig)
def lift {α : Type} (p : Code I.PK P.b α) : Full P I α := p.via fun x => call (R := Two Point.Ans fun _ => Option I.Sig) (.inl x)
def signBy (p : ℕ) (m : Bytes) : Full P I (Option I.Sig) := call (R := Two Point.Ans fun _ => Option I.Sig) (.inr (p, m))
/-- The identity keys' programs, on the oracle `H` of the game. -/
def onH {α : Type} (p : Prog Bytes (fun _ => Out) α) : Code I.PK P.b α := p.via hashH
/-- The adversary's calls: the oracles, a request to a party or to a run by its number, a signature by an identity key on
any formatted string that is no vouch of threshold `T`, and a corruption. -/
inductive Move
  | point (x : Point I.PK P.b) | offer (p : ℕ) (L : Committee I.PK) (i : ℕ)
  | «open» (ℓ : ℕ) (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Vec 8 Fq) (terms : Terms)
  | commit (ℓ : ℕ) | finish (ℓ : ℕ) (ops : List Seed)
  | reveal (ℓ n : ℕ) (salt : Salt) (ds : List Dig) (sum : Pad P.b) (ctx M : Bytes) | answer (ℓ n : ℕ) (ops : List Seed)
  | other (p : ℕ) (ctx M : Bytes) | corrupt (p : ℕ)
variable {P I}
def Move.isOracle : Move P I → Bool | .point _ => true | _ => false
abbrev Move.Reply : Move P I → Type
  | .point x => x.Ans | .offer .. => Except Abort (Dig × Vec 8 Fq) | .open .. => Except Abort Seed
  | .commit _ => Except Abort (Dig × Pad P.b) | .finish .. => Except Abort I.Sig | .reveal .. => Except Abort Seed
  | .answer .. => Except Abort (Vec 7 ℤ) | .other .. => Option I.Sig | .corrupt _ => Option (I.SK × List (Run I.PK P.b))
/-- The identity keys, the corrupt parties, the runs by number, and a log with an entry for each Reveal that passed: the
party, the vouch of its run and the formatted message. -/
structure State (P : Params) (I : SigScheme Bytes fun _ => Out) where
  (keys : List (I.PK × I.SK)) (corrupt : List ℕ) (runs : ℕ → Option (Run I.PK P.b)) (next : ℕ)
  (log : List (ℕ × Vouch × Bytes))
/-- The vouch of a finished run. -/
def Run.vouch (a : Rho × Mat) (r : Run I.PK P.b) : Option Vouch := match r.opened, r.key with
  | some o, some t => some ⟨r.h, o.S, PK.of a t, o.terms⟩
  | _, _ => none
variable (P I)
/-- A request to run `ℓ`, if the run exists and its party is not corrupt. -/
def onRun {α : Type} (ℓ : ℕ) (g : State P I) (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) :
    Full P I (Except Abort α × State P I) := match g.runs ℓ with
  | some r => if r.p ∈ g.corrupt then pure (.error .state, g) else do
      let x ← lift P I (f r); pure (x.1, { g with runs := update g.runs ℓ (some x.2) })
  | none => pure (.error .state, g)
/-- How the game answers each call. -/
def host (a : Rho × Mat) : (x : Move P I) → State P I → Full P I (x.Reply × State P I)
  | .point x, g => (·, g) <$> lift P I (call x)
  | .offer p L i, g => match g.keys[p]? with
    | some k => if p ∉ g.corrupt ∧ L.Ok ∧ L.t = P.T ∧ L.key i = some k.1 then do
        let s ← sample P.share; let op ← sample (unif Seed)
        let x ← lift P I (offer P a p L i s op)
        pure (.ok x.2, { g with runs := update g.runs g.next (some x.1), next := g.next + 1 })
      else pure (.error .malformed, g)
    | none => pure (.error .malformed, g)
  | .open ℓ S ds salt sum terms, g => onRun P I ℓ g («open» P S ds salt sum terms)
  | .commit ℓ, g => do
    let y ← sample P.nonce; let op ← sample (unif Seed)
    onRun P I ℓ g (commit P a y op)
  | .finish ℓ ops, g => do
    let x ← onRun P I ℓ g (finish P a ops)
    match x.1 with
    | .ok m => do
      let σ ← signBy P I (g.runs ℓ |>.elim 0 (·.p)) m
      pure (σ.elim (.error .identity) .ok, x.2)
    | .error e => pure (.error e, x.2)
  | .reveal ℓ n salt ds sum ctx M, g => do
    let x ← onRun P I ℓ g (reveal P a n salt ds sum ctx M)
    pure (x.1, match x.1, x.2.runs ℓ >>= Run.vouch a with
      | .ok _, some v => { x.2 with log := (g.runs ℓ |>.elim 0 (·.p), v, formatted ctx M) :: x.2.log }
      | _, _ => x.2)
  | .answer ℓ n ops, g => onRun P I ℓ g (answer P a n ops)
  | .other p ctx M, g => match g.keys[p]? with
    | some _ => if p ∉ g.corrupt ∧ ctx.length ≤ 255 ∧ ¬ Reserved P.T ctx M then
        (·, g) <$> signBy P I p (formatted ctx M) else pure (none, g)
    | none => pure (none, g)
  | .corrupt p, g => match g.keys[p]? with
    | some k => pure (some (k.2, (List.range g.next).filterMap fun ℓ => (g.runs ℓ).filter (·.p = p)),
        { g with corrupt := p :: g.corrupt })
    | none => pure (none, g)

/-- A certificate: the signer set, the key's seed `ρ` and high part, the terms and the vouches in the order of the set. For
a seed other than the game's, the adversary names the matrix. -/
structure Certificate (IS : Type) where (S : List ℕ) (rho : Rho) (A : Mat) (t1 : Vec 8 (Fin 1024)) (terms : Terms) (vouches : List IS)
/-- The key that a certificate gives. -/
def Certificate.pk {IS : Type} (a : Rho × Mat) (c : Certificate IS) : PK := ⟨c.rho, if c.rho = a.1 then a.2 else c.A, c.t1⟩
/-- The adversary's output: a committee, a certificate, the verifier's time, a message with its context, and
signatures. -/
structure Output where (L : Committee I.PK) (c : Certificate I.Sig) (now : ℕ) (ctx M : Bytes) (sigs : List Sig)
/-- **The verifier.** It tests first that the certificate holds `T` places and `T` vouches. The list is well formed with threshold `T`, the signer set rises inside it, the dates hold, each vouch
passes under the identity key of its place, and each signature passes FIPS 204's verifier under the key. -/
def verifier (a : Rho × Mat) (out : Output I) : Code I.PK P.b Prop :=
  if ¬ (out.c.S.length = P.T ∧ out.c.vouches.length = P.T) then pure False else do
  let h ← G (.list out.L)
  let v : Vouch := ⟨h, out.c.S, out.c.pk a, out.c.terms⟩
  let vs ← (out.c.S.zip out.c.vouches).mapM fun x => match out.L.key x.1 with
    | some k => onH P I (I.verify k (formatted vouchContext v.bytes) x.2)
    | none => pure False
  let ss ← out.sigs.mapM (accepts hashH 75 (out.c.pk a) (formatted out.ctx out.M))
  pure ((out.L.Ok ∧ out.L.t = P.T ∧ out.c.S.length = P.T ∧ out.c.S.Pairwise (· < ·) ∧
    (∀ j ∈ out.c.S, 1 ≤ j ∧ j ≤ out.L.n) ∧ out.c.vouches.length = P.T ∧ ∀ x ∈ vs, x) ∧
    (out.c.terms.notBefore ≤ out.now ∧ out.now ≤ out.c.terms.notAfter ∧ out.c.terms.notAfter ≤ out.L.last ∧
      out.c.terms.free.length ≤ 255) ∧
    out.ctx.length ≤ 255 ∧ ∀ x ∈ ss, x)
/-- The Reveals that the runs of party `p` which finished on `v` passed on the message. -/
def State.approvals {P : Params} {I : SigScheme Bytes fun _ => Out} (g : State P I) (p : ℕ) (v : Vouch) (msg : Bytes) : ℕ := g.log.count (p, v, msg)
/-- The verifier's tests but those of the vouches: the lengths, the committee, the signer set, the dates, the context and
the signatures. -/
def tests (a : Rho × Mat) (out : Output I) : Code I.PK P.b Prop := do
  let ss ← out.sigs.mapM (accepts hashH 75 (out.c.pk a) (formatted out.ctx out.M))
  pure ((out.L.Ok ∧ out.L.t = P.T ∧ out.c.S.length = P.T ∧ out.c.S.Pairwise (· < ·) ∧
    (∀ j ∈ out.c.S, 1 ≤ j ∧ j ≤ out.L.n) ∧ out.c.vouches.length = P.T) ∧
    (out.c.terms.notBefore ≤ out.now ∧ out.now ≤ out.c.terms.notAfter ∧ out.c.terms.notAfter ≤ out.L.last ∧
      out.c.terms.free.length ≤ 255) ∧ out.ctx.length ≤ 255 ∧ ∀ x ∈ ss, x)
/-- **A win.** The verifier's tests pass on `m` distinct signatures, and some party was never corrupted, holds a place of
the signer set, and passed fewer than `m` Reveals on the message in its runs on this vouch. Of the vouches only one must
pass: the one at the first place that holds that party's identity key. So the adversary's own keys need not be keys of
the scheme, and an output that the whole verifier passes wins too (`Covers`). The Reveals are counted for the identity
key over all its places: a key that holds several places of one committee approves for all of them together. -/
def wins (a : Rho × Mat) (out : Output I) (g : State P I) : Code I.PK P.b Prop := do
  let ok ← tests P I a out
  let h ← G (.list out.L)
  let v : Vouch := ⟨h, out.c.S, out.c.pk a, out.c.terms⟩
  let vs ← ((out.c.S.zip out.c.vouches).take P.T).mapM fun x => (x.1, ·) <$> match out.L.key x.1 with
    | some k => if k ∈ g.keys.map (·.1) then onH P I (I.verify k (formatted vouchContext v.bytes) x.2) else pure False
    | none => pure False
  pure (ok ∧ out.sigs.Nodup ∧ ∃ p k, g.keys[p]? = some k ∧ p ∉ g.corrupt ∧
    (∃ x ∈ vs.find? fun x => out.L.key x.1 = some k.1, x.2) ∧ g.approvals p v (formatted out.ctx out.M) < out.sigs.length)
/-- The adversary gets the seed and the matrix and the identity keys of `n` parties. -/
abbrev Adversary := (Rho × Mat) × List I.PK → Prog (Move P I) Move.Reply (Output I)
/-- The identity keys sign with the keys of the list. -/
def signing (keys : List (I.PK × I.SK)) : (x : Point I.PK P.b ⊕ ℕ × Bytes) → Code I.PK P.b (Two Point.Ans (fun _ => Option I.Sig) x)
  | .inl x => call x
  | .inr (p, m) => match keys[p]? with
    | some k => onH P I (I.sign k.2 m)
    | none => pure none
/-- The game: `n` parties make identity keys, and the adversary plays. -/
def game (n : ℕ) (𝒜 : Adversary P I) : Code I.PK P.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (host P I a) ⟨keys, [], fun _ => none, 0, []⟩).via (signing P I keys)
  wins P I a r.1 r.2
/-- The probability of a win, with all hashes random oracles. -/
def chance (n : ℕ) (𝒜 : Adversary P I) : ℝ := (lazy Point.law (game P I n 𝒜) (fun _ => none) True).toReal

/-! ## The same game with the whole verifier -/
namespace Verified
/-- The whole verifier passes `m` distinct signatures, and some place of the signer set holds the identity key of a party
that was never corrupted and passed fewer than `m` Reveals. -/
def wins (a : Rho × Mat) (out : Output I) (g : State P I) : Code I.PK P.b Prop := do
  let ok ← verifier P I a out
  let h ← G (.list out.L)
  let v : Vouch := ⟨h, out.c.S, out.c.pk a, out.c.terms⟩
  pure (ok ∧ out.sigs.Nodup ∧ ∃ j ∈ out.c.S, ∃ p k, g.keys[p]? = some k ∧ p ∉ g.corrupt ∧ out.L.key j = some k.1 ∧
    g.approvals p v (formatted out.ctx out.M) < out.sigs.length)
def game (n : ℕ) (𝒜 : Adversary P I) : Code I.PK P.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (host P I a) ⟨keys, [], fun _ => none, 0, []⟩).via (signing P I keys)
  wins P I a r.1 r.2
def chance (n : ℕ) (𝒜 : Adversary P I) : ℝ := (lazy Point.law (game P I n 𝒜) (fun _ => none) True).toReal
end Verified
/-- A bound on `chance` is a bound for the whole verifier. -/
def Covers : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n : ℕ) (𝒜 : Adversary P I),
  Verified.chance P I n 𝒜 ≤ chance P I n 𝒜
end Game
end Nilas

