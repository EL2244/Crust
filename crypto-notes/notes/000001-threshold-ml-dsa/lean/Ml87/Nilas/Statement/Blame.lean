import Ml87.Nilas.Statement.Correct
import Ml87.Nilas.Statement.Rows
-- A copy of `Nilas.Statement.Blame` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas: blame, cheating parties and later sessions

The coordinator is honest, and any of the parties may cheat.

* A step names a signer only if the reply that it holds for that signer fails a public test (`Blames`). A step that goes
  through had no false opening or vouch, and a session with all `T` responses and room in the ledger that gives no signature
  names a signer unless each response passed (`Names`).
* An honest party agrees with the coordinator on the key and on each challenge, whatever the others send (`Forms`,
  `OneHonestKey`, `Commits`, `OneHonestSession`), and through any order of steps and sessions (`StepsKeep`, `Room`).
* The gap of an honest response is its own noise (`HonestGap`), so an honest party is named only if its response or that
  noise exceeds a bound (`HonestKept`). For any responses, the verifier's value is off by the sum of the gaps (`AnySum`), so
  the bounds of the test limit what cheaters add.

**Limits.** The claims are facts on single steps and on what steps keep, and no game or whole run joins them. Blame rests on the coordinator's word and is no
evidence for a third party. It needs authenticated channels that
bind each reply to its run and session, since a digest covers an opening and not a body. A run takes requests only from
the coordinator that took its offer, or others spend its nonces and budget and it refuses with nobody named. An honest
party holds the committee's key for its place, and its scheme's signatures verify. Silence and a claimed refusal stop a step with nobody
named, and a refusal must not be passed on as a reply. Two chances are computed outside Lean: that an honest response
exceeds a bound (under `2^-64` plus an advantage against MLWE, for each run and Reveal number fixed ahead), and, for the simulated ways of cheating alone, that
cheaters inside the bounds spoil a session. -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Finset Function

/-! ## What the coordinator's steps give, on any replies -/
/-- **Forms.** The signer set, terms and lengths carry from step to step, the key is the sum of the public shares, and the
challenge comes from the steered sum of the opened commitments. -/
def Forms : Prop := ∀ (IK : Type) (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (L : Committee IK),
  (∀ S offers salt terms o x, Opening.new P O L S offers salt terms = .ok (o, x) →
    o.S = S ∧ S.length = P.T ∧ S.Nodup ∧ Rising L S ∧ terms.Fit L ∧ ∀ ops k ops', o.finish P O L ops = .ok (k, ops') →
      k.S = S ∧ k.terms = terms ∧ k.ledger = 0 ∧ k.shares.length = P.T ∧ k.t = k.shares.sum) ∧
  ∀ (k : KeyState) cms salt ctx M e x ops q ops', k.reveal P O a cms salt ctx M = .ok (e, x) →
    Session.answer P O a k e ops = .ok (q, ops') → q.opened.length = k.S.length ∧
    let W := ShortLived.dec (turned q.g q.opened); q.kappa = pick P.R a.2 W ∧ q.w1 = steered P.R a.2 W

/-- **Blame falls on a failed reply.** The reply that the coordinator holds for a named signer is an opening that does not
give the digest held for it, a vouch that fails, or a response that fails the public test. The steps that take
commitments name nobody. -/
def Blames : Prop := ∀ (IK IS : Type) (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (L : Committee IK) (k : KeyState)
  (p : ℕ) (why : Abort),
  (∀ S offers salt terms, Opening.new P O L S offers salt terms ≠ .error ⟨some p, why⟩) ∧
  (∀ cms salt ctx M, k.reveal P O a cms salt ctx M ≠ .error ⟨some p, why⟩) ∧
  (∀ (o : Opening) ops, o.finish P O L ops = .error ⟨some p, why⟩ → why = .opening ∧
    ∃ (j : ℕ) (op : Seed), o.S[j]? = some p ∧ ops[j]? = some op ∧ o.ds[j]? ≠ some (O (.share (O (.list L)) p op)).1) ∧
  (∀ (ivf : IK → Bytes → IS → Prop) vouches, k.certificate P O a L ivf vouches = .error ⟨some p, why⟩ → why = .vouch ∧
    ∃ (j : ℕ) (σ : IS), k.S[j]? = some p ∧ vouches[j]? = some σ ∧ ¬ ∃ key ∈ L.key p, ivf key (k.vouchString O a L) σ) ∧
  (∀ (e : Session P.b) ops, Session.answer P O a k e ops = .error ⟨some p, why⟩ → why = .opening ∧
    ∃ (j : ℕ) (op : Seed), k.S[j]? = some p ∧ ops[j]? = some op ∧ e.ds[j]? ≠ some (O (.nonce k.kid p op)).1) ∧
  ∀ (Bd : Bounds) (q : Asked P.b) zs, (k.combine P a Bd q zs).2 = .error ⟨some p, why⟩ → why = .response ∧
    ∃ (j : ℕ) (z : Vec 7 ℤ), k.S[j]? = some p ∧ zs[j]? = some z ∧ ¬ Plausible Bd q.c z
      (gap a.2 (ShortLived.dec (q.opened[j]?.getD 0)) (turn q.g j) q.c (k.shares[j]?.getD 0) z)

/-- **False replies are found.** A step that goes through had each opening give its digest and each vouch pass, and a
session that ends with no signature and no fault had each response pass the public test. -/
def Names : Prop := ∀ (IK IS : Type) (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (L : Committee IK) (k : KeyState)
  (j p : ℕ),
  (∀ (o : Opening) ops x op, o.finish P O L ops = .ok x → o.S[j]? = some p → ops[j]? = some op →
    o.ds[j]? = some (O (.share (O (.list L)) p op)).1) ∧
  (∀ (ivf : IK → Bytes → IS → Prop) vouches c σ, k.certificate P O a L ivf vouches = .ok c → k.S[j]? = some p →
    vouches[j]? = some σ → ∃ key ∈ L.key p, ivf key (k.vouchString O a L) σ) ∧
  (∀ (e : Session P.b) ops x op, Session.answer P O a k e ops = .ok x → k.S[j]? = some p → ops[j]? = some op →
    e.ds[j]? = some (O (.nonce k.kid p op)).1) ∧
  ∀ (Bd : Bounds) (q : Asked P.b) zs z, (k.combine P a Bd q zs).2 = .ok none → k.S[j]? = some p → zs[j]? = some z →
    Plausible Bd q.c z (gap a.2 (ShortLived.dec (q.opened[j]?.getD 0)) (turn q.g j) q.c (k.shares[j]?.getD 0) z)

/-- **The equation of a session, for any responses.** The list holds each signer's opened commitment, public share and
response. The verifier's value is the steered commitment less the sum of the gaps, `-c t₀` and an error of decoding that
is at most `(T + 1)/2` at each coefficient. -/
def AnySum : Prop := ∀ (b : ℕ) (A : Mat) (c : Fin 256 → ℤ) (κ : Fin 16) (g : Fin 128 → ZMod 512)
  (l : List (Pad b × Vec 8 Fq × Vec 7 ℤ)),
  let W := ShortLived.dec (turned g (l.map (·.1))); let t := (l.map (·.2.1)).sum
  let err := W - turned g (l.map fun x => ShortLived.dec x.1)
  let gaps := (l.zipIdx.map fun x => gap A (ShortLived.dec x.1.1) (turn g x.2) c x.1.2.1 x.1.2.2).sum
  A.app (modq ((l.map (·.2.2)).sum + unit κ)) - scale c (scaleUp (high t)) =
    W + rot κ.val (column A) - (err + modq gaps - scale c (modq (low t))) ∧ 2 * size (centred err) ≤ l.length + 1

/-! ## An honest party among any others -/
/-- **An honest response's gap is its own noise:** the rounding of its commitment, the second part of its nonce, and `c`
times the second part of its share, each turned. -/
def HonestGap : Prop := ∀ (b : ℕ) (A : Mat) (c : Fin 256 → ℤ) (s y : Pair) (g r : Fin 128 → ZMod 512) (j : ℕ),
  let w := ShortLived.dec (enc b (image A y))
  gap A w (turn g j) c (rot (turn r j) (image A s)) (response g r c y s j) =
    centred (rot (turn g j) (w - image A y + modq y.2) + scale c (rot (turn r j) (modq s.2)))

/-- **An honest party is named only for its own noise.** The signer number `j`, at place `p`, is not named for an opening that
gives its digest or a vouch that passes. With an honest share, commitment and response, it is not named if the response and
its own noise meet the bounds of the test. -/
def HonestKept : Prop := ∀ (IK IS : Type) (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (L : Committee IK) (k : KeyState)
  (j p : ℕ) (why : Abort),
  (∀ (o : Opening) ops op, o.S.Nodup → o.S[j]? = some p → ops[j]? = some op →
    o.ds[j]? = some (O (.share (O (.list L)) p op)).1 → o.finish P O L ops ≠ .error ⟨some p, why⟩) ∧
  (k.S.Nodup → k.S[j]? = some p →
    (∀ (ivf : IK → Bytes → IS → Prop) vouches σ, vouches[j]? = some σ → (∃ key ∈ L.key p, ivf key (k.vouchString O a L) σ) →
      k.certificate P O a L ivf vouches ≠ .error ⟨some p, why⟩) ∧
    (∀ (e : Session P.b) ops op, ops[j]? = some op → e.ds[j]? = some (O (.nonce k.kid p op)).1 →
      Session.answer P O a k e ops ≠ .error ⟨some p, why⟩) ∧
    ∀ (Bd : Bounds) (q : Asked P.b) zs (r : Fin 128 → ZMod 512) (s y : Pair),
      k.shares[j]? = some (rot (turn r j) (image a.2 s)) → q.opened[j]? = some (enc P.b (image a.2 y)) →
      zs[j]? = some (response q.g r q.c y s j) →
      Plausible Bd q.c (response q.g r q.c y s j) (centred (rot (turn q.g j)
        (ShortLived.dec (enc P.b (image a.2 y)) - image a.2 y + modq y.2) + scale q.c (rot (turn r j) (modq s.2)))) →
      (k.combine P a Bd q zs).2 ≠ .error ⟨some p, why⟩)

/-- The run `r'` stands where `r` stands in the key generation. -/
def Run.SameKey {IK : Type} {b : ℕ} (r r' : Run IK b) : Prop :=
  r'.h = r.h ∧ r'.i = r.i ∧ r'.s = r.s ∧ r'.opened = r.opened ∧ r'.key = r.key
/-- **Key generation.** The signer number `j` offers honestly and approves the coordinator's terms. Whatever the others offer,
it passes Open and its opening gives its digest. If the coordinator takes all openings, it holds the party's true public
share, and the party forms the coordinator's key, also if it has made nonces since Open. -/
def OneHonestKey : Prop := ∀ (IK : Type) (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (L : Committee IK) (S S' : List ℕ)
  (offers : List (Dig × Vec 8 Fq)) (salt salt' : Salt) (terms : Terms) (o : Opening) (ds : List Dig) (sum : Vec 8 Fq)
  (who i j : ℕ) (s : Pair) (op : Seed) (r₀ : Run IK P.b) (x : Dig × Vec 8 Fq),
  Gives O (offer P a who L i s op) (r₀, x) → S[j]? = some i → offers[j]? = some x →
  Opening.new P O L S offers salt terms = .ok (o, S', ds, salt', sum) →
  ∃ r₁, Gives O («open» P S' ds salt' sum terms r₀) (.ok op, r₁) ∧ o.ds[j]? = some (O (.share (O (.list L)) i op)).1 ∧
    ∀ ops k ops', o.finish P O L ops = .ok (k, ops') → ops[j]? = some op →
      k.shares[j]? = some (rot (turn (O (.turn k.kid)) j) (image a.2 s)) ∧
      ∀ r, r₁.SameKey r → ∃ r₂, Gives O (finish P a ops' r) (.ok (k.vouchString O a L), r₂) ∧ Holds O k i s r₂

/-- **Commit.** Under its cap, an opened run keeps the new nonce at the next number and sends its digest and padded value. -/
def Commits : Prop := ∀ (IK : Type) (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (r : Run IK P.b) (y : Pair) (op : Seed),
  ∀ o ∈ r.opened, r.made < P.cap → let x : Dig × Pad P.b := O (.nonce o.kid r.i op)
  ∃ r', Gives O (commit P a y op r) (.ok (x.1, enc P.b (image a.2 y) + x.2), r') ∧ r'.nonces r.made = some ⟨y, op, x.1, none⟩

/-- **A session.** The signer number `j` committed to the nonce `y` under the number `n`, and approves the coordinator's message.
Whatever the others send, it passes Reveal under its cap, and its opening gives its digest. If the coordinator takes all
openings, it opens the party's true commitment. The party answers on the coordinator's challenge, and adds that charge to
its ledger, if it fits the budget beside the other open Reveals. -/
def OneHonestSession : Prop := ∀ (IK : Type) (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (k : KeyState)
  (cms : List (Dig × Pad P.b)) (salt salt' : Salt) (ctx M : Bytes) (e : Session P.b) (ds : List Dig) (sum : Pad P.b)
  (i j n : ℕ) (s y : Pair) (op : Seed),
  let x : Dig × Pad P.b := O (.nonce k.kid i op); let β : Binding P.b := ⟨e.mu, salt', e.ds, e.sum, e.g⟩
  k.S.length = P.T → k.S.Nodup → k.S[j]? = some i → cms[j]? = some (x.1, enc P.b (image a.2 y) + x.2) →
  k.reveal P O a cms salt ctx M = .ok (e, salt', ds, sum) →
  (∀ r, Holds O k i s r → r.nonces n = some ⟨y, op, x.1, none⟩ → r.count < P.cap →
    ∃ r', Gives O (reveal P a n salt' ds sum ctx M r) (.ok op, r') ∧ r'.nonces n = some ⟨y, op, x.1, some β⟩) ∧
  e.ds[j]? = some x.1 ∧
  ∀ ops q ops', Session.answer P O a k e ops = .ok (q, ops') → ops[j]? = some op →
    q.opened[j]? = some (enc P.b (image a.2 y)) ∧
    ∀ r, Holds O k i s r → r.nonces n = some ⟨y, op, x.1, some β⟩ → r.answered < r.count →
      if ∀ ζ, r.ledger ζ + worst * (r.count - r.answered - 1) + charge q.c ζ ≤ P.B * 2 ^ 32 then
        ∃ r', Gives O (answer P a n ops' r) (.ok (response q.g (O (.turn k.kid)) q.c y s j), r') ∧
          r'.ledger = fun ζ => r.ledger ζ + charge q.c ζ
      else ∃ r', Gives O (answer P a n ops' r) (.error .budget, r') ∧ r'.ledger = r.ledger

/-! ## Any order of steps -/
/-- The run is tidy, each answer and each bound nonce had its own Reveal, and the ledger is within the budget. -/
def Run.Sound {IK : Type} (P : Params) (r : Run IK P.b) : Prop := r.Tidy ∧
  r.answered + #{n ∈ range r.made | ∃ e ∈ r.nonces n, e.bound.isSome} ≤ r.count ∧ ∀ ζ, r.ledger ζ ≤ P.B * 2 ^ 32
/-- **What steps keep,** on any requests and any answers of the oracles. A run starts sound and stays sound, holds its key
for good, and never lowers its ledger. A sound run with a bound nonce passes Answer's test of its counts. A refused Open or
Finish changes nothing, the other steps leave the key generation as it was, and a step touches no nonce but the one that
it makes or names. -/
def StepsKeep : Prop := ∀ (IK : Type) (P : Params) (a : Rho × Mat),
  (∀ p (L : Committee IK) i s op, Leaves (·.1.Sound P) (offer P a p L i s op)) ∧ ∀ r : Run IK P.b,
  (∀ c, Next P a r c → Leaves (fun r' => (r.Sound P → r'.Sound P) ∧ (∀ O k i s, Holds O k i s r → Holds O k i s r') ∧
    ∀ ζ, r.ledger ζ ≤ r'.ledger ζ) c) ∧
  (r.Sound P → ∀ n, ∀ e ∈ r.nonces n, e.bound.isSome → r.answered < r.count) ∧
  (∀ S ds salt sum terms, Leaves (fun x => (¬ x.1.isOk → x.2 = r) ∧ (r.opened.isSome → ¬ x.1.isOk) ∧ x.2.nonces = r.nonces)
    («open» P S ds salt sum terms r)) ∧
  (∀ ops, Leaves (fun x => (¬ x.1.isOk → x.2 = r) ∧ x.2.nonces = r.nonces) (finish P a ops r)) ∧
  (∀ y op, Leaves (fun x => r.SameKey x.2 ∧ ∀ n ≠ r.made, x.2.nonces n = r.nonces n) (commit P a y op r)) ∧
  (∀ m salt ds sum ctx M, Leaves (fun x => r.SameKey x.2 ∧ ∀ n ≠ m, x.2.nonces n = r.nonces n)
    (reveal P a m salt ds sum ctx M r)) ∧
  ∀ m ops, Leaves (fun x => r.SameKey x.2 ∧ ∀ n ≠ m, x.2.nonces n = r.nonces n) (answer P a m ops r)
/-- **The two ledgers.** Combining adds the challenge's charge to the coordinator's ledger and changes nothing else. It does
not stop on the budget if some sound run's ledger holds this charge and all that were combined before. Let the coordinator
find room beside `n` open sessions, of which a party has answered `m`, so that its ledger passes the coordinator's by at most
`m` times `worst`, and has at most `n - m` others open. Then the party refuses only a challenge that is charged more than 550
units at some root. -/
def Room : Prop := ∀ (IK : Type) (P : Params) (a : Rho × Mat) (Bd : Bounds) (k : KeyState) (q : Asked P.b)
  (zs : List (Vec 7 ℤ)) (r : Run IK P.b),
  ((k.combine P a Bd q zs).1 = if zs.length = k.S.length ∧ ∀ ζ, k.ledger ζ + charge q.c ζ ≤ P.B * 2 ^ 32 then
    { k with ledger := fun ζ => k.ledger ζ + charge q.c ζ } else k) ∧
  (r.Sound P → (∀ ζ, k.ledger ζ + charge q.c ζ ≤ r.ledger ζ) → (k.combine P a Bd q zs).2 ≠ .error (unblamed .budget)) ∧
  ∀ n m, k.RoomBeside P n → (∀ ζ, r.ledger ζ ≤ k.ledger ζ + worst * m) → r.count - r.answered - 1 + m ≤ n →
    (∀ ζ, charge q.c ζ ≤ 550 * 2 ^ 32) → ∀ ζ, r.ledger ζ + worst * (r.count - r.answered - 1) + charge q.c ζ ≤ P.B * 2 ^ 32

/-- All claims on blame and on later sessions. -/
def FairBlame : Prop := Forms ∧ Blames ∧ Names ∧ AnySum ∧ HonestGap ∧ HonestKept ∧ OneHonestKey ∧ Commits ∧
  OneHonestSession ∧ StepsKeep ∧ Room
end Nilas
