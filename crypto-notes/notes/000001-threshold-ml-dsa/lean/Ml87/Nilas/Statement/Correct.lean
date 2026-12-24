import Ml87.Nilas.Statement.Coordinator
-- A copy of `Nilas.Statement.Correct` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas: correctness

These claims join the parties' steps of `Nilas.Statement.Game` to the coordinator's. They hold for every choice of fixed
functions for the hashes: for SHAKE256 and cSHAKE256, and for each outcome of a random oracle. All parties are honest
here, approve the coordinator's terms and message, and get its requests unchanged.

* The parties and the coordinator make one key (`HonestKey`), and valid vouches give a certificate that the verifier takes
  (`CertificatePasses`).
* In a session all parties derive the coordinator's challenge. Each answers unless its charges so far, with `worst` for each
  other Reveal that has no answer, leave no room for it (`HonestSession`). A Reveal that is dropped stays charged.
* The responses sum to the steered commitment less an explicit noise (`HonestSum`, `Rounding`). If that noise is under `γ₂`, `z`
  is short, at most 75 hints are needed and the coordinator's ledger has room, the coordinator outputs a signature
  (`CombineSucceeds`, `SessionSigns`). Each signature that it outputs verifies (`CombineVerifies`).

The verifier is `accepts 75`. It is FIPS 204's, for the matrix expanded from `ρ`, whenever SampleInBall needs at most 256
bytes (`Ml87.agrees`). Responses are integers here. On the wire each value keeps the bits of its row, which changes
no response inside the first bound of the public test (`WireFits`). The chance that an honest session gives no signature is
computed outside Lean. It is the chance of more than 75 hints, of noise at `γ₂` or above, of a long `z`, of a response outside
the wire's range, of a refusal on the budget, or of a challenge that 256 bytes do not fill. `Nilas.Statement.Blame` treats cheating parties, later sessions and
other orders of steps, such as a Commit before Finish. -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Finset Function
variable {IK α : Type} {b : ℕ}

/-- The program returns `x` for sure when `O` answers its calls. -/
def Gives (O : Oracles IK b) (p : Code IK b α) (x : α) : Prop := fixed O p = .pure x
/-- The same for a test that calls `H` alone: it passes for sure. -/
def Passes (O : Oracles IK b) (p : Prog Bytes (fun _ => Out) Prop) : Prop := fixed (hashOf O) p = .pure True
/-- The string that the signers of the key `k` vouch for. -/
def KeyState.vouchString (O : Oracles IK b) (a : Rho × Mat) (L : Committee IK) (k : KeyState) : Bytes :=
  formatted vouchContext (Vouch.bytes ⟨O (.list L), k.S, PK.of a k.t, k.terms⟩)
/-- The run `r` at place `i` of the committee holds the coordinator's key `k`, with the share `s`. -/
def Holds (O : Oracles IK b) (k : KeyState) (i : ℕ) (s : Pair) (r : Run IK b) : Prop :=
  r.i = i ∧ r.s = s ∧ r.key = some k.t ∧ ∃ o ∈ r.opened, o.S = k.S ∧ o.kid = k.kid ∧ o.r = O (.turn k.kid)
/-- The honest response of signer number `j`: `X^(g_j) y₁ + c X^(r_j) s₁`. -/
def response (g r : Fin 128 → ZMod 512) (c : Fin 256 → ℤ) (y s : Pair) (j : ℕ) : Vec 7 ℤ :=
  rot (turn g j) y.1 + scale c (rot (turn r j) s.1)

/-- **One key.** The parties at the places `S` offer shares `s i` under openings `op i`. Then every step of key generation
passes, each party forms the coordinator's key `t = ∑ X^(r_j) Ā s_j` and is given the same string to vouch for. -/
def HonestKey : Prop := ∀ (IK : Type) (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (L : Committee IK) (S : List ℕ)
  (who : ℕ → ℕ) (s : ℕ → Pair) (op : ℕ → Seed) (salt : Salt) (terms : Terms) (r₀ : ℕ → Run IK P.b)
  (offers : ℕ → Dig × Vec 8 Fq), S.length = P.T → Rising L S → terms.Fit L →
  (∀ i ∈ S, Gives O (offer P a (who i) L i (s i) (op i)) (r₀ i, offers i)) →
  ∃ (o : Opening) (ds : List Dig) (sum : Vec 8 Fq) (k : KeyState) (r₁ r₂ : ℕ → Run IK P.b),
    Opening.new P O L S (S.map offers) salt terms = .ok (o, S, ds, salt, sum) ∧
    (∀ i ∈ S, Gives O («open» P S ds salt sum terms (r₀ i)) (.ok (op i), r₁ i)) ∧
    o.finish P O L (S.map op) = .ok (k, S.map op) ∧
    (∀ i ∈ S, Gives O (finish P a (S.map op) (r₁ i)) (.ok (k.vouchString O a L), r₂ i) ∧ Holds O k i (s i) (r₂ i) ∧
      (r₂ i).made = 0 ∧ (r₂ i).count = 0 ∧ (r₂ i).answered = 0 ∧ (r₂ i).ledger = 0) ∧
    k.S = S ∧ k.terms = terms ∧ k.ledger = 0 ∧ k.t = turned (O (.turn k.kid)) (S.map fun i => image a.2 (s i)) ∧
    k.shares = S.zipIdx.map fun x => rot (turn (O (.turn k.kid)) x.2) (image a.2 (s x.1))

/-- **Certificates pass.** Vouches that the identity scheme's verifier takes give a certificate. For a well-formed
committee, signer set and terms, and at a time inside the terms, the verifier of the game takes a certificate that the
coordinator outputs with signatures that pass under the key. -/
def CertificatePasses : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (O : Oracles I.PK P.b) (a : Rho × Mat)
  (L : Committee I.PK) (k : KeyState) (vouches : List I.Sig),
  let made := k.certificate P O a L (fun key m σ => Passes O (I.verify key m σ)) vouches
  (vouches.length = k.S.length →
    (∀ x ∈ k.S.zip vouches, ∃ key ∈ L.key x.1, Passes O (I.verify key (k.vouchString O a L) x.2)) → ∃ c, made = .ok c) ∧
  ∀ (c : Certificate I.Sig) (now : ℕ) (ctx M : Bytes) (sigs : List Sig), made = .ok c →
    L.Ok → L.t = P.T → k.S.length = P.T → Rising L k.S → k.terms.Fit L →
    k.terms.notBefore ≤ now → now ≤ k.terms.notAfter → ctx.length ≤ 255 →
    (∀ σ ∈ sigs, Passes O (accepts call 75 (PK.of a k.t) (formatted ctx M) σ)) →
    Gives O (verifier P I a ⟨L, c, now, ctx, M, sigs⟩) True

/-- **One challenge.** The parties hold the key and are under the cap on nonces and on Reveals (the host's cap on unrevealed nonces is left out). Each commits to a nonce `y i`.
Then every step passes up to Answer, the coordinator opens `Enc_b(Ā y_j)` for each signer and steers their turned sum, and
each party answers on the coordinator's challenge if that fits its budget beside its other open Reveals. -/
def HonestSession : Prop := ∀ (IK : Type) (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (k : KeyState)
  (s y : ℕ → Pair) (op : ℕ → Seed) (salt : Salt) (ctx M : Bytes) (r₀ : ℕ → Run IK P.b),
  k.S.length = P.T → k.S.Nodup → ctx.length ≤ 255 →
  (∀ i ∈ k.S, Holds O k i (s i) (r₀ i) ∧ (r₀ i).made < P.cap ∧ (r₀ i).count < P.cap ∧ (r₀ i).answered ≤ (r₀ i).count) →
  ∃ (cm : ℕ → Dig × Pad P.b) (e : Session P.b) (ds : List Dig) (sum : Pad P.b) (q : Asked P.b) (r₁ r₂ r₃ : ℕ → Run IK P.b),
    (∀ i ∈ k.S, Gives O (commit P a (y i) (op i) (r₀ i)) (.ok (cm i), r₁ i)) ∧
    k.reveal P O a (k.S.map cm) salt ctx M = .ok (e, salt, ds, sum) ∧
    (∀ i ∈ k.S, Gives O (reveal P a (r₀ i).made salt ds sum ctx M (r₁ i)) (.ok (op i), r₂ i)) ∧
    Session.answer P O a k e (k.S.map op) = .ok (q, k.S.map op) ∧
    (∀ x ∈ k.S.zipIdx, let r := r₀ x.1
      Gives O (answer P a r.made (k.S.map op) (r₂ x.1))
        (if ∀ ζ, r.ledger ζ + worst * (r.count - r.answered) + charge q.c ζ ≤ P.B * 2 ^ 32 then
          .ok (response q.g (O (.turn k.kid)) q.c (y x.1) (s x.1) x.2) else .error .budget, r₃ x.1) ∧
      Holds O k x.1 (s x.1) (r₃ x.1)) ∧
    q.opened = k.S.map (fun i => enc P.b (image a.2 (y i))) ∧
    let W := ShortLived.dec (turned q.g q.opened); q.kappa = pick P.R a.2 W ∧ q.w1 = steered P.R a.2 W

/-- The noise of an honest session with the decoded commitment `W`: the error of `W` against the nonces' images, the second
parts of the nonces and of `c` times the shares, and `-c t₀`. -/
def noise (A : Mat) (c : Fin 256 → ℤ) (g r : Fin 128 → ZMod 512) (S : List ℕ) (s y : ℕ → Pair) (W : Vec 8 Fq) : Vec 8 Fq :=
  (W - turned g (S.map fun i => image A (y i))) + turned g (S.map fun i => modq (y i).2) +
    scale c (turned r (S.map fun i => modq (s i).2)) - scale c (modq (low (turned r (S.map fun i => image A (s i)))))
/-- The honest responses, in the order of the signer set. -/
def responses (g r : Fin 128 → ZMod 512) (c : Fin 256 → ℤ) (S : List ℕ) (s y : ℕ → Pair) : List (Vec 7 ℤ) :=
  S.zipIdx.map fun x => response g r c (y x.1) (s x.1) x.2
/-- **The equation of a session.** For honest responses, the verifier's value `A z - c 2^d t₁` is the steered commitment
`W + X^κ A₁` less the noise. -/
def HonestSum : Prop := ∀ (A : Mat) (c : Fin 256 → ℤ) (κ : Fin 16) (g r : Fin 128 → ZMod 512) (S : List ℕ) (s y : ℕ → Pair)
  (W : Vec 8 Fq),
  A.app (modq ((responses g r c S s y).sum + unit κ)) - scale c (scaleUp (high (turned r (S.map fun i => image A (s i))))) =
    W + rot κ.val (column A) - noise A c g r S s y W
/-- **Rounding.** The decoded sum of `T` rounded commitments, each turned, lies within `T q/2^(b + 1) + 1/2` of their exact sum
at each coefficient. -/
def Rounding : Prop := ∀ (b : ℕ) (g : Fin 128 → ZMod 512) (ws : List (Vec 8 Fq)),
  2 ^ (b + 1) * size (centred (ShortLived.dec (turned g (ws.map (enc b))) - turned g ws)) ≤ ws.length * q + 2 ^ b

/-- **Small noise gives a signature.** Let `w₁` be the high part of `V`. If the verifier's value lies less than `γ₂` from `V`, `z` is
short, at most 75 hints are needed and the coordinator's ledger has room, then the coordinator outputs a signature. -/
def CombineSucceeds : Prop := ∀ (P : Params) (a : Rho × Mat) (Bd : Bounds) (k : KeyState) (q : Asked P.b)
  (zs : List (Vec 7 ℤ)) (V : Vec 8 Fq),
  let z := modq (zs.sum + unit q.kappa); let w := a.2.app z - scale q.c (scaleUp (high k.t))
  q.w1 = highBits V → zs.length = k.S.length → (∀ ζ, k.ledger ζ + charge q.c ζ ≤ P.B * 2 ^ 32) →
  size (centred (V - w)) < 261888 → size (centred z) < 524288 - 120 → weight (hintsFor w q.w1) ≤ 75 →
  (k.combine P a Bd q zs).2 = .ok (some ⟨q.ct, z, hintsFor w q.w1⟩)

/-- **Outputs verify.** Whatever the parties send, a signature that the coordinator outputs for a session on the message
passes the verifier under the key. The ledger may have moved between the steps. -/
def CombineVerifies : Prop := ∀ (IK : Type) (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (Bd : Bounds) (k : KeyState)
  (cm : List (Dig × Pad P.b)) (salt : Salt) (ctx M : Bytes) (e : Session P.b) (rq : Salt × List Dig × Pad P.b)
  (ops ops' : List Seed) (q : Asked P.b) (ledger : Fin 128 → ℕ) (zs : List (Vec 7 ℤ)) (σ : Sig),
  k.reveal P O a cm salt ctx M = .ok (e, rq) → Session.answer P O a k e ops = .ok (q, ops') →
  (KeyState.combine P a Bd { k with ledger := ledger } q zs).2 = .ok (some σ) →
  Passes O (accepts call 75 (PK.of a k.t) (formatted ctx M) σ)

/-- **An honest session with small noise signs.** Take the key of `HonestKey` and the session of `HonestSession`, with all
responses given. If the noise is under `γ₂`, `z` is short, at most 75 hints are needed and the coordinator's ledger has room,
then the coordinator outputs a signature that verifies. -/
def SessionSigns : Prop := ∀ (IK : Type) (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (Bd : Bounds) (k : KeyState)
  (cm : List (Dig × Pad P.b)) (salt : Salt) (ctx M : Bytes) (e : Session P.b) (rq : Salt × List Dig × Pad P.b)
  (ops ops' : List Seed) (q : Asked P.b) (s y : ℕ → Pair) (ledger : Fin 128 → ℕ),
  let r := O (.turn k.kid); let W := ShortLived.dec (turned q.g q.opened)
  let zs := responses q.g r q.c k.S s y; let E := noise a.2 q.c q.g r k.S s y W
  k.reveal P O a cm salt ctx M = .ok (e, rq) → Session.answer P O a k e ops = .ok (q, ops') →
  k.t = turned r (k.S.map fun i => image a.2 (s i)) → q.kappa = pick P.R a.2 W → q.w1 = steered P.R a.2 W →
  (∀ ζ, ledger ζ + charge q.c ζ ≤ P.B * 2 ^ 32) → size (centred E) < 261888 →
  size (centred (modq (zs.sum + unit q.kappa))) < 524288 - 120 →
  weight (hintsFor (W + rot q.kappa.val (column a.2) - E) q.w1) ≤ 75 →
  ∃ σ, (KeyState.combine P a Bd { k with ledger := ledger } q zs).2 = .ok (some σ) ∧
    Passes O (accepts call 75 (PK.of a k.t) (formatted ctx M) σ)

/-- In each row, a response inside the first bound of the public test fits the bits that the wire keeps. -/
def WireFits : Prop := ∀ x ∈ testRows, x.2.2.zSup < 2 ^ (x.2.1 - 1)

/-- All claims on correctness. -/
def Correct : Prop := HonestKey ∧ CertificatePasses ∧ HonestSession ∧ HonestSum ∧ Rounding ∧ CombineSucceeds ∧
  CombineVerifies ∧ SessionSigns ∧ WireFits
end Nilas
