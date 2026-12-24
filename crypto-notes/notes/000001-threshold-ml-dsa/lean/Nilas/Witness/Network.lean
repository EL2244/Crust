import Nilas.Statement.Correct
import Nilas.Statement.Rows
/-! # An honest coordinator plays Nilas's game to a signature

`network` is the coordinator of `Nilas.Statement.Coordinator`, written as an adversary of Nilas's game. It relays one key
generation and one session to `T` honest parties through the game's own host. It reads each hash value by a call, keeps the
answers in a table and runs the coordinator's steps on that table. It leaves the test of the vouches to the verifier, and
skips the tests of its ledger before Reveal and Answer (`RoomBeside`, `Fits`), which an empty ledger passes at each row.

`Signs` fixes any hash functions, matrix, distinct ML-DSA-65 identity keys, shares, nonces, openings and salts that the game can
draw. If the session on these draws is `Quiet`, the three conditions of `Nilas.SessionSigns`, then the run can end on these draws with
a certificate and a signature that the whole verifier takes and the game does not count as a win. The key is that of the
shares, and `z` is the sum of the responses and the shift. The network is within the premises of `Nilas.AtRows`. The clause for fixed hash
functions carries the claim. The clause for random oracles follows from it, and alone it shows little, since a path may then
choose each hash value.

`Met` shows quiet sessions under all hash functions and matrices, for each key whose secret is `Short`. By a Gaussian estimate outside
Lean, at a row's largest threshold more than 99% of the secrets are short for up to 33 signers, and at least 18% at the last two rows.

**Limits.** The claim gives no rate. The chance of a quiet session comes from a simulation (proofs/nilas.md, section 8), which is no bound, and only there does a row have to
suit its threshold. The proof of `Met` chooses nonces far from typical: they are zero but for one coefficient, which cancels the shift of
the steering, so `κ = 0`, `w₁ = 0` and no hint is set. In the proof each identity key signs with the nonce 0. There is one key and one
session, nobody is corrupt, and the bounds of the public test are not read. The proofs are in `Nilas.Witness.NetworkSigns`. -/
noncomputable section
namespace Nilas.Network
open Common ShortLived Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {IK α : Type} {b : ℕ}

/-! ## The coordinator as an adversary -/
/-- What the applications ask for: the committee's last date, the signer set, the key's terms, the verifier's time and a message
with its context. The last field holds the bounds of the coordinator's public test. -/
structure Job where (last : ℕ) (S : List ℕ) (terms : Terms) (now : ℕ) (ctx M : Bytes) (Bd : Bounds)
/-- The committee of threshold `T` whose place `i` holds the key of party `i - 1`. -/
def Job.list (j : Job) (T : ℕ) (keys : List IK) : Committee IK := ⟨T, keys.length, j.last, keys⟩
/-- The job is well formed for `T` of `n` parties. -/
def Job.Ok (j : Job) (T n : ℕ) : Prop :=
  (2 ≤ T ∧ T ≤ n ∧ n ≤ 128 ∧ j.last < 2 ^ 64) ∧ (j.S.length = T ∧ j.S.Pairwise (· < ·) ∧ ∀ i ∈ j.S, 1 ≤ i ∧ i ≤ n) ∧
  (j.terms.notBefore ≤ j.now ∧ j.now ≤ j.terms.notAfter ∧ j.terms.notAfter ≤ j.last ∧ j.terms.free.length ≤ 255) ∧
  j.ctx.length ≤ 255
abbrev Net (P : Params) (I : SigScheme Bytes fun _ => Out) := Prog (Move P I) Move.Reply
def move (x : Move P I) : Net P I x.Reply := call x
/-- One request to each signer, named by its place and its number in the set. The result holds all replies, if none is a refusal. -/
def round (S : List ℕ) (f : ℕ × ℕ → Net P I (Except Abort α)) : Net P I (Option (List α)) :=
  (·.mapM Except.toOption) <$> S.zipIdx.mapM f
/-- The coordinator's table of hash values, before its first call. -/
def blank : Oracles IK b
  | .h _ => 0 | .list _ => 0 | .share .. => 0 | .key .. => 0 | .turn _ => 0 | .nonce .. => 0 | .spin .. => 0
/-- Calls the oracles at the points of a list and writes the answers into the table. -/
def learn : List (Point I.PK P.b) → Oracles I.PK P.b → Net P I (Oracles I.PK P.b)
  | [], O => pure O
  | x :: l, O => do learn l (update O x (← move (.point x)))
variable (j : Job) (a : Rho × Mat)
/-- Key generation. Signer number `n` makes run number `n`. -/
def makeKey (L : Committee I.PK) : Net P I (Option (KeyState × Certificate I.Sig)) := do
  let some offers ← round j.S fun x => move (.offer (x.1 - 1) L x.1) | pure none
  let salt ← sample (unif Salt)
  let O ← learn [.list L] blank
  let O ← learn [.key (O (.list L)) j.S (offers.map (·.1)) salt j.terms] O
  let O ← learn [.turn (O (.key (O (.list L)) j.S (offers.map (·.1)) salt j.terms))] O
  let .ok (o, _, ds, _, sum) := Opening.new P O L j.S offers salt j.terms | pure none
  let some ops ← round j.S fun x => move (.open x.2 j.S ds salt sum j.terms) | pure none
  let O ← learn ((j.S.zip ops).map fun x => .share (O (.list L)) x.1 x.2) O
  let .ok (k, _) := o.finish P O L ops | pure none
  let some vouches ← round j.S fun x => move (.finish x.2 ops) | pure none
  let .ok c := k.certificate P O a L (fun _ _ _ => True) vouches | pure none
  pure (some (k, c))
/-- The first session on the key `k`. A first run of `Session.answer` gives `w₁`, and so the points at which `H` gives the challenge. -/
def session (k : KeyState) : Net P I (Option Sig) := do
  let some cms ← round j.S fun x => move (.commit x.2) | pure none
  let salt ← sample (unif Salt)
  let O ← learn [.h (PK.of a k.t).encode] blank
  let tr := take 64 (hashOf O (PK.of a k.t).encode)
  let O ← learn [.h (tr ++ formatted j.ctx j.M)] O
  let O ← learn [.spin k.kid (take 64 (hashOf O (tr ++ formatted j.ctx j.M))) salt (cms.map (·.1))] O
  let .ok (e, _, ds, sum) := k.reveal P O a cms salt j.ctx j.M | pure none
  let some ops ← round j.S fun x => move (.reveal x.2 0 salt ds sum j.ctx j.M) | pure none
  let O ← learn ((j.S.zip ops).map fun x => .nonce k.kid x.1 x.2) O
  let .ok (q, _) := Session.answer P O a k e ops | pure none
  let O ← learn [.h (e.mu ++ w1Encode q.w1)] O
  let O ← learn [.h (take 48 (hashOf O (e.mu ++ w1Encode q.w1)))] O
  let .ok (q, _) := Session.answer P O a k e ops | pure none
  let some zs ← round j.S fun x => move (.answer x.2 0 ops) | pure none
  let .ok (some σ) := (k.combine P a j.Bd q zs).2 | pure none
  pure (some σ)
/-- The network: one key and one session. If a step fails, it outputs no signature. -/
def network : Adversary P I := fun i => do
  let L := j.list P.T i.2
  let failed : Output I := ⟨L, ⟨[], 0, 0, 0, j.terms, []⟩, j.now, j.ctx, j.M, []⟩
  let some (k, c) ← makeKey j i.1 L | pure failed
  let some σ ← session j i.1 k | pure failed
  pure ⟨L, c, j.now, j.ctx, j.M, [σ]⟩

/-! ## The claim -/
/-- The game with another test of its end. -/
def play (n : ℕ) (𝒜 : Adversary P I) (test : Rho × Mat → Output I → State P I → Code I.PK P.b Prop) : Code I.PK P.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (host P I a) ⟨keys, [], fun _ => none, 0, []⟩).via (signing P I keys)
  test a r.1 r.2
/-- With the test of a win it is the game. -/
theorem play_wins (n : ℕ) (𝒜 : Adversary P I) : play n 𝒜 (wins P I) = game P I n 𝒜 := rfl
/-- The group's secret key: the sum of the shares `s i` of the signers, each turned by its rotation. -/
def secret (r : Fin 128 → ZMod 512) (S : List ℕ) (s : ℕ → Pair) : Pair :=
  ((S.zipIdx.map fun x => rot (turn r x.2) (s x.1).1).sum, (S.zipIdx.map fun x => rot (turn r x.2) (s x.1).2).sum)
/-- A secret key that leaves room for the largest `c t₀`. -/
def Short (s : Pair) : Prop := size s.1 ≤ 10000 ∧ size s.2 ≤ 1080
/-- The draws of a run, by place: shares with their openings and salt, and nonces with theirs. -/
structure Draws where (s : ℕ → Pair) (op : ℕ → Seed) (salt : Salt) (y : ℕ → Pair) (op' : ℕ → Seed) (salt' : Salt)
/-- The turns, the spins, the key, the decoded commitment, the challenge and the response. -/
structure Values where (r g : Fin 128 → ZMod 512) (pk : PK) (W : Vec 6 Fq) (c : Fin 256 → ℤ) (z : Vec 5 Fq)
/-- The values of an honest run on the draws `d`, under the hash functions `O`. -/
def values (O : Oracles IK b) (R : ℤ) (L : Committee IK) (d : Draws) : Values :=
  let h : Dig := O (.list L)
  let kid : Dig := O (.key h j.S (j.S.map fun i => (O (.share h i (d.op i))).1) d.salt j.terms)
  let r : Fin 128 → ZMod 512 := O (.turn kid)
  let pk := PK.of a (image a.2 (secret r j.S d.s))
  let mu := take 64 (hashOf O (take 64 (hashOf O pk.encode) ++ formatted j.ctx j.M))
  let g : Fin 128 → ZMod 512 := O (.spin kid mu d.salt' (j.S.map fun i => (O (.nonce kid i (d.op' i))).1))
  let W := ShortLived.dec (turned g (j.S.map fun i => enc b (image a.2 (d.y i))))
  let c := sampleInBall (hashOf O (take 48 (hashOf O (mu ++ w1Encode (steered R a.2 W)))))
  ⟨r, g, pk, W, c, modq ((responses g r c j.S d.s d.y).sum + unit (pick R a.2 W))⟩
/-- The noise is under `γ₂`, `z` is short and at most 55 hints are needed. -/
def Quiet (R : ℤ) (d : Draws) (v : Values) : Prop :=
  let E := noise a.2 v.c v.g v.r j.S d.s d.y v.W
  size (centred E) < 261888 ∧ size (centred v.z) < 524288 - 196 ∧
    weight (hintsFor (v.W + rot (pick R a.2 v.W).val (column a.2) - E) (steered R a.2 v.W)) ≤ 55
/-- The state holds these identity keys, nobody is corrupt, and the run of each signer shows the draws `d`. -/
def Drew (keys : List (I.PK × I.SK)) (d : Draws) (g : State P I) : Prop :=
  g.keys = keys ∧ g.corrupt = [] ∧ ∀ x ∈ j.S.zipIdx, ∃ r ∈ g.runs x.2, r.p = x.1 - 1 ∧ r.s = d.s x.1 ∧ r.op = d.op x.1 ∧
    (∃ o ∈ r.opened, o.salt = d.salt) ∧ ∃ e ∈ r.spent, e.y = d.y x.1 ∧ e.op = d.op' x.1 ∧ ∃ β ∈ e.bound, β.salt = d.salt'
/-- The whole verifier takes a certificate of the job's signers and one signature on its message, and the game counts no win.
The draws were `a`, `keys` and `d`, and the key and the response are those of `v`. -/
def signed (keys : List (I.PK × I.SK)) (d : Draws) (v : Values) (a' : Rho × Mat) (out : Output I) (g : State P I) :
    Code I.PK P.b Prop := do
  let ok ← verifier P I a' out
  let won ← wins P I a' out g
  pure (ok ∧ ¬ won ∧ (∃ c σ, out = ⟨j.list P.T (keys.map (·.1)), c, j.now, j.ctx, j.M, [σ]⟩ ∧ c.S = j.S ∧ c.terms = j.terms ∧
    c.pk a = v.pk ∧ σ.z = v.z) ∧ a' = a ∧ Drew j keys d g)
/-- The key pair of ML-DSA-65 for a seed, a matrix and a secret. -/
def stockKey {L : ℕ} (k : (Rho × Mat) × Pair) : (stock L).PK × (stock L).SK := ((k.1, shown false (image k.1.2 k.2)), k)
/-- Distinct key pairs that key generation can give. -/
def Identities (L : ℕ) {n : ℕ} (ids : Fin n → (Rho × Mat) × Pair) : Prop :=
  (∀ i, (ids i).2 ∈ Stock.key.support) ∧ Injective fun i => (stockKey (L := L) (ids i)).1

/-- **The network signs.** At each row, for each threshold, committee, well-formed job and cap `L` from 1 to `2^64` on the passes of the identity keys' signer,
the network meets the premises of `Nilas.AtRows`, and on
each choice of draws and hash functions with a quiet session it ends in `signed` with positive chance. -/
def Signs : Prop := ∀ w ∈ rows, ∀ (T L n : ℕ) (j : Job), j.Ok T n → 0 < L → L ≤ 2 ^ 64 →
  let P := rowParams w T; let 𝒜 : Adversary P (stock L) := network j
  (Counted P _ 𝒜 (2 * T + 8) (6 * T) T 1 ∧ calls P n (2 * T + 8) (6 * T) 1 (2 * L + 4) ≤ 2 ^ 128 ∧ T ≤ 2 ^ 40) ∧
  ∀ (a : Rho × Mat) (ids : Fin n → (Rho × Mat) × Pair) (d : Draws) (O : Oracles (stock L).PK P.b), Identities L ids →
    (∀ i ∈ j.S, d.s i ∈ w.share.support ∧ d.y i ∈ w.nonce.support) →
    let keys := List.ofFn fun i => stockKey (ids i); let v := values j a O w.R (j.list T (keys.map (·.1))) d
    let run := play n 𝒜 (signed j a keys d v)
    Quiet j a w.R d v → 0 < fixed O run True ∧ 0 < lazy Point.law run (fun _ => none) True
/-- The premises can be met. There are jobs and identity keys for each threshold and size. Shares with values -1, 0 and 1 can be
drawn and give a short secret. If the secret under the run's own turns is short, some nonces that can be drawn give a quiet session. -/
def Met : Prop := ∀ T n : ℕ, (2 ≤ T → T ≤ n → n ≤ 128 → (∃ j : Job, j.Ok T n) ∧ ∀ L, ∃ ids : Fin n → _, Identities L ids) ∧
  ∀ w ∈ rows, ∀ j : Job, j.Ok T n →
    (∀ s : ℕ → Pair, (∀ i, size (s i).1 ≤ 1 ∧ size (s i).2 ≤ 1) → (∀ i, s i ∈ w.share.support) ∧ ∀ r, Short (secret r j.S s)) ∧
    ∀ (IK : Type) (O : Oracles IK w.b) (a : Rho × Mat) (L : Committee IK) (d : Draws), Short (secret (values j a O w.R L d).r j.S d.s) →
      ∃ y, (∀ i, y i ∈ w.nonce.support) ∧ Quiet j a w.R { d with y := y } (values j a O w.R L { d with y := y })
/-- **Control.** If the identity keys give up at once, no run ends in `signed`. The network gives up at Finish. -/
def NeedsVouches : Prop := ∀ w ∈ rows, ∀ (T n : ℕ) (j : Job), j.Ok T n → ∀ a keys d v,
  lazy Point.law (play n (network j : Adversary (rowParams w T) (stock 0)) (signed j a keys d v)) (fun _ => none) True = 0
/-- **Control.** The verifier refuses each output that holds a vouch or a signature with an empty commitment hash. -/
def TestsVouches : Prop := ∀ (P : Params) (L : ℕ) (a : Rho × Mat) (out : Output (stock L)) (σ : Sig),
  σ ∈ out.c.vouches ∨ σ ∈ out.sigs → σ.ct = [] → Leaves Not (verifier P (stock L) a out)
end Nilas.Network
