import Ml87.Nilas.Statement.Game
-- A copy of `Nilas.Statement.Coordinator` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas: the coordinator

The coordinator is not trusted for unforgeability, so the game of `Nilas.Statement.Game` leaves it to the adversary. An
honest one gathers the replies, forms the requests, the certificate and the signature, and names a signer whose reply
fails a public test. Its steps are plain functions of fixed functions `O` for the protocol's hash and `H`. Each step makes
its tests in the order of the specification, and blame falls on the first signer whose reply fails. The claims are in
`Nilas.Statement.Correct` and `Nilas.Statement.Blame`.

A *place* `i` numbers a key of the committee, from 1. The signer set `S` lists `T` places, and the *signer number* `j` counts
along it, from 0. Replies come in the order of `S`, and blame names a place. `Ā s` is `A s₁ + s₂`. The rotations of a key
generation are its *turns* and those of a session its *spins*. `P.T` is the committee's threshold.

The steps read decoded values. On bytes, a reply of the wrong length or with a value not below `q` names its sender before
any test here that blames a reply. In `combine` the charge of the ledger comes first. A request also repeats the terms or the message, and a party whose application approved others refuses.
The caller passes each step the committee, key and session that belong together.

Key generation: `Opening.new`, `Opening.finish`, `KeyState.certificate`. Signing: `KeyState.reveal`, `Session.answer`,
`KeyState.combine`. The test before the request of Answer (`KeyState.Fits`, the crate's `Key::fits`), the rule on further
Reveals and their claim are in `Nilas.Statement.Fits`. `combine`'s own test of the ledger is extra: the specification's Combine has none. -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Finset Function

/-- Fixed functions for the protocol's hash and `H`. -/
abbrev Oracles (IK : Type) (b : ℕ) := (x : Point IK b) → x.Ans
variable {IK IS : Type} {b : ℕ}
/-- `H` among the oracles. -/
def hashOf (O : Oracles IK b) (x : Bytes) : Out := O (.h x)
/-- Element `i` of a vector of ring elements. -/
def part {S : Type} {n : ℕ} (v : Vec n S) (i : Fin n) : Fin 256 → S := fun k => v (finProdFinEquiv (i, k))
/-- Why the coordinator stopped, and the place to blame: `none` if its own input is at fault, a reply is missing or its
ledger is full. -/
structure Fault where (party : Option ℕ) (why : Abort)
def unblamed (why : Abort) : Fault := ⟨none, why⟩
def blame (p : ℕ) (why : Abort) : Fault := ⟨some p, why⟩
/-- The place of the first signer number `j` whose reply fails `ok j`. -/
def firstBad {α : Type} (S : List ℕ) (replies : List α) (ok : ℕ → α → Prop) : Option ℕ :=
  (((S.zip replies).zipIdx).find? fun x => ¬ ok x.2 x.1.2).map (·.1.1)
/-- The signer set lists places of the committee in rising order. -/
def Rising (L : Committee IK) (S : List ℕ) : Prop := S.Pairwise (· < ·) ∧ ∀ j ∈ S, 1 ≤ j ∧ j ≤ L.n
/-- The dates are in order and end with the committee's at the latest, and the free bytes are at most 255. -/
def Terms.Fit (τ : Terms) (L : Committee IK) : Prop := τ.notBefore ≤ τ.notAfter ∧ τ.notAfter ≤ L.last ∧ τ.free.length ≤ 255

/-! ## Key generation -/
/-- A key generation that waits for the openings: the signer set, the terms, the key id, the digests and bodies. -/
structure Opening where (S : List ℕ) (terms : Terms) (kid : Dig) (ds : List Dig) (bodies : List (Vec 8 Fq))
variable (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (L : Committee IK)
/-- **Opening.new.** From the `T` offers, a fresh salt and the application's terms to the request of Open: the signer set,
the digests, the salt and the sum of the bodies, each turned by its rotation. -/
def Opening.new (S : List ℕ) (offers : List (Dig × Vec 8 Fq)) (salt : Salt) (terms : Terms) :
    Except Fault (Opening × List ℕ × List Dig × Salt × Vec 8 Fq) :=
  if ¬ (S.length = P.T ∧ Rising L S) then .error (unblamed .signerSet)
  else if ¬ terms.Fit L then .error (unblamed .terms)
  else if offers.length ≠ S.length then .error (unblamed .malformed)
  else
    let h := O (.list L); let ds := offers.map (·.1); let bodies := offers.map (·.2)
    let kid := O (.key h S ds salt terms)
    .ok (⟨S, terms, kid, ds, bodies⟩, S, ds, salt, turned (O (.turn kid)) bodies)
/-- A finished key: its signer set, terms and id, each party's public share `X^(r_j) t_j`, the key vector and the
coordinator's own ledger. -/
structure KeyState where (S : List ℕ) (terms : Terms) (kid : Dig) (shares : List (Vec 8 Fq)) (t : Vec 8 Fq) (ledger : Fin 128 → ℕ)
/-- **Opening.finish.** From the openings to the key and the request of Finish. Each opening must give its digest; the
public share of signer number `j` is `X^(r_j) (body_j - pad_j)` and the key is their sum. -/
def Opening.finish (o : Opening) (ops : List Seed) : Except Fault (KeyState × List Seed) :=
  if ops.length ≠ o.S.length then .error (unblamed .malformed) else
  let h := O (.list L); let r := O (.turn o.kid)
  let got := (o.S.zip ops).map fun x => O (.share h x.1 x.2)
  match firstBad o.S got (fun j x => o.ds[j]? = some x.1) with
  | some p => .error (blame p .opening)
  | none =>
    let shares := ((o.bodies.zip got).zipIdx).map fun x => rot (turn r x.2) (x.1.1 - x.1.2.2)
    .ok (⟨o.S, o.terms, o.kid, shares, shares.sum, fun _ => 0⟩, ops)
/-- **KeyState.certificate.** From one vouch of each signer, tested by the identity scheme's verifier `ivf`, to the
certificate. -/
def KeyState.certificate (ivf : IK → Bytes → IS → Prop) (k : KeyState) (vouches : List IS) : Except Fault (Certificate IS) :=
  if vouches.length ≠ k.S.length then .error (unblamed .malformed) else
  let v : Vouch := ⟨O (.list L), k.S, PK.of a k.t, k.terms⟩
  match firstBad k.S vouches (fun j σ => ∃ key, (k.S[j]? >>= L.key) = some key ∧ ivf key (formatted vouchContext v.bytes) σ) with
  | some p => .error (blame p .vouch)
  | none => .ok ⟨k.S, a.1, a.2, high k.t, k.terms, vouches⟩

/-! ## Signing -/
/-- A session that waits for the openings of the nonces: `μ`, the digests, the bodies, the spins and the sum. -/
structure Session (b : ℕ) where (mu : Bytes) (ds : List Dig) (bodies : List (Pad b)) (g : Fin 128 → ZMod 512) (sum : Pad b)
/-- **KeyState.reveal.** From one nonce commitment of each signer, a fresh salt and the message to the request of Reveal:
the salt, the digests and the sum of the bodies, each turned by its spin. -/
def KeyState.reveal (k : KeyState) (commitments : List (Dig × Pad P.b)) (salt : Salt) (ctx M : Bytes) :
    Except Fault (Session P.b × Salt × List Dig × Pad P.b) :=
  if commitments.length ≠ k.S.length then .error (unblamed .malformed)
  else if 255 < ctx.length then .error (unblamed .malformed)
  else
    let mu := take 64 (hashOf O (take 64 (hashOf O (PK.of a k.t).encode) ++ formatted ctx M))
    let ds := commitments.map (·.1); let bodies := commitments.map (·.2)
    let g := (O (.spin k.kid mu salt ds) : Fin 128 → ZMod 512)
    .ok (⟨mu, ds, bodies, g, turned g bodies⟩, salt, ds, turned g bodies)
/-- A session that waits for the responses: each party's opened commitment, the spins, the steering shift `κ`, `w₁`, the
commitment hash `c~` and the challenge. -/
structure Asked (b : ℕ) where
  (opened : List (Pad b)) (g : Fin 128 → ZMod 512) (kappa : Fin 16) (w1 : Vec 8 (ZMod 16)) (ct : Bytes) (c : Fin 256 → ℤ)
/-- **Session.answer.** From the openings of the nonces to the challenge and the request of Answer. The sum less the
turned pads is decoded to `W`, steered, and hashed as FIPS 204 does. -/
def Session.answer (k : KeyState) (s : Session P.b) (ops : List Seed) : Except Fault (Asked P.b × List Seed) :=
  if ops.length ≠ k.S.length then .error (unblamed .malformed) else
  let got := (k.S.zip ops).map fun x => (O (.nonce k.kid x.1 x.2) : Dig × Pad P.b)
  match firstBad k.S got (fun j x => s.ds[j]? = some x.1) with
  | some p => .error (blame p .opening)
  | none =>
    let W := ShortLived.dec (s.sum - turned s.g (got.map (·.2)))
    let w1 := steered P.R a.2 W
    let ct := take 64 (hashOf O (s.mu ++ w1Encode w1))
    .ok (⟨(s.bodies.zip got).map (fun y => y.1 - y.2.2), s.g, pick P.R a.2 W, w1, ct, sampleInBall (hashOf O ct)⟩, ops)

/-! ## Combining and blame -/
/-- The bounds of the public test of one response: on each value of `z` and the norm of each of its elements, on each value
of the gap and its whole norm, and, for the test at the roots, the variance of a value of the gap without the share
(`v0`), the variance that the share adds for each unit of `|c(ζ)|²` (`vs`), and a factor. -/
structure Bounds where (zSup zPoly eSup eNorm v0 vs rootFactor : ℕ)
/-- For each row of the specification: the largest threshold, the bits of a value of `z` on the wire, and the bounds. -/
def testRows : List (ℕ × ℕ × Bounds) := [
  (3, 16, ⟨32715, 76052, 54045, 270655, 26618615, 820, 157 * 128⟩),
  (9, 16, ⟨32715, 76052, 32964, 165116, 9871419, 820, 157 * 128⟩),
  (17, 16, ⟨32715, 76052, 25060, 125546, 5683938, 820, 157 * 128⟩),
  (33, 16, ⟨21474, 49954, 18911, 94766, 3215361, 820, 157 * 128⟩),
  (67, 15, ⟨16321, 38042, 12569, 63009, 1422186, 328, 157 * 128⟩),
  (128, 15, ⟨11168, 26491, 9611, 48209, 823351, 328, 157 * 128⟩)]
/-- The number of values of size above `m`. -/
def above (v : Fin 256 → ℤ) (m : ℕ) : ℕ := #{k | m < (v k).natAbs}
/-- The squared norm. -/
def energy (v : Fin 256 → ℤ) : ℕ := ∑ k, (v k).natAbs ^ 2
/-- The squared size of `v` at the root `ζ_j`, with both parts rounded to integers by the table of cosines. -/
def sizeAtRoot (v : Fin 256 → ℤ) (j : Fin 128) : ℕ :=
  ((32768 + ∑ k : Fin 256, v k * cosTab (k * (2 * j + 1))).fdiv 65536).natAbs ^ 2 +
  ((32768 + ∑ k : Fin 256, v k * cosTab (k * (2 * j + 1) + 384)).fdiv 65536).natAbs ^ 2
/-- The second part of a response that the equation `A z + z' = X^g w + c t` implies, modulo `q` and centred. -/
def gap (A : Mat) (w : Vec 8 Fq) (g : ZMod 512) (c : Fin 256 → ℤ) (t : Vec 8 Fq) (z : Vec 7 ℤ) : Vec 8 ℤ :=
  centred (rot g w + scale c t - A.app (modq z))
/-- **The public test of a response** `z` with gap `e`: both meet their bounds, and no root holds too much of `e` for the
challenge's charge there. -/
def Plausible (Bd : Bounds) (c : Fin 256 → ℤ) (z : Vec 7 ℤ) (e : Vec 8 ℤ) : Prop :=
  (∀ i, above (part z i) Bd.zSup = 0 ∧ energy (part z i) ≤ Bd.zPoly ^ 2) ∧
  ∑ i, above (part e i) Bd.eSup = 0 ∧ ∑ i, energy (part e i) ≤ Bd.eNorm ^ 2 ∧
  ∀ j, ∑ i, sizeAtRoot (part e i) j ≤ Bd.rootFactor * (Bd.v0 + Bd.vs * ((charge c j + (2 ^ 32 - 1)) / 2 ^ 32))
/-- `X^κ` in the first element of a response. -/
def unit (κ : Fin 16) : Vec 7 ℤ := fun i => if i = finProdFinEquiv ((0 : Fin 7), (⟨κ.val, by omega⟩ : Fin 256)) then 1 else 0
/-- The hints that FIPS 204's verifier needs: the places where `HighBits(w)` differs from `w₁`. -/
def hintsFor (w : Vec 8 Fq) (w1 : Vec 8 (ZMod 16)) : Vec 8 Bool := fun i => highBits w i ≠ w1 i
/-- **KeyState.combine.** Spend the challenge in the coordinator's ledger, sum the responses with `X^κ`, and set the
hints for the verifier's `w' = A z - c 2^d t₁`. The signature stands if the hints give `w₁`, `z` is short and there are at
most 75 hints. Otherwise the first party whose response fails the public test is blamed, and if none fails the session
failed with nobody to blame and the key serves on. The ledger stays spent. The code derives `c` from `c~` once more as the
standard does, which gives the same `c` whenever SampleInBall needs at most 256 bytes. If they run out, the specification and the code give no signature, while
this step can give one on the lighter challenge. -/
def KeyState.combine (Bd : Bounds) (k : KeyState) (q : Asked P.b) (zs : List (Vec 7 ℤ)) :
    KeyState × Except Fault (Option Sig) :=
  if zs.length ≠ k.S.length then (k, .error (unblamed .malformed))
  else if ¬ ∀ j, k.ledger j + charge q.c j ≤ P.B * 2 ^ 32 then (k, .error (unblamed .budget)) else
  let k' := { k with ledger := fun j => k.ledger j + charge q.c j }
  let z := modq (zs.sum + unit q.kappa)
  let w := a.2.app z - scale q.c (scaleUp (high k.t))
  let h := hintsFor w q.w1
  if (∀ i, useHint (h i) (w i) = q.w1 i) ∧ size (centred z) < 524288 - 120 ∧ weight h ≤ 75 then (k', .ok (some ⟨q.ct, z, h⟩))
  else
    let ok (j : ℕ) (x : Vec 7 ℤ) : Prop :=
      Plausible Bd q.c x (gap a.2 (ShortLived.dec ((q.opened[j]?).getD 0)) (turn q.g j) q.c ((k.shares[j]?).getD 0) x)
    (k', match firstBad k.S zs ok with | some p => .error (blame p .response) | none => .ok none)

/-- The whole units of budget that are left at the fullest root of the coordinator's ledger. -/
def KeyState.headroom (k : KeyState) : ℕ := (P.B * 2 ^ 32 - univ.sup k.ledger) / 2 ^ 32
/-- The key should be replaced, even with no session open. -/
def KeyState.Spent (k : KeyState) : Prop := k.headroom P < 550
/-- A further session fits beside `n` sessions whose Reveal was sent and that were not combined, the dropped ones included for the
life of the key. An honest coordinator asks this before it sends a Reveal, since the parties hold back `worst` for each
such session. Here the parties alone count nonces and Reveals against the cap. The specification's coordinator also counts Commits against it and retires the key there. -/
def KeyState.RoomBeside (k : KeyState) (n : ℕ) : Prop := 3602 * n + 550 ≤ k.headroom P
end Nilas
