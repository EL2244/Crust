import Rime.Estimates.Model.Functions
import Rime.Model.Protocol
/-! # Suites 7 and 11: the parts of the signer

The inputs of the hash, the requests, the states and the values of a session. Repair.Model.Signing puts them together
into the steps. Accept bits come first: Sign runs the accept test on the residual and sends the flags, and Respond
(the request answer) sends the masked responses of at most four named attempts, on the whole share.

*A flag counts as a release.* Sign records the pick of each attempt whose flag it sets, and Respond records nothing.
So an attempt is released once all honest signers have set its flag, whether or not a response followed. A lone honest
signer flags about K/M attempts of a session, in suite 7 from 6 of 10 at 3 of 5 to 212 of 480 at 7 of 10 (computed),
and responds to four at most. -/
noncomputable section
namespace Rime.Estimates.Masked
open Classical Finset Function Shared.Games Common
variable (ρ : Row) (W : World ρ.n)
/-- The setting of a row: the weights of the even split, pair keys, and the world. The field check is always true, since
the only key check is ready, on the residual. -/
abbrev setting : Setting where
  n := ρ.n
  t := ρ.t
  dist := ρ.dist
  pairs := true
  weight i S C := if i ∉ C then ρ.L / #(S \ C) else 0
  check _ _ _ := true
  redraw := keyCheck ρ.nb ρ.nom ρ.tilt ρ.off
  W := W
/-- The parts of all K attempts. -/
abbrev Wraps := Fin ρ.K → Wrap ρ.t
/-- The inputs of the hash in signing, one constructor for each prefix. estimate gives the label of the noise of
estimates, and the signer reads it at sid. -/
inductive Point
  | handle (r : Seed) | token (gid : Dig) (i : Party (setting ρ W)) (u : Dig) (salt : Key) | nonce (tau : Dig) (k : Fin ρ.K)
  | coin (tau X : Dig) (k : Fin ρ.K) | mask (X : Dig) (k : Fin ρ.K) | commit (gid : Dig) (i : Party (setting ρ W)) (sd : Seed)
  | session (gid : Dig) (mu : Bytes) (S : SignerSet (setting ρ W)) (cms : S.1 → Dig) (padded : Wraps ρ) | challenges (ct : Dig) (cts : Fin ρ.K → Bytes)
  | estimate (sid : Dig)
variable {ρ W}
abbrev Point.Ans : Point ρ W → Type
  | commit .. => Dig × Wraps ρ | handle _ | token .. | nonce .. | coin .. | mask .. | session .. | challenges .. | estimate _ => Dig
def Point.law : (x : Point ρ W) → PMF x.Ans
  | commit .. | handle _ | token .. | nonce .. | coin .. | mask .. | session .. | challenges .. | estimate _ => unif _
/-- The five requests: Offer, Commit, Reveal, Sign and Respond (answer). Values at parties outside S are not read. -/
inductive Req (ρ : Row) (W : World ρ.n)
  | offer | commit (u : Dig) (salt : Key)
  | reveal (u : Dig) (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (padded : Wraps ρ) (ctx M : Bytes)
  | sign (u : Dig) (sd : Fin ρ.n → Seed) | answer (u : Dig) (want : Fin ρ.K → Bool)
/-- Offer gives a handle. Commit gives the digest, the padded cells and a new handle. Reveal gives sd. Sign gives the
flags, and Respond the responses. -/
abbrev Req.Rep : Req ρ W → Type
  | offer => Dig | commit .. => Dig × Wraps ρ × Dig | reveal .. => Seed | sign .. => Fin ρ.K → Bool
  | answer .. => Fin ρ.K → Option (Vec 5 Fq)
/-- What Reveal keeps: the signers, μ, the session identifier, the digests and the sum of the padded cells. -/
structure Session (ρ : Row) (W : World ρ.n) where
  (S : SignerSet (setting ρ W)) (mu : Bytes) (ssid : Dig) (commits : Fin ρ.n → Dig) (sum : Wraps ρ)
/-- What Sign keeps for Respond: the signers, the label X of the masks, and the challenge of each attempt whose flag is
set. -/
structure Flagged (ρ : Row) (W : World ρ.n) where (S : SignerSet (setting ρ W)) (X : Dig) (c : Fin ρ.K → Option Challenge)
/-- The stage of a session after Commit, Reveal or Sign. -/
inductive Stage (ρ : Row) (W : World ρ.n) | committed | revealed (c : Session ρ W) | flagged (f : Flagged ρ W)
/-- A link holds one offered handle and one session, with its handle, salt and stage. -/
structure Link (ρ : Row) (W : World ρ.n) where (offer : Option Dig) (other : Option ((Dig × Key) × Stage ρ W))
/-- A program of a signer. -/
abbrev Z (ρ : Row) (W : World ρ.n) := Prog (Ask (setting ρ W) (Point ρ W)) (Ask.Reply Point.Ans)
/-- A call of the hash at an input of signing. -/
def H (x : Point ρ W) : Z ρ W x.Ans := call (Ask.h x)
/-- A call of FIPS 204's hash. -/
def fips (y : Bytes) : Z ρ W Out := call (Ask.f y)
/-- F under the party's own key. -/
def own (u : Use) : Z ρ W u.Ans := call (Ask.own u)
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))

/-- A new handle from 48 fresh bytes. -/
def offer : Z ρ W Dig := do H (.handle (← sample (unif Seed)))
/-- The values of a Commit: the token, the K nonces (none where a draw fails), sd, the digest and the pad. -/
structure Values (ρ : Row) where (token : Dig) (nonce : Fin ρ.K → Option Pair) (sd : Seed) (commit : Dig) (pad : Wraps ρ)
/-- The values for a handle and a salt. Reveal, Sign and Respond of the inner games compute them again, and the forgery game keeps those of Commit. -/
def values (u : Dig) (salt : Key) : Z ρ W (Values ρ) := do
  let tau ← H (.token g.gid a.i u salt)
  let x ← each ρ.K fun k => H (.nonce tau k) >>= fun lab => gaussianSample (32 * ρ.V, 1) (ρ.V, 1) <$> own (.nonce lab)
  let sd ← own (.sd tau); let o ← H (.commit g.gid a.i sd); pure ⟨tau, x, sd, o.1, o.2⟩
/-- The pick of each attempt: Steer on μ and the opened sum. -/
def picks {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (c : Session ρ W) (pad : Wraps ρ) :
    Prog Q R (Fin ρ.K → Option Pick) :=
  each _ fun k => steer hash g.A g.key ρ.hidden c.mu (dec ρ.t (c.sum k - pad k))
/-- The sum of the masks of party i with the other signers under the label lab, each with its sign. -/
def masks (S : SignerSet (setting ρ W)) (lab : Dig) : Z ρ W (Vec 5 Fq) := do
  let m ← each ρ.n fun j => if j ∈ S.1.erase a.i then maskOf <$> call (Ask.pair j (.mask (pairNumber a.i j) lab)) else pure 0
  pure (∑ j, if a.i < j then m j else -m j)
/-- The masked response of attempt k under the challenge c: the nonce, plus c times the whole share divided by L, plus the
masks. -/
def share (S : SignerSet (setting ρ W)) (v : Values ρ) (X : Dig) (k : Fin ρ.K) (c : Challenge) : Z ρ W (Vec 5 Fq) := do
  let N := shareOf a.E a.i S; let x := (v.nonce k).getD 0
  pure (modq x.1 + scale c ((ρ.L : Fq)⁻¹ • modq N.1) + (← masks a S (← H (.mask X k))))

section
variable (i : Party (setting ρ W)) (E : PieceSet (setting ρ W) → Pair) (X : Fin ρ.n → Strings)
/-- The estimate of party i with party j: the noise on the blocks X j plus the scaled sum of the pieces that both hold. It
is 0 if the row has no such estimate, and none if the draw fails. -/
def estimate (j : Fin ρ.n) : Option Pair := (ρ.noise i j).elim (some 0) fun v =>
  (noiseOf v (X j)).map (· + scaled (∑ C ∈ univ.filter fun C : PieceSet (setting ρ W) => i ∉ C.1 ∧ j ∉ C.1, E C))
/-- Residual of the specification: the integer share of party i in S less its weighted estimates. -/
def rest (S : SignerSet (setting ρ W)) : Pair := shareOf E i S - ρ.guess i S.1 fun j => (estimate i E X j).getD 0
/-- The last check of Load: no draw of noise fails, and the key check passes on the residual for each signer set that
holds i (V9). -/
def ready : Bool := decide ((∀ j, (estimate i E X j).isSome) ∧
  ∀ S : SignerSet (setting ρ W), i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (rest i E X S))
end
/-- The flag of attempt k under the challenge c: the accept test on the residual R and the party's own coins (V16). -/
def flag (R : Pair) (v : Values ρ) (X : Dig) (k : Fin ρ.K) (c : Challenge) : Z ρ W Bool := do
  let u ← own (.coins (← H (.coin v.token X k)))
  pure (accept ρ.Z ρ.L ρ.lnMZ c R ((v.nonce k).getD 0) fun j => u (.ofNat _ j))

/-- The challenge input x is released: some party bound a session on the message, and each honest signer of it sent its
flag set for one attempt with this input. No response need have followed. -/
def Released (l : List (Party (setting ρ W) × Note (setting ρ W))) (msg x : Bytes) : Prop := ∃ (S : SignerSet (setting ρ W)) (ct : Dig) (k : ℕ),
  (∃ j, (j, .bind S ct msg) ∈ l) ∧ ∀ j ∈ S.1, Honest j → ∃ pts, (j, .answer ct pts) ∈ l ∧ (k, x) ∈ pts
end Rime.Estimates.Masked
