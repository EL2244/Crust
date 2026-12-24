import Rime.Mldsa87.Model.Protocol
import Rime.Mldsa87.Model.StampedRows
/-! # The stamped form: the signer and its games

The steps Offer, Commit, Bind and Sign of the stamped form (suite 10 of specs/rime-variants.md), as one signer runs them in the inner game of
Rime.Mldsa87.Model.Protocol. Commit and Bind come before the message, and Sign follows it. Sign puts the stamp, 66
bytes, at the head of the context string. A commitment answers one Bind and one Sign. The session identifier, the
digits and the offsets are uniform answers of the hash, each at an input of its own.

*What counts.* A call of Sign is the approval. A Sign that aborts on its coin sets no flag and leaves no record, so a
forgery on that message is still a win here, although the call approved the message. This adds wins. A
lone honest signer releases about K/M challenge inputs in a session, from 6 at 2 of 2 to 22 at 4 of 5 (computed), and
a signature on any of them is no win. So a bound on these wins does not limit a request to one signature.

*What takes runs away.* No claim outside the tie Rime.Mldsa87.StampedTie.refines carries this form to a game with one state for each handle and with no check on zero
outputs, as Rime.Mldsa87.Statement.Claims does for the masked form. A link holds one offered handle and one other
state, which each Commit that succeeds replaces. So a Commit on the handle that the last Commit returned erases the
earlier commitment of that link. The adversary can hold many commitments ahead of the message only on many links, each
from an Offer of its own. Sign refuses a message of more than Row.most bytes. The
bounds and the numbers hold for each value of this cap. Offer, Commit and Sign refuse past the caps of the world. A
Commit whose draw fails uses up its handle and counts as a commitment.

*Left out.* The coordinator. Rime.Mldsa87.Standard.Statement shows that each signature from Combine verifies, and does not join this to the responses of an honest session. No
claim bounds how often an honest session gives a signature. -/
noncomputable section
namespace Rime.Mldsa87.Stamped
open Classical Finset Function Shared.Games Common
variable (ρ : Row) (W : World ρ.n)
/-- The setting of a row: pair keys, the weights L / |S \ U| of the even split, the key check of this form at every place,
and Row.keeps as the test at n = t. -/
abbrev setting : Setting where
  n := ρ.n
  t := ρ.t
  dist := ρ.dist
  pairs := true
  weight i S C := if i ∉ C then ρ.L / #(S \ C) else 0
  check _ _ := keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt
  redraw := ρ.keeps
  W := W
/-- The inputs of the hash that sessions use: the handle, the value tk of a Commit (whose input names the signer set), the
label of a vector, the digest cm with its pad, the digest dg of a batch (stamp), the session identifier, the digits
and the offset of an attempt, the label of a session's challenges, and the labels of coins and masks. D is dg. -/
inductive Point
  | handle (r : Seed) | token (gid : Dig) (i : Fin ρ.n) (u : Dig) (salt : Key) (S : SignerSet (setting ρ W))
  | nonce (tau : Dig) (j : Fin ρ.slots) | commit (gid : Dig) (i : Fin ρ.n) (sd : Seed)
  | stamp (gid : Dig) (S : SignerSet (setting ρ W)) (cms : S.1 → Dig) (total : Wh ρ) (pads : S.1 → Dig)
  | session (D mu : Dig) | digits (D mu : Dig) (k : Fin ρ.K) | offset (D mu : Dig) (k : Fin ρ.K)
  | challenges (ct : Dig) (cts : Fin ρ.K → Bytes) | coin (tau X : Dig) (k : Fin ρ.K) | mask (X : Dig) (k : Fin ρ.K)
variable {ρ W}
/-- The answers: the digest cm comes with a pad of 64 bytes, digits and offsets are values of their types, and all others
are digests. -/
abbrev Point.Ans : Point ρ W → Type
  | commit .. => Dig × Dig | digits .. => Digits ρ | offset .. => Offsets
  | handle _ | token .. | nonce .. | stamp .. | session .. | challenges .. | coin .. | mask .. => Dig
def Point.law : (x : Point ρ W) → PMF x.Ans
  | commit .. | digits .. | offset .. | handle _ | token .. | nonce .. | stamp .. | session .. | challenges .. | coin .. | mask .. => unif _
/-- The requests: Offer; Commit on a handle with a salt and the signer set; Bind with each signer's digest cm and the
total; and Sign with each signer's opening sd, the counter of the stamp, the context and the message. Values at
parties outside the signer set change no reply. -/
inductive Req (ρ : Row) (W : World ρ.n)
  | offer | commit (u : Dig) (salt : Key) (S : SignerSet (setting ρ W)) | bind (u : Dig) (cms : Fin ρ.n → Dig) (total : Wh ρ)
  | sign (u : Dig) (sd : Fin ρ.n → Seed) (ctr : B 2) (ctx M : Bytes)
/-- The replies: a handle; the digest cm, the top bits and the next handle; sd; and the masked response of each attempt
whose flag is set. -/
abbrev Req.Rep : Req ρ W → Type
  | offer => Dig | commit .. => Dig × Wh ρ × Dig | bind .. => Seed | sign .. => Fin ρ.K → Option (Vec 7 Fq)
/-- What Commit keeps: the handle, the signer set, the value tk (tau), sd, the digest cm and the vectors. -/
structure Token (ρ : Row) (W : World ρ.n) where
  (u : Dig) (S : SignerSet (setting ρ W)) (tau : Dig) (sd : Seed) (cm : Dig) (body : Body ρ)
/-- What Bind adds: the list of digests cm and the total. -/
structure Batch (ρ : Row) where (cms : Fin ρ.n → Dig) (total : Wh ρ)
/-- The state of a link: an offered handle, and one other state, which is a commitment, with its batch after Bind. -/
structure Link (ρ : Row) (W : World ρ.n) where (offer : Option Dig) (other : Option (Token ρ W × Option (Batch ρ)))
abbrev Z (ρ : Row) (W : World ρ.n) := Prog (Ask (setting ρ W) (Point ρ W)) (Ask.Reply Point.Ans)
def H (x : Point ρ W) : Z ρ W x.Ans := call (Ask.h x)
def fips (y : Bytes) : Z ρ W Out := call (Ask.f y)
def own (u : Use) : Z ρ W u.Ans := call (Ask.own u)

section
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- μ for a formatted message, as FIPS 204 computes it from the key. -/
def muOf (k : PK) (msg : Bytes) : Prog Q R Dig := do pure (B.take 64 (← hash (take 64 (← hash k.encode) ++ msg)))
/-- The challenge input μ ‖ w1Encode(w₁) that Steer gives for the vector V. -/
def pointAt (A : Mat) (hidden : ℕ) (mu : Dig) (V : Vec 8 Fq) : Bytes := mu.bytes ++ w1Encode (cells A hidden V).w1
/-- The pick at a challenge input, by two calls of FIPS 204's hash, or none if the challenge fails the filter. -/
def pick (filt : ℕ) (point : Bytes) : Prog Q R (Option Pick) := do
  let ct ← take 64 <$> hash point
  pure ((challenge filt (← hash ct)).map (⟨point, ct, ·⟩))
end
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))
/-- A new handle, the hash of 48 fresh bytes. -/
def offer : Z ρ W Dig := do H (.handle (← sample (unif Seed)))
/-- The sum of the pair masks of party i with the other signers, each with its sign, under the label of the attempt. -/
def masks (S : SignerSet (setting ρ W)) (lab : Dig) : Z ρ W (Vec 7 Fq) := do
  let m ← each ρ.n fun j => if j ∈ S.1.erase a.i then maskOf <$> call (Ask.pair j (.mask (pairNumber a.i j) lab)) else pure 0
  pure (∑ j, if a.i < j then m j else -m j)
/-- The masked response of attempt k under the digits u and the challenge c, if the accept test passes on the core. X is
the label of the session's challenges. -/
def share (b : Token ρ W) (X : Dig) (k : Fin ρ.K) (u : Digits ρ) (c : Challenge) : Z ρ W (Option (Vec 7 Fq)) := do
  let N := shareOf a.E a.i b.S
  if accept ρ.Z ρ.L ρ.lnMZ c N (b.body.x k) (← own (.coins (← H (.coin b.tau X k)))) then do
    pure (some (bare b.body k u c N + (← masks a b.S (← H (.mask X k)))))
  else pure none
/-- The part of Sign after the checks and the coin: the picks, and the response of each attempt that the accept test
keeps. -/
def answers (b : Token ρ W) (total : Wh ρ) (D mu ct : Dig) (u : Fin ρ.K → Digits ρ) :
    Z ρ W ((Fin ρ.K → Option Pick) × (Fin ρ.K → Option (Vec 7 Fq))) := do
  let p ← each ρ.K fun k => do
    pick fips ρ.filt (pointAt g.A ρ.hidden mu (aim g.A (partsOf total) k (← H (.offset D mu k)) (u k)))
  let X ← H (.challenges ct fun k => (p k).elim (List.replicate 64 0) (·.ctilde))
  pure (p, ← each ρ.K fun k => (p k).elim (pure none) fun x => share a b X k (u k) x.c)

/-- One step on a link. Sign checks the openings, computes the stamp, μ and the session identifier, checks that the
identifier passes, that Narrow holds and that the cap on sessions leaves room, and reads the coin. If the coin lets it
go on, it records the session on the formatted message, with the stamp in its context, and the challenge input of each
attempt that it flags. A Sign on another handle, or with too long a context or message, leaves the state as it is. -/
def step (room : Room) : (x : Req ρ W) → Link ρ W → Z ρ W (Option x.Rep × Link ρ W × List (Note (setting ρ W)))
  | .offer, s => if room.offer then do let u ← offer; pure (some u, { s with offer := u }, [.offer]) else pure (none, s, [])
  | .commit u salt S, s => if s.offer = some u ∧ a.i ∈ S.1 ∧ room.offer ∧ room.commit then do
      let tau ← H (.token g.gid a.i u salt S)
      let v ← each ρ.slots fun j => H (.nonce tau j) >>= fun lab => ρ.draw j <$> own (.nonce lab)
      match Body.of v with
      | some b => do
        let sd ← own (.seed tau); let o ← H (.commit g.gid a.i sd); let u' ← offer
        pure (some (o.1, shown g.A b, u'), ⟨u', some (⟨u, S, tau, sd, o.1, b⟩, none)⟩, [.offer, .commit])
      | none => pure (none, { s with offer := none }, [.commit])
    else pure (none, s, [])
  | .bind u cms total, s => pure <| match s.other with
    | some (b, none) => if b.u = u then
        if cms a.i = b.cm then (some b.sd, { s with other := some (b, some ⟨cms, total⟩) }, [])
        else (none, { s with other := none }, [])
      else (none, s, [])
    | _ => (none, s, [])
  | .sign u sd ctr ctx M, s => match s.other with
    | some (b, some c) => if b.u = u ∧ ctx.length ≤ 189 ∧ M.length ≤ ρ.most then do
        let s' := { s with other := none }
        let o ← each ρ.n fun j => if j ∈ b.S.1 then H (.commit g.gid j (sd j)) else pure (c.cms j, 0)
        if ∀ j, (o j).1 = c.cms j then do
          let D ← H (.stamp g.gid b.S (c.cms ·) c.total fun j => (o j).2)
          let msg := format (D.bytes ++ ctr.bytes ++ ctx) M
          let mu ← muOf fips g.pk msg; let ct ← H (.session D mu)
          if low ρ.wb ct then do
            let d ← each ρ.K fun k => H (.digits D mu k)
            if narrow d ∧ room.bind ct then do
              if low ρ.eb (← own (.abort b.tau)) then pure (some fun _ => none, s', []) else do
                let (p, z) ← answers g a b c.total D mu ct d
                pure (some z, s', [.bind b.S ct msg,
                  .answer ct ((List.finRange ρ.K).filterMap fun k => (z k).bind fun _ => (p k).map (k, ·.point))])
            else pure (none, s', [])
          else pure (none, s', [])
        else pure (none, s', [])
      else pure (none, s, [])
    | _ => pure (none, s, [])
/-- The challenge input x is released on a formatted message: some honest party answered a session on it, and every honest
signer of that session recorded x for one and the same attempt. -/
def Given (l : List (Party (setting ρ W) × Note (setting ρ W))) (msg x : Bytes) : Prop :=
  ∃ (S : SignerSet (setting ρ W)) (ct : Dig) (k : ℕ), (∃ j, (j, .bind S ct msg) ∈ l) ∧
    ∀ j ∈ S.1, Honest j → ∃ pts, (j, .answer ct pts) ∈ l ∧ (k, x) ∈ pts
variable (ρ W)
/-- The stamped form as a signing form. -/
abbrev signer : Signer (setting ρ W) := ⟨Point ρ W, Point.Ans, Point.law, Req ρ W, Req.Rep, Link ρ W, ⟨none, none⟩, step, Given⟩

/-- The released win. The forgery's context is the whole context string, stamp included, of under 256 bytes. A signature
under a context of fewer than 66 bytes is never released, so it wins here if it verifies. -/
abbrev four := game (signer ρ W) .released
/-- An honest party answered a Sign on the application's context and message, under some stamp. -/
def Answered {G : Setting} (l : List (Party G × Note G)) (ctx M : Bytes) : Prop :=
  ∃ i S ct, ∃ stamp : B 66, (i, .bind S ct (format (stamp.bytes ++ ctx) M)) ∈ l
/-- The weak win for the stamped verifier: the forgery's context is a stamp and then the application's context, and no
honest party answered a Sign on that context and message. A plain signature under a context of fewer than 66 bytes is
no win here, where the weak win of the proof counts it. The game four covers it, under the same bound. -/
def zero : Game (Fin ρ.n → Option W.identity.VK) (Call.Reply (T := signer ρ W)) (Forgery (setting ρ W)) :=
  { four ρ W with
    last := fun f s => Hop.lower <| s.description.elim (pure false) fun p => do
      (← (check p f.recoveryData).run).elim (pure false) fun g => do
        let x ← pointOf (fun y => call (Ora.f y)) g.pk (format f.ctx f.msg) f.first
        pure (decide (66 ≤ f.ctx.length ∧ f.ctx.length < 256 ∧ x.isSome ∧
          ¬ Answered (under s.log g.gid) (f.ctx.drop 66) f.msg)) }
/-- The weak win is no likelier than the released win, so one bound serves both. -/
def Order : Prop := ∀ (ρ : Row) (W : World ρ.n) A, (zero ρ W).chance A ≤ (four ρ W).chance A
end Rime.Mldsa87.Stamped
