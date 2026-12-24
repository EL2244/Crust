import Rime.Estimates.Model.Signing
import Rime.Estimates.Proof.Rest
/-! # Suites 7 and 11: the masked signer on residuals

The signer of the stage below toShown. It has the steps of the masked form, with ten bits a coefficient of a
commitment, and it reads the residual in place of the share. Sign gives the masked response on the residual for each
attempt that it accepts, in one reply. The layer toShown makes of these replies the flags and the responses of the
signer with estimates. -/
open Common
noncomputable section
namespace Rime.Estimates.Rest.Masked
open Classical Finset Function Shared.Games Common
open Rime.Estimates.Masked (setting)
variable (ρ : Row) (W : World ρ.n)
/-- The padded cells, the pads or their sums, for all K attempts. -/
abbrev Wraps := Fin ρ.K → Wrap ρ.t
/-- The inputs of the hash that sessions use. The input of estimates is not among them. -/
inductive Point
  | handle (r : Seed) | token (gid : Dig) (i : Party (setting ρ W)) (u : Dig) (salt : Key) | nonce (tau : Dig) (k : Fin ρ.K)
  | coin (tau X : Dig) (k : Fin ρ.K) | mask (X : Dig) (k : Fin ρ.K) | commit (gid : Dig) (i : Party (setting ρ W)) (sd : Seed)
  | session (gid : Dig) (mu : Bytes) (S : SignerSet (setting ρ W)) (cms : S.1 → Dig) (sealed : Wraps ρ) | challenges (ct : Dig) (cts : Fin ρ.K → Bytes)
variable {ρ W}
/-- The type of each answer. A commitment gives a digest and a pad. -/
abbrev Point.Ans : Point ρ W → Type
  | commit .. => Dig × Wraps ρ | handle _ | token .. | nonce .. | coin .. | mask .. | session .. | challenges .. => Dig
/-- Each answer is uniform. -/
def Point.law : (x : Point ρ W) → PMF x.Ans
  | commit .. | handle _ | token .. | nonce .. | coin .. | mask .. | session .. | challenges .. => unif _
/-- The requests Offer, Commit, Reveal and Sign. Values at parties outside the signer set are not read. -/
inductive Req (ρ : Row) (W : World ρ.n)
  | offer | commit (u : Dig) (salt : Key)
  | reveal (u : Dig) (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (sealed : Wraps ρ) (ctx M : Bytes)
  | sign (u : Dig) (sd : Fin ρ.n → Seed)
/-- The type of each reply. Sign gives a masked response for each attempt that the signer accepts. -/
abbrev Req.Rep : Req ρ W → Type
  | offer => Dig | commit .. => Dig × Wraps ρ × Dig | reveal .. => Seed | sign .. => Fin ρ.K → Option (Vec 5 Fq)
/-- A session after Reveal: the signer set, μ, the session identifier, the digests of the commitments and the sum of the
padded cells. -/
structure Session (ρ : Row) (W : World ρ.n) where
  (S : SignerSet (setting ρ W)) (mu : Bytes) (ssid : Dig) (commits : Fin ρ.n → Dig) (sum : Wraps ρ)
/-- The state of a link: the offered handle, which an Offer or a Commit gives, and a commitment, by its handle and the
coordinator's salt, with its session after Reveal. -/
structure Link (ρ : Row) (W : World ρ.n) where (offer : Option Dig) (other : Option ((Dig × Key) × Option (Session ρ W)))
/-- A program that calls the two hashes and F under the party's keys. -/
abbrev Z (ρ : Row) (W : World ρ.n) := Prog (Ask (setting ρ W) (Point ρ W)) (Ask.Reply Point.Ans)
/-- A call of the hash at an input of sessions. -/
def H (x : Point ρ W) : Z ρ W x.Ans := call (Ask.h x)
/-- A call of the hash of FIPS 204. -/
def fips (y : Bytes) : Z ρ W Out := call (Ask.f y)
/-- A use of F under the party's own key. -/
def own (u : Use) : Z ρ W u.Ans := call (Ask.own u)
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))

/-- A new handle, the hash of 48 fresh bytes. -/
def offer : Z ρ W Dig := do H (.handle (← sample (unif Seed)))
/-- The values of a commitment: its token, nonces, seed, digest and pad. -/
structure Values (ρ : Row) where (token : Dig) (nonce : Fin ρ.K → Option Pair) (sd : Seed) (commit : Dig) (pad : Wraps ρ)
/-- The values that a handle and a salt give, by the hash and by F under the party's own key. Each step computes them
again. -/
def values (u : Dig) (salt : Key) : Z ρ W (Values ρ) := do
  let tau ← H (.token g.gid a.i u salt)
  let x ← each ρ.K fun k => H (.nonce tau k) >>= fun lab => gaussianSample (32 * ρ.V, 1) (ρ.V, 1) <$> own (.nonce lab)
  let sd ← own (.sd tau); let o ← H (.commit g.gid a.i sd); pure ⟨tau, x, sd, o.1, o.2⟩
/-- The pick of each attempt, from the sum of the padded cells less the pads. -/
def picks {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (c : Session ρ W) (pad : Wraps ρ) :
    Prog Q R (Fin ρ.K → Option Pick) :=
  each _ fun k => steer hash g.A g.key ρ.hidden c.mu (dec ρ.t (c.sum k - pad k))
/-- The sum of the party's masks with the other members of S under the label, with their signs. -/
def masks (S : SignerSet (setting ρ W)) (lab : Dig) : Z ρ W (Vec 5 Fq) := do
  let m ← each ρ.n fun j => if j ∈ S.1.erase a.i then maskOf <$> call (Ask.pair j (.mask (pairNumber a.i j) lab)) else pure 0
  pure (∑ j, if a.i < j then m j else -m j)
/-- The masked response on the residual for attempt k under the challenge c, if the accept test passes. -/
def share (S : SignerSet (setting ρ W)) (v : Values ρ) (X : Dig) (k : Fin ρ.K) (c : Challenge) : Z ρ W (Option (Vec 5 Fq)) := do
  let N := shareOf a.E a.i S; let x := (v.nonce k).getD 0; let u ← own (.coins (← H (.coin v.token X k)))
  if accept ρ.Z ρ.L ρ.lnMZ c N x fun j => u (.ofNat _ j) then do
    pure (some (modq x.1 + scale c ((ρ.L : Fq)⁻¹ • modq N.1) + (← masks a S (← H (.mask X k)))))
  else pure none

/-- One step of the signer: the reply, the new state of the link and the records. -/
def step (room : Room) : (x : Req ρ W) → Link ρ W → Z ρ W (Option x.Rep × Link ρ W × List (Note (setting ρ W)))
  | .offer, s => if room.offer then do let u ← offer; pure (some u, { s with offer := u }, [.offer]) else pure (none, s, [])
  | .commit u salt, s => if s.offer = some u ∧ room.offer ∧ room.commit then do
      let v ← values g a u salt
      if ∀ k, (v.nonce k).isSome then do
        let u' ← offer
        pure (some (v.commit, fun k => (encodeHigh (Common.image g.A ((v.nonce k).getD 0))).wrap + v.pad k, u'),
          ⟨u', some ((u, salt), none)⟩, [.offer, .commit])
      else pure (none, { s with offer := none }, [.commit])
    else pure (none, s, [])
  | .reveal u S cms sealed ctx M, s => match s.other with
    | some (k, none) => if k.1 = u ∧ a.i ∈ S.1 ∧ ctx.length < 256 then do
        let v ← values g a u k.2; let gone := (none, { s with other := none }, [])
        if cms a.i = v.commit then do
          let mu ← digest fips g.pk (format ctx M); let ct ← H (.session g.gid mu S (cms ·) sealed)
          pure (if room.bind ct then (some v.sd, { s with other := some (k, some ⟨S, mu, ct, cms, sealed⟩) },
            [.bind S ct (format ctx M)]) else gone)
        else pure gone
      else pure (none, s, [])
    | _ => pure (none, s, [])
  | .sign u sd, s => match s.other with
    | some (k, some c) => if k.1 = u then do
        let s' := { s with other := none }
        let o ← each ρ.n fun j => if j ∈ c.S.1 then H (.commit g.gid j (sd j)) else pure (c.commits j, 0)
        if ∀ j, (o j).1 = c.commits j then do
          let p ← picks g fips c (∑ j, (o j).2)
          if ∃ m, (p m).isSome then do
            let X ← H (.challenges c.ssid fun m => (p m).elim (List.replicate 48 0) (·.ctilde)); let v ← values g a u k.2
            let z ← each ρ.K fun m => (p m).elim (pure none) fun x => share a c.S v X m x.c
            pure (some z, s', [.answer c.ssid ((List.finRange ρ.K).filterMap fun m => (z m).bind fun _ => (p m).map (m, ·.point))])
          else pure (none, s', [])
        else pure (none, s', [])
      else pure (none, s, [])
    | _ => pure (none, s, [])
/-- A challenge input is released if a session on the message was bound and each honest member of its set recorded a
response at this input for one attempt. -/
def Released (l : List (Party (setting ρ W) × Note (setting ρ W))) (msg x : Bytes) : Prop := ∃ (S : SignerSet (setting ρ W)) (ct : Dig) (k : ℕ),
  (∃ j, (j, .bind S ct msg) ∈ l) ∧ ∀ j ∈ S.1, Honest j → ∃ pts, (j, .answer ct pts) ∈ l ∧ (k, x) ∈ pts
variable (ρ W)
/-- The masked signer on residuals as a signing form, with the row's estimates and key check. -/
abbrev signer : Signer (setting ρ W) := ⟨Point ρ W, Point.Ans, Point.law, Req ρ W, Req.Rep, Link ρ W, ⟨none, none⟩, step, Released,
  starLaw (setting ρ W) ρ.family, keyCheck ρ.nb ρ.nom ρ.tilt ρ.off⟩
end Rime.Estimates.Rest.Masked
