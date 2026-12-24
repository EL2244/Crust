import Rime.Model.Protocol
/-! # Rime: a signing session in the masked form

The steps Offer, Commit, Reveal and Sign of section 8 of specs/rime.md for the masked form, as one signer runs them
on its share. A state under a handle holds the handle and what the requests gave, and each step computes the token and
the nonces again from them. A link of the inner game holds one offered handle and one other state, which each Commit that succeeds replaces. So such a Commit on
the handle that the last Commit returned erases the earlier commitment or session of that link, where the specification keeps it. The adversary can hold many
commitments on many links, each from an Offer of its own. A Reveal request counts as the application's approval (V14). A Commit whose nonce draw
fails still uses up its handle and counts as a commitment. A Reveal whose signer set lacks the party, or whose context has 256 bytes or more, leaves its state
in place, where (V11) uses it up. -/
open Common
noncomputable section
namespace Rime.Masked
open Classical Finset Function Shared.Games Common
variable (ρ : Row) (W : World ρ.n)
/-- The setting of a row: the weights L / |S \ U| of the even split, and the key check with the row's constants at every
place. -/
abbrev setting : Setting where
  n := ρ.n
  t := ρ.t
  dist := ρ.dist
  pairs := true
  weight i S C := if i ∉ C then ρ.L / #(S \ C) else 0
  check _ _ := keyCheck ρ.nb ρ.nom ρ.tilt ρ.off
  redraw := ρ.keeps
  W := W
abbrev Wraps := Fin ρ.K → Wrap 1
/-- The inputs of the hash that sessions use: the handle from fresh bytes, the token of a Commit, the label of a nonce,
the label of an attempt's coins, the label of an attempt's masks, the commitment with its pad, the session identifier,
and the challenges of a session. -/
inductive Point
  | handle (r : Seed) | token (gid : Dig) (i : Party (setting ρ W)) (u : Dig) (salt : Key) | nonce (tau : Dig) (k : Fin ρ.K)
  | coin (tau X : Dig) (k : Fin ρ.K) | mask (X : Dig) (k : Fin ρ.K) | commit (gid : Dig) (i : Party (setting ρ W)) (sd : Seed)
  | session (gid : Dig) (mu : Bytes) (S : SignerSet (setting ρ W)) (cms : S.1 → Dig) (padded : Wraps ρ) | challenges (ct : Dig) (cts : Fin ρ.K → Bytes)
variable {ρ W}
abbrev Point.Ans : Point ρ W → Type
  | commit .. => Dig × Wraps ρ | handle _ | token .. | nonce .. | coin .. | mask .. | session .. | challenges .. => Dig
def Point.law : (x : Point ρ W) → PMF x.Ans
  | commit .. | handle _ | token .. | nonce .. | coin .. | mask .. | session .. | challenges .. => unif _
/-- The requests of a session: Offer; Commit on a handle with the coordinator's salt; Reveal on a handle with the signer
set, each signer's commitment, the padded sum, the context and the message; and Sign on a handle with each signer's
opening sd. -/
inductive Req (ρ : Row) (W : World ρ.n)
  | offer | commit (u : Dig) (salt : Key)
  | reveal (u : Dig) (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (padded : Wraps ρ) (ctx M : Bytes)
  | sign (u : Dig) (sd : Fin ρ.n → Seed)
abbrev Req.Rep : Req ρ W → Type
  | offer => Dig | commit .. => Dig × Wraps ρ × Dig | reveal .. => Seed | sign .. => Fin ρ.K → Option (Vec 5 Fq)
/-- What Reveal binds: the signer set, μ, the session identifier, the commitments and the padded sum. -/
structure Session (ρ : Row) (W : World ρ.n) where
  (S : SignerSet (setting ρ W)) (mu : Bytes) (ssid : Dig) (commits : Fin ρ.n → Dig) (sum : Wraps ρ)
structure Link (ρ : Row) (W : World ρ.n) where (offer : Option Dig) (other : Option ((Dig × Key) × Option (Session ρ W)))
abbrev Z (ρ : Row) (W : World ρ.n) := Prog (Ask (setting ρ W) (Point ρ W)) (Ask.Reply Point.Ans)
def H (x : Point ρ W) : Z ρ W x.Ans := call (Ask.h x)
def fips (y : Bytes) : Z ρ W Out := call (Ask.f y)
def own (u : Use) : Z ρ W u.Ans := call (Ask.own u)
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))

def offer : Z ρ W Dig := do H (.handle (← sample (unif Seed)))
/-- What a Commit computes from the handle and the salt: the token, the K nonces (none where a draw fails), sd, the
commitment and the pad. -/
structure Values (ρ : Row) where (token : Dig) (nonce : Fin ρ.K → Option Pair) (sd : Seed) (commit : Dig) (pad : Wraps ρ)
/-- The token tk = H("token", [gid, i, hd, salt]), the nonces by Sample under the party's root key, sd = F(κ_i, TAG, 2,
tk), and cm ‖ pad = H("commit", [gid, i, sd]). -/
def values (u : Dig) (salt : Key) : Z ρ W (Values ρ) := do
  let tau ← H (.token g.gid a.i u salt)
  let x ← each ρ.K fun k => H (.nonce tau k) >>= fun lab => gaussianSample (32 * ρ.V, 1) (ρ.V, 1) <$> own (.nonce lab)
  let sd ← own (.sd tau); let o ← H (.commit g.gid a.i sd); pure ⟨tau, x, sd, o.1, o.2⟩
/-- The pick of each attempt: Steer on the opened sum of its cells. -/
def picks {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (c : Session ρ W) (pad : Wraps ρ) :
    Prog Q R (Fin ρ.K → Option Pick) :=
  each _ fun k => steer hash g.A g.key ρ.hidden c.mu (openSum ρ.t (c.sum k - pad k))
/-- The sum of the pair masks of party i with the other signers, each with its sign, under the label of the attempt. -/
def masks (S : SignerSet (setting ρ W)) (lab : Dig) : Z ρ W (Vec 5 Fq) := do
  let m ← each ρ.n fun j => if j ∈ S.1.erase a.i then maskOf <$> call (Ask.pair j (.mask (pairNumber a.i j) lab)) else pure 0
  pure (∑ j, if a.i < j then m j else -m j)
/-- The response of attempt k under the challenge c if the accept test passes: y + c ŝ₁ L⁻¹ plus the pair masks, mod q. -/
def share (S : SignerSet (setting ρ W)) (v : Values ρ) (X : Dig) (k : Fin ρ.K) (c : Challenge) : Z ρ W (Option (Vec 5 Fq)) := do
  let N := shareOf a.E a.i S; let x := (v.nonce k).getD 0; let u ← own (.coins (← H (.coin v.token X k)))
  if accept ρ.Z ρ.L ρ.lnMZ c N x fun j => u (.ofNat _ j) then do
    pure (some (modq x.1 + scale c ((ρ.L : Fq)⁻¹ • modq N.1) + (← masks a S (← H (.mask X k)))))
  else pure none

/-- One step of the session, with checks (V11) to (V16). -/
def step (room : Room) : (x : Req ρ W) → Link ρ W → Z ρ W (Option x.Rep × Link ρ W × List (Note (setting ρ W)))
  | .offer, s => if room.offer then do let u ← offer; pure (some u, { s with offer := u }, [.offer]) else pure (none, s, [])
  | .commit u salt, s => if s.offer = some u ∧ room.offer ∧ room.commit then do
      let v ← values g a u salt
      if ∀ k, (v.nonce k).isSome then do
        let u' ← offer
        pure (some (v.commit, fun k => (cellOf (Common.image g.A ((v.nonce k).getD 0))).wrap + v.pad k, u'),
          ⟨u', some ((u, salt), none)⟩, [.offer, .commit])
      else pure (none, { s with offer := none }, [.commit])
    else pure (none, s, [])
  | .reveal u S cms padded ctx M, s => match s.other with
    | some (k, none) => if k.1 = u ∧ a.i ∈ S.1 ∧ ctx.length < 256 then do
        let v ← values g a u k.2; let gone := (none, { s with other := none }, [])
        if cms a.i = v.commit then do
          let mu ← digest fips g.pk (format ctx M); let ct ← H (.session g.gid mu S (cms ·) padded)
          pure (if room.bind ct then (some v.sd, { s with other := some (k, some ⟨S, mu, ct, cms, padded⟩) },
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
/-- A point is released on a message: some honest party bound a session on the message, and every honest signer of that
session answered one attempt with its flag set and this point. -/
def Released (l : List (Party (setting ρ W) × Note (setting ρ W))) (msg x : Bytes) : Prop := ∃ (S : SignerSet (setting ρ W)) (ct : Dig) (k : ℕ),
  (∃ j, (j, .bind S ct msg) ∈ l) ∧ ∀ j ∈ S.1, Honest j → ∃ pts, (j, .answer ct pts) ∈ l ∧ (k, x) ∈ pts
variable (ρ W)
/-- The masked form as a signing form. -/
abbrev signer : Signer (setting ρ W) := ⟨Point ρ W, Point.Ans, Point.law, Req ρ W, Req.Rep, Link ρ W, ⟨none, none⟩, step, Released⟩
end Rime.Masked
