import Rime.Model.Signing
/-! # Bound sessions: the signer

Bound sessions tie each commitment to its signer set. Commit names the set and the handles of its members. For each
co-signer, F under the pair key gives a tag and a gate on the session identifier, in each direction. Reveal sends the
opening masked by the gates of the co-signers, with the party's own tags and gates. Sign refuses unless each tag is
the co-signer's. Fresh bytes are uniform and no state is copied, so the claims show that the option keeps
unforgeability, and not that it protects a copied or repeated signer. A Commit or a Reveal that fails its test of the
set, of the handles or of the length of the context leaves its state in place, where (V11) uses it up. That this only
adds power in the forgery games is proved in proofs/rime-carried.md (Lemma 2), since the adversary can compute the tests. A refusal names nobody. -/
open Common
noncomputable section
namespace Rime.BoundSessions.Masked
open Classical Finset Function Shared.Games Common
export Rime.Masked (setting Wraps Values Released)
/-- What a Commit request adds to the handle: the coordinator's salt, the signer set and the handles of its members. -/
structure Stamp (ρ : Row) (W : World ρ.n) where (salt : Key) (S : SignerSet (setting ρ W)) (hds : S.1 → Dig)
variable (ρ : Row) (W : World ρ.n)
/-- The inputs of the hash that sessions use, as in the masked form. The token also holds the set, the handles and the
fresh bytes, and the session identifier the handles. -/
inductive Point
  | handle (r : Seed) | token (gid : Dig) (i : Party (setting ρ W)) (u : Dig) (stamp : Stamp ρ W × Seed)
  | nonce (tau : Dig) (k : Fin ρ.K) | coin (tau X : Dig) (k : Fin ρ.K) | mask (X : Dig) (k : Fin ρ.K)
  | commit (gid : Dig) (i : Party (setting ρ W)) (sd : Seed)
  | session (gid : Dig) (mu : Bytes) (S : SignerSet (setting ρ W)) (cms : S.1 → Dig) (padded : Wraps ρ) (hds : S.1 → Dig)
  | challenges (ct : Dig) (cts : Fin ρ.K → Bytes)
variable {ρ W}
abbrev Point.Ans : Point ρ W → Type
  | commit .. => Dig × Wraps ρ | handle _ | token .. | nonce .. | coin .. | mask .. | session .. | challenges .. => Dig
def Point.law : (x : Point ρ W) → PMF x.Ans
  | commit .. | handle _ | token .. | nonce .. | coin .. | mask .. | session .. | challenges .. => unif _
/-- The requests of a session: Offer; Commit on a handle with the salt, the signer set and the handles of its members;
Reveal as in the masked form; and Sign with each signer's opening sd and the tags of the co-signers. -/
inductive Req (ρ : Row) (W : World ρ.n)
  | offer | commit (u : Dig) (salt : Key) (S : SignerSet (setting ρ W)) (hds : Fin ρ.n → Dig)
  | reveal (u : Dig) (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (padded : Wraps ρ) (ctx M : Bytes)
  | sign (u : Dig) (sd : Fin ρ.n → Seed) (tags : Fin ρ.n → Key)
abbrev Req.Rep : Req ρ W → Type
  | offer => Dig | commit .. => Dig × Wraps ρ × Dig | reveal .. => Seed × (Fin ρ.n → B 80)
  | sign .. => Fin ρ.K → Option (Vec 5 Fq)
/-- What Reveal binds: the signer set, μ, the session identifier, the commitments, the padded sum and the handles. -/
structure Session (ρ : Row) (W : World ρ.n) where
  (S : SignerSet (setting ρ W)) (mu : Bytes) (ssid : Dig) (commits : Fin ρ.n → Dig) (sum : Wraps ρ) (hds : Fin ρ.n → Dig)
/-- What a process keeps under each handle: whether it was offered, the values of a Commit with its set and handles, and
the values and session of a Reveal. -/
structure Link (ρ : Row) (W : World ρ.n) where
  (offered : Dig → Bool) (committed : Dig → Option (Values ρ × SignerSet (setting ρ W) × (Fin ρ.n → Dig)))
  (revealed : Dig → Option (Values ρ × Session ρ W))
def Link.empty : Link ρ W := ⟨fun _ => false, fun _ => none, fun _ => none⟩
abbrev Z (ρ : Row) (W : World ρ.n) := Prog (Ask (setting ρ W) (Point ρ W)) (Ask.Reply Point.Ans)
def H (x : Point ρ W) : Z ρ W x.Ans := call (Ask.h x)
def fips (y : Bytes) : Z ρ W Out := call (Ask.f y)
def own (u : Use) : Z ρ W u.Ans := call (Ask.own u)
def pair (j : Fin ρ.n) (u : Use) : Z ρ W u.Ans := call (Ask.pair j u)
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))

def offer : Z ρ W Dig := do H (.handle (← sample (unif Seed)))
/-- The token tk = H("token", [gid, i, hd, salt, S, hds, fresh]), the nonces by Sample under the party's root key, sd =
F(κ_i, TAG, 2, tk), and cm ‖ pad = H("commit", [gid, i, sd]). -/
def values (u : Dig) (stamp : Stamp ρ W × Seed) : Z ρ W (Values ρ) := do
  let tau ← H (.token g.gid a.i u stamp)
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
/-- The response of attempt k under the challenge c if the accept test passes, with the pair masks, mod q. -/
def share (S : SignerSet (setting ρ W)) (v : Values ρ) (X : Dig) (k : Fin ρ.K) (c : Challenge) : Z ρ W (Option (Vec 5 Fq)) := do
  let N := shareOf a.E a.i S; let x := (v.nonce k).getD 0; let u ← own (.coins (← H (.coin v.token X k)))
  if accept ρ.Z ρ.L ρ.lnMZ c N x fun j => u (.ofNat _ j) then do
    pure (some (modq x.1 + scale c ((ρ.L : Fq)⁻¹ • modq N.1) + (← masks a S (← H (.mask X k)))))
  else pure none

section
variable {Q : Type} {R : Q → Type}
/-- The bytes of x, then those of y, 80 in all. -/
def join {m : ℕ} (y : B 80) (x : B m) : B 80 := fun i => if h : i.val < m then x ⟨i, h⟩ else y ⟨i - m, by omega⟩
/-- The first 80 bytes of F at purpose 4, the counter c and the label: a tag of 32 bytes and a gate of 48. At the counters
2 and 3 they begin with the bytes that two other uses of F read, so that no two uses read one byte. -/
def tag (F : (u : Use) → Prog Q R u.Ans) (c : ℕ) (lab : Dig) : Prog Q R (B 80) := do
  let y ← F (.tag c lab)
  if c = 2 then join y <$> F (.sd lab) else if c = 3 then join y <$> F (.rnd lab) else pure y
/-- For each co-signer j, the tag and gate at the counter c j under the key shared with j. -/
def tags (F : Fin ρ.n → (u : Use) → Prog Q R u.Ans) (i : Fin ρ.n) (S : SignerSet (setting ρ W)) (c : Fin ρ.n → ℕ) (lab : Dig) :
    Prog Q R (Fin ρ.n → B 80) :=
  each ρ.n fun j => if j ∈ S.1.erase i then tag (F j) (c j) lab else pure 0
/-- The pad seed xor the gates in t. -/
def gated (sd : Seed) (t : Fin ρ.n → B 80) : Seed := (List.finRange ρ.n).foldr (fun j s => xor s ((t j).drop 32 48)) sd
end

/-- One step of a process. Commit tests that the own handle stands at the own place, Reveal tests the kept set, and Sign
tests the tags. -/
def step (room : Room) : (x : Req ρ W) → Link ρ W → Z ρ W (Option x.Rep × Link ρ W × List (Note (setting ρ W)))
  | .offer, s => if room.offer then do
      let u ← offer; pure (some u, { s with offered := update s.offered u true }, [.offer])
    else pure (none, s, [])
  | .commit u salt S hds, s => if (s.offered u ∧ a.i ∈ S.1 ∧ hds a.i = u) ∧ room.offer ∧ room.commit then do
      let s' := { s with offered := update s.offered u false }
      let r ← sample (unif Seed); let v ← values g a u (⟨salt, S, (hds ·)⟩, r)
      if ∀ k, (v.nonce k).isSome then do
        let u' ← H (.handle r)
        pure (some (v.commit, fun k => (cellOf (Common.image g.A ((v.nonce k).getD 0))).wrap + v.pad k, u'),
          { s' with offered := update s'.offered u' true, committed := update s.committed u (some (v, S, hds)) },
          [.offer, .commit])
      else pure (none, s', [.commit])
    else pure (none, s, [])
  | .reveal u S cms padded ctx M, s => match s.committed u with
    | some (v, S', hds) => if S' = S ∧ a.i ∈ S.1 ∧ ctx.length < 256 then
        let s' := { s with committed := update s.committed u none }
        if cms a.i = v.commit then do
          let mu ← digest fips g.pk (format ctx M); let ct ← H (.session g.gid mu S (cms ·) padded (hds ·))
          if room.bind ct then do
            let t ← tags pair a.i S (fun _ => number a.i) ct; let t' ← tags pair a.i S (number (G := setting ρ W)) ct
            pure (some (gated v.sd t', t), { s' with revealed := update s.revealed u (some (v, ⟨S, mu, ct, cms, padded, hds⟩)) },
              [.bind S ct (format ctx M)])
          else pure (none, s', [])
        else pure (none, s', [])
      else pure (none, s, [])
    | none => pure (none, s, [])
  | .sign u sd t, s => match s.revealed u with
    | some (v, c) => do
      let s' := { s with revealed := update s.revealed u none }
      let o ← each ρ.n fun j => if j ∈ c.S.1 then H (.commit g.gid j (sd j)) else pure (c.commits j, 0)
      if ∀ j, (o j).1 = c.commits j then do
        let t' ← tags pair a.i c.S (number (G := setting ρ W)) c.ssid
        if ∀ j ∈ c.S.1.erase a.i, t j = (t' j).take 32 then do
          let p ← picks g fips c (∑ j, (o j).2)
          if ∃ m, (p m).isSome then do
            let X ← H (.challenges c.ssid fun m => (p m).elim (List.replicate 48 0) (·.ctilde))
            let z ← each ρ.K fun m => (p m).elim (pure none) fun x => share a c.S v X m x.c
            pure (some z, s', [.answer c.ssid ((List.finRange ρ.K).filterMap fun m => (z m).bind fun _ => (p m).map (m, ·.point))])
          else pure (none, s', [])
        else pure (none, s', [])
      else pure (none, s', [])
    | none => pure (none, s, [])
variable (ρ W)
/-- Bound sessions as a signing form. -/
abbrev signer : Signer (setting ρ W) := ⟨Point ρ W, Point.Ans, Point.law, Req ρ W, Req.Rep, Link ρ W, .empty, step, Released⟩
end Rime.BoundSessions.Masked
