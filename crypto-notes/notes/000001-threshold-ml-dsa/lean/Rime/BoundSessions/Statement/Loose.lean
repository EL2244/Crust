import Rime.BoundSessions.Model.Signing
import Rime.Model.Dealer
/-! # Bound sessions: the signer with no tags, and the layer onto it

The loose signer hashes the points of bound sessions but tests no offer, no kept set and no tag. The layer loosen
makes an adversary of its sessions from one of bound sessions. It runs the tests itself, gives each Commit a process
of its own, and makes tags and gates by F under a key shared with a corrupt party, and from a table of its own for two
honest parties. So the bounds on forgery do not use the tags. -/
open Common
noncomputable section
namespace Rime.BoundSessions
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n}
namespace Share.Masked
export Rime.Masked (setting Wraps Values Released)
export Rime.BoundSessions.Masked (Stamp Point Session Z H fips own offer values picks masks share)
inductive Req (ρ : Row) (W : World ρ.n)
  | offer | commit (u : Dig) (salt : Stamp ρ W)
  | reveal (u : Dig) (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (sealed : Wraps ρ) (hds : Fin ρ.n → Dig) (ctx M : Bytes)
  | sign (u : Dig) (sd : Fin ρ.n → Seed)
abbrev Req.Rep : Req ρ W → Type
  | offer => Dig | commit .. => Dig × Wraps ρ × Dig | reveal .. => Seed | sign .. => Fin ρ.K → Option (Vec 5 Fq)
structure Link (ρ : Row) (W : World ρ.n) where
  (offer : Option Dig) (other : Option ((Dig × Stamp ρ W × Seed) × Option (Session ρ W)))
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))
/-- One step of the loose signer. Each Commit draws its own fresh bytes. -/
def step (room : Room) : (x : Req ρ W) → Link ρ W → Z ρ W (Option x.Rep × Link ρ W × List (Note (setting ρ W)))
  | .offer, s => if room.offer then do let u ← offer; pure (some u, { s with offer := u }, [.offer]) else pure (none, s, [])
  | .commit u salt, s => if room.offer ∧ room.commit then do
      let r ← sample (unif Seed); let u' ← H (.handle r); let v ← values g a u (salt, r)
      if ∀ k, (v.nonce k).isSome then
        pure (some (v.commit, fun k => (cellOf (Common.image g.A ((v.nonce k).getD 0))).wrap + v.pad k, u'),
          ⟨u', some ((u, salt, r), none)⟩, [.offer, .commit])
      else pure (none, { s with offer := none }, [.commit])
    else pure (none, s, [])
  | .reveal u S cms sealed hds ctx M, s => match s.other with
    | some (k, none) => if k.1 = u ∧ a.i ∈ S.1 ∧ ctx.length < 256 then do
        let v ← values g a u k.2; let gone := (none, { s with other := none }, [])
        if cms a.i = v.commit then do
          let mu ← digest fips g.pk (format ctx M); let ct ← H (.session g.gid mu S (cms ·) sealed (hds ·))
          pure (if room.bind ct then (some v.sd, { s with other := some (k, some ⟨S, mu, ct, cms, sealed, hds⟩) },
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
variable (ρ W)
/-- The loose signer as a signing form. -/
abbrev signer : Signer (setting ρ W) :=
  ⟨Point ρ W, Masked.Point.Ans, Masked.Point.law, Req ρ W, Req.Rep, Link ρ W, ⟨none, none⟩, step, Released⟩
end Share.Masked

namespace Loosen
abbrev Gs (ρ : Row) (W : World ρ.n) := Masked.setting ρ W
abbrev Upper (ρ : Row) (W : World ρ.n) := Masked.signer ρ W
abbrev Lower (ρ : Row) (W : World ρ.n) := Share.Masked.signer ρ W
/-- What the layer keeps of a process under each handle: whether it was offered, and for each state the process below with
the set and the handles, or with the set and the session identifier. -/
structure Noted (ρ : Row) (W : World ρ.n) where
  (offered : Dig → Bool) (committed : Dig → Option (ℕ × SignerSet (Gs ρ W) × (Fin ρ.n → Dig)))
  (revealed : Dig → Option (ℕ × SignerSet (Gs ρ W) × Dig))
/-- The pair keys that each party loaded, the next unused process below, and the notes on each process. -/
structure State (ρ : Row) (W : World ρ.n) where
  (keys : Fin ρ.n → Fin ρ.n → Key) (next : ℕ) (noted : Fin ρ.n × ℕ × ℕ → Noted ρ W)
/-- The layer's table: the uses of F under the key of two honest parties. -/
abbrev Cell (ρ : Row) := Fin ρ.n × Fin ρ.n × Use
abbrev U (ρ : Row) (W : World ρ.n) := Prog (Dealt.Call (Lower ρ W) ⊕ Cell ρ) (Two Dealt.Call.Reply fun z : Cell ρ => z.2.2.Ans)
def below (x : Dealt.Call (Lower ρ W)) : U ρ W x.Reply := call (Sum.inl x)
/-- F under the key of the parties i and j. -/
def pairs (i : Fin ρ.n) (k : Fin ρ.n → Key) (j : Fin ρ.n) (u : Use) : U ρ W u.Ans :=
  if j ≠ i ∧ j ∉ W.C then call (Sum.inr (min i j, max i j, u)) else pure (W.prf.use (k j) u)
/-- One request to party i, with the tests of bound sessions run by the layer. -/
def request (i : Fin ρ.n) (free : Bool) (k : Fin ρ.n → Key) (n : ℕ) : (x : Masked.Req ρ W) → Noted ρ W →
    U ρ W ((Option x.Rep × List (Note (Gs ρ W))) × Noted ρ W × ℕ)
  | .offer, s => (fun r : Option Dig × _ => (r, r.1.elim s fun u => { s with offered := update s.offered u true }, n)) <$>
      below (.request i (n, 0) free .offer)
  | .commit u salt S hds, s => if s.offered u ∧ i ∈ S.1 ∧ hds i = u then
      (fun r : Option (Dig × Masked.Wraps ρ × Dig) × _ =>
        let s' := if r.2 = [] then s else { s with offered := update s.offered u false }
        (r, r.1.elim s' fun y => { s' with offered := update s'.offered y.2.2 true,
                                           committed := update s.committed u (some (n, S, hds)) }, n + 1)) <$>
        below (.request i (n, 0) free (.commit u ⟨salt, S, (hds ·)⟩))
    else pure ((none, []), s, n)
  | .reveal u S cms sealed ctx M, s => match s.committed u with
    | some (l, S', hds) => if S' = S ∧ i ∈ S.1 ∧ ctx.length < 256 then do
        let s' := { s with committed := update s.committed u none }
        let r : Option Seed × List (Note (Gs ρ W)) ← below (.request i (l, 0) free (.reveal u S cms sealed hds ctx M))
        match r with
        | (some sd, [.bind _ ct _]) => do
          let t ← Masked.tags (pairs i k) i S (fun _ => number (G := Gs ρ W) i) ct
          let t' ← Masked.tags (pairs i k) i S (number (G := Gs ρ W)) ct
          pure ((some (Masked.gated sd t', t), r.2), { s' with revealed := update s.revealed u (some (l, S, ct)) }, n)
        | _ => pure ((none, r.2), s', n)
      else pure ((none, []), s, n)
    | none => pure ((none, []), s, n)
  | .sign u sd t, s => match s.revealed u with
    | some (l, S, ct) => do
      let s' := { s with revealed := update s.revealed u none }
      let t' ← Masked.tags (pairs i k) i S (number (G := Gs ρ W)) ct
      if ∀ j ∈ S.1.erase i, t j = (t' j).take 32 then (·, s', n) <$> below (.request i (l, 0) free (.sign u sd))
      else pure ((none, []), s', n)
    | none => pure ((none, []), s, n)
def host : (x : Dealt.Call (Upper ρ W)) → State ρ W → U ρ W (x.Reply × State ρ W)
  | .s x, s => (·, s) <$> below (.s x)
  | .f y, s => (·, s) <$> below (.f y)
  | .tries, s => (·, s) <$> below .tries
  | .deal img, s => (·, s) <$> below (.deal img)
  | .load i E k, s => (fun r : Bool => (r, if r then { s with keys := update s.keys i k } else s)) <$> below (.load i E k)
  | .name gid vs, s => (·, s) <$> below (.name gid vs)
  | .request i l free x, s => (fun r => (r.1, { s with next := r.2.2, noted := update s.noted (i, l) r.2.1 })) <$>
      request i free (s.keys i) s.next x (s.noted (i, l))
end Loosen
/-- The layer plays the game after key generation with bound sessions over the game of the loose signer. -/
def loosen (ρ : Row) (W : World ρ.n) : Layer (Dealt.Input (Loosen.Gs ρ W)) (Dealt.Call.Reply (T := Loosen.Upper ρ W)) Dealt.Output
    (Dealt.Input (Loosen.Gs ρ W)) (Dealt.Call.Reply (T := Loosen.Lower ρ W)) Dealt.Output where
  σ := Loosen.State ρ W
  Z := Loosen.Cell ρ
  V z := z.2.2.Ans
  ν z := z.2.2.law
  first i := pure (i, ⟨0, 0, fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩⟩)
  host := Loosen.host
  last o _ := pure o
end Rime.BoundSessions
