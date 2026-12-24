import Rime.Estimates.Model.Signing
import Rime.Estimates.Repair.Model.Protocol
/-! # Suites 7 and 11: the steps of the signer

Sign reads the label of estimates at sid. It records each attempt that it flags and Respond records nothing, so an
attempt is released once all honest signers have set its flag, whether or not a response followed.

*Against the specification.* A call of Reveal is the approval (V14). A link holds one offer and one session, so a
Commit on the handle that the last Commit returned drops the earlier session. The adversary may open any number of
links, each with its own Offer. A request with another handle or at another stage changes nothing, as in the specification. A Reveal whose signer set or
context fails (V12) and a Respond that names more than four attempts keep the state, where (V11) uses it up. The
checks against faults are left out here, and Proof.Guarded has a signer with checks at Offer and Commit that an honest value can fail, without the test of a response against its image. -/
open Common
noncomputable section
namespace Rime.Estimates.Repair.Masked
open Classical Finset Function Shared.Games Common
open Rime.Estimates.Masked
variable {ρ : Row} {W : World ρ.n} (g : Group (setting ρ W)) (a : Share (setting ρ W))
/-- One step of a signer on a link, with the notes that it records. room says whether the caps on offers, commitments and
sessions leave room. -/
def step (room : Room) : (x : Req ρ W) → Link ρ W → Z ρ W (Option x.Rep × Link ρ W × List (Note (setting ρ W)))
  | .offer, s => if room.offer then do let u ← offer; pure (some u, { s with offer := u }, [.offer]) else pure (none, s, [])
  | .commit u salt, s => if s.offer = some u ∧ room.offer ∧ room.commit then do
      let v ← values g a u salt
      if ∀ k, (v.nonce k).isSome then do
        let u' ← offer
        pure (some (v.commit, fun k => (encodeHigh (Common.image g.A ((v.nonce k).getD 0))).wrap + v.pad k, u'),
          ⟨u', some ((u, salt), .committed)⟩, [.offer, .commit])
      else pure (none, { s with offer := none }, [.commit])
    else pure (none, s, [])
  | .reveal u S cms padded ctx M, s => match s.other with
    | some (k, .committed) => if k.1 = u ∧ a.i ∈ S.1 ∧ ctx.length < 256 then do
        let v ← values g a u k.2; let gone := (none, { s with other := none }, [])
        if cms a.i = v.commit then do
          let mu ← digest fips g.pk (format ctx M); let ct ← Masked.H (.session g.gid mu S (cms ·) padded)
          pure (if room.bind ct then (some v.sd, { s with other := some (k, .revealed ⟨S, mu, ct, cms, padded⟩) },
            [.bind S ct (format ctx M)]) else gone)
        else pure gone
      else pure (none, s, [])
    | _ => pure (none, s, [])
  | .sign u sd, s => match s.other with
    | some (k, .revealed c) => if k.1 = u then do
        let s' := { s with other := none }
        let o ← each ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)
        if ∀ j, (o j).1 = c.commits j then do
          let p ← picks g fips c (∑ j, (o j).2)
          if ∃ m, (p m).isSome then do
            let X ← Masked.H (.challenges c.ssid fun m => (p m).elim (List.replicate 48 0) (·.ctilde)); let v ← values g a u k.2
            let R := rest a.i a.E (← noise (.estimate g.sid) id a.i) c.S
            let f ← each ρ.K fun m => (p m).elim (pure false) fun x => flag R v X m x.c
            let q m := (p m).filter fun _ => f m
            pure (some f, { s with other := some (k, .flagged ⟨c.S, X, fun m => (q m).map (·.c)⟩) },
              [.answer c.ssid ((List.finRange ρ.K).filterMap fun m => (q m).map (m, ·.point))])
          else pure (none, s', [])
        else pure (none, s', [])
      else pure (none, s, [])
    | _ => pure (none, s, [])
  | .answer u want, s => match s.other with
    | some (k, .flagged f) => if k.1 = u ∧ #{m | want m} ≤ 4 then do
        let v ← values g a u k.2
        let z ← each ρ.K fun m => ((f.c m).filter fun _ => want m).elim (pure none) fun c => some <$> share a f.S v f.X m c
        pure (some z, { s with other := none }, [])
      else pure (none, s, [])
    | _ => pure (none, s, [])
variable (ρ W)
/-- The signer as a signing form. -/
abbrev signer : Signer (setting ρ W) :=
  ⟨Masked.Point ρ W, Masked.Point.Ans, Masked.Point.law, Req ρ W, Req.Rep, Link ρ W, ⟨none, none⟩, step, Released, .estimate, fun _ => id, ready⟩
end Rime.Estimates.Repair.Masked
