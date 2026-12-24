import Potluck.Spec.StaticReduction
import Potluck.Threshold.Defs
/-! The intermediate games of the static proof, and its three hops. -/
namespace Faest.Static
open Prog hiding pure bind
open Group (Sid Coins Request lazily)
open Thr (ex val WinsMid WinsCore)
variable {G : Group} (E : Setup G)

/-- Game 1: the key check passes exactly when the corrupt inputs change nothing, and then yields `k`. -/
def oracles1 (k : G.C.Key) (pk : PK G.C.P) (lbl : G.C.Mu) (share : G.Party → G.Triple) :
    (q : Call G) → State G → Prog (PrfSig G) ((Api G).R q × State G)
  | .check first shares, s =>
    if ¬ first.toList.Nodup then pure (none, s)
    else if G.sharesOk share ⟨[], first, []⟩ E.corrupt shares then pure (some 0, { s with checks := s.checks ++ [some k] })
    else do pure (some (← GF.random), { s with checks := s.checks ++ [none] })
  | q, s => oracles E k pk lbl share q s

/-- Game 2: a trusted party holds the presignatures and the MAC keys. -/
def office (k : G.C.Key) (pk : PK G.C.P) : (q : TicketQ G) → Thr.Core G → Prog G.C.O ((TicketApi G).R q × Thr.Core G)
  | .ro q, s => .query q fun r => pure (r, s)
  | .sign msg rho, s => do
    let σ ← G.C.sign' k pk msg rho
    pure (σ, { s with base.signed := (msg, σ) :: s.base.signed })
  | .presign sid given, s =>
    if (s.base.sessions.lookup sid).isSome then pure (none, s) else do
    let pre ← G.C.freshPresig k pk
    let fresh ← vec G.randomCoins G.n
    pure (some pre.pub, { s with base.sessions := (sid, pre, E.merge sid fresh given) :: s.base.sessions })
  | .ticket sid msg mu, s =>
    match s.base.sessions.lookup sid with
    | none => pure (G.zeros, s)
    | some e => pure (G.eval (G.ticket e.1.a e.2) mu, { s with released := (sid, msg, mu) :: s.released })
  | .redeem sid i mu a m, s =>
    match s.base.sessions.lookup sid with
    | none => pure (none, s)
    | some e =>
      if (i ∈ sid.signers ∧ i ∉ E.corrupt) ∧ m = G.mac e.2[i] a mu then do
        let found ← G.C.challenge e.1.pub.ch2 a mu
        pure (some (found.map fun c => (c, visible G c.1 (G.nodesOf e.1))), s)
      else pure (none, s)

def TicketQ.isRedeem : TicketQ G → Bool | .redeem .. => true | _ => false

/-- Hop 1 (`Key.lean`). -/
def KeyHop : Prop := ∀ {α : Type} (H : Query → G.C.Ans) (k : G.C.Key) (pk lbl)
  (A : (G.Party → Option G.Triple) → Prog (Api G) α) (n : Nat), (∀ l, (A l).AtMost Call.isCheck n) →
  ∀ F : α × State G → Rat, (∀ r, 0 ≤ F r) → (∀ r, F r ≤ 1) →
  (G.deal ⟨k⟩).expect (fun share => ex H (withRandom ((A (E.leak share)).simulate (oracles E k pk lbl share) {})) F) ≤
    (G.deal 0).expect (fun share => ex H (withRandom ((A (E.leak share)).simulate (oracles1 E k pk lbl share) {})) F)
      + 3 * (n : Rat) / 2 ^ G.C.P.lam

/-- Hop 2 (`Outer.lean`). -/
def OuterHop : Prop := ∀ {α : Type} (H : Query → G.C.Ans) (k pk lbl share) (A : Prog (Api G) α) (W : α → G.C.Signed → Prop),
  ex H (withRandom (A.simulate (oracles1 E k pk lbl share) {}))
      (fun r => ind (WinsMid pk H ⟨E.corrupt, r.2.sessions, r.2.signed⟩ r.2.votes (W r.1))) ≤
    ex H ((A.simulate (outer E pk share) {}).simulate (office E k pk) {}) fun r => ind (WinsCore pk H r.2 (W r.1.1))

/-- Hop 3 (`Inner.lean`). -/
def InnerHop : Prop := ∀ {α : Type} (H : Query → G.C.Ans) (k pk) (B : Prog (TicketApi G) α) (n : Nat),
  B.AtMost TicketQ.isRedeem n → ∀ W : α → G.C.Signed → Prop,
  ex H (B.simulate (office E k pk) {}) (fun r => ind (WinsCore pk H r.2 (W r.1))) ≤
    ex H ((B.simulate (inner E pk) {}).simulate (G.C.preOracles k pk) {}) (fun r => ind (W r.1.1 r.2.signed))
      + (n : Rat) / 2 ^ G.C.P.lam

end Faest.Static
