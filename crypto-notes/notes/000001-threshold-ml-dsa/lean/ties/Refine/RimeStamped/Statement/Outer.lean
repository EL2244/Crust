import Rime.Mldsa87.Model.Game
import Rime.Mldsa87.Proof.HashBytes.Spec
/-! # The forgery game of the stamped form

This is the game of Rime/Mldsa87/Model/Game.lean with the setting and the steps of the stamped form (suite 10). Key
generation is that file's, word for word. A process keeps one state for each step under its handle, and runs Stamped.step
on it, with digits and offsets read from streams of bytes. The adversary can also make it drop a state, as a malformed
request does. No step counts: the counts are conditions of the win. The wins are those of the inner game. If pair holds,
the output verifies under a context that 66 bytes head, and no honest party answered a session on the rest of the context
and the message. Otherwise its point is the pick of no attempt that all honest signers of a session answered. Unlike the
inner game, this one shows no secrets of failed runs, and has no other description on the same seeds. -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Model
open Classical Finset Function Shared.Games Common
open Stamped (Token Batch Link Req Answered Given)
export MaskedForm.Model (Tests Counts Face both)
variable {ρ : Row} {W : World ρ.n} {α : Type}
abbrev setting (ρ : Row) (W : World ρ.n) := Stamped.setting ρ W
abbrev signer (ρ : Row) (W : World ρ.n) := Streamed.signer ρ W

/-! ## Key generation -/
/-- A signature under a party's identity key, in one of the contexts "rime/keygen/round", "rime/keygen/certify" and
"rime/keygen/ack". The identity key pair comes from the party's seed, and rnd is given. -/
def identitySign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Y (signer ρ W) W.identity.Sig := do
  need (W.identity.sign (W.identity.gen (← H (.identity seed))).2 (context c) m.bytes rnd)
/-- What a run sends: the entry of round 1, the entry of round 2 with its signature, the entry of round 3 with the private
messages to parties of higher number, the opening of round 4 (none if the party deals no piece), and at the end the
certification with the view and the public values. -/
inductive Message (ρ : Row) (W : World ρ.n)
  | one (e : FirstEntry) | two (e : SecondEntry (setting ρ W) × W.identity.Sig) | three (e : ThirdEntry (setting ρ W)) (parcels : List (Parcel (setting ρ W)))
  | four (op : Option Seed) | certification (vw : Dig) (pub : Public (setting ρ W)) (s : Box × W.identity.Sig)
section
variable (x : Tests) (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))
/-- Round 1 of key generation for party i: it draws the run's key from 32 fresh bytes, and commits to its coin and to the
seeds that it deals to each party of higher number. The check (V1) on the description is run when the description is
named. -/
def round1 : Y (signer ρ W) (Message ρ W × Run (setting ρ W)) := do
  let pid ← H (.description p); let run ← H (.run seed pid (← OptionT.lift (sample (unif Key))))
  let rs ← H (.draw run pid .role)
  let e : FirstEntry := ⟨← H (.draw run pid .nonce), ← H (.coin pid i (← H (.dealDraw rs .coin))),
    ← (above i).mapM fun j => do H (.dealDigest pid i j (← dealSeeds rs i j))⟩
  pure (.one e, .one run rs e)
/-- Rounds 2, 3 and 4 and the certification, each on the reply to the round before, with checks (V2) to (V9). A step
returns nothing at its first failed check, and the run ends there. After the certification the run ends with the box
of the party's secret values. -/
def round : Run (setting ρ W) → Reply (setting ρ W) → Y (signer ρ W) (Message ρ W × Option (Run (setting ρ W)))
  | .one run rs mine, .one e => do
    let pid ← H (.description p)
    test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)
    if x.emptyDeals then all (parties _) fun j => all ((above j).filter (sent j · = [])) fun k => do
      test ((e j).deal j k = some (← H (.dealDigest pid j k [])))
    let vw₁ ← view pid 1 fun j => .one (e j)
    let m : SecondEntry (setting ρ W) := ⟨(W.kem.gen (← H (.draw run vw₁ .kem))).1, ← H (.dealDraw rs .coin)⟩
    let s ← identitySign seed "round" (← H (.round vw₁ 2 (number i) (← H (.entry (.two m))))) (← H (.draw run vw₁ .sig))
    pure (.two (m, s), some (.two run rs vw₁ e (m, s)))
  | .two run rs vw₁ e₁ mine, .two e => do
    let pid ← H (.description p); test (e i = mine)
    all (parties _) fun j => do test (W.identity.verify (p.keys j) (context "round")
      (← H (.round vw₁ 2 (number j) (← H (.entry (.two (e j).1))))).bytes (e j).2)
    test (∀ j, W.kem.valid (e j).1.ek)
    all (parties _) fun j => do test ((← H (.coin pid j (e j).1.coin)) = (e₁ j).coin)
    let vw₂ ← view vw₁ 2 fun j => .two (e j).1
    let (rho, sid) ← H (.rho vw₁ fun j => (e j).1.coin); let A ← expandA rho
    let E ← (dealtBy i).mapM fun C => do piece (← H (.dealDraw rs (.seed C))) sid C
    let out ← (above i).mapM fun j => do
      let (enc, key) := W.kem.enc (e j).1.ek (← H (.draw run vw₂ (.m (number j) (e j).1.ek)))
      let ps ← H (.pair key vw₂ (number i) (number j) enc); let y ← dealSeeds rs i j; let y' := hide y (← H (.pad ps))
      test (x.zeros → y = [] ∨ y' ≠ y); pure ((enc, y'), ← H (.tag ps y'), ← H (.give ps))
    let κ := (← H (.rootKey (← H (.dealDraw rs .root)))).1
    let ids ← ((above i).zip out).mapM fun (j, o) => do keyId (← H (.pairKey o.2.2)) sid i j
    let img ← if dealtBy i = [] then pure none else do
      let op ← H (.dealDraw rs (.opening vw₂)); let (head, pad) ← H (.image vw₂ i op)
      test (x.zeros → op ≠ 0 ∧ ∀ k, pad k ≠ 0)
      pure (some (head, List.zipWith Wide.xor (E.map fun y => Wide.of (image A y.2)) (List.ofFn pad)))
    let m : ThirdEntry (setting ρ W) := ⟨out.map (·.2.1), ← keyId κ sid i i, ids, none, img⟩
    pure (.three m (out.map (·.1)),
      some (.three run rs vw₁ vw₂ e₁ rho sid (fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0) m))
  | .three run rs vw₁ vw₂ e₁ rho sid upper mine, .three e parcel => do
    let pid ← H (.description p)
    test (e i = mine ∧ (∀ j ∈ below i, (parcel j).2.length = (sent j i).length) ∧ ∀ j, (e j).tags.length = (above j).length ∧
      Listed j (e j).pairIds (e j).sessionKey ∧ (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)
    let dk := (W.kem.gen (← H (.draw run vw₁ .kem))).2
    let got ← (below i).mapM fun j => do
      let ps ← H (.pair (W.kem.dec dk (parcel j).1) vw₂ (number j) (number i) (parcel j).1)
      test ((e j).tags[(above j).idxOf i]? = some (← H (.tag ps (parcel j).2)))
      let y := hide (parcel j).2 (← H (.pad ps))
      test ((e₁ j).deal j i = some (← H (.dealDigest pid j i y))); pure (y, ← H (.give ps))
    let vw₃ ← view vw₂ 3 fun j => .three (e j)
    let op ← if dealtBy i = [] then pure none else some <$> H (.dealDraw rs (.opening vw₂))
    pure (.four op, some (.four run rs vw₂ vw₃ rho sid e (fun j => (got[j.val]?.map (·.2)).getD (upper j))
      (fun j => (got[j.val]?.map (·.1)).getD []) op))
  | .four run rs vw₂ vw₃ rho sid e₃ ps got mine, .four e => do
    test (e i = mine ∧ ∀ j, (e j).isSome ↔ dealtBy j ≠ [])
    let pads ← (parties _).mapM fun j => (e j).elim (pure []) fun op => do
      let (head, pad) ← H (.image vw₂ j op); test ((e₃ j).images.map (·.1) = some head); pure (List.ofFn pad)
    let im (C : PieceSet (setting ρ W)) : Option (Vec 8 Fq) := do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← pads[j.val]?)[k]?))
    test (∀ C, (im C).isSome)
    let pub : Public (setting ρ W) := ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (im C).getD 0⟩
    let vw₄ ← view vw₃ 4 fun j => .four (e j)
    let gid ← H (.group (← H (.description p)) vw₄ (← H (.publicValues pub)))
    let κ ← (others i).mapM fun j => H (.pairKey (ps j))
    let sp ← (held i).mapM fun C => match dealer C with
      | some j => if j = i then H (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
      | none => failure
    let sec := flat ((← H (.dealDraw rs .root)) :: κ ++ sp)
    let mac ← H (G := setting ρ W) (.mac seed gid (number i) sec); let b : Box := (xorBytes sec (← H (.box seed mac)).bytes, mac)
    discard (load pub i (keys (← unbox seed gid (number i) b))); test (x.zeros → b.1 ≠ sec)
    pure (.certification vw₄ pub (b, ← identitySign seed "certify" (← H (.certify gid (number i) b)) (← H (.draw run vw₄ .sig))), none)
  | _, _ => failure
end

/-! ## Sessions -/
/-- What a process keeps under its handles: an offer, a commitment, and a commitment with its batch. -/
structure Store (ρ : Row) (W : World ρ.n) where
  (offered : Dig → Bool) (drawn : Dig → Option (Token ρ W)) (bound : Dig → Option (Token ρ W × Batch ρ))
/-- The store after a step on the states under the handle u, which left the link l. -/
def Store.put (s : Store ρ W) (u : Dig) (l : Link ρ W) : Store ρ W where
  offered := l.offer.elim s.offered fun o => update s.offered o true
  drawn := match l.other with | some (k, none) => update s.drawn u k | _ => s.drawn
  bound := match l.other with | some (k, some c) => update s.bound u (some (k, c)) | _ => s.bound
/-- The state that a request takes, as a link, and the store without it. -/
def Store.take (s : Store ρ W) : Req ρ W → Dig × Link ρ W × Store ρ W
  | .offer => (0, ⟨none, none⟩, s)
  | .commit u .. => (u, ⟨if s.offered u then some u else none, none⟩, { s with offered := update s.offered u false })
  | .bind u .. => (u, ⟨none, (s.drawn u).map (·, none)⟩, { s with drawn := update s.drawn u none })
  | .sign u .. => (u, ⟨none, (s.bound u).map fun y => (y.1, some y.2)⟩, { s with bound := update s.bound u none })
/-- The store without the offer (step 0), the commitment (1) or the batch (2) under the handle u. -/
def Store.drop (s : Store ρ W) (u : Dig) : ℕ → Store ρ W
  | 0 => { s with offered := update s.offered u false } | 1 => { s with drawn := update s.drawn u none }
  | _ => { s with bound := update s.bound u none }
def session (g : Group (setting ρ W)) (a : Share (setting ρ W)) (y : Req ρ W) (s : Store ρ W) :
    Prog (Ask (setting ρ W) (Stamped.Point ρ W)) (Ask.Reply Streamed.Ans) (Option y.Rep × Store ρ W × List (Note (setting ρ W))) :=
  (fun r => (r.1, (s.take y).2.2.put (s.take y).1 r.2.1, r.2.2)) <$> (signer ρ W).step g a ⟨true, true, fun _ => true⟩ y (s.take y).2.1

/-! ## The game -/
inductive Move (ρ : Row) (W : World ρ.n)
  | name (p : Description (setting ρ W)) | start (i : Fin ρ.n) | deliver (m : ℕ) (r : Reply (setting ρ W))
  | recover (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) | ack (i : Fin ρ.n) (gid : Dig) | request (m : ℕ) (y : Req ρ W)
  | drop (m step : ℕ) (u : Dig)
abbrev Move.Reply : Move ρ W → Type
  | name _ | drop .. => Unit | start _ | deliver .. => Option (Message ρ W) | recover .. => Bool | ack .. => Option W.identity.Sig
  | request _ y => Option y.Rep
abbrev Keys (ρ : Row) (W : World ρ.n) := Fin ρ.n → Option W.identity.VK
abbrev Log (ρ : Row) (W : World ρ.n) := List (Dig × Fin ρ.n × Note (setting ρ W))
structure State (ρ : Row) (W : World ρ.n) where
  (seed : Fin ρ.n → Key) (vk : Keys ρ W) (description : Option (Description (setting ρ W))) (runs : List (Fin ρ.n × Option (Run (setting ρ W))))
  (processes : List (Group (setting ρ W) × Held (setting ρ W))) (kept : ℕ → Store ρ W) (log : Log ρ W)
def setup : X (signer ρ W) (Keys ρ W × State ρ W) := do
  let seed ← sample (unif (Fin ρ.n → Key))
  let xi ← each ρ.n fun j => if j ∉ W.C then (H (T := signer ρ W) (.identity (seed j))).run else pure none
  let vk := fun j => (xi j).map fun y => (W.identity.gen y).1
  pure (vk, ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩)
variable (x : Tests)
def answer : (y : Move ρ W) → State ρ W → X (signer ρ W) (y.Reply × State ρ W)
  | .name p, s => pure ((), if s.description = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ W.C, s.vk j = some (p.keys j)
      then { s with description := p } else s)
  | .start j, s => match s.description with
    | some p => if j ∉ W.C then
        (round1 p (s.seed j) j).run >>= fun o => pure (o.map (·.1), { s with runs := s.runs ++ [(j, o.map (·.2))] })
      else pure (none, s)
    | none => pure (none, s)
  | .deliver m r, s => match s.description, s.runs[m]? with
    | some p, some (j, some a) =>
      (round x p (s.seed j) j a r).run >>= fun o => pure (o.map (·.1), { s with runs := s.runs.set m (j, o.bind (·.2)) })
    | _, _ => pure (none, s)
  | .recover j r, s => match s.description with
    | some p => if j ∉ W.C then
        (recover p (s.seed j) j r).run >>= fun o => pure (o.isSome, { s with processes := s.processes ++ o.toList })
      else pure (false, s)
    | none => pure (false, s)
  | .ack j gid, s => if j ∉ W.C then do
      let rnd ← sample (unif Key); (·, s) <$> (identitySign (s.seed j) "ack" gid rnd).run
    else pure (none, s)
  | .request m y, s => match s.processes[m]? with
    | some (g, a) => (fun r => (r.1, { s with kept := update s.kept m r.2.1, log := r.2.2.map (g.gid, a.i, ·) ++ s.log }))
        <$> (session g a.toShare y (s.kept m)).via (a.answer (T := signer ρ W))
    | none => pure (none, s)
  | .drop m step u, s => pure ((), { s with kept := update s.kept m ((s.kept m).drop u step) })
/-- The run kept the counts. If least holds, some honest party made at most qG runs; otherwise the party h did. -/
def Within (k : Counts) (least : Prop) (s : State ρ W) : Prop :=
  s.runs.length ≤ k.qRun ∧ (∃ j ∉ W.C, (least ∨ j = W.h) ∧ s.runs.countP (·.1 = j) ≤ k.qG) ∧
  s.log.countP (·.2.2 matches .offer) ≤ k.qOff ∧ ∀ gid,
    (under (G := setting ρ W) s.log gid).countP (·.2 matches .commit) ≤ k.qC ∧ #(sessionIds (under (G := setting ρ W) s.log gid)) ≤ k.qS
/-- What the adversary hands in: recovery data, a context with the stamp at its head, a message and a signature. -/
structure Output (ρ : Row) (W : World ρ.n) where (recoveryData : RecoveryData (setting ρ W)) (ctx msg sig : Bytes)
def final (k : Counts) (least : Prop) (pair : Bool) (f : Output ρ W) (s : State ρ W) : X (signer ρ W) Bool :=
  s.description.elim (pure false) fun p => do
    (← (check p f.recoveryData).run).elim (pure false) fun g => do
      let l := under (G := setting ρ W) s.log g.gid
      let a ← pointOf (fun y => call (Ora.f y)) g.pk (format f.ctx f.msg) f.sig
      pure (decide (f.ctx.length < 256 ∧ (∃ y ∈ a, if pair then 66 ≤ f.ctx.length ∧ ¬ Answered l (f.ctx.drop 66) f.msg
        else ¬ Given l (format f.ctx f.msg) y) ∧ Within k least s))
variable (Φ : Face (signer ρ W))
abbrev Replies := Two Φ.Rep (Move.Reply (ρ := ρ) (W := W))
abbrev Player (α : Type) := Keys ρ W → Prog (Φ.O ⊕ Move ρ W) (Replies Φ) α
def host : (y : Φ.O ⊕ Move ρ W) → State ρ W → Prog Φ.Z Φ.V (Replies Φ y × State ρ W)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (answer x y s).via Φ.text
def game (k : Counts) (least : Prop) (pair : Bool) : Game (Keys ρ W) (Replies Φ) (Output ρ W) :=
  .on Φ.ν (setup.via Φ.text) (host x Φ) fun f s => (final k least pair f s).via Φ.text
def chance (k : Counts) (least : Prop) (pair : Bool) (A : Player Φ (Output ρ W)) : ℝ := (game x Φ k least pair).chance A
end Rime.Mldsa87.StampedTie.Model
