import Rime.BoundSessions.Model.Encoding
import Rime.BoundSessions.Model.Faces
import Rime.BoundSessions.Model.Sessions
/-! # Bound sessions: the forgery game

The game of Rime.Model.Game with two changes. Sessions run the steps of Rime.BoundSessions.Model.Signing, with tags
and gates. Rounds 3 and 4 of key generation keep the values of pairs and lock the openings, and the certification tests the lengths of the entries of round 4,
reads each opening through the listed locks and hashes each entry as the point of its bytes. All other text is that of
the plain game. Fresh bytes are uniform and no state is copied. -/
open Common
namespace Rime.BoundSessions.Model
export Rime.Model (Counts Tests setting Keys Log Output Released noTests)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Wide
export Rime.Wide (of read xor)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {α : Type}
export Rime.Model (setting Tests noTests Keys Log Counts Released Output)

/-- A signature under a party's identity key, in one of the contexts "rime/keygen/round", "rime/keygen/certify" and
"rime/keygen/ack". The identity key pair comes from the party's seed, and rnd is given. -/
def identitySign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Y (signer ρ W) W.identity.Sig := do
  need (W.identity.sign (W.identity.gen (← H (.identity seed))).2 (context c) m.bytes rnd)
variable (x : Tests) (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))
/-- Round 1 of key generation for party i: it draws the run's key from 32 fresh bytes, and commits to its coin and to the
seeds that it deals to each party of higher number. The check (V1) on the description is run when the description is
named. -/
def round1 : Y (signer ρ W) (_root_.Rime.BoundSessions.Model.Message ρ W × Run (setting ρ W)) := do
  let pid ← H (.description p); let run ← H (.run seed pid (← OptionT.lift (sample (unif Key))))
  let rs ← H (.draw run pid .role)
  let e : FirstEntry := ⟨← H (.draw run pid .nonce), ← H (.coin pid i (← H (.dealDraw rs .coin))),
    ← (above i).mapM fun j => do H (.dealDigest pid i j (← dealSeeds rs i j))⟩
  pure (.one e, .one run rs e)
/-- Rounds 2, 3 and 4 and the certification, each on the reply to the round before, with checks (V2) to (V9). Round 3
keeps the value of each pair. Round 4 locks the opening and lists the locks of the dealers below. The certification
reads each opening through the listed locks. A step returns nothing at its first failed check, and the run ends there. -/
def round : Run (setting ρ W) → Reply (setting ρ W) → Y (signer ρ W) (_root_.Rime.BoundSessions.Model.Message ρ W × Option (Run (setting ρ W)))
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
      test (x.zeros → y = [] ∨ y' ≠ y); pure ((enc, y'), ← H (.tag ps y'), ← H (.give ps), ps)
    let κ := (← H (.rootKey (← H (.dealDraw rs .root)))).1
    let ids ← ((above i).zip out).mapM fun (j, o) => do keyId (← H (.pairKey o.2.2.1)) sid i j
    let img ← if dealtBy i = [] then pure none else do
      let op ← H (.dealDraw rs (.opening vw₂)); let (head, pad) ← H (.image vw₂ i op)
      test (x.zeros → op ≠ 0 ∧ ∀ k, pad k ≠ 0)
      pure (some (head, List.zipWith Wide.xor (E.map fun y => Wide.of (Common.image A y.2)) (List.ofFn pad)))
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
      test ((e₁ j).deal j i = some (← H (.dealDigest pid j i y))); pure (y, ← H (.give ps), ps)
    let vw₃ ← view vw₂ 3 fun j => .three (e j)
    let ps (j : Party (setting ρ W)) : Dig × Dig := (got[j.val]?.map (·.2)).getD (upper j)
    let top ← if dealtBy i = [] then pure [] else do
      let op ← H (.dealDraw rs (.opening vw₂)); pure [unlock op (← (above i).mapM fun j => H (.lock (ps j).2 vw₃))]
    let low ← (dealers i).mapM fun j => H (.lock (ps j).2 vw₃)
    pure (.four (top ++ low), some (.four run rs vw₂ vw₃ rho sid e (fun j => (ps j).1)
      (fun j => (got[j.val]?.map (·.1)).getD []) (top ++ low)))
  | .four run rs vw₂ vw₃ rho sid e₃ ps got mine, .four e => do
    test (e i = mine ∧ ∀ j, (e j).length = fourLength j)
    let pads ← (parties _).mapM fun j => (openingOf e j).elim (pure []) fun op => do
      let (head, pad) ← H (.image vw₂ j op); test ((e₃ j).images.map (·.1) = some head); pure (List.ofFn pad)
    let im (C : PieceSet (setting ρ W)) : Option (Vec 6 Fq) := do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← pads[j.val]?)[k]?))
    test (∀ C, (im C).isSome)
    let pub : Public (setting ρ W) := ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (im C).getD 0⟩
    let vw₄ ← view vw₃ 4 fun j => .ofFour (e j)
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

/-- The adversary's moves other than oracle calls. name names the group description once. start starts a run of key
generation for an honest party. deliver hands a reply to a run, which the runs' numbers name in the order of their
starts. recover hands recovery data to Recover for an honest party; a success makes a new process. ack asks an honest
party to acknowledge a group identifier. request sends a session request to a process. -/
inductive Move (ρ : Row) (W : World ρ.n)
  | name (p : Description (setting ρ W)) | start (i : Fin ρ.n) | deliver (m : ℕ) (r : Reply (setting ρ W))
  | recover (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) | ack (i : Fin ρ.n) (gid : Dig) | request (m : ℕ) (y : Masked.Req ρ W)
abbrev Move.Reply : Move ρ W → Type
  | name _ => Unit | start _ | deliver .. => Option (_root_.Rime.BoundSessions.Model.Message ρ W) | recover .. => Bool | ack .. => Option W.identity.Sig
  | request _ y => Option y.Rep
/-- The game's state: all parties' seeds, the honest identity keys, the named description, the runs with their parties,
the processes with their groups and shares, the states kept under handles, and the log. -/
structure State (ρ : Row) (W : World ρ.n) where
  (seed : Fin ρ.n → Key) (vk : Keys ρ W) (description : Option (Description (setting ρ W))) (runs : List (Fin ρ.n × Option (Run (setting ρ W))))
  (processes : List (Group (setting ρ W) × Held (setting ρ W))) (kept : ℕ → Store ρ W) (log : Log ρ W)
/-- The game's first step: it draws a 32-byte seed for every party and shows the identity keys of the honest ones. -/
def setup : X (signer ρ W) (Keys ρ W × State ρ W) := do
  let seed ← sample (unif (Fin ρ.n → Key))
  let xi ← each ρ.n fun j => if j ∉ W.C then (H (T := signer ρ W) (.identity (seed j))).run else pure none
  let vk := fun j => (xi j).map fun y => (W.identity.gen y).1
  pure (vk, ⟨seed, vk, none, [], [], fun _ => .empty, []⟩)
/-- How the game answers each move. A description is accepted once, if its name has under 256 bytes, its keys are distinct
and each honest party's key stands at its place (V1). Runs, Recover and acknowledgements are refused for corrupt
parties. -/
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
/-- The run of the game kept the counts. If least holds, some honest party made at most qG runs; otherwise the party h of
the world did. -/
def Within (k : Counts) (least : Prop) (s : State ρ W) : Prop :=
  s.runs.length ≤ k.qRun ∧ (∃ j ∉ W.C, (least ∨ j = W.h) ∧ s.runs.countP (·.1 = j) ≤ k.qG) ∧
  s.log.countP (·.2.2 matches .offer) ≤ k.qOff ∧ ∀ gid,
    (under (G := setting ρ W) s.log gid).countP (·.2 matches .commit) ≤ k.qC ∧ #(sessionIds (under (G := setting ρ W) s.log gid)) ≤ k.qS
/-- The win, for an adversary that reports n calls. Check accepts the recovery data for the named description, the
signature verifies under the group's key with a context of under 256 bytes, and its challenge input μ ‖ w₁ is new: for
the weak win no honest party bound a session on the message, and otherwise the input is the pick of no released
attempt. The run kept the counts, and n is at most qH. -/
def final (k : Counts) (least : Prop) (weak : Bool) (f : Output ρ W × ℕ) (s : State ρ W) : X (signer ρ W) Bool :=
  s.description.elim (pure false) fun p => do
    (← (check p f.1.recoveryData).run).elim (pure false) fun g => do
      let l := under (G := setting ρ W) s.log g.gid; let msg := format f.1.ctx f.1.msg
      let a ← pointOf (fun y => call (Ora.f y)) g.pk msg f.1.sig
      pure (decide (f.1.ctx.length < 256 ∧ (∃ y ∈ a, if weak then ∀ j S con, (j, .bind S con msg) ∉ l else ¬ Released l y) ∧
        Within k least s ∧ f.2 ≤ k.qH))

variable (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W))
abbrev Replies := Two Φ.Rep (Move.Reply (ρ := ρ) (W := W))
/-- An adversary: given the honest identity keys, a program that calls the oracles of a face and makes moves. -/
abbrev Player (α : Type) := Keys ρ W → Prog (Φ.O ⊕ Move ρ W) (Replies Φ) α
/-- How the game answers a call: an oracle call through the face, and a move through answer. -/
def host : (y : Φ.O ⊕ Move ρ W) → State ρ W → Prog Φ.Z Φ.V (Replies Φ y × State ρ W)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (answer x y s).via Φ.text
/-- The forgery game on a face, with its checks, counts, reading of the cap on runs, and notion of win. -/
def game (k : Counts) (least : Prop) (weak : Bool) : Game (Keys ρ W) (Replies Φ) (Output ρ W × ℕ) :=
  .on Φ.ν (setup.via Φ.text) (host x Φ) fun f s => (final k least weak f s).via Φ.text
/-- The adversary with a count of its own oracle calls. -/
def tallied {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} (A : Player Φ α) : Player Φ (α × ℕ) := fun vk =>
  (A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0
/-- The chance of a win with at most qH oracle calls by the adversary. The proof in proofs/rime.md also counts honest calls. -/
def printed (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ := (game x Φ k least weak).chance (tallied A)
/-- The chance of a win with no cap on the adversary's calls. -/
def chance (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ :=
  (game x Φ k least weak).chance fun vk => (·, 0) <$> A vk
end Rime.BoundSessions.Model
