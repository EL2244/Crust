import MoulinMajority.Adaptive.Proof.Plan
import MoulinMajority.Adaptive.Static.Proof.FlowStageDefs
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandStep
/-! # A resharing that splits a key: the definitions

The game with falls at a fixed table is written out move by move. A ledger holds, for each session past its commit point, the outputs
of its parties and the length of its transcript at that point. A hit is the move at which the first old party outside a given set lists
its share of the coin, if that coin is a root of the error of the dealt shares. -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
variable {G : Setup} {β τ : Type} (g : Oracles)

/-! ## The moves, written out -/
def openOf (s : State G) (c : ℕ) (ts : List ℕ) (msg : Bytes) : (Response G × List (Party G × Task G × ℕ)) × State G :=
  match s.runs[c]? with
  | some a => match a.result with
    | some (some pool) => if ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, pool.image τ ≠ none then
        let y := State.ends g { s with runs := s.runs.set c (a.left pool ts) ++ [a.wave ts msg] } s.runs.length (a.wave ts msg)
          (noPool (signing a.transcript.task a.party pool ts msg))
        ((y.1, [(a.party, a.transcript.task, ts.length)]), y.2)
      else ((.quiet, []), s)
    | _ => ((.quiet, []), s)
  | none => ((.quiet, []), s)
def enterOf (e : Entry G) (s : State G) (u : Vals) : Response G × State G := (s.add (e.run s u)).ends g s.runs.length (e.run s u) e.flow
def wideLaw (e : Entry G) : PMF Vals := match e.transcript.task with | .keygen _ => fixed g drawWideMask | _ => pure 0
def passed (w : World G) (I : SessionId G) : World G := if (w.committed.lookup I).isSome then w else w.with I 0
def landed (z : Stand G) (w : World G) (c : ℕ) (a : PrepRun G) : PreCommit G (PrepResult G) → PMF (Response G × Stand G) :=
  letI := Bad.of z.fallen; fun
  | .send s k => pure (.sent (s.body (w.own a)), { z with w := w.flown c a s k })
  | .done κ => let a' : PrepRun G := { a with result := some κ }; let w₁ : World G := { w with runs := w.runs.set c a' }
    a.transcript.sid.elim (pure (.quiet, { z with w := w₁ })) fun I => let e := (passed w₁ I).entryAt I a' κ
      (wideLaw g e).map fun u => ((enterOf g e z.s u).1, { z with w := passed w₁ I, s := (enterOf g e z.s u).2 })
  | _ => pure (.quiet, { z with w := { w with runs := w.runs.set c a } })
def dithers (a : PrepRun G) : PMF (ℕ → Pair) := if Draws a then nth <$> each 64 fun _ => dither a.transcript.task.roundingRow else pure a.own.2
def Begins (z : Stand G) (j : Party G) (t : Task G) : Prop :=
  t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ z.fallen ∧ z.w.runs.length < G.maxRuns ∧ (z.s.share t j).isSome
def stopped (z : Stand G) (c : ℕ) (a : PrepRun G) : Stand G := { z with w := { z.w with runs := z.w.runs.set c { a with wait := none } } }
def plays (z : Stand G) : (x : Act G) → PMF (x.Reply × Stand G) := letI := Bad.of z.fallen; fun
  | .fall j => pure (if z.May j then (some (z.history j), z.without j) else (none, z))
  | .move (.start j t) => pure (if Begins z j t then (.sent {}, { z with w := z.w.begun Task.plan j t }) else (.quiet, z))
  | .move .look => pure ((z.w.tags, z.w.runs.length), z)
  | .move (.abort c) => pure (match z.w.runs[c]? with
    | none => (.quiet, z)
    | some a => (if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then
        .disclosed (z.w.own a).streams a.own.2 else .quiet, stopped z c a))
  | .move (.reply c r p) => match z.w.runs[c]?, z.w.hears c r (z.names c p) with
    | some a, some (.inr k) => (z.w.draw ⟨a.transcript.task, r :: a.transcript.past⟩).bind fun w => (dithers a).bind fun v =>
        landed g z w c (heard a r (z.names c p) v) k
    | some a, some (.inl x) => pure (x, stopped z c a)
    | _, _ => pure (.quiet, z)
  | .move (.online (.ora y)) => pure (g y, z)
  | .move (.online .look) => pure ((z.s.tags, z.s.runs.map (·.log.head?.elim .other (·.1.step)), z.s.stored.map fun y => (y.1, y.2.1)), z)
  | .move (.online (.next c r p)) => pure ((nextOf g z.s c r p).1, { z with s := (nextOf g z.s c r p).2 })
  | .move (.online (.sign c ts msg)) =>
    pure ((openOf g z.s c ts msg).1.1, { z with s := (openOf g z.s c ts msg).2, opened := z.opened ++ (openOf g z.s c ts msg).1.2 })
/-- The states that one move can reach. -/
inductive Went (z : Stand G) : Stand G → Prop
  | same : Went z z
  | fall (j) : z.May j → Went z (z.without j)
  | start (j t) : Begins z j t → Went z { z with w := z.w.begun Task.plan j t }
  | stop (c a) : z.w.runs[c]? = some a → Went z (stopped z c a)
  | reply (c r p a k w v y) : z.w.runs[c]? = some a → @World.hears (Bad.of z.fallen) G z.w c r (z.names c p) = some (.inr k) →
      w ∈ (z.w.draw ⟨a.transcript.task, r :: a.transcript.past⟩).support → v ∈ (dithers a).support →
      y ∈ (landed g z w c (@heard (Bad.of z.fallen) G a r (z.names c p) v) k).support → Went z y.2
  | next (c r p) : Went z { z with s := (@nextOf (Bad.of z.fallen) G g z.s c r p).2 }
  | sign (c ts msg) : Went z { z with s := (openOf g z.s c ts msg).2, opened := z.opened ++ (openOf g z.s c ts msg).1.2 }

/-! ## The ledger -/
structure Ledger (G : Setup) where (cm : List (SessionId G)) (E : SessionId G → Party G → OutputShares) (L : SessionId G → ℕ)
def Ledger.init : Ledger G := ⟨[], 0, 0⟩
/-- The number of the key that session number n makes. -/
def Ledger.of (l : Ledger G) (n : ℕ) : ℕ := (l.cm.take n).countP (·.1 matches .keygen _)
/-- The outputs of a key generation lie on polynomials of degree f outside F. -/
def Ledger.Fit (l : Ledger G) (F : Finset (Party G)) (I : SessionId G) : Prop :=
  ∃ c : ℕ → OutputShares, ∀ j ∈ I.1.parties \ F, ∀ x ≠ .pad, l.E I j x = curve I.1.f (c · x) (G.point j)
def Ledger.Fits (l : Ledger G) (F : Finset (Party G)) : Prop := ∀ I ∈ l.cm, I.1 matches .keygen _ → l.Fit F I
/-- The ledger stays, or takes the session of a first commit. -/
def Grown (z : Stand G) (l : Ledger G) (z' : Stand G) (l' : Ledger G) : Prop := l' = l ∨ ∃ I ∉ l.cm, l'.cm = l.cm ++ [I] ∧
  (∀ J ≠ I, l'.E J = l.E J ∧ l'.L J = l.L J) ∧ I.1.Ok ∧ (I.1 matches .keygen _ → ¬ z.Spoils z' → l'.Fit z.fallen I) ∧
  ∀ j ∈ I.1.parties \ z.fallen, (z.s.share I.1 j).isSome
/-- The entry is that of a batch, or is the first of its party in a session of the ledger. -/
def Comes (l : Ledger G) (F : Finset (Party G)) (s : State G) (e : Entry G) : Prop := e.party ∉ F ∧ (e.transcript.task matches .batch .. ∨
  ∃ I, e.transcript.sid = some I ∧ l.cm[e.runNo]? = some I ∧ e.keyNo = l.of e.runNo ∧ e.transcript.past.length = l.L I ∧
    (I.1 matches .reshare .. → l.L I = 3) ∧ e.party ∈ I.1.parties ∪ I.1.receivers ∧ (∀ x ≠ .pad, e.out x = l.E I e.party x) ∧
    ∀ a ∈ s.runs, a.party = e.party → a.transcript.sid ≠ some I)
/-- A move as the steps after the commit point see it. -/
inductive Turn (z : Stand G) (l : Ledger G) : Stand G → Ledger G → Prop
  | quiet (z') : z'.falls = z.falls → z'.s = z.s → Turn z l z' l
  | fall (j) : z.May j → Turn z l (z.without j) l
  | next (c r p) : Turn z l { z with s := (@nextOf (Bad.of z.fallen) G g z.s c r p).2 } l
  | sign (c ts msg) : Turn z l { z with s := (openOf g z.s c ts msg).2, opened := z.opened ++ (openOf g z.s c ts msg).1.2 } l
  | enter (z' l' e u) : z'.falls = z.falls → Grown z l z' l' → Comes l' z.fallen z.s e → z'.s = (enterOf g e z.s u).2 → Turn z l z' l'

/-! ## What stored shares and tags say -/
/-- No message and no stored share of the steps reads the coin. -/
inductive Deaf : PostCommit G β → Prop
  | done (b) : Deaf (.done b)
  | fail : Deaf .fail
  | send (m k) : (∀ o e, m.body (o + Pi.single .checkCoin e) = m.body o) → (∀ r l, Deaf (k r l)) → Deaf (.send m k)
  | ask (x k) : (∀ key share, x = Ask.store key share → ∀ o e, share (o + Pi.single .checkCoin e) = share o) → (∀ y, Deaf (k y)) → Deaf (.ask x k)
/-- The share x comes from a key generation, on a sum that all parties outside F have tagged. -/
def Made (l : Ledger G) (F : Finset (Party G)) (s : State G) (x : Party G × KeyInfo × Vals) : Prop := ∃ I ρ d,
  l.cm[x.2.1.runNo]? = some I ∧ I.1 = .keygen ρ ∧ x.2.1.keyNo = l.of x.2.1.runNo ∧ x.2.1.committee = ρ ∧ x.1 ∈ I.1.parties ∧
  d.sid = some I ∧ d.past.length = l.L I + 1 ∧ (∀ h ∈ I.1.parties \ F, s.Tagged h d) ∧ x.2.2 = keyStored (d.reply (l.L I + 1)).sum (l.E I x.1)
/-- The share x comes from a resharing whose test has passed on true values of the parties outside F. -/
def Moved (l : Ledger G) (F : Finset (Party G)) (s : State G) (x : Party G × KeyInfo × Vals) : Prop := ∃ I S key ρ d,
  l.cm[x.2.1.runNo]? = some I ∧ I.1 = .reshare S key ρ ∧ x.2.1 = { key with runNo := x.2.1.runNo, committee := ρ } ∧ x.1 ∈ G.members ρ ∧
  d.sid = some I ∧ d.past.length = 4 ∧ (∀ h ∈ S \ F, s.Tagged h d) ∧ x.2.2 = handShare (d.reply 4).sum (l.E I x.1) ∧
  ∃ c u y : ℕ → Vals, let r := ResharingField.wide (c 0); let n := (2944, 1280)
    (∀ i ∈ S \ F, l.E I i .checkCoin = curve I.1.f c (G.point i) ∧ ∃ v, (i, key, v) ∈ s.stored ∧
      ResharingField.fitSum n r (cat n v (l.E I i .blind)) = curve I.1.f u (G.point i)) ∧
    (∀ i ∈ G.members ρ \ F, ResharingField.fitSum n r (l.E I i .keyMask) = curve (G.f ρ) y (G.point i)) ∧
    ResharingField.wide (u 0 - y 0) = ResharingField.wide (ResharingField.fitSum n r (d.reply 4).sum)
/-- What the other parts read of the state after the commit point. -/
structure Told (l : Ledger G) (F : Finset (Party G)) (s : State G) : Prop where
  sessions : l.cm.Nodup ∧ ∀ (n : ℕ) I, l.cm[n]? = some I → I.1.Ok ∧
    ∀ S key ρ, I.1 = .reshare S key ρ → key.runNo < n ∧ ∀ j ∈ S \ F, ∃ v, (j, key, v) ∈ s.stored
  stored : ∀ x ∈ s.stored, x.1 ∉ F → Made l F s x ∨ Moved l F s x
  tags : ∀ τ ∈ s.tags, ¬ τ.2.1.task matches .batch .. → (∃ I ∈ l.cm, τ.2.1.sid = some I) ∧
    ∀ τ' ∈ s.tags, τ'.1 = τ.1 → τ'.2.1.sid = τ.2.1.sid → τ'.2.1.past.length = τ.2.1.past.length → τ'.2.1 = τ.2.1
  hands : ∀ a ∈ s.runs, ∀ S key ρ, a.transcript.task = .reshare S key ρ → (∃ I ∈ l.cm, a.transcript.sid = some I) ∧
    (∀ p, a.result ≠ some (some p)) ∧ ∀ k ∈ a.wait, if a.transcript.past.length = 3 then
      ∃ no, k = fun r _ => noPool (handCoin a.transcript.task a.party key ρ no r.sum) else ∀ r v, Deaf (k r v)

/-! ## Roots and hits -/
def low (K : Finset (Party G)) (f : ℕ) : Finset (Party G) := ((K.sort (· ≤ ·)).take (f + 1)).toFinset
/-- The test passes on the values of the old parties K and the new parties R, although the new shares do not hold the key. -/
def Root (t : Task G) (ρ : ℕ) (K R : Finset (Party G)) (E : Party G → OutputShares) (key : Party G → Vals) (x : Vals) : Prop :=
  let top (v : Party G → Vals) := through G.point (low K t.f) v 0
  RowsAt G.point R (G.f ρ) (E · .keyMask) (top key) (top (E · .blind)) x (ResharingField.wide (top (E · .checkCoin))) ∧
    ¬ WholeAt G.point R (G.f ρ) (E · .keyMask) (top key) x
/-- What party j holds in session I. -/
def hold (z : Stand G) (I : SessionId G) (j : Party G) : PartyState G :=
  (z.w.runs.find? fun b => b.party = j ∧ b.transcript.sid = some I).elim ⟨0, 0, 0⟩ (@World.own (Bad.of z.fallen) G z.w)
def outs (z : Stand G) (I : SessionId G) (j : Party G) : OutputShares := (I.1.plan.handKept I.1).out j (hold z I j)
/-- The tag is that of a party of K on its share of the coin. -/
def Lists (I : SessionId G) (K : Finset (Party G)) (τ : Tag G) : Prop := τ.1 ∈ K ∧ τ.2.1.sid = some I ∧ τ.2.1.past.length = 4
def Opened (s : State G) (I : SessionId G) (K : Finset (Party G)) : Prop := ∃ τ ∈ s.tags, Lists I K τ
def HitAt (I : SessionId G) (D D' : Finset (Party G)) (z z' : Stand G) : Prop := ∃ S key ρ, I.1 = .reshare S key ρ ∧
  z'.fallen ∩ S ⊆ D ∧ ¬ Opened z.s I (S \ D) ∧ ∃ τ ∈ z'.s.tags, Lists I (S \ D) τ ∧
    Root I.1 ρ (S \ D) (G.members ρ \ D') (outs z' I) (fun j => (z'.s.share I.1 j).getD 0) (τ.2.1.reply 4).sum
/-- The session whose streams were drawn at place k. -/
def sessionAt (w : World G) (k : ℕ) : Option (SessionId G) := (w.tables.reverse.map (·.1))[k]?
def Hit (k : ℕ) (D D' : Finset (Party G)) (z z' : Stand G) : Prop := ∃ I ∈ sessionAt z'.w k, HitAt I D D' z z'
/-- The host with a flag for the moves of kind E. -/
def flagBy (E : Stand G → Stand G → Prop) (h : Falling G (Stand G × τ)) : Falling G ((Stand G × τ) × Bool) :=
  fun x z => (h x z.1).map fun r => (r.1, r.2, z.2 || decide (E z.1.1 r.2.1))
/-- In each resharing that is open at one of the sets D, the first sum that was tagged is no root. -/
def Unrooted (D : ℕ → Finset (Party G)) (l : Ledger G) (F : Finset (Party G)) (s : State G) : Prop :=
  ∀ I ∈ l.cm, ∀ S key ρ, I.1 = .reshare S key ρ → ∀ i < G.sets, ∀ i' < G.sets, F ∩ S ⊆ D i → F ∩ G.members ρ ⊆ D i' → Opened s I (S \ D i) →
    ∃ τ ∈ s.tags, Lists I (S \ D i) τ ∧ ∃ v : Party G → Vals, (∀ j ∈ S \ F, (j, key, v j) ∈ s.stored) ∧
      ¬ Root I.1 ρ (S \ D i) (G.members ρ \ D i') (l.E I) v (τ.2.1.reply 4).sum
/-- The sets D i run through all sets that a committee bears. -/
def Covers (D : ℕ → Finset (Party G)) : Prop := (∀ i, G.Bears (D i)) ∧
  ∀ F, G.Bears F → ∀ ρ, (G.members ρ).Nonempty → ∃ i < G.sets, G.members ρ ∩ D i = G.members ρ ∩ F
end MoulinMajority.Adaptive.Apart
