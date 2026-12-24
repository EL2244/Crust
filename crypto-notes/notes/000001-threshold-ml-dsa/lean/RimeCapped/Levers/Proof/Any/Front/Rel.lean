import RimeCapped.Levers.Proof.Any.Front.Sane
import RimeCapped.Levers.Proof.Any.Front.Below
import RimeCapped.Levers.Proof.Front.Rel
/-! # Any T of N: the relation between the direct game and the middle game

Each run of Commit has a secret: its fresh bytes, token, seeds, nonces and pads. The secrets are independent of the state of the middle game. Given them,
the holders' state is a function of that state, and the two tables agree at all cells that no secret names. -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
open RimeCapped.Any (Tag Masked)
variable {G : Sharing} {D : Draws G} {α β : Type}

/-! ## The holders' state -/
namespace Rec
variable (u : Rec G) (σ : Secret G.ρ)
/-- The seeds, nonces and pads of a run, from its secret until they show. -/
def seed : Seed := if u.passed < 2 then σ.sd else u.sd
def seed' : Seed := if u.passed < 4 then σ.sd' else u.sd'
def nonces : Fin G.ρ.K → Pair := if u.passed < 2 then σ.y else u.y
def pads : Fin G.ρ.K → G.ρ.Fine := if u.passed < 3 then σ.fine else if u.passed < 4 then u.fines σ.fine else u.fine
def made : Committed G.ρ := ⟨σ.tk, u.seed σ, u.seed' σ, u.cm, u.cm', u.pads σ, u.nonces σ⟩
def seen (S : Signers G) : Opened G := ⟨u.made σ, u.first, S, u.list, u.sums, u.last, u.pk, u.file⟩
def fill : Session G := match u.stage, u.S with
  | 1, _ => .committed (u.made σ)
  | 2, some S => .opened (u.seen σ S)
  | 3, some S => .refined ⟨u.seen σ S, u.lows, u.kept⟩
  | 4, some S => .revealed ⟨⟨u.seen σ S, u.lows, u.kept⟩, u.mu, u.live⟩
  | 5, some S => .flagged (u.seen σ S) u.ready
  | _, _ => .gone
/-- Two secrets agree on all that the record leaves hidden. -/
def Same (σ' : Secret G.ρ) : Prop := σ.fresh = σ'.fresh ∧ σ.tk = σ'.tk ∧ (u.passed < 2 → σ.sd = σ'.sd) ∧ (u.passed < 4 → σ.sd' = σ'.sd') ∧
  (1 ≤ u.passed → u.nonces σ = u.nonces σ' ∧ u.pads σ = u.pads σ')
end Rec
def St.real (t : St G) (ω : Hidden G.ρ) : State G :=
  ⟨t.key, t.gid, t.sessions.map fun u => (u.i, u.fill (ω u.run)), t.books, t.approved, t.flags⟩
def Agree (t : St G) (ω ω' : Hidden G.ρ) : Prop := ∀ u ∈ t.all, u.Same (ω u.run) (ω' u.run)

/-! ## Cells that a secret names -/
def Hides (gid : Option Dig) (σ : Secret G.ρ) (u : Rec G) : Spot G → Prop
  | .inr (.inl (.token _ _ x)) => x = σ.fresh
  | .inr (.inl (.seeds tk)) | .inr (.inl (.draw tk _ _)) => tk = σ.tk
  | .inr (.inl (.low g l x)) => gid = some g ∧ l = u.i ∧ x = σ.sd ∧ u.passed < 2
  | .inr (.inl (.high g l x)) => gid = some g ∧ l = u.i ∧ x = σ.sd' ∧ u.passed < 4
  | _ => False
/-- A cell that only holders read, or one that a secret names. -/
def Covered (t : St G) (ω : Hidden G.ρ) (z : Spot G) : Prop := (∃ d, z = sealed d) ∨ ∃ u ∈ t.all, Hides t.gid (ω u.run) u z
/-- The uses of draws that are still to come. -/
def Rec.Pending (u : Rec G) (n : Fin 3) : Prop := (u.stage = 1 ∨ u.stage = 2) ∧ n ≠ 0 ∨ (u.stage = 3 ∨ u.stage = 4) ∧ n = 2

/-! ## Digests -/
/-- The 64 bytes of a value that must not collide, and those that a new cell must avoid for a record. -/
def mark : (z : Spot G) → Val D z → Option Bytes
  | .inl _, o => some (Common.take 64 o)
  | .inr (.inl (.low ..)), v | .inr (.inl (.high ..)), v => some (List.ofFn v.1)
  | .inr (.inl (.view ..)), v | .inr (.inl (.view2 ..)), v | .inr (.inl (.view3 ..)), v | .inr (.inl (.file ..)), v => some (List.ofFn v)
  | _, _ => none
def Rec.watch (u : Rec G) : Spot G → Option Bytes
  | .inr (.inl (.low _ l _)) => if 2 ≤ u.passed then (u.S.bind (place · l)).map fun m => List.ofFn (u.list m).1 else none
  | .inr (.inl (.high _ l _)) => if 4 ≤ u.passed then (u.S.bind (place · l)).map fun m => List.ofFn (u.list m).2 else none
  | _ => none
def Clean (T : Table D) : Prop := ∀ z z' v v' m, T z = some v → T z' = some v' → mark z v = some m → mark z' v' = some m → z = z'
/-- The value v at the new cell z meets an old digest or a listed one. -/
def Hits (t : St G) (T : Table D) (z : Spot G) (v : Val D z) : Prop := ∃ m, mark z v = some m ∧
  ((∃ z' v', T z' = some v' ∧ mark z' v' = some m) ∨ ∃ u ∈ t.all, u.watch z = some m)
/-- The table gives μ for the message, and c̃ and the challenge c for a challenge input. -/
def Digests (T : Table D) (k : PK) (msg mu : Bytes) : Prop :=
  ∃ o o', T.hash k.encode = some o ∧ T.hash (Common.take 64 o ++ msg) = some o' ∧ mu = Common.take 64 o'
def Challenged (T : Table D) (input ct : Bytes) (c : Challenge) : Prop :=
  ∃ o o', T.hash input = some o ∧ ct = Common.take 48 o ∧ T.hash ct = some o' ∧ c = sampleInBall o'

/-! ## Facts that stay as the tables grow -/
variable (a : Rho × Mat) (g : Dig)
/-- The two streams of a session, in the table of the direct game. -/
def Own (σ : Secret G.ρ) (T : Table D) (u : Rec G) : Prop :=
  T.low g u.i (u.seed σ) = some (u.cm, some (lowPads a.2 u.sent (u.nonces σ))) ∧
    T.high g u.i (u.seed' σ) = some (u.cm', some (highPads a.2 u.sent (u.nonces σ) (u.pads σ)))
/-- What a session has shown, in the table of the middle game. -/
structure Shown (T : Table D) (u : Rec G) : Prop where
  opened : 2 ≤ u.passed → ∃ S, u.S = some S ∧ Viewed T g u.file S u.list u.sums u.vw ∧ T.low g u.i u.sd = some (u.cm, some (lowPads a.2 u.sent u.y))
  refined : 3 ≤ u.passed → ∀ S ∈ u.S, T.view2 u.vw u.sds u.es = some u.vw' ∧
    (∀ m, T.low g (S.at m) (u.sds m) = some ((u.list m).1, some (u.lows m))) ∧ ∀ j, ∀ k ∈ u.kept j, ∃ e, u.es j = some e ∧
      ∃ keys, T.order u.vw u.sds j = some keys ∧ offer (G.ρ.offsets u.pk u.file) (low (u.sums j) - ∑ m, u.lows m j) keys e = some (k.o, k.I)
  revealed : 4 ≤ u.passed → T.view3 u.vw' u.mu u.live = some u.last ∧ T.high g u.i u.sd' = some (u.cm', some (highPads a.2 u.sent u.y u.fine))
def Joined.Holds (T : Table D) (vw : Dig) (J : Joined G) : Prop := Viewed T g J.file J.S J.list J.sums vw ∧ (∀ j, T.order vw J.seeds j = some (J.keys j)) ∧
  ∃ pads : Fin G.ρ.T → LowPads G.ρ, (∀ m, T.low g (J.S.at m) (J.seeds m) = some ((J.list m).1, some (pads m))) ∧
    ∀ j, J.x j = low (J.sums j) - ∑ m, pads m j
/-- What Sign computes for the attempt j from the pads, up to the test. -/
def Hit (T : Table D) (u : Rec G) (pads : Fin G.ρ.T → HighPads G.ρ) (j : Fin G.ρ.K) (n : Fin G.ρ.k) (v : Option (Bytes × Bytes × Challenge)) : Prop :=
  ∀ S' ∈ u.live j, ∀ k ∈ u.kept j, let w := position k.o k.I (u.sums j - ∑ m, pad (u.lows m j) (pads m j).1) (S' - ∑ m, (pads m j).2)
    ∃ hs : Fin G.ρ.G → Bytes × Challenge, (∀ m, Challenged T (u.mu ++ w1Encode (candidate k.I w m)) (hs m).1 (hs m).2) ∧ v = chosen u.pk u.mu k.I w hs n
def Aimed.Holds (T : Table D) (X : Aimed G) : Prop := ∃ (pads : Fin G.ρ.T → HighPads G.ρ) (ns : Fin G.ρ.K → Fin G.ρ.k),
  (∀ m, T.high g (X.S.at m) (X.seeds m) = some ((X.lead.list m).2, some (pads m))) ∧
    ∀ j, T.rank X.lead.last X.seeds j = some (ns j) ∧ Hit T X.lead pads j (ns j) (X.hit j)
/-- The masks of the parties that responded are in the table, and they make up the difference between what was sent and what is owed. -/
def Masks (t : St G) (T : Table D) (vw : Dig) (j : Fin G.ρ.K) (S : Signers G) (ct : Bytes) (c : Challenge) : Prop :=
  (∀ i ∈ t.done (vw, j), ∀ l ∈ S.honest.erase i, T.mask vw j ct c i l ≠ none) ∧
    t.given (vw, j) = (fun p => Int.cast (t.owed (vw, j) p)) + ∑ i ∈ t.done (vw, j), ∑ l ∈ S.honest.erase i,
      if i < l then (T.mask vw j ct c i l).getD 0 else -(T.mask vw j ct c i l).getD 0

/-! ## The relation -/
/-- The table T of the direct game, of at most b cells, beside the table T' of the middle game. -/
structure Base (b : ℕ) (t : St G) (ω : Hidden G.ρ) (T T' : Table D) : Prop where
  same : ∀ z, ¬ Covered t ω z → T z = T' z
  blank : ∀ z, Covered t ω z → T' z = none
  apart : ∀ u ∈ t.all, ∀ v ∈ t.all, ∀ z, Hides t.gid (ω u.run) u z → Hides t.gid (ω v.run) v z → u.run = v.run
  size : Tab.size T ≤ b
  clean : Clean T
  own : ∀ g ∈ t.gid, ∀ u ∈ t.sessions, Own a g (ω u.run) T u
  shown : ∀ g ∈ t.gid, ∀ u ∈ t.sessions, Shown a g T' u
  joined : ∀ g ∈ t.gid, ∀ vw, ∀ J ∈ t.joined vw, J.Holds g T' vw
  aims : ∀ g ∈ t.gid, ∀ vw, ∀ X ∈ t.aims vw, X.Holds g T'
  unread : ∀ u ∈ t.all, ∀ n j, u.Pending n → T (cell (.draw (ω u.run).tk n j)) = none
  aimed : ∀ mu ∈ t.aimed, ∃ msg ∈ t.approved, ∃ v, t.key = some v ∧ Digests T (.of a v) msg mu
  cm : ∀ u ∈ t.sessions, ∀ v ∈ t.sessions, u.i = v.i → u.cm = v.cm → u.run = v.run
  shape : t.Shape
  begun : ∀ u ∈ t.sessions, 1 ≤ u.passed
  keyed : ∀ u ∈ t.sessions, 2 ≤ u.passed → u.pk = (a, t.key.getD 0)
/-- A view that all honest signers have opened was joined, unless one of them was lost before Refine or a digest has no preimage. -/
def Joins (t : St G) (T : Table D) : Prop := ∀ u ∈ t.sessions, 2 ≤ u.passed → ∀ S ∈ u.S,
  (∀ l ∈ S.honest, ∃ v ∈ t.sessions, v.i = l ∧ 2 ≤ v.passed ∧ v.vw = u.vw) → (t.joined u.vw).isSome ∨
    (∃ v ∈ t.sessions, v.vw = u.vw ∧ v.passed = 2 ∧ v.stage = 0) ∨ ∃ m, ∀ x p, T.low g (S.at m) x ≠ some ((u.list m).1, some p)
/-- A view that all honest signers have revealed was aimed, unless a digest has no preimage. -/
def Aims (t : St G) (T : Table D) : Prop := ∀ u ∈ t.sessions, 4 ≤ u.passed → ∀ S ∈ u.S,
  (∀ l ∈ S.honest, ∃ v ∈ t.sessions, v.i = l ∧ 4 ≤ v.passed ∧ v.last = u.last) →
    (t.aims u.last).isSome ∨ ∃ m, ∀ x p, T.high g (S.at m) x ≠ some ((u.list m).2, some p)
structure Guards (t : St G) (T : Table D) : Prop where
  opened : Joins g t T
  revealed : Aims g t T
/-- The tags in the table are those that were sent, and a mask was read only by a party that responded. -/
structure Seals (t : St G) (T : Table D) : Prop where
  tags : ∀ vw i l, T.tag vw i l = t.tags (vw, i, l)
  unread : ∀ vw j ct c i l, T (sealed (.mask vw j ct c i l)) ≠ none → i ∈ t.done (vw, j) ∨ l ∈ t.done (vw, j)
  masks : ∀ vw, ∀ X ∈ t.aims vw, ∀ j, ∀ x ∈ X.hit j, Masks t T vw j X.S x.2.1 x.2.2
structure Tabs (b : ℕ) (t : St G) (ω : Hidden G.ρ) (T T' : Table D) : Prop extends Base a b t ω T T' where
  guards : ∀ g ∈ t.gid, Guards g t T
  seals : Seals t T

/-! ## Bounds by steps -/
/-- The largest value over the tables that the relation allows. -/
def worst (b : ℕ) (t : St G) (T' : Table D) (F : State G → Table D → ℝ≥0∞) (ω : Hidden G.ρ) : ℝ≥0∞ :=
  ⨆ T, ⨆ _ : Tabs a b t ω T T', F (t.real ω) T
/-- One step: the code d of the direct game against the law q of the middle game. -/
def Matches (b b' : ℕ) (t : St G) (T' : Table D) (e : ℝ≥0∞) (d : State G → Code D (α × State G)) (q : PMF (α × St G × Table D)) : Prop :=
  ∀ F : (α × State G) × Table D → ℝ≥0∞, (∀ r, F r ≤ 1) → Nice F →
    mean (hidden D.toDraws a.2 t.count) (worst a b t T' fun s T => mean (run (d s) T) F) ≤
      mean q (fun r => mean (hidden D.toDraws a.2 r.2.1.count) (worst a b' r.2.1 r.2.2 fun s T => F ((r.1, s), T))) + e
variable (D) (key : Key G)
def StepAt (m : Move G) : Prop := ∀ t T' b Q N, t.Sane → b + cost m ≤ Q → t.count + (!m.isOracle).toNat ≤ N →
  Matches a b (b + cost m) t T' (cost m * (guess N + clash Q N) + (!m.isOracle).toNat * stale Q + t.tested m / 2 ^ 256) (Direct.answer D a key m)
    (answer D a key m (t, T'))
/-- The test of the forgery. -/
def EndAt (w : Win) : Prop := ∀ (o : Forgery) t ω T T' b Q N, b + 7 ≤ Q → t.count ≤ N → Tabs a b t ω T T' →
  mean (run (judge D a w o (t.real ω)) T) (fun r => ind r.1) ≤ mean (run (judge' D a w o t) T') (fun r => ind r.1) + 7 * clash Q N
variable {D}
/-- The end of a step on the session h with the record u. -/
def Ends (b : ℕ) (t : St G) (h : ℕ) (u : Rec G) (ω : Hidden G.ρ) (r : Option (β × State G) × Table D) (r' : Done D β) : Prop :=
  r'.1.elim (r.1 = none ∧ Tabs a b (t.lose h u) ω r.2 r'.2) fun v => r.1 = some (v.1, v.2.real ω) ∧ Tabs a b v.2 ω r.2 r'.2
/-- A value that reads only what is still hidden. -/
def Stable (Φ : Done D β → Hidden G.ρ → ℝ≥0∞) : Prop := ∀ v T ω ω', Agree v.2 ω ω' → Φ (some v, T) ω = Φ (some v, T) ω'
end RimeCapped.Levers.Any.Middle
