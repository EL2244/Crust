import MoulinMajority.Sealed.Identify.Proof.BatchPlan
import MoulinMajority.Live.Proof.NetworkSigns
/-! # The steps of the bound on misses over ideal channels -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Miss
open Classical Finset Common Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinMajority.Live (Pins batchAt IsBatch listFail oldPoints Unfit Atypical Typical)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α : Type}

abbrev Given' (G : Setup) := Broadcast G × (Bool → Party G → Vals)
/-- The tasks of the runs that started, the messages that runs sent in reply, and these replies with their private parts. -/
structure Rec (G : Setup) where (tasks : List (Task G) := []) (said : List (ℕ × Message G) := []) (took : List (ℕ × Given' G) := [])
def Rec.note : (x : Move G) → x.Reply → Rec G → Rec G
  | .start _ t, y, L => match (y : Response G) with | .sent _ => { L with tasks := L.tasks ++ [t] } | _ => L
  | .reply c r p, y, L => match (y : Response G) with
    | .sent b => { L with said := L.said ++ [(c, b)], took := L.took ++ [(c, r, p.received)] } | _ => L
  | _, _, L => L
def Rec.sent (L : Rec G) (c : ℕ) : List (Message G) := (L.said.filter (·.1 = c)).map (·.2)
def Rec.got (L : Rec G) (c : ℕ) : List (Given' G) := (L.took.filter (·.1 = c)).map (·.2)
/-- The replies l are those that the run answered, and the sixth one gave the shares that it holds at their places. -/
def Heard (l : List (Given' G)) (a : PrepRun G) : Prop := let n := a.log.length - 1; let t := a.transcript.task
  n ≤ l.length ∧ (l.map (·.1)).take n = a.transcript.past.reverse.take n ∧ (a.wait.isSome → l.length = n ∧ a.transcript.past.length = n) ∧
    (t.slots ≠ 0 → 6 ≤ n → ∀ j x, Packed.place t true 6 ≤ x → x < Packed.place t true 7 → a.own.1.received true j x = (l.getD 5 ({}, 0)).2 true j (x - Packed.place t true 6))
def Tracks (L : Rec G) (w : World G) : Prop := L.tasks = w.runs.map (·.transcript.task) ∧ (∀ c, w.runs.length ≤ c → L.sent c = [] ∧ L.got c = []) ∧
  ∀ c a, w.runs[c]? = some a → a.log.reverse.tail.map (·.2) <+: L.sent c ∧ (a.wait.isSome → a.log ≠ [] ∧ a.log.reverse.tail.map (·.2) = L.sent c) ∧ Heard (L.got c) a
def recorded (p : Prog (Move G) Move.Reply α) (L : Rec G) : Prog (Move G) Move.Reply (α × Rec G) :=
  p.serve (fun x L => .ask x fun y => .ret (y, L.note x y)) L
/-- The shares that the sixth reply handed to party j. -/
def handIn (L : Rec G) (d : Transcript G) (j : Party G) : Vals :=
  ((d.reply 1).nonces j).elim (fun c x => ((L.got c).getD 5 ({}, 0)).2 true j (x - Packed.place d.task true 6)) 0
/-- The public part of the nonce from the record. -/
def partIn (L : Rec G) (d : Transcript G) (told : ℕ → Option (ℕ → Fp)) (τ : ℕ) : Both Fq := let t := d.task; let r := rounded t (shownBy t told (handIn L d) τ) 0
  both (fun k => ∑ i ∈ t.rounders, ((d.reply 1).nonces i).elim
    (fun c => (((L.sent c).getD 1 {}).toCoordinator (2816 * Correct.roundingPair d τ + k)).2) 0) + (modq r.1, modq r.2)
def TagS (tag : Dig → Dig → Prop) (b : OnlineRun G) : Prop := IsBatch b.transcript.task ∧ tag (b.transcript.reply 1).sid (b.transcript.reply 2).sid
/-- AllMiss, read from the record and the state after the commit point. The transcript d lacks the last reply. -/
def Vis (g : Oracles) (L : Rec G) (s : State G) (tag : Dig → Dig → Prop) (m : Bytes) (k : ℕ) : Prop :=
  k ≤ #((s.runs.filter (TagS tag ·)).map (·.transcript.sid)).toFinset ∧ ∀ b ∈ s.runs, TagS tag b → ∃ (d : Transcript G) (told : ℕ → Option (ℕ → Fp))
    (o : Party G → OutputShares) (S key K τ : _), d.afterCommit.sid = b.transcript.sid ∧ 4 ≤ d.past.length ∧ d.task = .batch S key K ∧ Rounds d.task ∧
    (∃ j, (j, key) ∈ s.reports) ∧ (List.range 32).find? (told · ≠ none) = some τ ∧
    (∀ j ∈ d.task.signers \ G.corrupt, (∃ c, (d.reply 1).nonces j = .inl c ∧ L.tasks[c]? = some d.task ∧ d.past.reverse <+: (L.got c).map (·.1)) ∧
      (∃ u k, ∃ κ : PrepResult G, (d.task.plan.party d.task j).after d.gots = .send u k ∧ (∀ r l, k r l = .done κ) ∧ κ.revealed = told) ∧
      ∃ b' ∈ s.runs, b'.party = j ∧ b'.own.2 = o j ∧ b'.transcript.sid = b.transcript.sid) ∧
    fixed g (missCode d.task key (secretOf d.task.signers d.task.f o) (partIn L d told τ) τ m) = .pure True
def TagAt (tag : Dig → Dig → Prop) (z : World G × State G × Bool) (no : ℕ) : Prop :=
  ∃ D, Pins z.1 z.2.1 no D ∧ tag (D.base.reply 1).sid (D.base.reply 2).sid
/-- The entries of the batches that carry the tag. -/
def tagged (tag : Dig → Dig → Prop) (z : World G × State G × Bool) : List (Live.Entry G) :=
  (List.range z.1.committed.length).reverse.filterMap fun no => if TagAt tag z no then batchAt z no else none
def allFail (tag : Dig → Dig → Prop) (δ : ℝ≥0∞) (m : Bytes) (k : ℕ) (_ : α) (z : World G × State G × Bool) : X Bool :=
  if z.2.2 = false ∧ k ≤ (tagged tag z).length then listFail (Live.Entry.fails δ m) (tagged tag z) else pure false
/-- Each session that passed its commit point has a later run. -/
def Present (z : World G × State G × Bool) : Prop := ∀ no < z.1.committed.length, ∃ b ∈ z.2.1.runs, b.own.1 = no

/-- The record follows the runs in each game of the chain, and a payoff may move between the record and the runs. -/
def Records : Prop := ∀ (G : Setup) (α : Type) (U : Above G) (μ : Mode G (Laws U)) (J : St U → Prop) (F : α → St U → ℝ≥0∞) (F' : α × Rec G → St U → ℝ≥0∞)
  (p : Prog (Move G) Move.Reply α) (s : U.σ), μ.Plain → Steady μ J → J (.empty, s) →
  ((∀ a L z, J z → Tracks L z.1 → F a z ≤ F' (a, L) z) → val (step Task.plan μ) F p (.empty, s) ≤ val (step Task.plan μ) F' (recorded p {}) (.empty, s)) ∧
  ((∀ a L z, J z → Tracks L z.1 → F' (a, L) z ≤ F a z) → val (step Task.plan μ) F' (recorded p {}) (.empty, s) ≤ val (step Task.plan μ) F p (.empty, s))
def ToVis : Prop := ∀ (G : Setup) (g : Oracles) (z : St (later G g)) L tag m k, G.Ok → MoulinMajority.Reached g z → z.2.2 = false → Tracks L z.1 →
  AllMiss g (z.1, z.2.1) tag m k → Vis g L z.2.1 tag m k
def TaggedFail : Prop := ∀ (G : Setup) (α : Type) (A : Adversary G α) tag (δ : ℝ≥0∞) m k M, G.Ok → δ ≠ 0 → Law.Calls (fun _ => true) (A ()) M →
  lazy Ora.law (Live.middleGame A (allFail tag δ m k)) (fun _ => none) true ≤ (δ + oldPoints ((1024 + 35) * M + 1 + 2)) ^ k
def Presents : Prop := ∀ (G : Setup) (g : Oracles) (z : St (Live.Mid G g)), G.Ok → Live.Reached z → z.2.2 = false → Present z
def FromVis : Prop := ∀ (G : Setup) (g : Oracles) (w : World G) (s : State G) L tag m k (δ : ℝ≥0∞), G.Ok → Live.Reached (g := g) (w, s, false) → Present (w, s, false) →
  Tracks L w → ¬ s.BrokenAt g → ¬ Atypical (fun _ => Typical) w →
  (¬ ∃ x ∈ s.reports, (G.members x.2.committee).Nonempty ∧ ∃ k, s.Consistent (g (.a x.2.rho)) x.2 k ∧ Unfit δ (g (.a x.2.rho)) k) →
  Vis g L s tag m k → k ≤ (tagged tag (w, s, false)).length ∧ ∀ b ∈ tagged tag (w, s, false), fixed g (b.fails δ m) = .pure true
end MoulinMajority.Sealed.Identify.Miss
