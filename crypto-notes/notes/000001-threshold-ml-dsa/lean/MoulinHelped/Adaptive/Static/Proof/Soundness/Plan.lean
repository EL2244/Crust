-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.Plan`.
import Moulin.Proof.Majority.Stop.Reach
import MoulinHelped.Adaptive.Static.Proof.Packed.StopDefs
open Common MoulinMajority MoulinMajority.Check MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
open MoulinMajority.Check (Sums)
open MoulinMajority.Check.Stop (reach)
open scoped ENNReal
variable {G : Setup} {α : Type}
variable (ρ : Task G → Plan) (w : World G)

def Stop.Lose : Prop := ∃ (c : ℕ) (a : PrepRun G) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (r : Broadcast G)
  (l : Party G → Vals) (κ : PrepResult G), w.runs[c]? = some a ∧ a.wait = some k ∧ k r l = .done κ ∧
  (∃ p, a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr (k r l))) ∧ 2 ≤ a.transcript.past.length ∧
  (∀ I ∈ a.transcript.sid, w.committed.lookup I = none) ∧ ¬ w.Sound ρ ⟨a.transcript.task, r :: a.transcript.past⟩

def World.dealtP (d : Transcript G) : Dealt := fun b n => (w.dealt ρ d b n).1
def World.coinP (d : Transcript G) (v : ℕ) : Kp := (ρ d.task).coin (w.dealtP ρ d) v
def World.coinQ (d : Transcript G) : Kq := (wide (w.dealt ρ d false)).2
def World.err (d : Transcript G) (b : Bool) (j : Party G) : Vals :=
  w.points ρ d b j - MoulinMajority.through G.point (d.task.core b) (w.points ρ d b) (G.point j)
def Plan.weighs (P : Plan) (t : Task G) (b : Bool) : ℕ × ℕ := if b then (P.kept, P.keptModQ) else ((P.count t false).1 - 8, 0)
def World.FitP (d : Transcript G) : Prop := ∀ b, ∀ j ∈ d.task.dealtTo b, j ∉ G.corrupt → ∀ n, (w.err ρ d b j n).1 = 0
def World.FitQ (d : Transcript G) : Prop := ∀ j ∈ d.task.dealtTo true, j ∉ G.corrupt → ∀ n, (w.err ρ d true j n).2 = 0
def World.rootsP (d : Transcript G) : Finset Kp := {r | ∀ b, ∀ j ∈ d.task.dealtTo b, j ∉ G.corrupt →
  (wide (fitSum ((ρ d.task).weighs d.task b) (r, 0) (w.err ρ d b j))).1 = 0}
def World.rootsQ (d : Transcript G) : Finset Kq := {r | ∀ j ∈ d.task.dealtTo true, j ∉ G.corrupt →
  (wide (fitSum ((ρ d.task).weighs d.task true) (0, r) (w.err ρ d true j))).2 = 0}
def Stop.heard (a : PrepRun G) : Option (List OpenedRelation × List (Broadcast G)) := if a.transcript.task.slots = 0 then ((ρ a.transcript.task).trace a.transcript).map (·.2)
  else if 11 ≤ a.transcript.past.length then some ([], a.transcript.past.reverse.drop 11) else none
def Stop.coinSeen (t : Task G) (γ : List (Broadcast G)) (n : ℕ) : Kp × Kq :=
  ((γ[n]?).bind fun r => fit G.point t.dealers.toFinset t.f r.list).elim 0 fun c => wide (c 0)
def Stop.sumsSeen (γ : List (Broadcast G)) (n : ℕ) : Sums := fun m => (wide (skip (8 * m.val, 0) ((γ[n]?).elim 0 (·.sum)))).1
def World.badP (d : Transcript G) (l : List OpenedRelation) (γ : List (Broadcast G)) : ℕ → Finset Kp
  | 0 => if w.FitP ρ d then (ρ d.task).Bad0 (w.dealtP ρ d) l else w.rootsP ρ d
  | 1 => (ρ d.task).Bad1 (w.dealtP ρ d) l (Stop.coinSeen d.task γ 0).1 (Stop.sumsSeen γ 1)
  | _ => (ρ d.task).Bad2 (w.dealtP ρ d) l (Stop.coinSeen d.task γ 0).1 (Stop.sumsSeen γ 1) (Stop.coinSeen d.task γ 2).1 (Stop.sumsSeen γ 3)
def World.badQ (d : Transcript G) : Finset Kq := if w.FitQ ρ d then ∅ else w.rootsQ ρ d
def Stop.place (v : ℕ) : ℕ := if v < 3 then 2 * v else 0
def World.BadAt (v : ℕ) (a : PrepRun G) : Prop := ∃ y ∈ Stop.heard ρ a,
  if a.transcript.task.slots ≠ 0 then Halt.Bad a.transcript.task (w.pointsK a.transcript) a.transcript.reply v else if v < 3 then w.coinP ρ a.transcript v ∈ w.badP ρ a.transcript y.1 y.2 v else w.coinQ ρ a.transcript ∈ w.badQ ρ a.transcript

def Task.listers (t : Task G) : List (Party G) := if t.slots = 0 then t.dealers else Packed.dealtTo t true
def World.Lister (I : SessionId G) (v : ℕ) (a : PrepRun G) : Prop := I.1.receivers = ∅ ∧ a ∈ w.runs ∧ a.transcript.sid = some I ∧
  a.party ∈ I.1.listers ∧ a.party ∉ G.corrupt ∧ ∃ y ∈ Stop.heard ρ a, Stop.place v ≤ y.2.length
def World.DeadAt (I : SessionId G) : Prop := ∃ a ∈ w.runs, a.transcript.sid = some I ∧ (a.wait.isNone ∧ ¬ a.Locked ∨
  a.transcript.task.receivers = ∅ ∧ ∃ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party ∧ a.own.1.named j ≠ none)
def World.Safe (I : SessionId G) (v : ℕ) : Prop := w.DeadAt I ∨ ∃ a, w.Lister ρ I v a ∧ ¬ w.BadAt ρ v a
def World.Hit (I : SessionId G) (v : ℕ) : Prop := (∃ a, w.Lister ρ I v a) ∧ ¬ w.Safe ρ I v
def World.ridAt (k : ℕ) : Option (SessionId G) := (w.tables.reverse[k]?).map (·.1)
def World.bump (I : SessionId G) (D : Table G) : World G := { w with tables := w.tables.map fun y => if y.1 = I then (y.1, y.2 + D) else y }
def Stop.spike (P : Plan) (v : ℕ) (x : Kp × Kq) : Vals := fun n =>
  if v < 3 then (if P.signs + P.masks + 8 * v ≤ n then (narrow (x.1, 0) (n - (P.signs + P.masks + 8 * v))).1 else 0, 0)
  else (0, (narrow (0, x.2) n).2)

theorem Stop.heard_plain {a : PrepRun G} (h : a.transcript.task.slots = 0) : Stop.heard ρ a = ((ρ a.transcript.task).trace a.transcript).map (·.2) := if_pos h
theorem Stop.heard_packed {a : PrepRun G} (h : a.transcript.task.slots ≠ 0) :
    Stop.heard ρ a = if 11 ≤ a.transcript.past.length then some ([], a.transcript.past.reverse.drop 11) else none := if_neg h
theorem Task.listers_plain {t : Task G} (h : t.slots = 0) : t.listers = t.dealers := if_pos h
theorem Task.mem_listers {t : Task G} (h : t.slots ≠ 0) {j : Party G} : j ∈ t.listers ↔ j ∈ t.holders := by
  simp [Task.listers, h, Packed.dealtTo]
theorem Stop.came_packed {a : PrepRun G} (h : a.transcript.task.slots ≠ 0) {v : ℕ} :
    (∃ y ∈ Stop.heard ρ a, Stop.place v ≤ y.2.length) ↔ 11 + Stop.place v ≤ a.transcript.past.length := by
  rw [Stop.heard_packed ρ h]
  split_ifs with h11
  · simp only [Option.mem_def, Option.some.injEq, exists_eq_left', List.length_drop, List.length_reverse]; omega
  · simp only [Option.mem_def, reduceCtorEq, false_and, exists_false, false_iff]; omega
theorem World.badAt_packed {a : PrepRun G} (h : a.transcript.task.slots ≠ 0) {v : ℕ} :
    w.BadAt ρ v a ↔ 11 ≤ a.transcript.past.length ∧ Halt.Bad a.transcript.task (w.pointsK a.transcript) a.transcript.reply v := by
  rw [World.BadAt, Stop.heard_packed ρ h]
  split_ifs with h11 <;> simp [h11]

def Stop.Same : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (x : Move G) (z : World G × U.σ),
  G.Ok → Fitting ρ → z.1.Sane ρ → ¬ Stop.Lose ρ z.1 → step ρ (mode' ρ U false aim 0) x z = step ρ (mode' ρ U true aim 0) x z
def Stop.Chain : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (w : World G), G.Ok → Fitting ρ → w.Sane ρ → Stop.Lose ρ w →
  ∃ k < G.maxRuns, ∃ I ∈ w.ridAt k, ∃ v < 4, w.Hit ρ I v
def Stop.Rare : Prop := ∀ (G : Setup) (α : Type) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (k : ℕ)
  (A : Prog (Move G) Move.Reply α) (s : U.σ), G.Ok → Fitting ρ →
  reach (step ρ (mode' ρ U true aim 0)) (fun z => ∃ I ∈ z.1.ridAt k, ∃ v < 4, z.1.Hit ρ I v) A (.empty, s) ≤
    .ofReal (2 ^ (-329.2 : ℝ))

theorem Stop.stops_of (keeps : Keeps) (same : Stop.Same) (chain : Stop.Chain) (rare : Stop.Rare) : CheckSound := by
  intro G α ρ U pay A s hG hρ hp aim
  have hK := keeps G ρ hG hρ
  have keep : ∀ (x : Move G) (z : World G × U.σ), z.1.Sane ρ →
      ∀ r ∈ (step ρ (mode' ρ U true aim 0) x z).support, r.2.1.Sane ρ :=
    fun x z hz r hr => hK.2.1 x z.1 (r.1, r.2.1) hz (hK.2.2 U _ x z r hr)
  unfold worth
  refine (Stop.val_le_reach (Inv := fun z : World G × U.σ => z.1.Sane ρ)
    (B := fun z => Stop.Lose ρ z.1) (fun a z => hp.most a z.2) keep (fun x z hz h => same G ρ U aim x z hG hρ hz h) A
    (.empty, s) hK.1).trans (add_le_add le_rfl ?_)
  refine (Stop.reach_mono
    (B' := fun z => ∃ k ∈ range G.maxRuns, ∃ I ∈ z.1.ridAt k, ∃ v < 4, z.1.Hit ρ I v) keep (fun z hz h => ?_) A (.empty, s)
    hK.1).trans ((Stop.reach_sum (range G.maxRuns)
      (fun k (z : World G × U.σ) => ∃ I ∈ z.1.ridAt k, ∃ v < 4, z.1.Hit ρ I v) A _).trans ?_)
  · obtain ⟨k, hk, e⟩ := chain G ρ z.1 hG hρ hz h
    exact ⟨k, mem_range.2 hk, e⟩
  · refine (sum_le_card_nsmul _ _ _ fun k _ => rare G α ρ U aim k A s hG hρ).trans_eq ?_
    rw [card_range, nsmul_eq_mul]
end MoulinHelped.Adaptive
