import MoulinHelped.Adaptive.Proof.CheckDefs
import MoulinHelped.Adaptive.Proof.CheckFamiliesA
import MoulinHelped.Adaptive.Static.Proof.Programs.All
/-! # The four families of a session -/
open MoulinMajority.Check MoulinHelped.Adaptive.Packed
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {S : Spot G} {v N : ℕ}
attribute [local irreducible] instFintypeF4 instFintypeF8

section
variable [Bad] {ρ : Task G → Plan} {I : SessionId G} {shift : Vals →ₗ[Twin] Table G} {w : World G} {c : ℕ} {r : Broadcast G} {p : Private G}
  {a : PrepRun G} {s : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
  (hw : w.Sane ρ) (h0 : w.tables = []) (hc : w.runs[c]? = some a) (hp : a.transcript.past = [])
  (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) (hh : w.hears c r p = some (.inr (.send s k)))
  (key : ∀ j ∈ I.1.parties \ G.corrupt, j ≠ a.party → (heard a r p a.own.2).own.1.named j = none)
include hw h0 hc hp hI hh key
theorem first_plain (hρ : Fitting ρ) (hn : I.1.receivers = ∅) (hk : I.1.slots = 0) (hs : Stop.ShiftOk I.1 false shift) (T : Table G) (δ : Vals) :
    s.body (({ w with tables := [(I, T + shift δ)] } : World G).own (heard a r p a.own.2)) =
      s.body (({ w with tables := [(I, T)] } : World G).own (heard a r p a.own.2)) := by
  have hIt : I.1 = a.transcript.task := Stop.task_of_rid (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hI
  obtain ⟨K, e⟩ := Stop.first_reply hw hc hp hh (hIt ▸ hk)
  cases e
  have f := (hw.runs c a hc).task
  have := (Stop.shift_draw (w := w) (c := c) (K := k) hρ f.1 (hIt ▸ hk) (hIt ▸ hn) (mem_sdiff.1 f.2).2 hIt hI (by rw [h0]; rfl) (hIt ▸ key) shift hs δ T).2
  simp only [Stop.saidDraw, h0, Response.sent.injEq] at this
  exact this
theorem first_packed (hk : I.1.slots ≠ 0) (hs : Halt.KeptShift I.1 shift) {e : Vals} (he : Halt.Hidden I.1 v e) (T : Table G) :
    s.body (({ w with tables := [(I, T + shift e)] } : World G).own (heard a r p a.own.2)) =
      s.body (({ w with tables := [(I, T)] } : World G).own (heard a r p a.own.2)) := by
  have hIt : I.1 = a.transcript.task := Stop.task_of_rid (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hI
  obtain ⟨K, e'⟩ := Stop.first_step hw hc hp hh (Stop.member_packed _ _ _ (hIt ▸ hk))
  cases e'
  have f := (hw.runs c a hc).task.2
  rw [Task.new_packed (hIt ▸ hk), union_empty] at f
  have := (Stop.shift_packed (w := w) (c := c) (K := k) f hI (by rw [h0]; rfl) (hIt ▸ key) (hIt ▸ hs) (hIt ▸ he) T).2
  simp only [h0] at this
  exact this
end

theorem steps_packed [Bad] {ρ : Task G → Plan} {U : Above G} {aim : Aim G} {I : SessionId G} {X : Type} [AddCommGroup X]
    {shift : Vals →ₗ[Twin] Table G} {e : X → Vals} (hG : G.Ok) (hρ : Fitting ρ) (hk : I.1.slots ≠ 0) (hs : Halt.KeptShift I.1 shift)
    (he : ∀ δ, Halt.Hidden I.1 v (e δ))
    (few : ∀ x γ, Test I.1 γ 3 → ∃ (c : X) (B : Finset X), #B ≤ N ∧ ∀ δ, Halt.Bad I.1 (Halt.moved I.1 x (e δ)) γ v → c + δ ∈ B)
    (w : World G) (s : U.σ) (x : Move G) (hw : Stop.InFamily ρ I v (fun δ => shift (e δ)) w) :
    Stop.StepOk ρ aim I v (fun δ => shift (e δ)) N w s x := by
  have st := Halt.stopFacts.stages
  cases x with
  | start j t => exact Stop.stepOk_start w s j t hw
  | abort c => exact Stop.stepOk_stop keeps hG hρ w s c hw
  | look => exact Stop.stepOk_look w s hw
  | online y => exact Stop.stepOk_after w s y hw
  | reply c r p =>
    rcases hc : w.runs[c]? with _ | a
    · exact Stop.stepOk_reply_none w s c r p hw hc
    by_cases hr : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I
    swap
    · exact Stop.stepOk_reply_off keeps hG hρ w s c r p a hw hc hr
    by_cases hd : w.DeadAt I
    · exact Stop.stepOk_dead keeps hG hρ w s _ hw hd
    by_cases hco : Stop.Comes ρ w I v a r p
    · exact Halt.reply_first keeps st hG hρ hk hs he s hw hc hr Halt.badReads hd hco few
    · exact Halt.reply_blind keeps st hG hρ hk hs he s hw hc hr (Halt.blindFly Halt.stopFacts) hco

/-- A bound for each family gives the bound of the check. -/
theorem families (hS : S.Ok) (f : ℕ → Table G → ℝ≥0∞)
    (h : ∀ v < 4, ∀ (X : Type) [Fintype X] [AddCommGroup X] (D : X → Table G) (N : ℕ), S.Family v D N → ∀ T, ∑ δ, f v (T + D δ) ≤ N) :
    ∑ v ∈ range 4, mean (unif (Table G)) (f v) ≤ .ofReal (2 ^ (-329.2 : ℝ)) := by
  letI := Bad.of S.C
  have hG : G.Ok := hS.ok
  have hρ : Fitting (G := G) Task.plan := planned G hG
  have crew : S.I.1.parties \ G.corrupt = S.crew := by rw [corrupt_of]; rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  by_cases hk : S.I.1.slots = 0
  · obtain ⟨shift, hsh, hin⟩ := plain_shift hG hS.task hS.plain
    rw [crew] at hin
    have bP : ∀ v < 3, mean (unif (Table G)) (f v) ≤ Stop.roots S.I.1.plan v / Fintype.card Kp := fun v hv =>
      Stop.mean_le_of_shifts (fun δ : Kp => shift (Stop.spike S.I.1.plan v (δ, 0))) _ _ (h v (by omega) Kp _ _
        ⟨by simp only [Stop.spike_zero, LinearMap.map_zero], fun δ => hin _,
          fun U aim w s x hw => Stop.stepsP keeps G Task.plan U aim S.I v shift hG hρ hS.task hk hv hsh hS.plain w s x hw,
          fun w c r p a s k hw h0 hc hp hI hh key T δ => first_plain hw h0 hc hp hI hh (crew ▸ key) hρ hS.plain hk hsh T _⟩)
    have bQ : mean (unif (Table G)) (f 3) ≤ Stop.roots S.I.1.plan 3 / Fintype.card Kq :=
      Stop.mean_le_of_shifts (fun δ : Kq => shift (Stop.spike S.I.1.plan 3 (0, δ))) _ _ (h 3 (by omega) Kq _ _
        ⟨by simp only [Stop.spike_zero, LinearMap.map_zero], fun δ => hin _,
          fun U aim w s x hw => Stop.stepsQ keeps G Task.plan U aim S.I shift hG hρ hS.task hk hsh hS.plain w s x hw,
          fun w c r p a s k hw h0 hc hp hI hh key T δ => first_plain hw h0 hc hp hI hh (crew ▸ key) hρ hS.plain hk hsh T _⟩)
    exact (add_le_add (add_le_add (add_le_add (bP 0 (by norm_num)) (bP 1 (by norm_num))) (bP 2 (by norm_num))) bQ).trans
      (Stop.figure (hρ S.I.1 hS.task hk).sized)
  · have ho : Ok S.I.1 := ⟨hG, hS.task, hk⟩
    obtain ⟨shift, hsh, hin⟩ := packed_shift ho
    rw [crew] at hin
    obtain ⟨m0, m1, m3, mv⟩ := Halt.movedBad Halt.stopFacts G _ ho
    obtain ⟨few, fig⟩ := Halt.counted Halt.stopFacts G _ ho
    have one {X : Type} [Fintype X] [AddCommGroup X] (v N : ℕ) (hv : v < 4) (e : X → Vals) (h0 : e 0 = 0) (he : ∀ δ, Halt.Hidden S.I.1 v (e δ))
        (bad : ∀ x γ, Test S.I.1 γ 3 → ∃ (c : X) (B : Finset X), #B ≤ N ∧ ∀ δ, Halt.Bad S.I.1 (Halt.moved S.I.1 x (e δ)) γ v → c + δ ∈ B) :
        mean (unif (Table G)) (f v) ≤ N / Fintype.card X :=
      Stop.mean_le_of_shifts (fun δ => shift (e δ)) _ _ (h v hv X _ _
        ⟨by simp only [h0, LinearMap.map_zero], fun δ => hin _, fun U aim w s x hw => steps_packed hG hρ hk hsh he bad w s x hw,
          fun w c r p a s k hw h0 hc hp hI hh key T δ => first_packed hw h0 hc hp hI hh (crew ▸ key) hk hsh (he δ) T⟩)
    have zP (n) : Halt.spikeP S.I.1 n 0 = 0 := by funext e; simp [Halt.spikeP, narrow, nth]
    have zQ : Halt.spikeQ S.I.1 0 = 0 := by funext e; simp [Halt.spikeQ, narrow, nth]
    refine le_trans (add_le_add (add_le_add (add_le_add
      (one 0 _ (by omega) (fun u : Kp × Kp => Halt.spikeP S.I.1 0 u.1 + Halt.spikeP S.I.1 8 u.2) (by simp [zP]) m0 fun x γ h => ?_)
      (one 1 _ (by omega) (Halt.spikeP S.I.1 16) (zP 16) (fun u => (m1 u).1) fun x γ h => ?_))
      (one 2 _ (by omega) (Halt.spikeP S.I.1 24) (zP 24) (fun u => (m1 u).2) fun x γ h => ?_))
      (one 3 _ (by omega) (Halt.spikeQ S.I.1) zQ m3 fun x γ h => ?_)) fig
    all_goals obtain ⟨f0, f1, f2, f3⟩ := few x γ h; obtain ⟨v0, v1, v2, v3⟩ := mv x γ h
    exacts [⟨_, _, f0, fun δ => (v0 δ).1⟩, ⟨_, _, f1, fun δ => (v1 δ).1⟩, ⟨_, _, f2, fun δ => (v2 δ).1⟩, ⟨_, _, f3, fun δ => (v3 δ).1⟩]
end MoulinHelped.Adaptive.Chk
