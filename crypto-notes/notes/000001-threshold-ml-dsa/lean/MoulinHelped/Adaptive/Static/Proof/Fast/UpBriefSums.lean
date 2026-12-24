-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpBriefSums`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpBriefFacts
import MoulinHelped.Adaptive.Static.Proof.Fast.UpBriefIdeal
import MoulinHelped.Adaptive.Static.Proof.Simulation.Lin
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpBrief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief (rows back)
variable {G : Setup} {g : Oracles} {w : World G} {s s₂ : State G} {ds : List (Due G)} {γ : Gap G} {l : List Box.KeyState} {C : Crowd G}
  {key : KeyInfo} {σ x : OutputShares} {π : Party G → Vals} {τ : ℕ} {a b : OnlineRun G} {S : Finset (Party G)} {K : Size} {f : Outgoing G OutputShares}

variable (g w s s₂ ds C key a b S K) in
structure At : Prop where
  well : Well w g s ds
  crowd : (w.crowds ds)[C.no]? = some C
  task : C.t = .batch S key K
  run : b ∈ s.runs ∧ b.own.1 = C.no ∧ C.Short b.transcript
  same : a.party = b.party ∧ a.transcript = b.transcript ∧ a.own = b.own
  owns : s₂.runs.map (fun b => (b.party, b.own)) = s.runs.map fun b => (b.party, b.own)
  extra : s₂.fast.extra = 0
variable (hG : G.Ok) (A : At g w s s₂ ds C key a b S K) (eγ : γ C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j))
  (ex : γ.extra C.no = x)
include A
theorem At.under : C.Under a.transcript := A.same.2.1 ▸ (A.well.tidy.fine A.crowd A.run.1 A.run.2.1).under.1
theorem At.no : a.own.1 = C.no := A.same.2.2 ▸ A.run.2.1
theorem At.t : a.transcript.task = C.t := A.under.t
theorem At.home : a.transcript.task.committee = key.committee := by rw [A.t, A.task]; rfl
theorem At.held : s₂.sharesOf C.no = s.sharesOf C.no := held_congr A.owns
theorem At.less_held {j} (hj : j ∈ C.t.parties \ G.corrupt) : (s₂.less γ l).sharesOf C.no j = s₂.sharesOf C.no j - γ C.no j := by
  have : (s₂.less γ l).sharesOf C.no = (s.less γ l).sharesOf C.no := held_congr (by
    have e (s : State G) : (s.less γ l).runs.map (fun b => (b.party, b.own)) =
        (s.runs.map fun b => (b.party, b.own)).map fun b => (b.1, b.2.1, b.2.2 - γ b.2.1 b.1) := by
      rw [less_runs, List.map_map, List.map_map]; rfl
    rw [e, e, A.owns])
  rw [this, A.held, UpBrief.less_held A.well A.crowd A.run.1 A.run.2.1 A.run.2.2 hj]
theorem At.old {j} (hj : j ∈ a.transcript.task.signers \ G.corrupt) : j ∈ C.t.parties \ G.corrupt :=
  mem_sdiff.2 ⟨A.t ▸ a.transcript.task.keepers_old (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
theorem At.totals {y : Output} (h1 : y ≠ .part) (h2 : y ≠ .wideMask) : s₂.secrets a y = C.tot y := by
  rw [State.secrets, A.extra, Pi.zero_apply, add_zero, A.no, A.t, A.held]
  exact total_congr fun j hj => held_at A.well A.crowd A.run.1 A.run.2.1 A.run.2.2 hj h1 h2
include eγ ex
theorem At.points {j} (hj : j ∈ C.t.parties \ G.corrupt) : Alike ((s₂.less γ l).sharesOf C.no j + vanishing key.committee j • (s₂.less γ l).fast.extra C.no)
    (s₂.sharesOf C.no j - vanishing key.committee j • (σ - x)) := fun y h _ => by
  rw [A.less_held hj, eγ, show (s₂.less γ l).fast.extra C.no = x from ex]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_sub]; abel
include hG
theorem At.totals' {y : Output} (h : y ≠ .pad) : (s₂.less γ l).secrets (a.less γ) y = s₂.secrets a y - (σ - x) y := by
  have ok := A.well.tidy.ok A.crowd
  have hh : C.t.committee = key.committee := by rw [A.task]; rfl
  have z := total_Z hG ok.1 (honest_count hG ok.1 (f_bounds hG ok (by rw [A.task]; rfl)).2) σ
  have e : secretOf C.t.parties C.t.f ((s₂.less γ l).sharesOf C.no) y + σ y = secretOf C.t.parties C.t.f (s₂.sharesOf C.no) y := by
    rw [← congrFun z y, ← Pi.add_apply]
    refine (congrFun (total_add ..).symm _).trans (total_congr fun j hj => ?_)
    rw [Pi.add_apply, A.less_held hj, eγ, hh]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne h]; abel
  show (secretOf a.transcript.task.parties a.transcript.task.f ((s₂.less γ l).sharesOf a.own.1) + γ.extra a.own.1) y = _
  rw [State.secrets, A.extra, A.no, A.t, ex, Pi.add_apply, Pi.add_apply, ← e, Pi.sub_apply, Pi.zero_apply, Pi.zero_apply]; abel
theorem At.linear (lin : Lin fun o => (f.body o).sum) (al : ∀ o o', Alike o o' → (f.body o).sum = (f.body o').sum)
    (part : (σ - x) .part = 0) (z : (f.body (σ - x)).sum = 0) :
    all (s₂.less γ l) (a.less γ) f = all s₂ a f ∧ plainNote (s₂.less γ l) (a.less γ) f = plainNote s₂ a f := by
  refine ⟨sum_congr rfl fun j hj => ?_, ?_⟩
  · show (f.body (additiveShares a.transcript.task j (_ + vanishing a.transcript.task.committee j • _))).sum = _
    rw [show (a.less γ).own.1 = C.no from A.no, A.no, A.home, al _ _ ((A.points eγ ex (A.old hj)).shares _ j), shares_less part,
      lin_less lin z, A.extra, Pi.zero_apply, smul_zero, add_zero]
  · refine (al _ (update (s₂.secrets a) .part 0 - (1 : Twin) • (σ - x)) fun y h _ => ?_).trans (lin_less lin z _ _)
    rw [one_smul, Pi.sub_apply]
    by_cases e : y = .part
    · rw [e, update_self, update_self, part, sub_zero]
    · rw [update_of_ne e, update_of_ne e, A.totals' hG eγ ex h]
omit hG in
theorem At.shut {c live y z} (bare : (σ - x) .macKeys = 0 ∧ (σ - x) .part = 0) :
    let D := all s₂ a (sentShut C.t a.party c live y z) - all (s₂.less γ l) (a.less γ) (sentShut C.t a.party c live y z)
    D = cut (1280 * live.length, 0) D ∧ ∀ n τ, live[n]? = some τ → signZ (fun _ => some ((c τ).getD 0)) (σ - x) τ = 0 →
      ∀ k < 1280, (D (1280 * n + k)).1 = 0 := by
  intro D
  let X (j : Party G) (o : OutputShares) := rows live (1280, 0) fun τ => lifted ((c τ).getD 0) τ (additiveShares C.t j o)
  have e : D = ∑ j ∈ a.transcript.task.signers \ G.corrupt, (X j (s₂.sharesOf C.no j) - X j (s₂.sharesOf C.no j - vanishing key.committee j • (σ - x))) := by
    rw [sum_sub_distrib]
    refine sub_eq_sub_iff_add_eq_add.2 ?_
    rw [all, all, show (a.less γ).transcript = a.transcript from rfl, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [show (a.less γ).own.1 = C.no from A.no, A.no, A.home, A.t,
      sentShut_alike ((A.points eγ ex (A.old hj)).shares _ j), A.extra, Pi.zero_apply, smul_zero, add_zero, sentShut_sum, sentShut_sum]
    have : shutter C.t live z (additiveShares C.t j (s₂.sharesOf C.no j - vanishing key.committee j • (σ - x))) = shutter C.t live z (additiveShares C.t j (s₂.sharesOf C.no j)) :=
      funext fun τ => shutter_congr _ _ _ τ (by simp [additiveShares, bare.1, bare.2])
    rw [this]; abel
  refine ⟨?_, fun n τ hn hz k hk => ?_⟩
  · rw [e, ← cutL_apply, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_sub, cutL_apply, cutL_apply]
    have c (y) : rows live (1280, 0) y = cut (1280 * live.length, 0) (rows live (1280, 0) y) := by
      have := cut_rows live (1280, 0) y; rw [zero_mul] at this; exact this.symm
    exact congrArg₂ _ (c _) (c _)
  · rw [e, Finset.sum_apply, Prod.fst_sum]
    refine sum_eq_zero fun j _ => ?_
    rw [Pi.sub_apply, Prod.fst_sub, rows_one (1280, 0) _ hn hk, rows_one (1280, 0) _ hn hk, lifted_less _ _ ((c τ).getD 0) τ (congrFun hz), sub_self]
end MoulinHelped.Adaptive.UpBrief
