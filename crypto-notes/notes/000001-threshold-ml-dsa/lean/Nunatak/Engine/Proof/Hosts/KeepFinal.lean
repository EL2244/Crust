import Nunatak.Engine.Proof.Hosts.KeepTake
import Nunatak.Engine.Proof.Hosts.KeepRecords
/-! # The records agree where a batch joins

Under the invariant of the real engine, at each live point of a step where a taken body makes a batch join, the delivering
run's openings are true (`doneAt_join`), so the records that the signers computed are the records from the seeds' own values
(`keepJSettles`, from `settleTrue_of_done`). -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts Nunatak.Engine.Coin
  Nunatak.Engine.KeepHistory

section Final
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece : Party → ModPair) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)

/-- **At a live join, the delivering run's openings are true**, and so are those of every other done run. -/
theorem doneAt_join (z : RState F M) (st : RandState F M) (hz : z.Good c) (hJ : z.SeedJ c Fpr keys a.2 st)
    (hDI : z.DealtIn c a.2 (st.view c Fpr keys)) (hHi : z.History a.2 (st.view c Fpr keys)) :
    ∀ i r b rq sd P, z.runs[i]? = some r → z.Route c r b → r.request = some rq → r.sid = some sd →
      r.st.part = some P →
      Leaves (fun q => Leaves (fun q2 => ∀ k₁, q2.1.2.delivered →
          ¬ falseDealerAt c a.2 q.2.1 q.1 rq sd { r with st := q2.1.2 } P →
          ¬ falseSignerAt c a.2 q.1 rq sd { r with st := q2.1.2 } →
          let k₂ := q2.1.2.delivered ∧ falseDealerAt c a.2 q.2.1 q.1 rq sd { r with st := q2.1.2 } P
          let k₃ := q2.1.2.delivered ∧ falseSignerAt c a.2 q.1 rq sd { r with st := q2.1.2 }
          (joinPoint a.2 i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃).ready c rq sd →
          (joinPoint a.2 i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃).Live →
          (joinPoint a.2 i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃).DoneTrue a.2 (q2.2.view c Fpr keys))
        ((Hook.random W c a s piece Fpr keys).run ((Run.inputs F M a.2 r rq sd q.1).take P r.st b) q.2.2))
        ((Hook.random W c a s piece Fpr keys).seedsZ c rq sd z st) := by
  intro i r b rq sd P hi hroute hrq hsd hP
  have hr : r ∈ z.runs := List.mem_of_getElem? hi
  have hAH : AllHist a.2 (st.view c Fpr keys) z := (history_iff a.2 _ z).1 hHi
  refine leaves_mono (leaves_and (seedsZ_at c Fpr keys W a s piece rq sd z st) (seedsZ_frame _ c rq sd z st))
    fun q hq => ?_
  obtain ⟨seed, z1, st1⟩ := q
  obtain ⟨⟨gr, -, hseed, -⟩, hfr⟩ := hq
  dsimp only at hseed hfr gr ⊢
  subst hseed
  have hz1 : z1.Good c := hfr.good hz
  have hr1 : z1.runs = z.runs := hfr.1
  have hJ1 : z1.SeedJ c Fpr keys a.2 st1 :=
    (hJ.grow c Fpr keys hz gr).of_shape c Fpr keys (by rw [hr1]) hfr.2.2.2.1 hfr.2.2.2.2.2.1
      (by rewrite [hfr.2.1]; exact fun _ x => x)
  have hDI1 : z1.DealtIn c a.2 (st1.view c Fpr keys) := by
    have := hDI.grow c Fpr keys hJ hz gr
    intro r' hr' rq' sd' P' h1 h2 h3 h4 h5; exact this r' (hr1 ▸ hr') rq' sd' P' h1 h2 h3 h4 h5
  have hi1 : z1.runs[i]? = some r := by rw [hr1]; exact hi
  have hAH1 : AllHist a.2 (st1.view c Fpr keys) z1 := (hAH.grow c Fpr keys hJ.held gr).of_runs hr1
  have hHr : Hist (Run.inputs F M a.2 r rq sd ((st1.view c Fpr keys).at rq sd)) P r.st :=
    (hAH1 r (hr1 ▸ hr) rq sd P hrq hsd hP).seeds (at_reads _ rq sd)
  refine leaves_mono (leaves_and (leaves_hookRun _ (leaves_and (Inputs.take_leaves _ _ _ b)
    (take_hist Facts.causal hHr b)) st1) (run_random c Fpr keys W a s piece _ st1)) fun q2 hq2 => ?_
  obtain ⟨⟨out, st'⟩, st2⟩ := q2
  obtain ⟨⟨hT, hHt⟩, hst2⟩ := hq2
  dsimp only at hT hHt hst2 ⊢
  subst hst2
  intro k₁ hdel hnd hns hready hlive
  set k₂ : Prop := st'.delivered ∧ falseDealerAt c a.2 z1 ((st2.view c Fpr keys).at rq sd) rq sd { r with st := st' } P with hk₂
  set k₃ : Prop := st'.delivered ∧ falseSignerAt c a.2 ((st2.view c Fpr keys).at rq sd) rq sd { r with st := st' } with hk₃
  have hz2g : (((z1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃).Good c := ((hz1.slip _ _).slip _ _).slip _ _
  have hi2 : (((z1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃).runs[i]? = some r := by simp [hi1]
  have hset : (joinPoint a.2 i r rq sd ((st2.view c Fpr keys).at rq sd) z1 st' k₁ k₂ k₃).settled = z1.settled := by
    simp [joinPoint, RState.keep, RState.setRun]
  have hruns : (joinPoint a.2 i r rq sd ((st2.view c Fpr keys).at rq sd) z1 st' k₁ k₂ k₃).runs =
      z1.runs.set i (r.took st') := by simp [joinPoint, RState.keep, RState.setRun]
  -- the run is done now: a done run of another party would have joined its batch already
  have hdn : (r.took st').done = true := by
    by_contra hnd'
    obtain ⟨hns', ⟨y, hy, hys, hyd⟩, -⟩ := hready
    apply hns'; rw [hset]
    rw [hruns] at hy
    rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact hz1.doneJoined y hy hyd sd hys
    · exact absurd hyd hnd'
  have hfl : st'.failed = false := by
    simp only [Run.took, decide_eq_true_eq] at hdn; simpa using hdn.2
  rcases out with _ | o
  · exact absurd (hT.2.2.2.2 rfl) (by rw [hfl]; decide)
  have hrf : r.st.failed = false := by rw [← (hT.2.2.2.1 rfl).1]; exact hfl
  have hrd : r.done = false := by
    by_contra hd'
    have : r.done = true := by simpa using hd'
    exact hready.1 (by rw [hset]; exact hz1.doneJoined r (List.mem_of_getElem? hi1) this sd hsd)
  have hin : TakeIn c (((z1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃) i r rq sd P b (some o) st' :=
    ⟨hz2g, hi2, hrq, hsd, hP, hrf, hrd, hT, hroute.of_runs (by simp [hr1])⟩
  have hFg := (hin.good_delivered rfl hdel (fun k => (Run.inputs F M a.2 r rq sd ((st2.view c Fpr keys).at rq sd)).gFresh
    st' (toCap k))).1 hready (List.replicate rq.plan.fresh 0) (List.length_replicate ..)
  have hRH : RunHist a.2 (st2.view c Fpr keys) (r.took st') := by
    intro rq' sd' P' e1 e2 e3
    have e1' : rq' = rq := by
      have : r.request = some rq' := e1
      rw [hrq] at this; cases this; rfl
    have e2' : sd' = sd := by
      have : r.sid = some sd' := e2
      rw [hsd] at this; cases this; rfl
    have e3' : P' = P := by
      have : st'.part = some P' := e3
      rw [hT.1, hP] at this; cases this; rfl
    subst e1' e2' e3'
    exact hHt.seeds fun K s' hs' => (at_reads _ rq' sd' K s' hs').symm
  have hFh : ((joinPoint a.2 i r rq sd ((st2.view c Fpr keys).at rq sd) z1 st' k₁ k₂ k₃).join rq sd
      (List.replicate rq.plan.fresh 0)).History a.2 (st2.view c Fpr keys) :=
    (history_iff a.2 _ _).2 (hAH1.set (i := i) hRH (by simp [joinPoint, RState.keep, RState.setRun, RState.join]))
  have hround := round_of_take c Fpr keys Facts.sameTables Facts.causal hz1 hJ1 hDI1 hi1 hrq hsd hP
    (hroute.of_runs hr1) hT.1 hdel hnd hns (Fz := (joinPoint a.2 i r rq sd ((st2.view c Fpr keys).at rq sd) z1 st' k₁ k₂ k₃).join
      rq sd (List.replicate rq.plan.fresh 0)) (by simp [joinPoint, RState.keep, RState.setRun, RState.join]) hFg hFh
  have hJ2 : (((z1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃).SeedJ c Fpr keys a.2 st2 :=
    hJ1.of_shape c Fpr keys (by simp) (by simp) (by simp) (by simp)
  exact (hJ2.deliver c Fpr keys (i := i) hz2g hi2 hrq hsd st' hround).1.done
/-- **Under the invariant, the records agree where a batch joins.** -/
theorem keepJSettles : KeepJSettles W c a s piece Fpr keys := fun z st hJ _ =>
  settleTrue_of_done W c a s piece Fpr keys z st hJ.1 hJ.2.1 hJ.2.2.2.2.2.1 hJ.2.2.2.2.2.2.2.2 hJ.2.2.2.2.2.2.2.1
    (doneAt_join W c a s piece Fpr keys z st hJ.1 ⟨hJ.2.1, hJ.2.2.1, hJ.2.2.2.1, hJ.2.2.2.2.1⟩
      (dealtIn_of hJ.2.2.2.2.2.1 hJ.2.2.2.2.2.2.2.2) hJ.2.2.2.2.2.2.1)
end Final
end Nunatak.Engine
