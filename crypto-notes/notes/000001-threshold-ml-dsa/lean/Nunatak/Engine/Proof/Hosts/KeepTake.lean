import Nunatak.Engine.Proof.Hosts.KeepSeedJ
import Nunatak.Engine.Proof.Hosts.KeepHistory
import Nunatak.Engine.Proof.Facts.All
/-! # A taken body keeps the seed invariants

The step where a run takes a body keeps `RState.SeedJ`: a run that is not delivered changes nothing that the seed invariants
read, and a delivered run's openings are true by `rounds_at`, whose premises come from the history of both runs of the batch
(`History`, at the state after the step), the structural invariant, the dealt halves (`RState.DealtIn`) and the slips that
the delivery did not note. -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts Nunatak.Engine.Coin
  Nunatak.Engine.Facts

section Take
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

theorem halvesOf_prefix {st st' : RunState F M} {b b' : Bool}
    (h : (if b then st.mine else st.theirs) <+: (if b' then st'.mine else st'.theirs)) :
    Inputs.halvesOf st b <+: Inputs.halvesOf st' b' := by
  obtain ⟨t, e⟩ := h
  exact ⟨t.flatMap (·.halves), by simp only [Inputs.halvesOf, ← e, List.flatMap_append]⟩

theorem List.getD_of_prefix {α : Type} {l₁ l₂ : List α} (h : l₁ <+: l₂) {o : ℕ} (ho : o < l₁.length) (d : α) :
    l₁.getD o d = l₂.getD o d := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left ho]

/-- **A run that sent its end has its full history**: both lists of halves are full, and each half it sent is its honest
half. -/
theorem History.full {A : Mat} {v : SeedView F M} {z : RState F M} (h : z.History A v) {r : Run F M} (hr : r ∈ z.runs)
    {rq : Request} {sd : Sid} {P : Part F M} (hrq : r.request = some rq) (hsd : r.sid = some sd)
    (hP : r.st.part = some P) (hfin : (r.st.mine.filterMap (·.fin)) ≠ []) :
    let I := Run.inputs F M A r rq sd (v.at rq sd)
    (Inputs.halvesOf r.st true).length = I.total ∧ (Inputs.halvesOf r.st false).length = I.total ∧
      ∀ o < I.total, (Inputs.halvesOf r.st true).getD o 0 = I.myHalf P r.st o := by
  intro I
  obtain ⟨h1, -, -, h4, h5, h6⟩ := h r hr rq sd P hrq hsd hP
  obtain ⟨-, h5b⟩ := h5 hfin
  have hc : Inputs.coinsIn r.st ≠ [] := by
    intro e; rw [e] at h6; simp at h6; rw [h6] at h5b; exact absurd h5b (by norm_num)
  obtain ⟨e1, e2⟩ := h4 (.inl hc)
  refine ⟨e1, e2, fun o ho => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (e1 ▸ ho)]
  exact h1 o (e1 ▸ ho)
variable (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)

/-- **The openings of a run delivered by a taken body are true**, from the state after the step: its runs, its structural
invariant and its history; with the seed invariants and dealt halves before, and the slips not noted. -/
theorem round_of_take (hST : SameTables) (hC : Causal) {A : Mat} {z1 : RState F M} {st1 : RandState F M}
    (hz1 : z1.Good c) (hJ1 : z1.SeedJ c Fpr keys A st1) (hDI : z1.DealtIn c A (st1.view c Fpr keys))
    {i : ℕ} {r : Run F M} (hi : z1.runs[i]? = some r) {rq : Request} {sd : Sid} {P : Part F M}
    (hrq : r.request = some rq) (hsd : r.sid = some sd) (hP : r.st.part = some P) {b : Body F}
    (hroute : z1.Route c r b) {st' : RunState F M} (hpart' : st'.part = r.st.part) (hdel : st'.delivered)
    (hnd : ¬ falseDealerAt c A z1 ((st1.view c Fpr keys).at rq sd) rq sd { r with st := st' } P)
    (hns : ¬ falseSignerAt c A ((st1.view c Fpr keys).at rq sd) rq sd { r with st := st' })
    {Fz : RState F M} (hFr : Fz.runs = z1.runs.set i (r.took st')) (hFg : Fz.Good c)
    (hFh : Fz.History A (st1.view c Fpr keys)) :
    (∀ k : Fin cap, k.val < rq.plan.fresh →
      (Run.inputs F M A r rq sd ((st1.view c Fpr keys).at rq sd)).gFresh st' k =
        Nunatak.gOf fun K => ((st1.view c Fpr keys).at rq sd K sd).nonce k) ∧
    (∀ t : Fin cap, t.val < rq.plan.attempts.length →
      (Run.inputs F M A r rq sd ((st1.view c Fpr keys).at rq sd)).w1Hat st' t =
        w1Of (x's A (fun K => noncePiece ((st1.view c Fpr keys).at rq sd K) sd rq.plan (rq.plan.placeOf t))
          (fun K => maskImage A (((st1.view c Fpr keys).at rq sd K sd).attempt t))
          (fun K => dither'Of (((st1.view c Fpr keys).at rq sd K sd).attempt t))) +
        ((st1.view c Fpr keys).at rq sd 0 sd).eta t + ((st1.view c Fpr keys).at rq sd 1 sd).eta t) := by
  set v := st1.view c Fpr keys
  have hr : r ∈ z1.runs := List.mem_of_getElem? hi
  have hlt : i < z1.runs.length := (List.getElem?_eq_some_iff.1 hi).1
  have hplan := (Run.request_some hrq).1
  have hr' : r.took st' ∈ Fz.runs := hFr ▸ List.mem_set hlt _
  have hP' : (r.took st').st.part = some P := by simp [Run.took, hpart', hP]
  have hat : ∀ K, ∀ o ∈ rq.plan.old, v.at rq sd K o.1 = v.of rq.plan.roles K o.1 := fun K o ho => by
    simp only [SeedView.at, SeedView.of]
    split_ifs with h
    · rfl
    · have : o.1 = sd := by by_contra hne; exact h ⟨List.mem_map_of_mem ho, hne⟩
      rw [this]
  obtain ⟨e1, e2, hhalf⟩ := History.full hFh hr' (show (r.took st').request = some rq from hrq) hsd hP' hdel.1
  have hgold := (hJ1.gold r hr)
  refine rounds_at hST hC hz1 hr hrq (v.at rq sd) (fun j hj1 hj2 => ?_) hhalf (hDI r hr rq sd P hrq hsd hP) hnd hns ?_
  · rw [hgold.1 j (hplan ▸ hj1) (hplan ▸ hj2)]
    simp only [← hplan]
    congr 1; funext K
    exact noncePiece_old hj1 hj2 fun o ho => (hat K o ho).symm
  · intro hoh
    have hme_hon : ¬ c.At rq.plan.roles (roleOf r.me) := by rw [hplan]; exact (hz1.honest r hr).2.1
    have hboth : ¬ c.At rq.plan.roles 1 ∧ ¬ c.At rq.plan.roles 2 := by
      generalize r.me = m at hoh hme_hon
      rcases Fin2.cases' m with rfl | rfl
      · exact ⟨hme_hon, hoh⟩
      · exact ⟨hoh, hme_hon⟩
    have hth : (r.took st').st.theirs ≠ [] := fun e => hdel.2 (by simp [Run.took] at e; simp [e])
    obtain ⟨r'', hr''F, hme, hsd''⟩ := hFg.partner _ hr' rq sd hrq hsd hboth.1 hboth.2 hth
    have hpre := hFg.bodies _ hr' r'' hr''F rq sd hrq hsd hsd'' hme hboth.1 hboth.2
    have hr'' : r'' ∈ z1.runs := by
      rcases List.mem_or_eq_of_mem_set (hFr ▸ hr''F) with h | h
      · exact h
      · exfalso; rw [h] at hme; exact hme rfl
    have hfin'' : (r''.st.mine.filterMap (·.fin)) ≠ [] := by
      intro e; have := hpre.filterMap (·.fin); rw [e] at this; exact hdel.2 (List.prefix_nil.1 this)
    obtain ⟨P'', hP''⟩ := Option.isSome_iff_exists.1 (hFg.sentPart r'' hr''F (fun e => hfin'' (by simp [e])))
    obtain ⟨rq'', e'', n''⟩ := hz1.names.runs r'' hr'' sd hsd''
    obtain ⟨rq₀, e₀, n₀⟩ := hz1.names.runs r hr sd hsd
    rw [hrq] at e₀; cases e₀
    have e3 : rq'' = rq := hz1.names.one _ n'' _ n₀ rfl
    rw [e3] at e''
    have hplan'' := (Run.request_some e'').1
    obtain ⟨f1, f2, hhalf''⟩ := History.full hFh hr''F e'' hsd'' hP'' hfin''
    have hpre' := hFg.bodies r'' hr''F _ hr' rq sd e'' hsd'' hsd (Ne.symm hme) hboth.1 hboth.2
    refine ⟨r'', hr'', hme, hsd'', P'', hP'', hhalf'', fun n hn => ?_, fun o ho => ?_, fun o ho => ?_,
      hDI r'' hr'' rq sd P'' e'' hsd'' hP''⟩
    · have g1 := hJ1.gold r hr; have g2 := hJ1.gold r'' hr''
      rw [← hplan] at g1; rw [← hplan''] at g2
      by_cases hn' : n < rq.plan.nonces
      · rw [g1.1 n hn hn', g2.1 n hn hn']
      · rw [g1.2 n (by omega), g2.2 n (by omega)]
    · exact List.getD_of_prefix (halvesOf_prefix (b := false) (b' := true) hpre) (by rw [e2]; exact ho) 0
    · have e2' : (Inputs.halvesOf (r.took st').st false).length = (Run.inputs F M A r rq sd (v.at rq sd)).total := e2
      have f2' : (Inputs.halvesOf r''.st false).length = (Run.inputs F M A r rq sd (v.at rq sd)).total := f2
      funext k cc
      simp only [Inputs.opened]
      have a1 : (Inputs.halvesOf st' false).getD o 0 = (Inputs.halvesOf r''.st true).getD o 0 :=
        List.getD_of_prefix (halvesOf_prefix (b := false) (b' := true) hpre) (by rw [e2']; omega) 0
      have a2 : (Inputs.halvesOf r''.st false).getD o 0 = (Inputs.halvesOf st' true).getD o 0 :=
        List.getD_of_prefix (halvesOf_prefix (b := false) (b' := true) hpre') (by rw [f2']; omega) 0
      rw [a1, ← a2, add_comm]
theorem Run.seedShape_took {r : Run F M} {st : RunState F M} (hd : r.done = false) (hd' : (r.took st).done = false) :
    (r.took st).seedShape = r.seedShape := by
  simp only [Run.took] at hd'
  simp only [Run.seedShape, Run.took, hd', hd]; rfl

theorem seeds_grow_of_eq {st st' : RandState F M} (h : st'.seeds = st.seeds) : Grow st st' := fun ps v e => by rw [h]; exact e

theorem RState.DealtIn.grow {A : Mat} {z : RState F M} {st st' : RandState F M} (h : z.DealtIn c A (st.view c Fpr keys))
    (hJ : z.SeedJ c Fpr keys A st) (hz : z.Good c) (g : Grow st st') : z.DealtIn c A (st'.view c Fpr keys) := by
  intro r hr rq sd P hrq hsd hP hd hme side k hk
  have hplan := (Run.request_some hrq).1
  rw [SeedView.at_grow c Fpr keys g (hplan ▸ (hJ.held.1 r hr sd hsd).1) (fun o ho => hplan ▸ hJ.held.old c hz hr o (hplan ▸ ho))]
  exact h r hr rq sd P hrq hsd hP hd hme side k hk

variable [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- **A taken body keeps the seed invariants**, on live results whose structural invariant and history hold. -/
theorem take_seedJ (i : ℕ) (r : Run F M) (b : Body F) (z : RState F M) (st : RandState F M) (hz : z.Good c)
    (hJ : z.SeedJ c Fpr keys a.2 st) (hDI : z.DealtIn c a.2 (st.view c Fpr keys)) (hi : z.runs[i]? = some r)
    (hroute : z.Route c r b) :
    Leaves (fun q => q.2.1.Live → q.2.1.Good c → q.2.1.History a.2 (q.2.2.view c Fpr keys) →
        q.2.1.SeedJ c Fpr keys a.2 q.2.2)
      (z.takeBody (Hook.random W c a s piece Fpr keys) a.2 c piece i r b st) := by
  unfold RState.takeBody
  split
  · rename_i rq sd P hrq hsd hP
    by_cases hg : ¬ r.st.failed ∧ ¬ r.done
    · rw [if_pos hg]
      refine leaves_bind_of (leaves_and (seedsZ_at c Fpr keys W a s piece rq sd z st) (seedsZ_frame _ c rq sd z st))
        fun q hq => ?_
      obtain ⟨seed, z1, st1⟩ := q
      obtain ⟨⟨gr, -, hseed, -⟩, hfr⟩ := hq
      dsimp only at hseed hfr gr
      subst hseed
      have hd0 : r.done = false := by simpa using hg.2
      have hz1 : z1.Good c := hfr.good hz
      have hr1 : z1.runs = z.runs := hfr.1
      have hJ1 : z1.SeedJ c Fpr keys a.2 st1 :=
        (hJ.grow c Fpr keys hz gr).of_shape c Fpr keys (by rw [hr1]) hfr.2.2.2.1 hfr.2.2.2.2.2.1 (by rewrite [hfr.2.1]; exact fun _ x => x)
      have hDI1 : z1.DealtIn c a.2 (st1.view c Fpr keys) := by
        have := hDI.grow c Fpr keys hJ hz gr
        intro r' hr' rq' sd' P' h1 h2 h3 h4 h5; exact this r' (hr1 ▸ hr') rq' sd' P' h1 h2 h3 h4 h5
      have hi1 : z1.runs[i]? = some r := by rw [hr1]; exact hi
      refine leaves_bind_of (leaves_and (leaves_hookRun _ (Inputs.take_leaves _ _ _ _) st1)
        (run_random c Fpr keys W a s piece _ st1)) fun q hq => ?_
      obtain ⟨⟨out, st'⟩, st2⟩ := q
      obtain ⟨hT, hst2⟩ := hq
      dsimp only at hT hst2
      subst hst2
      have hlt : i < z1.runs.length := (List.getElem?_eq_some_iff.1 hi1).1
      have hri : z1.runs[i] = r := (List.getElem?_eq_some_iff.1 hi1).2
      have same : ∀ (k₁ k₂ k₃ : Prop), (r.took st').done = false →
          ((((z1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃).setRun i (r.took st')).SeedJ c Fpr keys a.2 st2 := by
        intro k₁ k₂ k₃ hd'
        refine hJ1.of_shape c Fpr keys ?_ (by simp [RState.setRun]) (by simp [RState.setRun]) (by simp [RState.setRun])
        simp only [RState.setRun, RState.slip_runs, List.map_set]
        have : (r.took st').seedShape = (z1.runs.map Run.seedShape)[i]'(by simpa using hlt) := by
          simp [hri, Run.seedShape_took hd0 hd']
        rw [this, List.set_getElem_self]
      rcases out with _ | o
      · have hfl : st'.failed = true := hT.2.2.2.2 rfl
        refine leaves_pure fun _ _ _ => ?_
        by_cases hm : r.st.mine = []
        · rw [if_pos hm]; exact same _ _ _ (by simp [Run.took, hfl])
        · rw [if_neg hm]
          exact (same _ _ _ (by simp [Run.took, hfl])).of_shape c Fpr keys rfl rfl rfl (fun _ x => x)
      · dsimp only
        by_cases hdel : st'.delivered
        · rw [if_pos hdel, RState.keep_eq_keepAt]
          have hsome : (some o : Option (Option (Body F) × Bool)).isSome := rfl
          have hpart' : st'.part = r.st.part := hT.1
          -- the seed invariants at the join point and after the join, given the run's true openings
          have key : ∀ (k₁ : Prop) (Fz : RState F M), Fz.Good c → Fz.History a.2 (st2.view c Fpr keys) →
              Fz.runs = z1.runs.set i (r.took st') →
              ¬ falseDealerAt c a.2 z1 ((st2.view c Fpr keys).at rq sd) rq sd { r with st := st' } P →
              ¬ falseSignerAt c a.2 ((st2.view c Fpr keys).at rq sd) rq sd { r with st := st' } →
              let z2 := ((z1.slip .coin k₁).slip .dealerRel (st'.delivered ∧
                  falseDealerAt c a.2 z1 ((st2.view c Fpr keys).at rq sd) rq sd { r with st := st' } P)).slip .signerRel
                  (st'.delivered ∧ falseSignerAt c a.2 ((st2.view c Fpr keys).at rq sd) rq sd { r with st := st' })
              let I := Run.inputs F M a.2 r rq sd ((st2.view c Fpr keys).at rq sd)
              let z4 := (z2.setRun i (r.took st')).keepAt (r.took st') sd fun k => I.gFresh st' (toCap k)
              (∀ st3 : RandState F M, st3.seeds = st2.seeds → z4.SeedJ c Fpr keys a.2 st3) ∧
                ∀ idx (st3 : RandState F M), st3.seeds = st2.seeds → (z4.join rq sd idx).SeedJ c Fpr keys a.2 st3 := by
            intro k₁ Fz hFg hFh hFr hnd hns z2 I z4
            have hround := round_of_take c Fpr keys Facts.sameTables Facts.causal hz1 hJ1 hDI1 hi1 hrq hsd hP
              (hroute.of_runs hr1) hpart' hdel hnd hns hFr hFg hFh
            have hJ2 : z2.SeedJ c Fpr keys a.2 st2 := hJ1.of_shape c Fpr keys (by simp [z2]) (by simp [z2]) (by simp [z2])
              (by simp [z2])
            have d := hJ2.deliver c Fpr keys (i := i) (((hz1.slip _ _).slip _ _).slip _ _) (by simp [z2, hi1]) hrq hsd st' hround
            have conv : ∀ (w : RState F M) (st3 : RandState F M), st3.seeds = st2.seeds → w.SeedJ c Fpr keys a.2 st2 →
                w.SeedJ c Fpr keys a.2 st3 := by
              intro w st3 e h
              have g := seeds_grow_of_eq (st := st2) (st' := st3) e
              have ev : st3.view c Fpr keys = st2.view c Fpr keys := by funext p sd'; simp [RandState.view, e]
              exact ⟨⟨fun r hr sd hs => ⟨(h.held.1 r hr sd hs).1.grow c g, fun o ho => ((h.held.1 r hr sd hs).2 o ho).grow c g⟩,
                fun e he => (h.held.2.1 e he).grow c g, fun x hx => (h.held.2.2 x hx).imp fun rq h => ⟨h.1, h.2.grow c g⟩⟩,
                by rw [ev]; exact h.gold, by rw [ev]; exact h.kept, by rw [ev]; exact h.done⟩
            exact ⟨fun st3 e => conv _ st3 e d.1, fun idx st3 e => conv _ st3 e (d.2 idx)⟩
          split_ifs with hready
          · refine leaves_pure fun hl hg' hh => ?_
            have hl2 := RState.live_of_slip (z := (z1.slip .coin _).slip .dealerRel _) (k := .signerRel) hl
            have hl1 := RState.live_of_slip hl2.2
            exact (key _ _ hg' hh (by simp [RState.join, RState.keepAt, RState.setRun, Run.took]) (fun h' => hl1.1 ⟨hdel, h'⟩)
              (fun h' => hl2.1 ⟨hdel, h'⟩)).2 _ _ rfl
          · refine leaves_pure fun hl hg' hh => ?_
            have hl2 := RState.live_of_slip (z := (z1.slip .coin _).slip .dealerRel _) (k := .signerRel) hl
            have hl1 := RState.live_of_slip hl2.2
            exact (key _ _ hg' hh (by simp [RState.join, RState.keepAt, RState.setRun, Run.took]) (fun h' => hl1.1 ⟨hdel, h'⟩)
              (fun h' => hl2.1 ⟨hdel, h'⟩)).1 _ rfl
        · rw [if_neg hdel]
          exact leaves_pure fun _ _ _ => same _ _ _ (by simp [Run.took, hdel])
    · rw [if_neg hg]; exact leaves_pure fun _ _ _ => hJ
  · exact leaves_pure fun _ _ _ => hJ
end Take
end Nunatak.Engine
