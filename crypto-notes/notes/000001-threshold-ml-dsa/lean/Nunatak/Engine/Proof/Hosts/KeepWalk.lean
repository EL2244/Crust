import Nunatak.Engine.Proof.Hosts.KeepFinal
/-! # The seed invariants along every step of the real engine

Each step of the engine over the hook with random seeds keeps `RState.SeedJ` on live results whose structural invariant and
history hold (`seedJ_step`): reads of seeds only add held seeds, new runs take their old roundings from the kept ones, and a
taken body is `take_seedJ`. With the structural invariant, the history and the records' parts, the whole invariant `KeepJ`
is kept (`keepJKept`), and the real engine agrees with the engine that joins with the seeds' own values (`keepAgree_holds`). -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts Nunatak.Engine.Coin
  Nunatak.Engine.KeepHistory

section Walk
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)

/-- The seed invariants read the hook's state only through its seeds. -/
theorem RState.SeedJ.seeds_eq {A : Mat} {z : RState F M} {st st' : RandState F M} (h : z.SeedJ c Fpr keys A st)
    (e : st'.seeds = st.seeds) : z.SeedJ c Fpr keys A st' := by
  have ev : st'.view c Fpr keys = st.view c Fpr keys := by funext p sd'; simp [RandState.view, e]
  have g := seeds_grow_of_eq (st := st) (st' := st') e
  exact ⟨⟨fun r hr sd hs => ⟨(h.held.1 r hr sd hs).1.grow c g, fun o ho => ((h.held.1 r hr sd hs).2 o ho).grow c g⟩,
    fun e he => (h.held.2.1 e he).grow c g, fun x hx => (h.held.2.2 x hx).imp fun rq h => ⟨h.1, h.2.grow c g⟩⟩,
    by rw [ev]; exact h.gold, by rw [ev]; exact h.kept, by rw [ev]; exact h.done⟩

theorem RState.failRun_seedShape (z : RState F M) {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r) :
    (z.failRun i r).runs.map Run.seedShape = z.runs.map Run.seedShape := by
  have hlt : i < z.runs.length := (List.getElem?_eq_some_iff.1 hi).1
  have hri : z.runs[i] = r := (List.getElem?_eq_some_iff.1 hi).2
  have : (z.setRun i { r with st := { r.st with failed := true } }).runs.map Run.seedShape = z.runs.map Run.seedShape := by
    simp only [RState.setRun, List.map_set]
    have e : Run.seedShape { r with st := { r.st with failed := true } } = (z.runs.map Run.seedShape)[i]'(by simpa using hlt) := by
      simp [hri, Run.seedShape]
    rw [e, List.set_getElem_self]
  unfold RState.failRun; split_ifs <;> exact this
theorem RState.named_index (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).index = z.index := by
  unfold RState.named; split_ifs <;> simp [RState.reads]
theorem RState.names_sub_named (z : RState F M) (rq : Request) (sd : Sid) : z.names ⊆ (z.named rq sd).names := by
  unfold RState.named; split_ifs <;> simp [RState.reads] <;> exact fun _ x => List.mem_append_left _ x

/-- The seed invariants pass to a state with the same runs, kept nonces and index, and no fewer names. -/
theorem RState.SeedJ.same {A : Mat} {z z' : RState F M} {st : RandState F M} (h : z.SeedJ c Fpr keys A st)
    (hr : z'.runs = z.runs) (hk : z'.kept = z.kept) (hi : z'.index = z.index) (hn : z.names ⊆ z'.names) :
    z'.SeedJ c Fpr keys A st := h.of_shape c Fpr keys (by rw [hr]) hk hi hn

/-- After a read of seeds, the seeds of the name and old names are held. -/
theorem held_of_read {st : RandState F M} {roles : Roles} {sd : Sid} {seed : Piece → Sid → Seed F M}
    (h : ∀ K, seedAt c Fpr keys st (roles (lacking K)) sd = some (seed K sd)) : st.Held c roles sd :=
  fun K hK => held_of_seedAt c Fpr keys (h K) hK

/-- A run that is not done changes, keeping its identity, its old roundings and not done: the seed invariants stay. -/
theorem RState.SeedJ.setRun {A : Mat} {z z' : RState F M} {st : RandState F M} (h : z.SeedJ c Fpr keys A st) {i : ℕ}
    {r r' : Run F M} (hi : z.runs[i]? = some r) (hd : r.done = false) (hd' : r'.done = false)
    (hid : r'.party = r.party ∧ r'.me = r.me ∧ r'.plan = r.plan ∧ r'.own = r.own ∧ r'.other = r.other ∧ r'.sid = r.sid ∧
      r'.gOld = r.gOld)
    (hr : z'.runs = z.runs.set i r') (hk : z'.kept = z.kept) (hix : z'.index = z.index) (hn : z.names ⊆ z'.names) :
    z'.SeedJ c Fpr keys A st := by
  have hlt : i < z.runs.length := (List.getElem?_eq_some_iff.1 hi).1
  have hri : z.runs[i] = r := (List.getElem?_eq_some_iff.1 hi).2
  refine h.of_shape c Fpr keys ?_ hk hix hn
  rw [hr, List.map_set]
  have : r'.seedShape = (z.runs.map Run.seedShape)[i]'(by simpa using hlt) := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hid
    simp [hri, Run.seedShape, e1, e2, e3, e4, e5, e6, e7, hd, hd']
  rw [this, List.set_getElem_self]

variable [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem ora_random (y : W.Q ⊕ Call F M) (st : RandState F M) :
    Leaves (fun q => q.2 = st) ((Hook.random W c a s piece Fpr keys).ora y st) :=
  leaves_map _ (leaves_true (fun _ => rfl) _)

/-- A read of seeds keeps the seed invariants, and holds the seeds of its request's name and old names. -/
theorem seedsZ_seedJ (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) (hz : z.Good c)
    (hJ : z.SeedJ c Fpr keys a.2 st) :
    Leaves (fun q => q.2.1.SeedJ c Fpr keys a.2 q.2.2 ∧ z.Frame q.2.1 ∧ q.2.2.Held c rq.plan.roles sd ∧
        (∀ o ∈ rq.plan.old, q.2.2.Held c rq.plan.roles o.1) ∧ Grow st q.2.2)
      ((Hook.random W c a s piece Fpr keys).seedsZ c rq sd z st) := by
  refine leaves_mono (leaves_and (seedsZ_at c Fpr keys W a s piece rq sd z st) (seedsZ_frame _ c rq sd z st))
    fun q hq => ?_
  obtain ⟨⟨g, -, -, hs⟩, hf⟩ := hq
  exact ⟨(hJ.grow c Fpr keys hz g).same c Fpr keys hf.1 hf.2.2.2.1 hf.2.2.2.2.2.1 (by rewrite [hf.2.1]; exact fun _ x => x),
    hf, held_of_read c Fpr keys fun K => hs K sd (.inl rfl),
    fun o ho => held_of_read c Fpr keys fun K => hs K o.1 (.inr (List.mem_map_of_mem ho)), g⟩
/-- **Each step of the real engine keeps the seed invariants**, on live results whose structural invariant and history hold. -/
theorem seedJ_step (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M) (st : RandState F M) (hz : z.Good c)
    (hJ : z.SeedJ c Fpr keys a.2 st) (hDI : z.DealtIn c a.2 (st.view c Fpr keys)) :
    Leaves (fun q => q.2.1.Live → q.2.1.Good c → q.2.1.History a.2 (q.2.2.view c Fpr keys) →
        q.2.1.SeedJ c Fpr keys a.2 q.2.2)
      (engineWith c (Ops.ofHook (Hook.random W c a s piece Fpr keys) a.2 c piece) x (z, st)) := by
  have keep : ∀ {β : Type} (o : β), Leaves (fun q : β × RState F M × RandState F M => q.2.1.Live → q.2.1.Good c →
      q.2.1.History a.2 (q.2.2.view c Fpr keys) → q.2.1.SeedJ c Fpr keys a.2 q.2.2)
      (pure (o, (z, st)) : Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) _) := fun _ _ _ _ => hJ
  rcases x with y | x
  · refine leaves_bind_of (ora_random c Fpr keys W a s piece y st) fun q e => ?_
    obtain ⟨r, s'⟩ := q
    dsimp only at e; subst e
    refine leaves_pure fun _ _ _ => hJ.same c Fpr keys ?_ ?_ ?_ ?_ <;>
      (rcases y with y | q
       · simp [RState.keyCheck]
       · cases q <;> simp [RState.keyCheck, RState.named_index, RState.names_sub_named])
  cases x with
  | start plan =>
    show Leaves _ (if _ then _ else _)
    split_ifs with hg
    · refine leaves_bind_all _ fun n => leaves_pure fun _ _ _ => ?_
      have hJ0 : ((z.slip .fresh (∃ r ∈ z.runs, r.own = n)).reads plan).SeedJ c Fpr keys a.2 st :=
        hJ.same c Fpr keys (by simp [RState.reads]) (by simp [RState.reads]) (by simp [RState.reads])
          (by simp [RState.reads])
      refine hJ0.addRun c Fpr keys ((hz.slip _ _).congr rfl rfl (fun _ x => List.mem_append_left _ x) rfl rfl rfl) _
        (fun o ho' => by simpa [RState.reads] using (hg.2.2 o ho').1) rfl rfl (fun _ h => by simp at h)
    · exact keep _
  | join plan n₁ =>
    show Leaves _ (if _ then _ else _)
    split_ifs with hg
    · refine leaves_bind_all _ fun n => ?_
      refine leaves_bind_of (ora_random c Fpr keys W a s piece _ st) fun q e => ?_
      obtain ⟨sd, s'⟩ := q; dsimp only at e; subst e
      refine leaves_bind_of (leaves_and (seedsZ_at c Fpr keys W a s piece ⟨plan, n₁, n⟩ sd _ s')
        (seedsZ_frame _ c ⟨plan, n₁, n⟩ sd _ s')) fun q hq => ?_
      obtain ⟨seed, z2, s2⟩ := q
      obtain ⟨⟨g, -, -, hs⟩, hf⟩ := hq
      refine leaves_pure fun hl _ _ => ?_
      have hl2 : z2.Live := hl
      have hz1 := (hz.slip _ _).named ⟨plan, n₁, n⟩ sd (hf.live hl2)
      have hJ1 := hJ.same c Fpr keys (z' := (z.slip .fresh (∃ r ∈ z.runs, r.own = n)).named ⟨plan, n₁, n⟩ sd)
        (by simp) (by simp) (by simp [RState.named_index]) (by simpa using RState.names_sub_named (z.slip .fresh _) _ sd)
      have hJ2 := (hJ1.grow c Fpr keys hz1 g).same c Fpr keys hf.1 hf.2.2.2.1 hf.2.2.2.2.2.1
        (by rewrite [hf.2.1]; exact fun _ x => x)
      refine hJ2.addRun c Fpr keys (hf.good hz1) _ (fun o ho => ?_) rfl rfl fun sd' h => ?_
      · rw [hf.2.2.2.1]; simpa using (hg.2.2 o ho).1
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨held_of_read c Fpr keys fun K => hs K sd (.inl rfl),
          fun o ho => held_of_read c Fpr keys fun K => hs K o.1 (.inr (List.mem_map_of_mem ho))⟩
    · exact keep _
  | adopt i n₂ =>
    simp only [engineWith]
    split
    · rename_i r hr
      split_ifs with hg
      · refine leaves_bind_of (ora_random c Fpr keys W a s piece _ st) fun q e => ?_
        obtain ⟨sd, s'⟩ := q; dsimp only at e; subst e
        refine leaves_bind_of (leaves_and (seedsZ_at c Fpr keys W a s piece ⟨r.plan, r.own, n₂⟩ sd _ s')
          (seedsZ_frame _ c ⟨r.plan, r.own, n₂⟩ sd _ s')) fun q hq => ?_
        obtain ⟨seed, z2, s2⟩ := q
        obtain ⟨⟨g, -, -, hs⟩, hf⟩ := hq
        refine leaves_pure fun hl _ _ => ?_
        have hl2 : z2.Live := hl
        have hz1 := hz.named ⟨r.plan, r.own, n₂⟩ sd (hf.live hl2)
        have hJ1 := hJ.same c Fpr keys (z' := z.named ⟨r.plan, r.own, n₂⟩ sd)
          (by simp) (by simp) (by simp [RState.named_index]) (RState.names_sub_named z _ sd)
        have hJ2 := (hJ1.grow c Fpr keys hz1 g).same c Fpr keys hf.1 hf.2.2.2.1 hf.2.2.2.2.2.1
          (by rewrite [hf.2.1]; exact fun _ x => x)
        exact hJ2.nameRun c Fpr keys (hf.good hz1) (by rw [hf.1, RState.named_runs]; exact hr)
          (hz.otherName r (List.mem_of_getElem? hr) hg.2) n₂ sd
          ⟨held_of_read c Fpr keys fun K => hs K sd (.inl rfl),
            fun o ho => held_of_read c Fpr keys fun K => hs K o.1 (.inr (List.mem_map_of_mem ho))⟩
      · exact keep _
    · exact keep _
  | deal rq t₁ t₂ =>
    simp only [engineWith]
    split_ifs
    · refine leaves_bind_of (ora_random c Fpr keys W a s piece _ st) fun q e => ?_
      obtain ⟨sd, s'⟩ := q; dsimp only at e; subst e
      refine leaves_bind_of (leaves_and (seedsZ_at c Fpr keys W a s piece rq sd _ s')
        (seedsZ_frame _ c rq sd _ s')) fun q hq => ?_
      obtain ⟨seed, z2, s2⟩ := q
      obtain ⟨⟨g, -, -, -⟩, hf⟩ := hq
      have fin : z2.Live → z2.SeedJ c Fpr keys a.2 s2 := fun hl2 => by
        have hz1 := hz.named rq sd (hf.live hl2)
        have hJ1 := hJ.same c Fpr keys (z' := z.named rq sd)
          (by simp) (by simp) (by simp [RState.named_index]) (RState.names_sub_named z _ sd)
        exact (hJ1.grow c Fpr keys hz1 g).same c Fpr keys hf.1 hf.2.2.2.1 hf.2.2.2.2.2.1
          (by rewrite [hf.2.1]; exact fun _ x => x)
      dsimp only
      split_ifs
      · refine leaves_bind_of (run_random c Fpr keys W a s piece _ s2) fun q e => ?_
        obtain ⟨out, s3⟩ := q; dsimp only at e; subst e
        exact leaves_pure fun hl _ _ => (fin hl).same c Fpr keys rfl rfl rfl (fun _ x => x)
      · exact leaves_pure fun hl _ _ => fin hl
    · exact keep _
  | part i x mac =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · rename_i rq sd hrq hsd
        split_ifs with hg
        · have hd0 : r.done = false := (hz.noPart r (List.mem_of_getElem? hr) hg.1).2.2
          refine leaves_bind_of (seedsZ_seedJ c Fpr keys W a s piece rq sd z st hz hJ) fun q hq => ?_
          obtain ⟨seed, z1, s1⟩ := q
          obtain ⟨hJ1, hf, -, -, -⟩ := hq
          have hi1 : z1.runs[i]? = some r := by rw [hf.1]; exact hr
          refine leaves_bind_of (run_random c Fpr keys W a s piece _ s1) fun q e => ?_
          obtain ⟨mac', s2⟩ := q; dsimp only at e; subst e
          have fin : ∀ (b : Prop) (r' : Run F M), r'.done = false → r'.party = r.party ∧ r'.me = r.me ∧ r'.plan = r.plan ∧
              r'.own = r.own ∧ r'.other = r.other ∧ r'.sid = r.sid ∧ r'.gOld = r.gOld →
              ((z1.slip .part b).setRun i r').SeedJ c Fpr keys a.2 s2 := fun b r' hd' hid =>
            hJ1.setRun c Fpr keys (z' := (z1.slip .part b).setRun i r') hi1 hd0 hd' hid (by simp [RState.setRun])
              (by simp [RState.setRun]) (by simp [RState.setRun]) (by simp [RState.setRun])
          rcases x with p | p <;> (
            dsimp only
            split
            · refine leaves_bind_of (run_random c Fpr keys W a s piece _ s2) fun q e => ?_
              obtain ⟨gs, s3⟩ := q; dsimp only at e; subst e
              dsimp only
              split
              · refine leaves_bind_of (run_random c Fpr keys W a s piece _ s3) fun q e => ?_
                obtain ⟨⟨out, st'⟩, s4⟩ := q; dsimp only at e; subst e
                exact leaves_pure fun _ _ _ => fin _ _ hd0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              · exact leaves_pure fun _ _ _ => fin _ _ hd0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · exact leaves_pure fun _ _ _ => fin _ _ hd0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        · exact keep _
      · exact keep _
    · exact keep _
  | body i b =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · rename_i rq hrq
        split_ifs with hc
        · refine take_seedJ c Fpr keys W a s piece i r b z st hz hJ hDI hr fun rq' hrq' hn => ?_
          rw [hrq] at hrq'; cases hrq'; exact absurd hc hn
        · exact keep _
      · exact keep _
    · exact keep _
  | relay i =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · rename_i rq sd hrq hsd
        split_ifs with hc
        · exact keep _
        · split
          · rename_i r' hr'
            split
            · rename_i b hb
              split_ifs with hgs
              · have hp := List.find?_some hr'
                simp only [decide_eq_true_eq] at hp
                exact take_seedJ c Fpr keys W a s piece i r b z st hz hJ hDI hr fun _ _ _ =>
                  ⟨r', List.mem_of_find?_eq_some hr', hp.1, hp.2.trans hsd.symm, hb⟩
              · exact leaves_pure fun _ _ _ =>
                  hJ.of_shape c Fpr keys (RState.failRun_seedShape z hr) (by unfold RState.failRun; split_ifs <;> rfl)
                    (by unfold RState.failRun; split_ifs <;> rfl)
                    (by unfold RState.failRun; split_ifs <;> exact fun _ x => x)
            · exact keep _
          · exact keep _
      · exact keep _
    · exact keep _
  | sign x =>
    cases x
    all_goals first
      | exact keep _
      | (refine leaves_map _ (leaves_map _ (leaves_true (fun q => ?_) _))
         exact fun _ _ _ => hJ.seeds_eq c Fpr keys rfl)
  | spoil i =>
    simp only [engineWith]
    split
    · rename_i r hr
      split_ifs
      · exact leaves_pure fun _ _ _ =>
          hJ.of_shape c Fpr keys (RState.failRun_seedShape z hr) (by unfold RState.failRun; split_ifs <;> rfl)
            (by unfold RState.failRun; split_ifs <;> rfl) (by unfold RState.failRun; split_ifs <;> exact fun _ x => x)
      · exact keep _
    · exact keep _
  | view i => exact keep _
  | onlineKey i =>
    simp only [engineWith]
    split
    · split
      · refine leaves_bind_of (seedsZ_seedJ c Fpr keys W a s piece _ _ z st hz hJ) fun q hq => ?_
        exact leaves_pure fun _ _ _ => hq.1
      · exact keep _
    · exact keep _
/-- **The real engine keeps the invariant** along live steps. -/
theorem keepJKept : KeepJKept W c a s piece Fpr keys := by
  intro x z st hJ hl
  obtain ⟨hG, hH, hGo, hK, hD, hP, hHi, hQ, hDT⟩ := hJ
  have hSJ : z.SeedJ c Fpr keys a.2 st := ⟨hH, hGo, hK, hD⟩
  have L1 : Leaves (fun r => r.2.1.Live → r.2.1.Good c)
      (engineWith c (Ops.ofHook (Hook.random W c a s piece Fpr keys) a.2 c piece) x (z, st)) := by
    rw [← engine_eq_engineWith]
    exact engine_good _ a.2 c piece (settles_random W c a s piece Fpr keys) x z st hG
  have L2 := seedJ_step c Fpr keys W a s piece x z st hG hSJ (dealtIn_of hP hDT)
  have L3 := history_kept W a s piece piece Facts.causal x z st hG hH hHi
  have L4 := records_step W c a s piece Fpr keys x z st hG hH hP hDT hQ
  refine leaves_mono (leaves_and (leaves_and L1 L2) (leaves_and L3 L4)) fun r ⟨⟨l1, l2⟩, l3, l4⟩ hlr => ?_
  have g := l1 hlr
  have sj := l2 hlr g l3
  obtain ⟨p, dt, pq⟩ := l4 hlr
  exact ⟨g, sj.held, sj.gold, sj.kept, sj.done, p, l3, pq sj.done, dt⟩
end Walk

/-- **The records that the signers computed are those of the seeds' own values, on live runs**. -/
theorem keepAgree_holds : KeepAgree := by
  intro _ H E F M Fpr c a s named keys
  exact keepAgree H E Fpr c a s named keys (keepJKept c Fpr keys (EW H E) a s (truePiece c s named))
    (keepJSettles (EW H E) c a s (truePiece c s named) Fpr keys)
end Nunatak.Engine
