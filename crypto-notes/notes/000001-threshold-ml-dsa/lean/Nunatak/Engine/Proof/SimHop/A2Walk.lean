import Nunatak.Engine.Proof.SimHop.A2Parts
/-! # Hop A2: each step of the two engines, and the hop

From a good state of the engine with redrawn records, each step of the compact simulator from a state that `fill` draws has,
on live results, the law of the same step of the engine with redrawn records followed by `fill` (`cpl_engine`). So the two
hosts agree on live runs (`redrawAgree`), by `Tools.DeferClose`. -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Engine.Hosts Nunatak.Engine.Coin
open Nunatak.Protocol hiding leaves_bind leaves_pure leaves_map leaves_mono
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {F : Field₂} {M : EtaMac}

theorem request_plan {r : Run F M} {rq : Request} (h : r.request = some rq) : rq.plan = r.plan := by
  unfold Run.request at h
  obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h
  split_ifs <;> rfl

/-- The old nonces of an honest run's plan have joined signing, as fresh nonces of well-formed batches with its roles. -/
theorem old_joined {c : Corruption} {z : RState F M} (hz : z.Good c) {r : Run F M} (hr : r ∈ z.runs) :
    ∀ o ∈ r.plan.old, (∃ i, ((o.1, o.2.val), i) ∈ z.index) ∧ ∃ rq', (rq', o.1) ∈ z.names ∧ rq'.plan.Ok ∧
      rq'.plan.roles = r.plan.roles ∧ o.2.val < rq'.plan.fresh := by
  intro o ho
  obtain ⟨g, hg⟩ := hz.taken r hr o ho
  obtain ⟨rq', h1, h2, h3, r', hr', -, h4, h5⟩ := hz.kept _ hg
  obtain ⟨x, hx, ex, h6⟩ := hz.settledFull _ (hz.doneJoined r' hr' h5 _ h4)
  have e1 : x.1 = rq' := hz.names.one x hx _ h1 ex
  obtain ⟨rq'', h7, h8⟩ := hz.names.runs r' hr' _ h4
  have e2 : rq'' = rq' := hz.names.one _ h8 _ h1 rfl
  refine ⟨h6 _ (e1 ▸ h3), rq', h1, ?_, h2.symm, h3⟩
  rw [← e2, request_plan h7]
  exact (hz.honest r' hr').2.2

theorem mac_notSid (k : B32) (x : MacIn F M) : Bound.AllCalls Bound.Call.NotSid (ask' (.mac k x)) :=
  Bound.allCalls_call (x := Call.mac k x) trivial

/-- A read of seeds and what follows it only add slips. -/
theorem seedsZ_tail {W : World} {Q σ β : Type} {R : Q → Type} (h : Hook F M W Q R σ) (c : Corruption) (rq : Request) (sd : Sid)
    (z : RState F M) (s : σ) {k : (Piece → Sid → Seed F M) × RState F M × σ → Prog Q R (β × (RState F M × σ))}
    (hk : ∀ seed z' s', Leaves (fun r => z'.slips <+: r.2.1.slips) (k (seed, z', s'))) :
    Leaves (fun r => z.slips <+: r.2.1.slips) (h.seedsZ c rq sd z s >>= k) :=
  leaves_bind_of (seedsZ_frame h c rq sd z s) fun q hq => leaves_mono (hk q.1 q.2.1 q.2.2) fun _ hr => hq.2.2.2.2.2.2.trans hr

variable [EarlyRule] {H : Bytes → Out} {E : Rho → Mat} {Fpr : PairKey → Sid → Seed F M}
  {c : Corruption} {a : Rho × Mat} {s : Pair} {named : Party → ModPair} {keys : Party → PairKey}

omit [EarlyRule] in
/-- A step that ends with a check of the hidden keys. -/
theorem cpl_end_keys {β : Type} {z₀ z : RState F M} {rs : RandState F M} (b : β) (hn : z.names = z₀.names)
    (hs : z.settled = z₀.settled) (hi : z.index = z₀.index) :
    Cpl (oracles (F := F) (M := M) H E) (fill a.2 named Fpr c keys z₀ rs)
      (fun ps => pure (b, (z.keyCheck ps.hiddenKeys, ps))) (pure (b, (z.keyCheck rs.hiddenKeys, rs)))
      (liftStep Fpr c a named keys) DeadStep :=
  Cpl.eq_on (fun ps hps => by rw [(over_fill hps).hiddenKeys])
    (cpl_end b (by simpa [RState.keyCheck] using hn) (by simpa [RState.keyCheck] using hs) (by simpa [RState.keyCheck] using hi))

variable {z : RState F M} {rs : RandState F M}
omit [EarlyRule] in
theorem Good.settled_named (hz : z.Good c) : ∀ sd ∈ z.settled, ∃ x ∈ z.names, x.2 = sd := fun sd h => by
  obtain ⟨x, hx, e, -⟩ := hz.settledFull sd h
  exact ⟨x, hx, e⟩

omit [EarlyRule] in
/-- A step that ends with a slip noted and one run changed. -/
theorem cpl_end_set {β : Type} {z₀ : RState F M} (b : β) (hf : z₀.Frame z) (k : SlipKind) (p : Prop) (i : ℕ) (r : Run F M) :
    Cpl (oracles (F := F) (M := M) H E) (fill a.2 named Fpr c keys z₀ rs)
      (fun ps => pure (b, ((z.slip k p).setRun i r, ps))) (pure (b, ((z.slip k p).setRun i r, rs)))
      (liftStep Fpr c a named keys) DeadStep :=
  cpl_end b (by simpa [RState.setRun] using hf.2.1) (by simpa [RState.setRun] using hf.2.2.2.2.1)
    (by simpa [RState.setRun] using hf.2.2.2.2.2.1)

/-- The forger's call of an oracle. -/
theorem cpl_ora (hz : z.Good c) (hS : Assemble.Side z rs) (y : (EW H E).Q ⊕ Call F M) :
    Cpl (oracles H E) (fill a.2 named Fpr c keys z rs)
      (fun ps => (Ops.ofHook (hookCompact H E Fpr c a s named keys) a.2 c named).ora y (z, ps))
      ((Ops.ofHook (hookRedraw H E Fpr c a s named keys) a.2 c named).ora y (z, rs)) (liftStep Fpr c a named keys) DeadStep := by
  by_cases hy : ∃ rq, y = .inr (.sid rq)
  · obtain ⟨rq, rfl⟩ := hy
    dsimp only [Ops.ofHook]
    exact cpl_sid rfl rfl rfl (Good.settled_named hz) hS (fun sd ps => leaves_pure (RState.slips_keyCheck _ _))
      (fun sd => leaves_pure (RState.slips_keyCheck _ _)) fun sd _ => cpl_end_keys _ rfl rfl rfl
  · have hy' : ∀ rq, y ≠ .inr (.sid rq) := fun rq e => hy ⟨rq, e⟩
    have e₂ : (hookRedraw H E Fpr c a s named keys).ora y rs = (·, rs) <$> call y := rfl
    simp only [Ops.ofHook, oraC_other hy', e₂, bind_map_left]
    refine Cpl.shared _ fun v => ?_
    rcases y with y | y
    · exact y.elim
    · cases y with
      | sid rq => exact absurd rfl (hy' rq)
      | _ => exact cpl_end_keys _ rfl rfl rfl

/-- The honest dealer's answer. -/
theorem cpl_deal (hz : z.Good c) (hS : Assemble.Side z rs) (rq : Request) (t₁ t₂ : B32) :
    Cpl (oracles H E) (fill a.2 named Fpr c keys z rs)
      (fun ps => (Ops.ofHook (hookCompact H E Fpr c a s named keys) a.2 c named).deal rq t₁ t₂ (z, ps))
      ((Ops.ofHook (hookRedraw H E Fpr c a s named keys) a.2 c named).deal rq t₁ t₂ (z, rs))
      (liftStep Fpr c a named keys) DeadStep := by
  dsimp only [Ops.ofHook]
  refine cpl_sid rfl rfl rfl (Good.settled_named hz) hS (fun sd ps => seedsZ_tail _ _ _ _ _ _ fun seed z' s' => ?_)
    (fun sd => seedsZ_tail _ _ _ _ _ _ fun seed z' s' => ?_) fun sd _ => ?_
  · dsimp +instances only
    split_ifs
    · exact leaves_bind_all _ fun _ => leaves_pure (List.prefix_refl _)
    · exact leaves_pure (List.prefix_refl _)
  · dsimp +instances only
    split_ifs
    · exact leaves_bind_all _ fun _ => leaves_pure (List.prefix_refl _)
    · exact leaves_pure (List.prefix_refl _)
  · dsimp +instances only
    refine cpl_seedsZ fun seed z' rs' hf _ => ?_
    dsimp +instances only
    split_ifs
    · refine cpl_run (Bound.dealer_notSid _ _ _ _ _ _ _) fun out => ?_
      dsimp +instances only
      exact cpl_end _ (by exact hf.2.1) (by exact hf.2.2.2.2.1) (by exact hf.2.2.2.2.2.1)
    · exact cpl_end _ hf.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1

/-- A run's taking of the dealer's part. -/
theorem cpl_part (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) :
    Cpl (oracles H E) (fill a.2 named Fpr c keys z rs)
      (fun ps => (Ops.ofHook (hookCompact H E Fpr c a s named keys) a.2 c named).part i r rq sd x mac (z, ps))
      ((Ops.ofHook (hookRedraw H E Fpr c a s named keys) a.2 c named).part i r rq sd x mac (z, rs))
      (liftStep Fpr c a named keys) DeadStep := by
  rcases x with p | p
  all_goals
    dsimp +instances only [Ops.ofHook]
    refine cpl_seedsZ fun seed z' rs' hf _ => ?_
    dsimp +instances only
    refine cpl_run (mac_notSid _ _) fun mac' => ?_
    dsimp +instances only
    split_ifs
    · refine cpl_run (Bound.digests_notSid _ _) fun gs => ?_
      dsimp +instances only
      refine cpl_run (Bound.send_notSid _ _ _) fun out => ?_
      dsimp +instances only
      exact cpl_end_set _ hf _ _ _ _
    · refine cpl_run (Bound.digests_notSid _ _) fun gs => ?_
      dsimp +instances only
      exact cpl_end_set _ hf _ _ _ _
    · exact cpl_end_set _ hf _ _ _ _

/-- A run's taking of the other signer's body, and the joining of its batch. -/
theorem cpl_take (hz : z.Good c) (hS : Assemble.Side z rs) {i : ℕ} {r : Run F M} (hr : z.runs[i]? = some r) (b : Body F) :
    Cpl (oracles H E) (fill a.2 named Fpr c keys z rs)
      (fun ps => (Ops.ofHook (hookCompact H E Fpr c a s named keys) a.2 c named).take i r b (z, ps))
      ((Ops.ofHook (hookRedraw H E Fpr c a s named keys) a.2 c named).take i r b (z, rs))
      (liftStep Fpr c a named keys) DeadStep := by
  have hmem : r ∈ z.runs := List.mem_of_getElem? hr
  show Cpl _ _ (fun ps => z.takeBody (hookCompact H E Fpr c a s named keys) a.2 c named i r b ps)
    (z.takeBody (hookRedraw H E Fpr c a s named keys) a.2 c named i r b rs) _ _
  unfold RState.takeBody
  rcases hrq : r.request with _ | rq
  · exact cpl_end _ rfl rfl rfl
  rcases hsd : r.sid with _ | sd
  · exact cpl_end _ rfl rfl rfl
  rcases hP : r.st.part with _ | P
  · exact cpl_end _ rfl rfl rfl
  dsimp +instances only
  by_cases h0 : ¬ r.st.failed ∧ ¬ r.done
  swap
  · simp only [if_neg h0]
    exact cpl_end _ rfl rfl rfl
  simp only [if_pos h0]
  refine cpl_seedsZ fun seed z' rs' hf hseed => ?_
  have hn := hf.2.1
  have hs := hf.2.2.2.2.1
  have hi := hf.2.2.2.2.2.1
  dsimp +instances only
  refine cpl_run (Bound.take_notSid _ _ _ _) fun q => ?_
  obtain ⟨out, st⟩ := q
  cases out with
  | none =>
    dsimp +instances only
    split_ifs <;> exact cpl_end _ (by simpa [RState.setRun, RState.drop] using hn)
      (by simpa [RState.setRun, RState.drop] using hs) (by simpa [RState.setRun, RState.drop] using hi)
  | some o =>
    dsimp +instances only
    split_ifs with h1 h2
    · have ep := request_plan hrq
      exact cpl_settle _ (by simpa [RState.setRun, RState.keep] using hn) (by simpa [RState.setRun, RState.keep] using hs)
        (by simpa [RState.setRun, RState.keep] using hi) hz.names (Assemble.run_named hz hmem hrq hsd).1
        (ep ▸ (hz.honest r hmem).2.2) h2.1 hS.index (ep ▸ old_joined hz hmem) hseed
    all_goals
      exact cpl_end _ (by simpa [RState.setRun, RState.keep] using hn)
        (by simpa [RState.setRun, RState.keep] using hs) (by simpa [RState.setRun, RState.keep] using hi)

omit [EarlyRule] in
theorem cpl_failRun {β : Type} (b : β) (i : ℕ) (r : Run F M) :
    Cpl (oracles (F := F) (M := M) H E) (fill a.2 named Fpr c keys z rs)
      (fun ps => pure (b, (z.failRun i r, ps))) (pure (b, (z.failRun i r, rs))) (liftStep Fpr c a named keys) DeadStep := by
  refine cpl_end b ?_ ?_ ?_ <;> unfold RState.failRun <;> split_ifs <;> rfl

/-- **Each step of the two engines**, from a good state whose held seeds lie at named or read names and whose index names
records of signing. -/
theorem cpl_engine (hz : z.Good c) (hS : Assemble.Side z rs) (x : FCall (EW H E) F M) :
    Cpl (oracles H E) (fill a.2 named Fpr c keys z rs)
      (fun ps => engineWith c (Ops.ofHook (hookCompact H E Fpr c a s named keys) a.2 c named) x (z, ps))
      (engineWith c (Ops.ofHook (hookRedraw H E Fpr c a s named keys) a.2 c named) x (z, rs))
      (liftStep Fpr c a named keys) DeadStep := by
  rcases x with y | x
  · exact cpl_ora hz hS y
  cases x with
  | start plan =>
    simp only [engineWith]
    split_ifs
    · exact Cpl.shared _ fun n => cpl_end _ (by simp [RState.reads]) (by simp [RState.reads]) (by simp [RState.reads])
    · exact cpl_end _ rfl rfl rfl
  | join plan n₁ =>
    simp only [engineWith]
    split_ifs
    · refine Cpl.shared _ fun n => ?_
      dsimp +instances only [Ops.ofHook]
      refine cpl_sid (z := z.slip .fresh (∃ r ∈ z.runs, r.own = n)) (by simp) (by simp) (by simp)
        (Good.settled_named (hz.slip _ _)) (hS.slip _ _)
        (fun sd ps => seedsZ_tail _ _ _ _ _ _ fun seed z' s' => leaves_pure (List.prefix_refl _))
        (fun sd => seedsZ_tail _ _ _ _ _ _ fun seed z' s' => leaves_pure (List.prefix_refl _)) fun sd _ => ?_
      dsimp +instances only
      refine cpl_seedsZ fun seed z' rs' hf _ => ?_
      dsimp +instances only
      exact cpl_end _ (by exact hf.2.1) (by exact hf.2.2.2.2.1) (by exact hf.2.2.2.2.2.1)
    · exact cpl_end _ rfl rfl rfl
  | adopt i n₂ =>
    rcases hr : z.runs[i]? with _ | r <;> simp only [engineWith, hr]
    · exact cpl_end _ rfl rfl rfl
    split_ifs
    · dsimp +instances only [Ops.ofHook]
      refine cpl_sid rfl rfl rfl (Good.settled_named hz) hS
        (fun sd ps => seedsZ_tail _ _ _ _ _ _ fun seed z' s' => leaves_pure (List.prefix_refl _))
        (fun sd => seedsZ_tail _ _ _ _ _ _ fun seed z' s' => leaves_pure (List.prefix_refl _)) fun sd _ => ?_
      dsimp +instances only
      refine cpl_seedsZ fun seed z' rs' hf _ => ?_
      dsimp +instances only
      exact cpl_end _ (by exact hf.2.1) (by exact hf.2.2.2.2.1) (by exact hf.2.2.2.2.2.1)
    · exact cpl_end _ rfl rfl rfl
  | deal rq t₁ t₂ =>
    simp only [engineWith]
    split_ifs
    · exact cpl_deal hz hS rq t₁ t₂
    · exact cpl_end _ rfl rfl rfl
  | part i x mac =>
    rcases hr : z.runs[i]? with _ | r <;> simp only [engineWith, hr]
    · exact cpl_end _ rfl rfl rfl
    rcases r.request with _ | rq
    · exact cpl_end _ rfl rfl rfl
    rcases r.sid with _ | sd
    · exact cpl_end _ rfl rfl rfl
    dsimp +instances only
    split_ifs
    · exact cpl_part i r rq sd x mac
    · exact cpl_end _ rfl rfl rfl
  | body i b =>
    rcases hr : z.runs[i]? with _ | r <;> simp only [engineWith, hr]
    · exact cpl_end _ rfl rfl rfl
    rcases r.request with _ | rq
    · exact cpl_end _ rfl rfl rfl
    dsimp +instances only
    split_ifs
    · exact cpl_take hz hS hr b
    · exact cpl_end _ rfl rfl rfl
  | relay i =>
    rcases hr : z.runs[i]? with _ | r <;> simp only [engineWith, hr]
    · exact cpl_end _ rfl rfl rfl
    rcases r.request with _ | rq
    · exact cpl_end _ rfl rfl rfl
    rcases r.sid with _ | sd
    · exact cpl_end _ rfl rfl rfl
    dsimp +instances only
    split_ifs
    · exact cpl_end _ rfl rfl rfl
    generalize List.find? _ z.runs = o
    rcases o with _ | r'
    · exact cpl_end _ rfl rfl rfl
    dsimp +instances only
    rcases r'.st.mine[r.st.theirs.length]? with _ | b
    · exact cpl_end _ rfl rfl rfl
    dsimp +instances only
    split_ifs
    · exact cpl_take hz hS hr b
    · exact cpl_failRun _ i r
  | sign x =>
    cases x with
    | batch _ _ _ => exact cpl_end _ rfl rfl rfl
    | nonce _ _ => exact cpl_end _ rfl rfl rfl
    | prepare _ _ _ _ _ _ => exact cpl_end _ rfl rfl rfl
    | _ => exact cpl_sign z rs trivial
  | spoil i =>
    rcases hr : z.runs[i]? with _ | r <;> simp only [engineWith, hr]
    · exact cpl_end _ rfl rfl rfl
    split_ifs
    · exact cpl_failRun _ i r
    · exact cpl_end _ rfl rfl rfl
  | view i => exact cpl_end _ rfl rfl rfl
  | onlineKey i =>
    rcases hr : z.runs[i]? with _ | r <;> simp only [engineWith, hr]
    · exact cpl_end _ rfl rfl rfl
    rcases r.request with _ | rq
    · exact cpl_end _ rfl rfl rfl
    rcases r.sid with _ | sd
    · exact cpl_end _ rfl rfl rfl
    dsimp +instances only [Ops.ofHook]
    refine cpl_seedsZ fun seed z' rs' hf _ => ?_
    dsimp +instances only
    exact cpl_end _ hf.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1

omit [EarlyRule] in
theorem dead_of_prefix {z z' : RState F M} (h : z.slips <+: z'.slips) (hl : ¬ z.Live) : ¬ z'.Live := fun e =>
  hl (by unfold RState.Live at e ⊢; rw [e] at h; exact List.prefix_nil.1 h)

/-- **The compact simulator and the engine with redrawn records agree on live runs** (`SimHop.RedrawAgree`, hop A2). -/
theorem redrawAgree : RedrawAgree := by
  intro _ H E F M Fpr c a s named keys α p f hf
  let ρ (t : (RState F M × RandState F M) × Table F M) : PMF ((RState F M × PState F M) × Table F M) :=
    (fill a.2 named Fpr c keys t.1.1 t.1.2).map fun ps => ((t.1.1, ps), t.2)
  have e := Tools.deferClose (hostCompact H E Fpr c a s named keys)
    (hostKernel H E Fpr c a s named keys named (redraw c a.2 (truePiece c s named) (EW H E))) ρ
    (fun u => u.1.1.Live) (fun t => t.1.1.Live) (fun t => t.1.1.Good c ∧ Assemble.Side t.1.1 t.1.2)
    (fun x u hl r hr => dead_of_prefix (mem_under_of_leaves (P := fun _ r => u.1.1.slips <+: r.2.1.slips) (oracles H E) _ x u
      (engineWith_slips c _ (ofHook_addsSlips _ a.2 c _) x u.1.1 u.1.2) r hr) hl)
    (fun x t hl r hr => dead_of_prefix (mem_under_of_leaves (P := fun _ r => t.1.1.slips <+: r.2.1.slips) (oracles H E) _ x t
      (engineWith_slips c _ (ofHook_addsSlips _ a.2 c _) x t.1.1 t.1.2) r hr) hl)
    (fun x t ht _ r hr hl => ⟨mem_under_of_leaves (P := fun _ r => r.2.1.Live → r.2.1.Good c) (oracles H E) _ x t
        (random_good (EW H E) c a s (truePiece c s named) named Fpr keys _ (settles_framed _ c _ _ _) x t.1.1 t.1.2 ht.1) r hr hl,
      mem_under_of_leaves (P := fun _ r => Assemble.Side r.2.1 r.2.2) (oracles H E) _ x t
        (Assemble.engine_side Fpr keys (EW H E) a s (truePiece c s named) a.2 _ _ named x ht.1 ht.2) r hr⟩)
    (fun x t ht _ Φ hΦ => ?_) p startRandom ⟨RState.good_init c, Assemble.side_init⟩ rfl
    (fun r => f (r.1, seenCompact r.2)) (fun r => f (r.1, seenRandom r.2))
    (fun r hr => hf _ _ _ (List.length_pos_of_ne_nil hr)) (fun b t _ u hu => ?_)
    fun b t hl => hf _ _ _ (List.length_pos_of_ne_nil hl)
  · have e₀ : ρ startRandom = PMF.pure startCompact := PMF.pure_map _ _
    rwa [e₀, PMF.pure_bind] at e
  · have h := cpl_engine (H := H) (E := E) (Fpr := Fpr) (a := a) (s := s) (named := named) (keys := keys) ht.1 ht.2 x t.2
      (fun r => Φ (r.1.1, r.1.2, r.2)) fun r hr => hΦ _ hr
    simp only [ρ, mean_bind, mean_map, hostCompact, hostKernel, under]
    refine h.trans (mean_congr _ fun r _ => ?_)
    unfold Tools.after liftStep
    dsimp only
    split_ifs with hl
    · rw [mean_map, mean_map]
    · rw [mean_map]
      exact Cpl.mean_zero _ fun ps _ => hΦ _ hl
  · obtain ⟨ps, hps, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    simp only [seenCompact, seenRandom, (over_fill hps).proto]
end Nunatak.Engine.SimHop
