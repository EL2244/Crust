import Nunatak.Engine.Proof.Slips.KeyNotes
/-! # Each step of the engine over the two hooks

Each ask gets the same answer from the engine over the hook with random seeds and from the engine over the hook with labels,
and the states stay related (`tied_engine`). -/
noncomputable section
namespace Nunatak.Engine.Slips
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Bound
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} [EarlyRule] {H : Bytes → Out} {E : Rho → Mat} {c : Corruption}
  {Fpr : PairKey → Sid → Seed F M} {a : Rho × Mat} {sk : Pair} {piece : Party → ModPair} {keys : Party → PairKey}
  {z z' : RState F M} {st : RandState F M} {T : Tab (Call.Reply F M)} {s : Protocol.State M × Sid} {l : LSt F M}

/-- The results of a step over the two hooks: equal answers and related states. -/
def Step {A : Type} (r : (A × RState F M × RandState F M) × Tab (Call.Reply F M))
    (r' : (A × RState F M × Protocol.State M × Sid) × LSt F M) : Prop :=
  r.1.1 = r'.1.1 ∧ Notes r.1.2.1 r'.1.2.1 r'.2 ∧ Tie r.1.2.2 r.2 r'.1.2.2 r'.2

/-- The name of an honest party's request. -/
theorem tied_sid (t : Tie st T s l) (rq : Request) :
    Tied H E c Fpr keys (fun r r' => r.1.1 = r'.1.1 ∧ Tie r.1.2 r.2 r'.1.2 r'.2 ∧ Grew c Fpr keys l r'.2)
      ((randomHook H E c Fpr a sk piece keys).ora (.inr (.sid rq)) st) T
      ((labelled H E c a sk piece false).ora (.inr (.sid rq)) s) l :=
  (tied_pub t (.sid rq)).map fun _ _ _ _ e => ⟨e.1, e.2.1, e.2.2.1⟩

/-- A batch joins signing. -/
theorem tied_settle (N : Notes z z' l) (t : Tie st T s l) (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) :
    Tied H E c Fpr keys (fun r r' => r.1.2 = r'.1.2 ∧ Tie r.1.1 r.2 r'.1.1 r'.2 ∧ r'.2 = l)
      ((randomHook H E c Fpr a sk piece keys).settle seed rq sd z st) T
      ((labelled H E c a sk piece false).settle (labAll rq seed) rq sd z' s) l := by
  simp only [Hook.random, labelled, N.records, ← t.proto]
  exact Tied.pure ⟨rfl, ⟨rfl, t.seeds, t.names, t.hid, t.table⟩, rfl⟩

theorem tied_takeBody (N : Notes z z' l) (t : Tie st T s l) (i : ℕ) (r : Run F M) (b : Body F) :
    Tied H E c Fpr keys Step (z.takeBody (randomHook H E c Fpr a sk piece keys) a.2 c piece i r b st) T
      (z'.takeBody (labelled H E c a sk piece false) a.2 c piece i r b s) l := by
  unfold RState.takeBody
  split
  swap
  · exact Tied.pure ⟨rfl, N, t⟩
  rename_i rq sd P _ _ _
  refine Tied.ite Iff.rfl (fun _ => ?_) fun _ => Tied.pure ⟨rfl, N, t⟩
  refine (tied_seedsZ N t rq sd).bind ?_
  rintro ⟨seed, z1, st1⟩ T1 ⟨_, z1', s1⟩ l1 ⟨rfl, rfl, N1, t1, hf⟩
  refine (tied_run (keyed_take (I := Run.inputs F M a.2 r rq s1.2 seed) P r.st (seedLacked_dealer rq _ seed _)
    (seedLacked_roles rq _ seed 2) b) t1 hf).bind ?_
  rintro ⟨⟨out, rs⟩, st2⟩ T2 _ l2 ⟨rfl, t2, g2⟩
  have N2 := fun b₁ r₁ r' => ((((N1.grew g2).slip (k := .coin) (by decide) (Iff.refl b₁)).slip (k := .dealerRel) (by decide)
    (and_congr (Iff.refl rs.delivered) (N1.falseDealerAt c a.2 seed rq s1.2 r₁ P))).slip (k := .signerRel) (by decide)
    (and_congr (Iff.refl rs.delivered) (falseSignerAt_lab c a.2 seed rq s1.2 r₁))).setRun i r'
  cases out with
  | none =>
    refine Tied.pure ⟨rfl, ?_, t2⟩
    dsimp only
    split_ifs
    exacts [N2 .., (N2 ..).drop _ _]
  | some o =>
    refine Tied.ite Iff.rfl (fun _ => ?_) fun _ => Tied.pure ⟨rfl, N2 .., t2⟩
    refine Tied.ite (((N2 ..).keep _ _ _ _).ready c rq _) (fun _ => ?_) fun _ => Tied.pure ⟨rfl, (N2 ..).keep _ _ _ _, t2⟩
    refine (tied_settle ((N2 ..).keep _ _ _ _) t2 seed rq _).bind ?_
    rintro ⟨st3, idx⟩ T3 ⟨s3, _⟩ _ ⟨rfl, t3, rfl⟩
    exact Tied.pure ⟨rfl, ((N2 ..).keep _ _ _ _).join _ _ _, t3⟩

theorem tied_part (N : Notes z z' l) (t : Tie st T s l) (i : ℕ) (x : Part F M) (mac : B32) :
    Tied H E c Fpr keys Step (engine (randomHook H E c Fpr a sk piece keys) a.2 c piece (.inr (.part i x mac)) (z, st)) T
      (engine (labelled H E c a sk piece false) a.2 c piece (.inr (.part i x mac)) (z', s)) l := by
  simp only [engine]
  rw [N.runs]
  rcases z'.runs[i]? with _ | r
  · exact Tied.pure ⟨rfl, N, t⟩
  dsimp only
  split
  swap
  · exact Tied.pure ⟨rfl, N, t⟩
  rename_i rq sd _ _
  refine Tied.ite Iff.rfl (fun _ => ?_) fun _ => Tied.pure ⟨rfl, N, t⟩
  refine (tied_seedsZ N t rq sd).bind ?_
  rintro ⟨seed, z1, st1⟩ T1 ⟨_, z1', s1⟩ l1 ⟨rfl, rfl, N1, t1, hf⟩
  have eD := seedLacked_dealer rq s1.2 seed r.me
  have eC := seedLacked_roles rq s1.2 seed 2
  cases x
  all_goals
    refine Tied.bind (tied_run (f := seedLacked rq s1.2 seed) (by first | exact Keyed.macOne eD _ | exact Keyed.macTwo eD _) t1 hf) ?_
    rintro ⟨mac', st2⟩ T2 _ l2 ⟨rfl, t2, g2⟩
    have N2 := (N1.grew g2).part
    refine Tied.ite Iff.rfl (fun _ => ?_) fun _ => Tied.pure ⟨rfl, (N2 ..).setRun _ _, t2⟩
    refine (tied_run (keyed_digests (I := Run.inputs F M a.2 r rq s1.2 seed) _ eD) t2 fun q => (hf q).grew g2).bind ?_
    rintro ⟨gs, st3⟩ T3 _ l3 ⟨rfl, t3, g3⟩
    refine Tied.ite Iff.rfl (fun _ => ?_) fun _ => Tied.pure ⟨rfl, ((N2 ..).grew g3).setRun _ _, t3⟩
    refine (tied_run (keyed_send (I := Run.inputs F M a.2 r rq s1.2 seed) _ _ eD eC) t3
      fun q => (hf q).grew (g2.trans g3)).bind ?_
    rintro ⟨⟨out, rs⟩, st4⟩ T4 _ l4 ⟨rfl, t4, g4⟩
    exact Tied.pure ⟨rfl, ((N2 ..).grew (g3.trans g4)).setRun _ _, t4⟩

theorem tied_ask (N : Notes z z' l) (t : Tie st T s l) (x : RAsk F M) :
    Tied H E c Fpr keys Step (engine (randomHook H E c Fpr a sk piece keys) a.2 c piece (.inr x) (z, st)) T
      (engine (labelled H E c a sk piece false) a.2 c piece (.inr x) (z', s)) l := by
  cases x with
  | start plan =>
    simp only [engine]
    refine Tied.ite (and_congr Iff.rfl (N.takes _ _)) (fun _ => Tied.sample _ fun n => ?_) fun _ => Tied.pure ⟨rfl, N, t⟩
    have N1 := (N.fresh n).reads plan
    exact Tied.pure ⟨rfl, N1.add (by rw [N1.gOf]), t⟩
  | join plan n₁ =>
    simp only [engine]
    refine Tied.ite (and_congr Iff.rfl (N.takes _ _)) (fun _ => Tied.sample _ fun n => ?_) fun _ => Tied.pure ⟨rfl, N, t⟩
    refine (tied_sid t _).bind ?_
    rintro ⟨sd, st1⟩ T1 ⟨_, s1⟩ l1 ⟨rfl, t1, g1⟩
    refine (tied_seedsZ (((N.grew g1).fresh n).named _ _) t1 _ _).bind ?_
    rintro ⟨seed, z2, st2⟩ T2 ⟨_, z2', s2⟩ l2 ⟨rfl, -, N2, t2, -⟩
    exact Tied.pure ⟨rfl, N2.add (by rw [N2.gOf]), t2⟩
  | adopt i n₂ =>
    simp only [engine]
    rw [N.runs]
    rcases z'.runs[i]? with _ | r
    · exact Tied.pure ⟨rfl, N, t⟩
    refine Tied.ite Iff.rfl (fun _ => ?_) fun _ => Tied.pure ⟨rfl, N, t⟩
    refine (tied_sid t _).bind ?_
    rintro ⟨sd, st1⟩ T1 ⟨_, s1⟩ l1 ⟨rfl, t1, g1⟩
    refine (tied_seedsZ ((N.grew g1).named _ _) t1 _ _).bind ?_
    rintro ⟨seed, z2, st2⟩ T2 ⟨_, z2', s2⟩ l2 ⟨rfl, -, N2, t2, -⟩
    exact Tied.pure ⟨rfl, N2.setRun _ _, t2⟩
  | deal rq t₁ t₂ =>
    simp only [engine]
    refine Tied.ite Iff.rfl (fun _ => ?_) fun _ => Tied.pure ⟨rfl, N, t⟩
    refine (tied_sid t _).bind ?_
    rintro ⟨sd, st1⟩ T1 ⟨_, s1⟩ l1 ⟨rfl, t1, g1⟩
    refine (tied_seedsZ ((N.grew g1).named _ _) t1 _ _).bind ?_
    rintro ⟨seed, z2, st2⟩ T2 ⟨_, z2', s2⟩ l2 ⟨rfl, rfl, N2, t2, hf⟩
    refine Tied.ite Iff.rfl (fun _ => ?_) fun _ => Tied.pure ⟨rfl, N2, t2⟩
    refine (tied_run (keyed_dealer a.2 rq _ _ _ _ _ (seedLacked_roles rq _ seed 0) (seedLacked_roles rq _ seed 1) _ _)
      t2 hf).bind ?_
    rintro ⟨out, st3⟩ T3 _ l3 ⟨rfl, t3, g3⟩
    exact Tied.pure ⟨rfl, (N2.grew g3).deal _, t3⟩
  | part i x mac => exact tied_part N t i x mac
  | body i b =>
    simp only [engine]
    rw [N.runs]
    rcases z'.runs[i]? with _ | r
    · exact Tied.pure ⟨rfl, N, t⟩
    dsimp only
    split
    · exact Tied.ite Iff.rfl (fun _ => tied_takeBody N t i r b) fun _ => Tied.pure ⟨rfl, N, t⟩
    · exact Tied.pure ⟨rfl, N, t⟩
  | relay i =>
    simp only [engine]
    rw [N.runs]
    rcases z'.runs[i]? with _ | r
    · exact Tied.pure ⟨rfl, N, t⟩
    dsimp only
    split
    swap
    · exact Tied.pure ⟨rfl, N, t⟩
    refine Tied.ite Iff.rfl (fun _ => Tied.pure ⟨rfl, N, t⟩) fun _ => ?_
    split
    swap
    · exact Tied.pure ⟨rfl, N, t⟩
    split
    · exact Tied.ite Iff.rfl (fun _ => tied_takeBody N t i r _) fun _ => Tied.pure ⟨rfl, N.failRun _ _, t⟩
    · exact Tied.pure ⟨rfl, N, t⟩
  | sign x =>
    have sg : Tied H E c Fpr keys (fun r r' => r.1.1 = r'.1.1 ∧ Tie r.1.2 r.2 r'.1.2 r'.2 ∧ r'.2 = l)
        ((randomHook H E c Fpr a sk piece keys).sign x st) T ((labelled H E c a sk piece false).sign x s) l := by
      unfold Tied
      simp only [Hook.random, labelled, lawWith_map, t.proto]
      rw [lawWith_via_plain, lawWith_via_plain H E (keyHost c Fpr keys), PMF.map_comp, PMF.map_comp]
      exact Below.same _ fun r => ⟨rfl, ⟨rfl, t.seeds, t.names, t.hid, t.table⟩, rfl⟩
    cases x
    case batch => exact Tied.pure ⟨rfl, N, t⟩
    case nonce => exact Tied.pure ⟨rfl, N, t⟩
    case prepare => exact Tied.pure ⟨rfl, N, t⟩
    all_goals exact sg.map fun _ _ _ _ e => ⟨e.1, e.2.2 ▸ N, e.2.1⟩
  | spoil i =>
    simp only [engine]
    rw [N.runs]
    rcases z'.runs[i]? with _ | r
    · exact Tied.pure ⟨rfl, N, t⟩
    exact Tied.ite Iff.rfl (fun _ => Tied.pure ⟨rfl, N.failRun _ _, t⟩) fun _ => Tied.pure ⟨rfl, N, t⟩
  | view i =>
    simp only [engine]
    rw [N.runs]
    exact Tied.pure ⟨rfl, N, t⟩
  | onlineKey i =>
    simp only [engine]
    rw [N.runs]
    rcases z'.runs[i]? with _ | r
    · exact Tied.pure ⟨rfl, N, t⟩
    dsimp only
    split
    swap
    · exact Tied.pure ⟨rfl, N, t⟩
    refine (tied_seedsZ N t _ _).bind ?_
    rintro ⟨seed, z2, st2⟩ T2 ⟨_, z2', s2⟩ l2 ⟨rfl, -, N2, t2, -⟩
    exact Tied.pure ⟨rfl, N2, t2⟩

theorem tied_call (N : Notes z z' l) (t : Tie st T s l) (y : Call F M) :
    Tied H E c Fpr keys Step (engine (randomHook H E c Fpr a sk piece keys) a.2 c piece (.inl (.inr y)) (z, st)) T
      (engine (labelled H E c a sk piece true) a.2 c piece (.inl (.inr y)) (z', s)) l := by
  simp only [engine]
  refine Tied.bind (Rl := fun r r' => r.1 = (r'.1.1, st) ∧ r'.1.2 = s ∧ Tie st r.2 s r'.2 ∧ Grew c Fpr keys l r'.2 ∧
    ∀ k ∈ keyOf y, k ∈ r'.2.fk) ?_ ?_
  · have e : route true s.2 y = call (R := KReply F M) (.pub y) := by cases y <;> rfl
    show Tied H E c Fpr keys _ ((·, st) <$> call (.inr y)) T ((·, s) <$> route true s.2 y) l
    rw [e]
    exact (tied_pub t y).map fun x T' y l' e => ⟨congrArg (·, st) e.1, rfl, e.2.1, e.2.2.1, e.2.2.2⟩
  rintro _ T' ⟨v, _⟩ l' ⟨rfl, rfl, t', g, hk⟩
  refine Tied.pure ⟨rfl, Notes.keyCheck ?_ t'.hid, t'⟩
  cases y with
  | sid rq => exact (N.grew g).named _ _
  | digest k _ _ => exact (N.grew g).note _ _ hk
  | mac k _ => exact (N.grew g).note _ _ hk
  | _ => exact N.grew g

variable (H E c a sk piece) in
/-- The engine over the hook with labels, which tells a call of the forger from a call of an honest party. -/
def labelledEngine (x : FAsk F M (Wp H E)) (u : RState F M × Protocol.State M × Sid) :
    Prog (KCall F M) (KReply F M)
      (Two (Two (Wp H E).R (Call.Reply F M)) (RAsk.Reply F M) x × RState F M × Protocol.State M × Sid) :=
  engine (labelled H E c a sk piece x.isLeft) a.2 c piece x u
/-- **Each step.** The engine over the two hooks gives equal answers and related states. -/
theorem tied_engine (N : Notes z z' l) (t : Tie st T s l) (x : FAsk F M (Wp H E)) :
    Tied H E c Fpr keys Step (engine (randomHook H E c Fpr a sk piece keys) a.2 c piece x (z, st)) T
      (labelledEngine H E c a sk piece x (z', s)) l := by
  rcases x with (e | y) | x
  · exact Empty.elim e
  · exact tied_call N t y
  · exact tied_ask N t x
end Nunatak.Engine.Slips
