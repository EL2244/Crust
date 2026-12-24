import Nunatak.Engine.Proof.SimHop.A2Kernel
/-! # Hop A2: how the draws of `fill` pass through the changes of a state

`fill` goes through the names in order. This file shows what each of its results holds (`Over`), and that a change of the
state of the engine with redrawn records that no planted name reads passes through it (`fill_map`). It then treats the
first read of a planted seed (`fill_read`) and a new name (`fill_named`). -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

/-! ## Draws along a list -/
section Fold
variable {σ X : Type}
theorem foldlM_cons' (f : σ → X → PMF σ) (s : σ) (x : X) (l : List X) :
    (x :: l).foldlM f s = (f s x).bind fun s' => l.foldlM f s' := rfl
theorem foldlM_nil' (f : σ → X → PMF σ) (s : σ) : ([] : List X).foldlM f s = PMF.pure s := rfl
theorem foldlM_append' (f : σ → X → PMF σ) (s : σ) (l l' : List X) :
    (l ++ l').foldlM f s = (l.foldlM f s).bind fun s' => l'.foldlM f s' := List.foldlM_append

/-- A property that each step keeps holds on each result. -/
theorem foldlM_inv (f : σ → X → PMF σ) (I : σ → Prop) (l : List X)
    (h : ∀ s, ∀ x ∈ l, I s → ∀ s' ∈ (f s x).support, I s') (s : σ) (hs : I s) : ∀ s' ∈ (l.foldlM f s).support, I s' := by
  induction l generalizing s with
  | nil => intro s' h'; rw [foldlM_nil', PMF.mem_support_pure_iff] at h'; exact h' ▸ hs
  | cons x l ih =>
    intro s' h'
    rw [foldlM_cons', PMF.mem_support_bind_iff] at h'
    obtain ⟨s₁, h₁, h₂⟩ := h'
    exact ih (fun s y hy => h s y (List.mem_cons_of_mem _ hy)) s₁ (h s x List.mem_cons_self hs s₁ h₁) s' h₂

/-- A map that passes through each step passes through the list. -/
theorem foldlM_map (f₁ f₂ : σ → X → PMF σ) (τ : σ → σ) (I : σ → Prop) (l : List X)
    (h : ∀ s, ∀ x ∈ l, I s → f₂ (τ s) x = (f₁ s x).map τ)
    (hI : ∀ s, ∀ x ∈ l, I s → ∀ s' ∈ (f₁ s x).support, I s') (s : σ) (hs : I s) :
    l.foldlM f₂ (τ s) = (l.foldlM f₁ s).map τ := by
  induction l generalizing s with
  | nil => rw [foldlM_nil', foldlM_nil', PMF.pure_map]
  | cons x l ih =>
    rw [foldlM_cons', foldlM_cons', h s x List.mem_cons_self hs, PMF.bind_map, PMF.map_bind]
    exact bind_congr_support _ fun s₁ h₁ => ih (fun s y hy => h s y (List.mem_cons_of_mem _ hy))
      (fun s y hy => hI s y (List.mem_cons_of_mem _ hy)) s₁ (hI s x List.mem_cons_self hs s₁ h₁)

/-- A list splits at the first entry that meets a test. -/
theorem split_first {l : List X} {P : X → Prop} (h : ∃ x ∈ l, P x) :
    ∃ pre x post, l = pre ++ x :: post ∧ P x ∧ ∀ y ∈ pre, ¬ P y := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    by_cases hy : P y
    · exact ⟨[], y, l, rfl, hy, by simp⟩
    · obtain ⟨x, hx, hP⟩ := h
      obtain ⟨pre, x', post, e, h1, h2⟩ := ih ⟨x, (List.mem_cons.1 hx).resolve_left fun e => hy (e ▸ hP), hP⟩
      refine ⟨y :: pre, x', post, by rw [e]; rfl, h1, fun w hw => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hy
      · exact h2 w hw
end Fold

variable {F : Field₂} {M : EtaMac}

section Fill
variable (A : Mat) (piece : Party → ModPair) (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (keys : Party → PairKey)

/-- The state with the seed `θ` planted for the entry `x`. -/
def plantAt (ps : PState F M) (x : Request × Sid) (θ : Seed F M) : PState F M :=
  { ps with
    seeds := update ps.seeds (c.party, x.2) (some θ)
    planted := update ps.planted x.2 (some x.1) }
/-- The state with the waiting values `ω` at a name. -/
def waitAt (ps : PState F M) (sd : Sid) (ω : Laws.Fields M) : PState F M :=
  { ps with waiting := update ps.waiting sd (some ω) }
/-- The state with other notes of read seeds and of keys. -/
def noteP (r : List (Party × Sid)) (k : List B32) (ps : PState F M) : PState F M := { ps with readSeeds := r, hiddenKeys := k }
/-- The state with another state of signing. -/
def protoP (st : Protocol.State M) (ps : PState F M) : PState F M := { ps with proto := st }
/-- The state with a seed drawn. -/
def seedP (k : Party × Sid) (θ : Seed F M) (ps : PState F M) : PState F M := { ps with seeds := update ps.seeds k (some θ) }
theorem plantAt_seeds (ps : PState F M) (x : Request × Sid) (θ : Seed F M) :
    (plantAt c ps x θ).seeds = update ps.seeds (c.party, x.2) (some θ) := rfl
theorem plantAt_planted (ps : PState F M) (x : Request × Sid) (θ : Seed F M) :
    (plantAt c ps x θ).planted = update ps.planted x.2 (some x.1) := by simp only [plantAt]
theorem plantAt_waiting (ps : PState F M) (x : Request × Sid) (θ : Seed F M) : (plantAt c ps x θ).waiting = ps.waiting := by
  simp only [plantAt]
theorem waitAt_planted (ps : PState F M) (sd : Sid) (ω : Laws.Fields M) : (waitAt ps sd ω).planted = ps.planted := by
  simp only [waitAt]
theorem waitAt_waiting (ps : PState F M) (sd : Sid) (ω : Laws.Fields M) :
    (waitAt ps sd ω).waiting = update ps.waiting sd (some ω) := by simp only [waitAt]
theorem seedP_seeds (k : Party × Sid) (θ : Seed F M) (ps : PState F M) : (seedP k θ ps).seeds = update ps.seeds k (some θ) := rfl
/-- The law of a planted seed: the seed drawn so far, or a uniform one. -/
def seedLaw (rs : RandState F M) (sd : Sid) : PMF (Seed F M) :=
  match rs.seeds (c.party, sd) with | some v => PMF.pure v | none => unif (Seed F M)
/-- The law of the waiting values of the entry `x` at the seed `θ`. -/
def waitLaw (ps : PState F M) (x : Request × Sid) (θ : Seed F M) : PMF (Laws.Fields M) :=
  plantKernel c A piece x.1 x.2 (knownOf Fpr keys x.1) (ps.hiddenAt c) ps.planted (ps.heldX (hiddenPiece c x.1.plan.roles)) θ

theorem fillName_eq (z : RState F M) (rs : RandState F M) (ps : PState F M) (x : Request × Sid) :
    fillName A piece Fpr c keys z rs ps x = if Plants c x.1 ∧ ps.planted x.2 = none then
      (seedLaw c rs x.2).bind fun θ => if x.2 ∈ z.settled then PMF.pure (plantAt c ps x θ) else
        (waitLaw A piece Fpr c keys ps x θ).map fun ω => waitAt (plantAt c ps x θ) x.2 ω
    else PMF.pure ps := by
  unfold fillName seedLaw
  by_cases hc : Plants c x.1 ∧ ps.planted x.2 = none
  · rw [if_pos hc, if_pos hc]; cases rs.seeds (c.party, x.2) <;> simp only [plantAt, waitAt, waitLaw]
  · rw [if_neg hc, if_neg hc]

variable {A piece Fpr c keys}
theorem mem_seedLaw {rs : RandState F M} {sd : Sid} {θ : Seed F M} (h : θ ∈ (seedLaw c rs sd).support) {v : Seed F M}
    (hv : rs.seeds (c.party, sd) = some v) : θ = v := by
  unfold seedLaw at h; rw [hv] at h; exact (PMF.mem_support_pure_iff _ _).1 h

/-- The results of one entry. -/
theorem mem_fillName {z : RState F M} {rs : RandState F M} {ps ps' : PState F M} {x : Request × Sid}
    (h : ps' ∈ (fillName A piece Fpr c keys z rs ps x).support) :
    (¬ (Plants c x.1 ∧ ps.planted x.2 = none) ∧ ps' = ps) ∨ ((Plants c x.1 ∧ ps.planted x.2 = none) ∧
      ∃ θ ∈ (seedLaw c rs x.2).support, (x.2 ∈ z.settled ∧ ps' = plantAt c ps x θ) ∨
        (x.2 ∉ z.settled ∧ ∃ ω, ps' = waitAt (plantAt c ps x θ) x.2 ω)) := by
  rw [fillName_eq] at h
  by_cases hc : Plants c x.1 ∧ ps.planted x.2 = none
  · rw [if_pos hc] at h
    obtain ⟨θ, hθ, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    refine .inr ⟨hc, θ, hθ, ?_⟩
    split_ifs at h with hs
    · exact .inl ⟨hs, (PMF.mem_support_pure_iff _ _).1 h⟩
    · obtain ⟨ω, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      exact .inr ⟨hs, ω, e.symm⟩
  · rw [if_neg hc] at h
    exact .inl ⟨hc, (PMF.mem_support_pure_iff _ _).1 h⟩

variable (c) in
/-- What a state that `fill` reaches after the entries `l` holds. -/
structure Over (z : RState F M) (rs : RandState F M) (l : List (Request × Sid)) (ps : PState F M) : Prop where
  proto : ps.proto = rs.proto
  readSeeds : ps.readSeeds = rs.readSeeds
  hiddenKeys : ps.hiddenKeys = rs.hiddenKeys
  index : ps.index = z.index
  held : ∀ k v, rs.seeds k = some v → ps.seeds k = some v
  free : ∀ p sd, (p ≠ c.party ∨ ps.planted sd = none) → ps.seeds (p, sd) = rs.seeds (p, sd)
  seed : ∀ sd rq, ps.planted sd = some rq → ps.seeds (c.party, sd) ≠ none ∧ Plants c rq ∧ (rq, sd) ∈ l
  all : ∀ x ∈ l, Plants c x.1 → ps.planted x.2 ≠ none
  waiting : ∀ sd, ps.planted sd = none → ps.waiting sd = none

theorem over_base (z : RState F M) (rs : RandState F M) : Over c z rs [] (fillBase z rs) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ _ => rfl, fun _ _ h => by simp [fillBase] at h, by simp, fun _ _ => rfl⟩

theorem Over.plant {z : RState F M} {rs : RandState F M} {l : List (Request × Sid)} {ps : PState F M} (h : Over c z rs l ps)
    {x : Request × Sid} (hc : Plants c x.1 ∧ ps.planted x.2 = none) {θ : Seed F M} (hθ : θ ∈ (seedLaw c rs x.2).support) :
    Over c z rs (l ++ [x]) (plantAt c ps x θ) := by
  refine ⟨h.proto, h.readSeeds, h.hiddenKeys, h.index, fun k v hk => ?_, fun p sd hp => ?_, fun sd rq hp => ?_,
    fun y hy hP => ?_, fun sd hp => ?_⟩
  · rw [plantAt_seeds]
    by_cases e : k = (c.party, x.2)
    · subst e; rw [update_self, mem_seedLaw hθ hk]
    · rw [update_of_ne e]; exact h.held k v hk
  · rw [plantAt_seeds]
    have hne : (p, sd) ≠ (c.party, x.2) := by
      rintro ⟨rfl, rfl⟩
      rcases hp with hp | hp
      · exact hp rfl
      · simp [plantAt] at hp
    rw [update_of_ne hne]
    refine h.free p sd (hp.imp_right fun hp => ?_)
    by_cases e : sd = x.2
    · subst e; exact hc.2
    · simpa [plantAt, update_of_ne e] using hp
  · by_cases e : sd = x.2
    · subst e
      simp only [plantAt, update_self, Option.some.injEq] at hp
      subst hp
      exact ⟨by simp [plantAt], hc.1, by simp⟩
    · simp only [plantAt, update_of_ne e] at hp
      obtain ⟨h1, h2, h3⟩ := h.seed sd rq hp
      refine ⟨?_, h2, List.mem_append_left _ h3⟩
      rwa [plantAt_seeds, update_of_ne (by simpa using e)]
  · rw [plantAt_planted]
    by_cases e : y.2 = x.2
    · rw [e, update_self]; simp
    · rw [update_of_ne e]
      rcases List.mem_append.1 hy with hy | hy
      · exact h.all y hy hP
      · exact absurd (by rw [List.mem_singleton.1 hy]) e
  · by_cases e : sd = x.2
    · subst e; simp [plantAt] at hp
    · exact h.waiting sd (by simpa [plantAt, update_of_ne e] using hp)

theorem Over.wait {z : RState F M} {rs : RandState F M} {l : List (Request × Sid)} {ps : PState F M} (h : Over c z rs l ps)
    {sd : Sid} (hp : ps.planted sd ≠ none) (ω : Laws.Fields M) : Over c z rs l (waitAt ps sd ω) := by
  constructor <;> simp only [waitAt]
  exacts [h.proto, h.readSeeds, h.hiddenKeys, h.index, h.held, h.free, h.seed, h.all, fun s' hs => by
    rw [update_of_ne (by rintro rfl; exact hp hs)]; exact h.waiting s' hs]

theorem Over.step {z : RState F M} {rs : RandState F M} {l : List (Request × Sid)} {ps ps' : PState F M}
    (h : Over c z rs l ps) {x : Request × Sid} (h' : ps' ∈ (fillName A piece Fpr c keys z rs ps x).support) :
    Over c z rs (l ++ [x]) ps' := by
  rcases mem_fillName h' with ⟨hc, rfl⟩ | ⟨hc, θ, hθ, ⟨-, rfl⟩ | ⟨-, ω, rfl⟩⟩
  · refine ⟨h.proto, h.readSeeds, h.hiddenKeys, h.index, h.held, h.free, fun sd rq hp => ?_, fun y hy hP => ?_, h.waiting⟩
    · obtain ⟨h1, h2, h3⟩ := h.seed sd rq hp
      exact ⟨h1, h2, List.mem_append_left _ h3⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact h.all y hy hP
      · rw [List.mem_singleton.1 hy] at hP ⊢; exact fun e => hc ⟨hP, e⟩
  · exact h.plant hc hθ
  · exact (h.plant hc hθ).wait (by rw [plantAt_planted, update_self]; simp) ω

theorem Over.fold {z : RState F M} {rs : RandState F M} (l : List (Request × Sid)) {l₀ : List (Request × Sid)}
    {ps : PState F M} (h : Over c z rs l₀ ps) :
    ∀ ps' ∈ (l.foldlM (fillName A piece Fpr c keys z rs) ps).support, Over c z rs (l₀ ++ l) ps' := by
  induction l generalizing l₀ ps with
  | nil => intro ps' h'; rw [foldlM_nil', PMF.mem_support_pure_iff] at h'; subst h'; simpa using h
  | cons x l ih =>
    intro ps' h'
    rw [foldlM_cons', PMF.mem_support_bind_iff] at h'
    obtain ⟨ps₁, h₁, h₂⟩ := h'
    simpa using ih (h.step h₁) ps' h₂

/-- **Each result of `fill`** holds what `Over` says for all the names. -/
theorem over_fill {z : RState F M} {rs : RandState F M} {ps : PState F M} (h : ps ∈ (fill A piece Fpr c keys z rs).support) :
    Over c z rs z.names ps := by
  simpa using Over.fold z.names (over_base z rs) ps h

/-- A name that no entry plants stays unplanted along one entry. -/
theorem planted_none_step {z : RState F M} {rs : RandState F M} {ps ps' : PState F M} {x : Request × Sid} {sd : Sid}
    (hx : x.2 = sd → ¬ Plants c x.1) (hp : ps.planted sd = none)
    (h' : ps' ∈ (fillName A piece Fpr c keys z rs ps x).support) : ps'.planted sd = none := by
  rcases mem_fillName h' with ⟨-, rfl⟩ | ⟨hc, θ, -, ⟨-, rfl⟩ | ⟨-, ω, rfl⟩⟩
  · exact hp
  all_goals
    have e : sd ≠ x.2 := fun e => hx e.symm hc.1
    simpa [waitAt, plantAt, update_of_ne e] using hp

/-- A planted name keeps its request and its waiting values along one entry. -/
theorem planted_some_step {z : RState F M} {rs : RandState F M} {ps ps' : PState F M} {x : Request × Sid} {sd : Sid}
    (hp : ps.planted sd ≠ none) (h' : ps' ∈ (fillName A piece Fpr c keys z rs ps x).support) :
    ps'.planted sd = ps.planted sd ∧ ps'.waiting sd = ps.waiting sd := by
  rcases mem_fillName h' with ⟨-, rfl⟩ | ⟨hc, θ, -, ⟨-, rfl⟩ | ⟨-, ω, rfl⟩⟩
  · exact ⟨rfl, rfl⟩
  all_goals
    have e : sd ≠ x.2 := fun e => hp (e ▸ hc.2)
    simp [waitAt, plantAt, update_of_ne e]

/-- **A change that passes through one entry**: it keeps the planted requests, and what the law of the waiting values reads,
and it commutes with planting. -/
theorem fillName_map (τ : PState F M → PState F M) {z₁ z₂ : RState F M} {rs₁ rs₂ : RandState F M} {ps : PState F M}
    {x : Request × Sid} (hp : (τ ps).planted = ps.planted)
    (hs : Plants c x.1 → ps.planted x.2 = none → rs₂.seeds (c.party, x.2) = rs₁.seeds (c.party, x.2) ∧
      (x.2 ∈ z₂.settled ↔ x.2 ∈ z₁.settled))
    (hh : ∀ s' rq', ps.planted s' = some rq' → (τ ps).seeds (c.party, s') = ps.seeds (c.party, s'))
    (ho : ∀ s' rq' (n : Fin cap), ps.planted s' = some rq' → n.val < rq'.plan.fresh → rq'.plan.roles = x.1.plan.roles →
      (τ ps).heldX (hiddenPiece c x.1.plan.roles) s' n = ps.heldX (hiddenPiece c x.1.plan.roles) s' n)
    (h1 : Plants c x.1 → ps.planted x.2 = none → ∀ θ, τ (plantAt c ps x θ) = plantAt c (τ ps) x θ)
    (h2 : Plants c x.1 → ps.planted x.2 = none → ∀ θ ω,
      τ (waitAt (plantAt c ps x θ) x.2 ω) = waitAt (plantAt c (τ ps) x θ) x.2 ω) :
    fillName A piece Fpr c keys z₂ rs₂ (τ ps) x = (fillName A piece Fpr c keys z₁ rs₁ ps x).map τ := by
  rw [fillName_eq, fillName_eq, hp]
  by_cases hc : Plants c x.1 ∧ ps.planted x.2 = none
  · rw [if_pos hc, if_pos hc]
    obtain ⟨e1, e2⟩ := hs hc.1 hc.2
    have e3 : seedLaw c rs₂ x.2 = seedLaw c rs₁ x.2 := by unfold seedLaw; rw [e1]
    rw [e3, PMF.map_bind]
    congr 1
    funext θ
    by_cases hset : x.2 ∈ z₁.settled
    · rw [if_pos hset, if_pos (e2.2 hset), PMF.pure_map, h1 hc.1 hc.2]
    · rw [if_neg hset, if_neg fun h => hset (e2.1 h), PMF.map_comp]
      have e4 : waitLaw A piece Fpr c keys (τ ps) x θ = waitLaw A piece Fpr c keys ps x θ := by
        unfold waitLaw
        rw [hp]
        exact plantKernel_congr c A piece x.1 x.2 _ θ (fun s' rq' h => by unfold PState.hiddenAt; rw [hh s' rq' h]) ho
      rw [e4]
      congr 1
      funext ω
      exact (h2 hc.1 hc.2 θ ω).symm
  · rw [if_neg hc, if_neg hc, PMF.pure_map]

variable (A piece Fpr c keys)
/-- `fill` reads of the engine's state the names, the batches that joined and the index. -/
theorem fill_congr {z z' : RState F M} (rs : RandState F M) (hn : z'.names = z.names) (hs : z'.settled = z.settled)
    (hi : z'.index = z.index) : fill A piece Fpr c keys z' rs = fill A piece Fpr c keys z rs := by
  have e : fillName A piece Fpr c keys z' rs = fillName A piece Fpr c keys z rs := by
    funext ps x; rw [fillName_eq, fillName_eq, hs]
  unfold fill fillBase
  rw [e, hn, hi]

/-- **A new name** adds one entry. -/
theorem fill_named (z : RState F M) (rs : RandState F M) (rq : Request) (sd : Sid) :
    fill A piece Fpr c keys (z.named rq sd) rs =
      (fill A piece Fpr c keys z rs).bind fun ps => fillName A piece Fpr c keys z rs ps (rq, sd) := by
  have hs : (z.named rq sd).settled = z.settled := by unfold RState.named; split_ifs <;> simp [RState.reads]
  have hi : (z.named rq sd).index = z.index := by unfold RState.named; split_ifs <;> simp [RState.reads]
  have hn : (z.named rq sd).names = z.names ++ [(rq, sd)] := by unfold RState.named; split_ifs <;> simp [RState.reads]
  have e : fillName A piece Fpr c keys (z.named rq sd) rs = fillName A piece Fpr c keys z rs := by
    funext ps x; rw [fillName_eq, fillName_eq, hs]
  unfold fill fillBase
  rw [e, hn, hi, foldlM_append']
  congr 1
  funext ps
  rw [foldlM_cons']
  exact PMF.bind_pure _

/-- The notes of read seeds and of keys pass through `fill`. -/
theorem fill_note (z : RState F M) (rs : RandState F M) (r : List (Party × Sid)) (k : List B32) :
    fill A piece Fpr c keys z { rs with readSeeds := r, hiddenKeys := k } =
      (fill A piece Fpr c keys z rs).map (noteP r k) :=
  foldlM_map _ _ (noteP r k) (fun _ => True) z.names
    (fun _ _ _ _ => fillName_map (noteP r k) rfl (fun _ _ => ⟨rfl, Iff.rfl⟩) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ => by simp only [noteP, plantAt]) fun _ _ _ _ => by simp only [noteP, plantAt, waitAt])
    (fun _ _ _ _ _ _ => trivial) (fillBase z rs) trivial

/-- A step of signing that keeps the pieces of each nonce passes through `fill`. -/
theorem fill_proto (z : RState F M) (rs : RandState F M) (st : Protocol.State M)
    (h : ∀ k d, (st.nonces.getD k d).X = (rs.proto.nonces.getD k d).X) :
    fill A piece Fpr c keys z { rs with proto := st } = (fill A piece Fpr c keys z rs).map (protoP st) := by
  refine foldlM_map _ _ (protoP st) (fun ps => ps.proto = rs.proto) z.names
    (fun ps x _ hp => fillName_map (protoP st) rfl (fun _ _ => ⟨rfl, Iff.rfl⟩) (fun _ _ _ => rfl) (fun s' _ n _ _ _ => ?_)
      (fun _ _ _ => by simp only [protoP, plantAt]) fun _ _ _ _ => by simp only [protoP, plantAt, waitAt])
    (fun ps x _ hp ps' h' => ?_) (fillBase z rs) rfl
  · unfold PState.heldX
    rw [show (protoP st ps).indexOf (s', n.val) = ps.indexOf (s', n.val) from rfl]
    cases ps.indexOf (s', n.val) with
    | none => rfl
    | some k => dsimp only [protoP]; rw [h, hp]
  · rcases mem_fillName h' with ⟨-, rfl⟩ | ⟨-, θ, -, ⟨-, rfl⟩ | ⟨-, ω, rfl⟩⟩ <;> exact hp

/-- The name is planted: an entry of the names has it, for a request that the compact simulator plants. -/
def Planted (z : RState F M) (sd : Sid) : Prop := ∃ x ∈ z.names, x.2 = sd ∧ Plants c x.1

/-- The draw of a seed that is not planted passes through `fill`. -/
theorem fill_free (z : RState F M) (rs : RandState F M) (p : Party) (sd : Sid) (θ : Seed F M)
    (hp : p ≠ c.party ∨ ¬ Planted c z sd) :
    fill A piece Fpr c keys z { rs with seeds := update rs.seeds (p, sd) (some θ) } =
      (fill A piece Fpr c keys z rs).map (seedP (p, sd) θ) := by
  have hne : ∀ x ∈ z.names, Plants c x.1 → (c.party, x.2) ≠ (p, sd) := by
    rintro x hx hP ⟨rfl, rfl⟩
    rcases hp with hp | hp
    · exact hp rfl
    · exact hp ⟨x, hx, rfl, hP⟩
  refine foldlM_map _ _ (seedP (p, sd) θ) (fun ps => p = c.party → ps.planted sd = none) z.names
    (fun ps x hx hI => fillName_map (seedP (p, sd) θ) rfl (fun hP _ => ⟨update_of_ne (hne x hx hP) _ _, Iff.rfl⟩) (fun s' rq' h => ?_)
      (fun _ _ _ _ _ _ => rfl) (fun hP _ θ' => ?_) fun hP _ θ' ω => ?_) (fun ps x hx hI ps' h' e => ?_) (fillBase z rs)
    fun _ => rfl
  · rw [seedP_seeds]
    refine update_of_ne ?_ _ _
    rintro ⟨rfl, rfl⟩
    rw [hI rfl] at h; cases h
  · simp only [seedP, plantAt, update_comm (hne x hx hP)]
  · simp only [seedP, waitAt, plantAt, update_comm (hne x hx hP)]
  · refine planted_none_step (fun ex hP => ?_) (hI e) h'
    exact hne x hx hP (by rw [ex, e])

/-- **The first read of a planted seed**: `fill` draws the seed uniformly, so the draw may come first. -/
theorem fill_read (z : RState F M) (rs : RandState F M) (sd : Sid) (hp : Planted c z sd) (hn : rs.seeds (c.party, sd) = none) :
    fill A piece Fpr c keys z rs = (unif (Seed F M)).bind fun θ =>
      fill A piece Fpr c keys z { rs with seeds := update rs.seeds (c.party, sd) (some θ) } := by
  obtain ⟨pre, x, post, e, ⟨ex, hP⟩, hpre⟩ := split_first (P := fun x : Request × Sid => x.2 = sd ∧ Plants c x.1) hp
  subst ex
  unfold fill
  simp only [e, foldlM_append', foldlM_cons']
  have hI := foldlM_inv (fillName A piece Fpr c keys z rs) (fun ps => ps.planted x.2 = none) pre
    (fun ps y hy h ps' h' => planted_none_step (fun ey hPy => hpre y hy ⟨ey, hPy⟩) h h') (fillBase z rs) rfl
  -- Before the name, the seed passes through the entries.
  have e1 (θ : Seed F M) : pre.foldlM (fillName A piece Fpr c keys z
      { rs with seeds := update rs.seeds (c.party, x.2) (some θ) }) (fillBase z { rs with seeds := update rs.seeds (c.party, x.2) (some θ) }) =
      (pre.foldlM (fillName A piece Fpr c keys z rs) (fillBase z rs)).map (seedP (c.party, x.2) θ) := by
    have hne : ∀ y ∈ pre, Plants c y.1 → (c.party, y.2) ≠ (c.party, x.2) := by
      intro y hy hPy e'
      exact hpre y hy ⟨(Prod.mk.inj e').2, hPy⟩
    refine foldlM_map _ _ (seedP (c.party, x.2) θ) (fun ps => ps.planted x.2 = none) pre
      (fun ps y hy hI => fillName_map (seedP (c.party, x.2) θ) rfl (fun hPy _ => ⟨update_of_ne (hne y hy hPy) _ _, Iff.rfl⟩) (fun s' rq' h => ?_)
        (fun _ _ _ _ _ _ => rfl) (fun hPy _ θ' => ?_) fun hPy _ θ' ω => ?_)
      (fun ps y hy h ps' h' => planted_none_step (fun ey hPy => hpre y hy ⟨ey, hPy⟩) h h') (fillBase z rs) rfl
    · rw [seedP_seeds]
      refine update_of_ne ?_ _ _
      intro e'
      rw [(Prod.mk.inj e').2, hI] at h; cases h
    · simp only [seedP, plantAt, update_comm (hne y hy hPy)]
    · simp only [seedP, waitAt, plantAt, update_comm (hne y hy hPy)]
  -- After the name, the entries read no other seed.
  have e2 (θ : Seed F M) (ps : PState F M) (h : ps.planted x.2 ≠ none) :
      post.foldlM (fillName A piece Fpr c keys z { rs with seeds := update rs.seeds (c.party, x.2) (some θ) }) ps =
        post.foldlM (fillName A piece Fpr c keys z rs) ps := by
    have := foldlM_map (fillName A piece Fpr c keys z rs)
      (fillName A piece Fpr c keys z { rs with seeds := update rs.seeds (c.party, x.2) (some θ) }) id
      (fun ps => ps.planted x.2 ≠ none) post
      (fun ps y _ hI => fillName_map id rfl (fun _ hy => ⟨update_of_ne (fun e' : (c.party, y.2) = (c.party, x.2) => hI ((Prod.mk.inj e').2 ▸ hy)) _ _, Iff.rfl⟩)
        (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ => rfl)
      (fun ps y _ h ps' h' => by rw [(planted_some_step h h').1]; exact h) ps h
    rwa [PMF.map_id] at this
  simp only [e1, PMF.bind_map]
  rw [PMF.bind_comm]
  refine bind_congr_support _ fun ps hps => ?_
  have hc : Plants c x.1 ∧ ps.planted x.2 = none := ⟨hP, hI ps hps⟩
  rw [fillName_eq, if_pos hc]
  have e3 : seedLaw c rs x.2 = unif (Seed F M) := by unfold seedLaw; rw [hn]
  rw [e3, PMF.bind_bind]
  congr 1
  funext θ
  simp only [Function.comp]
  rw [fillName_eq, if_pos (show Plants c x.1 ∧ (seedP (c.party, x.2) θ ps).planted x.2 = none from hc)]
  have e4 : seedLaw c { rs with seeds := update rs.seeds (c.party, x.2) (some θ) } x.2 = PMF.pure θ := by
    unfold seedLaw; simp only [update_self]
  have e5 : plantAt c (seedP (c.party, x.2) θ ps) x θ = plantAt c ps x θ := by
    simp only [seedP, plantAt, update_idem]
  have e6 : waitLaw A piece Fpr c keys (seedP (c.party, x.2) θ ps) x θ =
      waitLaw A piece Fpr c keys ps x θ := by
    refine plantKernel_congr c A piece x.1 x.2 _ θ (fun s' rq' h => ?_) fun _ _ _ _ _ _ => rfl
    have : s' ≠ x.2 := by rintro rfl; exact absurd (hc.2.symm.trans h) (by simp)
    simp only [PState.hiddenAt, seedP_seeds, update_of_ne (show (c.party, s') ≠ (c.party, x.2) by simpa using this)]
  rw [e4, PMF.pure_bind, e5, e6]
  refine bind_congr_support _ fun ps' h' => (e2 θ ps' ?_).symm
  split_ifs at h'
  · rw [(PMF.mem_support_pure_iff _ _).1 h']; simp [plantAt]
  · obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h'; simp [waitAt, plantAt]
end Fill
end Nunatak.Engine.SimHop
