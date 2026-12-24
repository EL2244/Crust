import Nunatak.Engine.Proof.Hosts.KeepSeeds
import Nunatak.Engine.Proof.Posterior.Pieces
import Nunatak.Engine.Proof.SimHop.Statement
/-! # Where the held seeds lie, and the range of signing's index

In the engine over the hook with random seeds and a framed kernel, each seed that the hook holds lies at a name that the oracle
gave or that a plan read, and each index of a nonce that joined signing names a record of signing. Every step keeps both. -/
noncomputable section
namespace Nunatak.Engine.Assemble
open Classical Function Common Nunatak.Engine.Hosts Nunatak.Engine.Coin
open Nunatak.Protocol hiding leaves_bind leaves_pure leaves_map leaves_mono
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- Each seed that the hook holds lies at a name that the oracle gave or that a plan read, and each index of a nonce that
joined signing is below the count of signing's nonces. -/
structure Side (z : RState F M) (st : RandState F M) : Prop where
  held : ∀ p sd, (st.seeds (p, sd)).isSome → sd ∈ z.names.map (·.2) ∨ sd ∈ z.read
  index : ∀ e ∈ z.index, e.2 < st.proto.nonces.length

theorem side_init : Side (RState.init F M) RandState.init := ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩

/-- A state with more names and read names, the same index, no new seed and no fewer nonces. -/
theorem Side.mono {z z' : RState F M} {st st' : RandState F M} (h : Side z st) (hn : z.names ⊆ z'.names)
    (hr : z.read ⊆ z'.read) (hi : z'.index = z.index) (hs : st'.seeds = st.seeds)
    (hp : st.proto.nonces.length ≤ st'.proto.nonces.length) : Side z' st' :=
  ⟨fun p sd e => (h.held p sd (hs ▸ e)).imp (fun m => List.map_subset _ hn m) fun m => hr m,
    fun e he => lt_of_lt_of_le (h.index e (hi ▸ he)) hp⟩
theorem Side.same {z z' : RState F M} {st : RandState F M} (h : Side z st) (hn : z'.names = z.names) (hr : z'.read = z.read)
    (hi : z'.index = z.index) : Side z' st := h.mono (hn ▸ fun _ m => m) (hr ▸ fun _ m => m) hi rfl le_rfl
theorem Side.named {z : RState F M} {st : RandState F M} (h : Side z st) (rq : Request) (sd : Sid) :
    Side (z.named rq sd) st := by
  refine h.mono ?_ ?_ ?_ rfl le_rfl <;> unfold RState.named <;> split_ifs <;> simp [RState.reads]
theorem Side.slip {z : RState F M} {st : RandState F M} (h : Side z st) (k : SlipKind) (b : Prop) : Side (z.slip k b) st :=
  h.same (by simp) (by simp) (by simp)
theorem Side.failRun {z : RState F M} {st : RandState F M} (h : Side z st) (i : ℕ) (r : Run F M) :
    Side (z.failRun i r) st := by
  refine h.same ?_ ?_ ?_ <;> unfold RState.failRun <;> split_ifs <;> rfl
/-- A well-formed request that the oracle just named has its old names read. -/
theorem named_read (z : RState F M) {rq : Request} (sd : Sid) (h : rq.plan.Ok) :
    ∀ o ∈ rq.plan.old, o.1 ∈ (z.named rq sd).read := by
  intro o ho
  unfold RState.named
  rw [if_pos h]
  simp only [RState.slip_read, RState.reads, List.mem_append]
  exact .inr (List.mem_map_of_mem ho)
/-- A run's request lies under the run's name, and its old names were read. -/
theorem run_named {c : Corruption} {z : RState F M} (hz : z.Good c) {r : Run F M} (hr : r ∈ z.runs) {rq : Request} {sd : Sid}
    (hrq : r.request = some rq) (hsd : r.sid = some sd) : (rq, sd) ∈ z.names ∧ ∀ o ∈ rq.plan.old, o.1 ∈ z.read := by
  obtain ⟨rq', e, hn⟩ := hz.names.runs r hr sd hsd
  obtain rfl : rq' = rq := Option.some.inj (e.symm.trans hrq)
  exact ⟨hn, fun o ho => (hz.names.old _ hn ((Run.request_some hrq).1 ▸ (hz.honest r hr).2.2) o ho).1⟩

variable (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey) [EarlyRule] (W : World) (a : Rho × Mat)
  (s : Pair) (piece : Party → ModPair)
/-- The state `st'` holds no seed that `st` does not hold, but at the names that `N` marks. -/
def NewAt (N : Sid → Prop) (st st' : RandState F M) : Prop :=
  ∀ p sd, (st'.seeds (p, sd)).isSome → (st.seeds (p, sd)).isSome ∨ N sd
omit [EarlyRule] in
theorem NewAt.trans {N : Sid → Prop} {st st' st'' : RandState F M} (h : NewAt N st st') (h' : NewAt N st' st'') :
    NewAt N st st'' := fun p sd e => (h' p sd e).elim (h p sd) .inr

theorem src_new {N : Sid → Prop} (p : Party) (o : Option Request) {sd : Sid} (hN : N sd) (st : RandState F M) :
    Leaves (fun r => NewAt N st r.2) ((hk c W a s piece Fpr keys).src p o sd st) := by
  rw [src_eq]
  refine lv_ite (fun _ => leaves_map _ ?_) fun _ => leaves_pure fun _ _ e => .inl e
  unfold drawAt
  cases st.seeds (p, sd)
  · refine leaves_bind_all _ fun v => leaves_pure fun p' sd' e => ?_
    rw [noteAt_seeds] at e
    by_cases h : (p', sd') = (p, sd)
    · cases h; exact .inr hN
    · exact .inl (by rwa [show ({ st with seeds := update st.seeds (p, sd) (some v) } : RandState F M).seeds (p', sd') =
        st.seeds (p', sd') from update_of_ne h _ _] at e)
  · exact leaves_pure fun _ _ e => .inl (by rwa [noteAt_seeds] at e)
theorem fetch_new {N : Sid → Prop} (p : Party) {rq : Request} {sd : Sid} (hN : N sd) (hO : ∀ o ∈ rq.plan.old, N o.1)
    (st : RandState F M) : Leaves (fun r => NewAt N st r.2) ((hk c W a s piece Fpr keys).fetch p rq sd st) := by
  have key : ∀ (l : List (Sid × Fin cap)), (∀ o ∈ l, N o.1) → ∀ acc : List (Sid × Seed F M) × RandState F M,
      Leaves (fun r => NewAt N acc.2 r.2) (l.foldlM (fun (acc : List (Sid × Seed F M) × RandState F M) x => do
        let (v, s) ← (hk c W a s piece Fpr keys).src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) acc) := by
    intro l
    induction l with
    | nil => exact fun _ _ => leaves_pure fun _ _ e => .inl e
    | cons x l ih =>
      intro hl acc
      rw [List.foldlM_cons]
      refine leaves_bind_of (G := fun b => NewAt N acc.2 b.2)
        (leaves_bind_of (src_new c Fpr keys W a s piece p none (hl x List.mem_cons_self) acc.2) fun q hq => leaves_pure hq)
        fun b hb => leaves_mono (ih (fun o ho => hl o (List.mem_cons_of_mem _ ho)) b) fun _ hr => hb.trans hr
  unfold Hook.fetch
  refine leaves_bind_of (src_new c Fpr keys W a s piece p _ hN st) fun q hq => ?_
  exact leaves_bind_of (key _ hO ([], q.2)) fun r hr => leaves_pure (hq.trans hr)

variable (A : Mat) (κ : FieldKernel F M) (pk : Party → ModPair)
/-- The hook with random seeds whose batches join signing through the framed kernel of `κ` under the matrix `A` and the pieces `pk`. -/
abbrev hookFramed : Hook F M W (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (RandState F M) :=
  { Hook.random W c a s piece Fpr keys with settle := framed c A pk W κ }

/-- A read of the seeds of a named request whose old names were read keeps both facts. -/
theorem seedsZ_side {rq : Request} {sd : Sid} {z : RState F M} {st : RandState F M} (h : Side z st)
    (hn : (rq, sd) ∈ z.names) (ho : ∀ o ∈ rq.plan.old, o.1 ∈ z.read) :
    Leaves (fun q => Side q.2.1 q.2.2) ((hookFramed c Fpr keys W a s piece A κ pk).seedsZ c rq sd z st) := by
  have hN : sd ∈ z.names.map (·.2) ∨ sd ∈ z.read := .inl (List.mem_map_of_mem (f := (·.2)) hn)
  have one (p : Party) (t : RandState F M) := fetch_new c Fpr keys W a s piece
    (N := fun s' => s' ∈ z.names.map (·.2) ∨ s' ∈ z.read) p (rq := rq) hN (fun o h => .inr (ho o h)) t
  have new : Leaves (fun q => NewAt (fun s' => s' ∈ z.names.map (·.2) ∨ s' ∈ z.read) st q.2.2)
      ((hk c W a s piece Fpr keys).seedsZ c rq sd z st) := by
    unfold Hook.seedsZ Hook.seeds
    simp only [bind_assoc]
    refine leaves_bind_of (one _ st) fun q₀ h₀ => ?_
    obtain ⟨f₀, s₀⟩ := q₀
    simp only [bind_assoc]
    refine leaves_bind_of (one _ s₀) fun q₁ h₁ => ?_
    obtain ⟨f₁, s₁⟩ := q₁
    simp only [bind_assoc]
    exact leaves_bind_of (one _ s₁) fun q₂ h₂ => leaves_pure (h₀.trans (h₁.trans h₂))
  refine leaves_mono (leaves_and (leaves_and new (seedsZ_view c Fpr keys W a s piece rq sd z st))
    (seedsZ_frame (hk c W a s piece Fpr keys) c rq sd z st)) fun q hq => ?_
  obtain ⟨⟨hw, -, hp, -⟩, -, e₁, e₂, -, -, e₃, -⟩ := hq
  refine ⟨fun p s' e => ?_, fun e he => ?_⟩
  · rw [e₁, e₂]; exact (hw p s' e).elim (h.held p s') id
  · rw [hp]; exact h.index e (e₃ ▸ he)
theorem run_side {α : Type} (p : Ask F M α) (st : RandState F M) :
    Leaves (fun q => q.2 = st) ((hookFramed c Fpr keys W a s piece A κ pk).run p st) := run_random c Fpr keys W a s piece p st
theorem ora_side (y : W.Q ⊕ Call F M) (st : RandState F M) :
    Leaves (fun q => q.2 = st) ((hookFramed c Fpr keys W a s piece A κ pk).ora y st) :=
  leaves_map _ (leaves_true (fun _ => rfl) _)
omit [EarlyRule] in
/-- A batch that joins signing through a framed kernel keeps both facts. -/
theorem join_side {z : RState F M} {st : RandState F M} (h : Side z st) (seed : Piece → Sid → Seed F M) (rq : Request)
    (sd : Sid) : Leaves (fun q => Side (z.join rq sd q.2) q.1) (framed c A pk W κ seed rq sd z st) := by
  refine leaves_bind_all _ fun ω => leaves_pure ⟨h.held, fun e he => ?_⟩
  show e.2 < (st.proto.nonces ++ _).length
  rw [List.length_append, List.length_map, List.length_range]
  rcases List.mem_append.1 he with he | he
  · exact lt_of_lt_of_le (h.index e he) (Nat.le_add_right _ _)
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
    rw [List.getElem_zipWith]
    have hj' : j < rq.plan.fresh := by
      rw [List.length_zipWith, List.length_range] at hj; omega
    simp only [ideal, List.getElem_map, List.getElem_range]
    omega

variable {c} (pc : Party → ModPair)
theorem take_side {z : RState F M} {st : RandState F M} (hz : z.Good c) (h : Side z st) {i : ℕ} {r : Run F M}
    (hi : z.runs[i]? = some r) (b : Body F) :
    Leaves (fun q => Side q.2.1 q.2.2) (z.takeBody (hookFramed c Fpr keys W a s piece A κ pk) a.2 c pc i r b st) := by
  unfold RState.takeBody
  split
  · rename_i rq sd P hrq hsd hP
    obtain ⟨hn, ho⟩ := run_named hz (List.mem_of_getElem? hi) hrq hsd
    refine lv_ite (fun _ => ?_) fun _ => leaves_pure h
    refine leaves_bind_of (seedsZ_side c Fpr keys W a s piece A κ pk h hn ho) ?_
    rintro ⟨seed, z₁, s₁⟩ h₁
    refine leaves_bind_of (run_side c Fpr keys W a s piece A κ pk _ s₁) ?_
    rintro ⟨⟨out, st'⟩, s₂⟩ rfl
    have h₂ (k₁ k₂ k₃ : Prop) : Side (((z₁.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃) s₂ :=
      ((h₁.slip _ _).slip _ _).slip _ _
    rcases out with _ | o
    · refine leaves_pure ?_
      dsimp only
      split_ifs <;> exact (h₂ _ _ _).same rfl rfl rfl
    · dsimp only
      refine lv_ite (fun _ => lv_ite (fun _ => ?_) fun _ => ?_) fun _ => ?_
      · exact leaves_bind_of (join_side c W A κ pk ((h₂ _ _ _).same (by rfl) (by rfl) (by rfl)) seed rq sd)
          fun q hq => leaves_pure hq
      · exact leaves_pure ((h₂ _ _ _).same rfl rfl rfl)
      · exact leaves_pure ((h₂ _ _ _).same rfl rfl rfl)
  · exact leaves_pure h

theorem part_side {z : RState F M} {st : RandState F M} (hz : z.Good c) (h : Side z st) {i : ℕ} {r : Run F M}
    (hi : z.runs[i]? = some r) {rq : Request} {sd : Sid} (hrq : r.request = some rq) (hsd : r.sid = some sd) (x : Part F M)
    (mac : B32) : Leaves (fun q => Side q.2.1 q.2.2)
      ((Ops.ofHook (hookFramed c Fpr keys W a s piece A κ pk) a.2 c pc).part i r rq sd x mac (z, st)) := by
  obtain ⟨hn, ho⟩ := run_named hz (List.mem_of_getElem? hi) hrq hsd
  refine leaves_bind_of (seedsZ_side c Fpr keys W a s piece A κ pk h hn ho) ?_
  rintro ⟨seed, z₁, s₁⟩ h₁
  refine leaves_bind_of (run_side c Fpr keys W a s piece A κ pk _ s₁) ?_
  rintro ⟨mac', s₂⟩ rfl
  refine lv_ite (fun _ => ?_) fun _ => leaves_pure ((h₁.slip _ _).same rfl rfl rfl)
  refine leaves_bind_of (run_side c Fpr keys W a s piece A κ pk _ s₂) ?_
  rintro ⟨gs, s₃⟩ rfl
  refine lv_ite (fun _ => ?_) fun _ => leaves_pure ((h₁.slip _ _).same rfl rfl rfl)
  refine leaves_bind_of (run_side c Fpr keys W a s piece A κ pk _ s₃) ?_
  rintro ⟨⟨out, st'⟩, s₄⟩ rfl
  exact leaves_pure ((h₁.slip _ _).same rfl rfl rfl)

/-- **Every step keeps where the held seeds lie and the range of signing's index**, from a state with the structural
invariant. -/
theorem engine_side (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) {z : RState F M} {st : RandState F M} (hz : z.Good c)
    (h : Side z st) : Leaves (fun q => Side q.2.1 q.2.2)
      (engineWith c (Ops.ofHook (hookFramed c Fpr keys W a s piece A κ pk) a.2 c pc) x (z, st)) := by
  rcases x with y | x
  · refine leaves_bind_of (ora_side c Fpr keys W a s piece A κ pk y st) ?_
    rintro ⟨v, t⟩ rfl
    refine leaves_pure (Side.slip ?_ _ _)
    rcases y with y | q
    · exact h
    · cases q
      all_goals first
        | exact h.named _ _
        | exact h.same rfl rfl rfl
  cases x with
  | start plan =>
    refine lv_ite (fun _ => leaves_bind_all _ fun n => leaves_pure ?_) fun _ => leaves_pure h
    exact (h.slip .fresh _).mono (fun _ m => m) (fun _ m => List.mem_append_left _ m) rfl rfl le_rfl
  | join plan n₁ =>
    refine lv_ite (fun hg => leaves_bind_all _ fun n => ?_) fun _ => leaves_pure h
    refine leaves_bind_of (ora_side c Fpr keys W a s piece A κ pk _ st) ?_
    rintro ⟨sd, t⟩ rfl
    refine leaves_bind_of (seedsZ_side c Fpr keys W a s piece A κ pk ((h.slip _ _).named _ sd) (RState.named_names _ _ _)
      (named_read _ sd hg.2.1)) ?_
    rintro ⟨seed, z₁, s₁⟩ h₁
    exact leaves_pure (h₁.same rfl rfl rfl)
  | adopt i n₂ =>
    simp only [engineWith]
    split
    · rename_i r hr
      refine lv_ite (fun hg => ?_) fun _ => leaves_pure h
      refine leaves_bind_of (ora_side c Fpr keys W a s piece A κ pk _ st) ?_
      rintro ⟨sd, t⟩ rfl
      refine leaves_bind_of (seedsZ_side c Fpr keys W a s piece A κ pk (h.named _ sd) (RState.named_names _ _ _)
        (named_read _ sd (hz.honest r (List.mem_of_getElem? hr)).2.2)) ?_
      rintro ⟨seed, z₁, s₁⟩ h₁
      exact leaves_pure (h₁.same rfl rfl rfl)
    · exact leaves_pure h
  | deal rq t₁ t₂ =>
    refine lv_ite (fun hg => ?_) fun _ => leaves_pure h
    refine leaves_bind_of (ora_side c Fpr keys W a s piece A κ pk _ st) ?_
    rintro ⟨sd, t⟩ rfl
    refine leaves_bind_of (seedsZ_side c Fpr keys W a s piece A κ pk (h.named _ sd) (RState.named_names _ _ _)
      (named_read _ sd hg.2)) ?_
    rintro ⟨seed, z₁, s₁⟩ h₁
    refine lv_ite (fun _ => ?_) fun _ => leaves_pure h₁
    refine leaves_bind_of (run_side c Fpr keys W a s piece A κ pk _ s₁) ?_
    rintro ⟨out, s₂⟩ rfl
    exact leaves_pure (h₁.same rfl rfl rfl)
  | part i x mac =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · rename_i rq sd hrq hsd
        exact lv_ite (fun _ => part_side Fpr keys W a s piece A κ pk pc hz h hr hrq hsd x mac) fun _ => leaves_pure h
      · exact leaves_pure h
    · exact leaves_pure h
  | body i b =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · exact lv_ite (fun _ => take_side Fpr keys W a s piece A κ pk pc hz h hr b) fun _ => leaves_pure h
      · exact leaves_pure h
    · exact leaves_pure h
  | relay i =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · refine lv_ite (fun _ => leaves_pure h) fun _ => ?_
        split
        · split
          · exact lv_ite (fun _ => take_side Fpr keys W a s piece A κ pk pc hz h hr _) fun _ => leaves_pure (h.failRun _ _)
          · exact leaves_pure h
        · exact leaves_pure h
      · exact leaves_pure h
    · exact leaves_pure h
  | sign x =>
    have key (x : Protocol.Ask M) (hx : ∀ b X, x ≠ .nonce b X) : Leaves (fun q : x.Reply × RState F M × RandState F M =>
        Side q.2.1 q.2.2) ((fun r => (r.1, (z, r.2))) <$> (Hook.random W c a s piece Fpr keys).sign x st) :=
      leaves_map _ (leaves_map _ (leaves_mono (lv_via (parties_samePieces W c a s piece x hx st.proto) _) fun r hr =>
        h.mono (fun _ m => m) (fun _ m => m) rfl rfl (by
          have := congrArg List.length hr
          rw [List.length_map, List.length_map] at this
          exact this.ge)))
    have hx := key x
    cases x
    all_goals first
      | exact leaves_pure h
      | exact hx fun _ _ e => by cases e
  | spoil i =>
    simp only [engineWith]
    split
    · exact lv_ite (fun _ => leaves_pure (h.failRun _ _)) fun _ => leaves_pure h
    · exact leaves_pure h
  | view i => exact leaves_pure h
  | onlineKey i =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · rename_i rq sd hrq hsd
        obtain ⟨hn, ho⟩ := run_named hz (List.mem_of_getElem? hr) hrq hsd
        exact leaves_bind_of (seedsZ_side c Fpr keys W a s piece A κ pk h hn ho) fun q hq => leaves_pure hq
      · exact leaves_pure h
    · exact leaves_pure h

/-- **A step of signing keeps the pieces of each nonce**, read at any place with any default. -/
theorem parties_pieces (c : Corruption) {x : Protocol.Ask M} (hx : SimHop.IsStep x) (st : Protocol.State M) :
    Leaves (fun r => ∀ k d, (r.2.nonces.getD k d).X = (st.nonces.getD k d).X) (Protocol.parties W c a s piece (.inr x) st) := by
  refine leaves_mono (parties_samePieces W c a s piece x (fun _ _ e => by subst e; exact hx) st) fun r hr k d => ?_
  have e (l : List Protocol.NonceRec) : (l.getD k d).X = (l.map (·.X)).getD k d.X := (List.getD_map l d (·.X)).symm
  rw [e, e]
  exact congrArg (·.getD k d.X) hr
end Nunatak.Engine.Assemble
