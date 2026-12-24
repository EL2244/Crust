import Nunatak.Engine.Proof.Links.Match
import Nunatak.Engine.Proof.Hosts.OfHook
import Nunatak.Engine.Proof.Bound.Calls
import Nunatak.Engine.Proof.SimHop.Statement
/-! # Two engines over two hooks that number signing's nonces apart

Two engines run over their own operations on two hooks, each served by its own host. Their states agree but for the values
of the index of signing's nonces, which only the joining of a batch reads and writes. If a relation ties the hooks' states,
and the hooks' oracles, reads of seeds, signing and joining are matched from tied states (`HookTied`), then each step of the
two engines is matched: equal answers and tied states, or two states with a slip (`HookTied.step`). -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts Nunatak.Engine.Links

variable {F : Field₂} {M : EtaMac}

/-- An index of signing's nonces, by batch and place. -/
abbrev Index := List ((Sid × ℕ) × ℕ)

/-- The engine's state with the index `lx` in place of its own. -/
def wi (z : RState F M) (lx : Index) : RState F M := { z with index := lx }

/-- The entries that a batch with name `sd` and `n` fresh nonces adds to the index when it joins with the numbers `idx`. -/
def entries (sd : Sid) (n : ℕ) (idx : List ℕ) : Index := (List.range n).zipWith (fun k i => ((sd, k), i)) idx

/-- What the engine knows when a batch joins signing: the names hold, the request is well formed and named, its batch has not
joined, and each old nonce of its plan is a fresh nonce of a batch that joined, whose request is well formed and has the same
roles. -/
structure JoinOk (z : RState F M) (rq : Request) (sd : Sid) : Prop where
  names : z.Names
  mem : (rq, sd) ∈ z.names
  ok : rq.plan.Ok
  new : sd ∉ z.settled
  old : ∀ o ∈ rq.plan.old, o.1 ∈ z.settled ∧ (∃ i, ((o.1, o.2.val), i) ∈ z.index) ∧
    ∃ rq', (rq', o.1) ∈ z.names ∧ rq'.plan.Ok ∧ rq'.plan.roles = rq.plan.roles ∧ o.2.val < rq'.plan.fresh

section Runs
variable {Q σ τ : Type} {R : Q → Type}
/-- The results of one step, or of a run, under two hosts: equal answers and related states, or two dead states. -/
def Step {α : Type} (Rel : σ → τ → Prop) (Dead : σ → Prop) (Dead' : τ → Prop) (r : α × σ) (r' : α × τ) : Prop :=
  (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ (Dead r.2 ∧ Dead' r'.2)

/-- Two hosts that keep a dead state dead, and whose steps from related states are matched, give matched runs. -/
theorem match_run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop}
    {Dead : σ → Prop} {Dead' : τ → Prop} (hd : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (hd' : ∀ x t, Dead' t → ∀ r ∈ (h' x t).support, Dead' r.2)
    (hs : ∀ x s t, Rel s t → Match (Step Rel Dead Dead') (h x s) (h' x t)) {α : Type} (p : Prog Q R α) {s : σ} {t : τ}
    (e : Rel s t) : Match (Step Rel Dead Dead') (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Match.pure (Or.inl ⟨rfl, e⟩)
  | draw l k ih => exact Match.draw l fun b _ => ih b e
  | ask x k ih =>
    refine (hs x s t e).bind (f := fun r => lawWith h (k r.1) r.2) (g := fun r => lawWith h' (k r.1) r.2)
      fun r _ r' _ rr => ?_
    rcases rr with ⟨e1, e2⟩ | ⟨d, d'⟩
    · rw [← e1]; exact ih r.1 e2
    · exact Match.of_forall fun a ha b hb => Or.inr ⟨lawWith_inv hd _ d a ha, lawWith_inv hd' _ d' b hb⟩
end Runs

section Walk
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {W : World} {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {σ σ' τ τ' : Type}

/-- The results of a step of the two engines: equal answers, states that agree but for the index, and tied states; or two
states with a slip. -/
def Res (Rel : RState F M → Index → σ → τ → σ' → τ' → Prop) {α : Type} (r : (α × (RState F M × σ)) × τ)
    (r' : (α × (RState F M × σ')) × τ') : Prop :=
  (r.1.1 = r'.1.1 ∧ r.1.2.1 = wi r'.1.2.1 r.1.2.1.index ∧ Rel r'.1.2.1 r.1.2.1.index r.1.2.2 r.2 r'.1.2.2 r'.2) ∨
    (r.1.2.1.slips ≠ [] ∧ r'.1.2.1.slips ≠ [])

/-- The hooks `h` under the host `g` and `h'` under `g'` are matched from tied states. The relation reads the second engine's
state, the first engine's index, and both hooks' and hosts' states; of the engine's state it reads only the names, the
names read, the batches that joined and the index. `Known` is what a read of the seeds shows of them. -/
structure HookTied (c : Corruption) (Rel : RState F M → Index → σ → τ → σ' → τ' → Prop)
    (Known : Request → Sid → (Piece → Sid → Seed F M) → Prop) (g : (y : Q) → τ → PMF (R y × τ))
    (g' : (y : Q') → τ' → PMF (R' y × τ')) (h : Hook F M W Q R σ) (h' : Hook F M W Q' R' σ') : Prop where
  congr : ∀ {z lx s t s' t'}, Rel z lx s t s' t' → ∀ z' : RState F M, z'.names = z.names → (∀ x ∈ z.read, x ∈ z'.read) →
    z'.settled = z.settled → z'.index = z.index → Rel z' lx s t s' t'
  hid : ∀ {z lx s t s' t'}, Rel z lx s t s' t' → h.hiddenKeys s = h'.hiddenKeys s'
  ora : ∀ {z lx s t s' t'}, Rel z lx s t s' t' → ∀ y, (∀ rq, y ≠ .inr (.sid rq)) →
    Match (fun r r' => r.1.1 = r'.1.1 ∧ Rel z lx r.1.2 r.2 r'.1.2 r'.2) (lawWith g (h.ora y s) t) (lawWith g' (h'.ora y s') t')
  sid : ∀ {z lx s t s' t'}, Rel z lx s t s' t' → z.Names → ∀ rq,
    Match (fun r r' => r.1.1 = r'.1.1 ∧ ((z.named rq r'.1.1).Live → Rel (z.named rq r'.1.1) lx r.1.2 r.2 r'.1.2 r'.2))
      (lawWith g (h.ora (.inr (.sid rq)) s) t) (lawWith g' (h'.ora (.inr (.sid rq)) s') t')
  seeds : ∀ {z lx s t s' t'}, Rel z lx s t s' t' → ∀ rq sd, (rq, sd) ∈ z.names → (∀ o ∈ rq.plan.old, o.1 ∈ z.read) →
    Match (fun r r' => r.1.1 = r'.1.1 ∧ Known rq sd r'.1.1 ∧ Rel z lx r.1.2 r.2 r'.1.2 r'.2)
      (lawWith g (h.seeds rq sd s) t) (lawWith g' (h'.seeds rq sd s') t')
  sign : ∀ {z lx s t s' t'}, Rel z lx s t s' t' → ∀ x, IsStep x →
    Match (fun r r' => r.1.1 = r'.1.1 ∧ Rel z lx r.1.2 r.2 r'.1.2 r'.2) (lawWith g (h.sign x s) t) (lawWith g' (h'.sign x s') t')
  settle : ∀ {z lx s t s' t'}, Rel z lx s t s' t' → ∀ seed rq sd, Known rq sd seed → JoinOk z rq sd →
    Match (fun r r' => Rel (z.join rq sd r'.1.2) (lx ++ entries sd rq.plan.fresh r.1.2) r.1.1 r.2 r'.1.1 r'.2)
      (lawWith g (h.settle seed rq sd (wi z lx) s) t) (lawWith g' (h'.settle seed rq sd z s') t')

/-! ### The index passes through the engine's changes of state -/
section Wi
variable (z : RState F M) (lx : Index)
@[simp] theorem wi_runs : (wi z lx).runs = z.runs := rfl
@[simp] theorem wi_kept : (wi z lx).kept = z.kept := rfl
@[simp] theorem wi_dropped : (wi z lx).dropped = z.dropped := rfl
@[simp] theorem wi_index : (wi z lx).index = lx := rfl
@[simp] theorem wi_settled : (wi z lx).settled = z.settled := rfl
@[simp] theorem wi_dealt : (wi z lx).dealt = z.dealt := rfl
@[simp] theorem wi_names : (wi z lx).names = z.names := rfl
@[simp] theorem wi_read : (wi z lx).read = z.read := rfl
@[simp] theorem wi_forgerKeys : (wi z lx).forgerKeys = z.forgerKeys := rfl
@[simp] theorem wi_slips : (wi z lx).slips = z.slips := rfl
theorem wi_slip (k : SlipKind) (b : Prop) : (wi z lx).slip k b = wi (z.slip k b) lx := by
  unfold RState.slip; split_ifs <;> rfl
theorem wi_reads (plan : Plan) : (wi z lx).reads plan = wi (z.reads plan) lx := rfl
theorem wi_named (rq : Request) (sd : Sid) : (wi z lx).named rq sd = wi (z.named rq sd) lx := by
  have e : ∀ y : RState F M, { (wi y lx).slip .clash ((wi y lx).clash rq sd) with names := (wi y lx).names ++ [(rq, sd)] } =
      wi { y.slip .clash (y.clash rq sd) with names := y.names ++ [(rq, sd)] } lx := fun y => by rw [wi_slip]; rfl
  unfold RState.named
  split_ifs
  · exact e (z.reads rq.plan)
  · exact e z
theorem wi_keyCheck (hid : List B32) : (wi z lx).keyCheck hid = wi (z.keyCheck hid) lx := wi_slip _ _ _ _
theorem wi_known (c : Corruption) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) :
    (wi z lx).known c rq sd seed = wi (z.known c rq sd seed) lx := rfl
theorem wi_setRun (i : ℕ) (r : Run F M) : (wi z lx).setRun i r = wi (z.setRun i r) lx := rfl
theorem wi_failRun (i : ℕ) (r : Run F M) : (wi z lx).failRun i r = wi (z.failRun i r) lx := by
  unfold RState.failRun; split_ifs <;> rfl
end Wi

theorem slip_eq_of_live {z : RState F M} {k : SlipKind} {b : Prop} (h : (z.slip k b).slips = []) : z.slip k b = z := by
  unfold RState.slip at *
  split_ifs at h ⊢
  · simp at h
  · rfl
theorem named_read (z : RState F M) (rq : Request) (sd : Sid) (hok : rq.plan.Ok) :
    ∀ o ∈ rq.plan.old, o.1 ∈ (z.named rq sd).read := by
  intro o ho
  unfold RState.named
  rw [if_pos hok]
  simp only [RState.slip_read, RState.reads, List.mem_append, List.mem_map]
  exact Or.inr ⟨o, ho, rfl⟩

variable {c : Corruption} {Rel : RState F M → Index → σ → τ → σ' → τ' → Prop}
  {Known : Request → Sid → (Piece → Sid → Seed F M) → Prop} {g : (y : Q) → τ → PMF (R y × τ)}
  {g' : (y : Q') → τ' → PMF (R' y × τ')} {h : Hook F M W Q R σ} {h' : Hook F M W Q' R' σ'}

/-- From two states with a slip, two programs that only add slips are matched. -/
theorem match_dead {α : Type} {z z' : RState F M} (d : z.slips ≠ []) (d' : z'.slips ≠ [])
    {p : Prog Q R (α × (RState F M × σ))} {p' : Prog Q' R' (α × (RState F M × σ'))}
    (hp : Leaves (fun r => z.slips <+: r.2.1.slips) p) (hp' : Leaves (fun r => z'.slips <+: r.2.1.slips) p') (t : τ) (t' : τ') :
    Match (Res Rel) (lawWith g p t) (lawWith g' p' t') :=
  Match.of_forall fun a ha b hb => Or.inr
    ⟨fun e => d (List.prefix_nil.1 (e ▸ lawWith_leaves hp t a ha)), fun e => d' (List.prefix_nil.1 (e ▸ lawWith_leaves hp' t' b hb))⟩

theorem res_same {α : Type} {z : RState F M} {lx : Index} {s : σ} {t : τ} {s' : σ'} {t' : τ'} (e : Rel z lx s t s' t') (a : α) :
    Match (Res Rel) (lawWith g (pure (a, (wi z lx, s))) t) (lawWith g' (pure (a, (z, s'))) t') :=
  match_ret (Or.inl ⟨rfl, rfl, e⟩)

/-- A program of the engine's oracles that names no request, served by the two hooks. -/
theorem HookTied.run (T : HookTied c Rel Known g g' h h') {α : Type} {p : Ask F M α}
    (hp : Bound.AllCalls Bound.Call.NotSid p) {z lx s t s' t'} (e : Rel z lx s t s' t') :
    Match (fun r r' => r.1.1 = r'.1.1 ∧ Rel z lx r.1.2 r.2 r'.1.2 r'.2) (lawWith g (h.run p s) t) (lawWith g' (h'.run p s') t') := by
  unfold Hook.run
  induction p generalizing s t s' t' with
  | ret a => exact match_ret ⟨rfl, e⟩
  | draw l k ih => exact Match.draw l fun b _ => ih b (hp b) e
  | ask x k ih =>
    refine match_seq (T.ora e (.inr x) fun rq hx => ?_) fun r _ r' _ ⟨e1, e2⟩ => ?_
    · cases hx; exact hp.1
    · rw [← e1]; exact ih r.1.1 (hp.2 _) e2

/-- The read of the seeds with the engine's notes. -/
theorem HookTied.seedsZ (T : HookTied c Rel Known g g' h h') {z lx s t s' t'} (e : Rel z lx s t s' t') {rq : Request} {sd : Sid}
    (hn : (rq, sd) ∈ z.names) (hr : ∀ o ∈ rq.plan.old, o.1 ∈ z.read) :
    Match (fun r r' => r.1.1 = r'.1.1 ∧ Known rq sd r'.1.1 ∧ r.1.2.1 = wi r'.1.2.1 lx ∧ z.Frame r'.1.2.1 ∧
        r'.1.2.1.dealt = z.dealt ∧ Rel r'.1.2.1 lx r.1.2.2 r.2 r'.1.2.2 r'.2)
      (lawWith g (h.seedsZ c rq sd (wi z lx) s) t) (lawWith g' (h'.seedsZ c rq sd z s') t') := by
  unfold Hook.seedsZ
  refine match_seq (T.seeds e rq sd hn hr) fun r _ r' _ ⟨e1, e2, e3⟩ => ?_
  obtain ⟨⟨seed, s₁⟩, t₁⟩ := r
  obtain ⟨⟨seed', s₁'⟩, t₁'⟩ := r'
  obtain rfl : seed = seed' := e1
  dsimp only at e2 e3 ⊢
  refine match_ret ⟨rfl, e2, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [wi_known, wi_keyCheck, T.hid e3]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, RState.slips_slip (z.known c rq sd seed) .key _⟩ <;> simp [RState.keyCheck, RState.known]
  · simp [RState.keyCheck, RState.known]
  · refine T.congr e3 _ ?_ ?_ ?_ ?_ <;> simp [RState.keyCheck, RState.known]

theorem Res.of {α : Type} {a : α} {z₁ z : RState F M} {s : σ} {t : τ} {s' : σ'} {t' : τ'} {lx : Index}
    (e1 : z₁ = wi z lx) (e : Rel z lx s t s' t') : Res Rel ((a, (z₁, s)), t) ((a, (z, s')), t') := by
  subst e1; exact Or.inl ⟨rfl, rfl, e⟩

theorem good_reads {z : RState F M} (hz : z.Good c) {r : Run F M} (hr : r ∈ z.runs) {rq : Request} {sd : Sid}
    (hq : r.request = some rq) (hs : r.sid = some sd) :
    (rq, sd) ∈ z.names ∧ rq.plan.Ok ∧ ∀ o ∈ rq.plan.old, o.1 ∈ z.read := by
  obtain ⟨rq', e, n⟩ := hz.names.runs r hr sd hs
  rw [hq] at e; cases e
  have hok : rq.plan.Ok := (Run.request_some hq).1 ▸ (hz.honest r hr).2.2
  exact ⟨n, hok, fun o ho => (hz.names.old _ n hok o ho).1⟩

theorem good_joinOk {z z' : RState F M} (hz : z.Good c) {r : Run F M} (hr : r ∈ z.runs) {rq : Request} {sd : Sid}
    (hq : r.request = some rq) (hs : r.sid = some sd) (hN : z'.Names) (hn : z'.names = z.names) (hset : z'.settled = z.settled)
    (hix : z'.index = z.index) (hnew : sd ∉ z'.settled) : JoinOk z' rq sd := by
  obtain ⟨n, hok, -⟩ := good_reads hz hr hq hs
  refine ⟨hN, hn ▸ n, hok, hnew, fun o ho => ?_⟩
  have hp := (Run.request_some hq).1
  obtain ⟨gv, hk⟩ := hz.taken r hr o (hp ▸ ho)
  obtain ⟨rq', n', hro, hlt, r', hr', -, hs', hd⟩ := hz.kept _ hk
  have hj := hz.doneJoined r' hr' hd _ hs'
  obtain ⟨x, hx, e, hfull⟩ := hz.settledFull _ hj
  have ex : x.1 = rq' := hz.names.one x hx _ n' e
  obtain ⟨rq'', e', n''⟩ := hz.names.runs r' hr' _ hs'
  have e2 : rq'' = rq' := hz.names.one _ n'' _ n' rfl
  subst e2
  refine ⟨hset ▸ hj, hix ▸ hfull _ (ex ▸ hlt), rq'', hn ▸ n', (Run.request_some e').1 ▸ (hz.honest r' hr').2.2, ?_, hlt⟩
  rw [hp]; exact hro.symm

theorem mac_notSid (k : B32) (x : MacIn F M) : Bound.AllCalls Bound.Call.NotSid (ask' (.mac k x) : Ask F M _) :=
  Bound.allCalls_call (x := Call.mac k x) trivial

theorem HookTied.slip (T : HookTied c Rel Known g g' h h') {z lx s t s' t'} (e : Rel z lx s t s' t') (k : SlipKind) (b : Prop) :
    Rel (z.slip k b) lx s t s' t' := T.congr e _ (by simp) (by simp) (by simp) (by simp)

variable (A : Mat) (pc : Party → ModPair)

theorem HookTied.ora' (T : HookTied c Rel Known g g' h h') {z lx s t s' t'} (e : Rel z lx s t s' t') (hz : z.Names)
    (y : W.Q ⊕ Call F M) :
    Match (Res Rel) (lawWith g ((Ops.ofHook h A c pc).ora y (wi z lx, s)) t) (lawWith g' ((Ops.ofHook h' A c pc).ora y (z, s')) t') := by
  by_cases hy : ∃ rq, y = .inr (.sid rq)
  · obtain ⟨rq, rfl⟩ := hy
    refine match_seq (T.sid e hz rq) fun r _ r' _ ⟨e1, e2⟩ => ?_
    obtain ⟨⟨sd, s₁⟩, t₁⟩ := r
    obtain ⟨⟨sd', s₁'⟩, t₁'⟩ := r'
    obtain rfl : sd = sd' := e1
    dsimp only at e2 ⊢
    rw [wi_named]
    by_cases hl : (z.named rq sd).Live
    · have e3 := e2 hl
      rw [wi_keyCheck, T.hid e3]
      exact match_ret (Res.of rfl (T.congr e3 _ (by simp [RState.keyCheck]) (by simp [RState.keyCheck])
        (by simp [RState.keyCheck]) (by simp [RState.keyCheck])))
    · refine match_ret (Or.inr ⟨fun e => hl ?_, fun e => hl ?_⟩)
      · exact List.prefix_nil.1 (e ▸ RState.slips_keyCheck (wi (z.named rq sd) lx) _)
      · exact List.prefix_nil.1 (e ▸ RState.slips_keyCheck (z.named rq sd) _)
  · refine match_seq (T.ora e y fun rq h => hy ⟨rq, h⟩) fun r _ r' _ ⟨e1, e2⟩ => ?_
    obtain ⟨⟨v, s₁⟩, t₁⟩ := r
    obtain ⟨⟨v', s₁'⟩, t₁'⟩ := r'
    obtain rfl : v = v' := e1
    dsimp only at e2 ⊢
    rw [T.hid e2]
    have key : ∀ z₁ : RState F M, z₁.names = z.names → z₁.read = z.read → z₁.settled = z.settled → z₁.index = z.index →
        Match (Res Rel) (lawWith g (pure (v, ((wi z₁ lx).keyCheck (h'.hiddenKeys s₁'), s₁))) t₁)
          (lawWith g' (pure (v, (z₁.keyCheck (h'.hiddenKeys s₁'), s₁'))) t₁') := fun z₁ a b c d =>
      match_ret (Res.of (wi_keyCheck _ _ _) (T.congr e2 _ (by simp [RState.keyCheck, a]) (by simp [RState.keyCheck, b])
        (by simp [RState.keyCheck, c]) (by simp [RState.keyCheck, d])))
    rcases y with y | y
    · exact key z rfl rfl rfl rfl
    · cases y with
      | sid rq => exact absurd ⟨rq, rfl⟩ hy
      | digest salt s x => exact key { z with forgerKeys := z.forgerKeys ++ [salt] } rfl rfl rfl rfl
      | mac k x => exact key { z with forgerKeys := z.forgerKeys ++ [k] } rfl rfl rfl rfl
      | coin s gs cs => exact key z rfl rfl rfl rfl
      | weights sd => exact key z rfl rfl rfl rfl

theorem HookTied.start' (T : HookTied c Rel Known g g' h h') {z lx s t s' t'} (e : Rel z lx s t s' t') (plan : Plan) :
    Match (Res Rel) (lawWith g (engineWith c (Ops.ofHook h A c pc) (.inr (.start plan)) (wi z lx, s)) t)
      (lawWith g' (engineWith c (Ops.ofHook h' A c pc) (.inr (.start plan)) (z, s')) t') := by
  simp only [engineWith]
  by_cases hc : ¬ c.At plan.roles 1 ∧ z.takes (plan.roles 1) plan
  · rw [if_pos hc, if_pos (show ¬ c.At plan.roles 1 ∧ (wi z lx).takes (plan.roles 1) plan from hc)]
    refine match_sample _ fun n _ => match_ret ?_
    rw [wi_runs, wi_slip]
    refine Res.of rfl (T.congr e _ ?_ ?_ ?_ ?_) <;> simp [RState.reads]
    exact fun x hx => Or.inl hx
  · rw [if_neg hc, if_neg (show ¬ (¬ c.At plan.roles 1 ∧ (wi z lx).takes (plan.roles 1) plan) from hc)]
    exact res_same e _

theorem HookTied.join' (T : HookTied c Rel Known g g' h h') {z lx s t s' t'} (e : Rel z lx s t s' t') (hz : z.Good c)
    (plan : Plan) (n₁ : B32) :
    Match (Res Rel) (lawWith g (engineWith c (Ops.ofHook h A c pc) (.inr (.join plan n₁)) (wi z lx, s)) t)
      (lawWith g' (engineWith c (Ops.ofHook h' A c pc) (.inr (.join plan n₁)) (z, s')) t') := by
  simp only [engineWith]
  by_cases hc : ¬ c.At plan.roles 2 ∧ z.takes (plan.roles 2) plan
  · rw [if_pos hc, if_pos (show ¬ c.At plan.roles 2 ∧ (wi z lx).takes (plan.roles 2) plan from hc)]
    refine match_sample _ fun n _ => ?_
    have e0 : Rel (z.slip .fresh (∃ r ∈ z.runs, r.own = n)) lx s t s' t' := T.congr e _ (by simp) (by simp) (by simp) (by simp)
    refine match_seq (T.sid e0 (hz.slip _ _).names ⟨plan, n₁, n⟩) fun r _ r' _ ⟨e1, e2⟩ => ?_
    obtain ⟨⟨sd, s₁⟩, t₁⟩ := r
    obtain ⟨⟨sd', s₁'⟩, t₁'⟩ := r'
    obtain rfl : sd = sd' := e1
    dsimp only at e2 ⊢
    rw [wi_runs, wi_slip, wi_named]
    by_cases hl : ((z.slip .fresh (∃ r ∈ z.runs, r.own = n)).named ⟨plan, n₁, n⟩ sd).Live
    · refine match_seq (T.seedsZ (e2 hl) (RState.named_names _ _ _) (named_read _ _ _ hc.2.1))
        fun r _ r' _ ⟨e3, _, e4, _, _, e5⟩ => ?_
      obtain ⟨⟨seed, z₂, s₂⟩, t₂⟩ := r
      obtain ⟨⟨seed', z₂', s₂'⟩, t₂'⟩ := r'
      dsimp only at e3 e4 e5 ⊢
      subst e3 e4
      exact match_ret (Res.of rfl (T.congr e5 _ rfl (fun _ x => x) rfl rfl))
    · refine match_dead (z := wi _ lx) hl hl ?_ ?_ _ _
      · exact leaves_bind_of ((ofHook_addsSlips h A c pc).seeds _ _ _ _) fun q hq => leaves_pure hq
      · exact leaves_bind_of ((ofHook_addsSlips h' A c pc).seeds _ _ _ _) fun q hq => leaves_pure hq
  · rw [if_neg hc, if_neg (show ¬ (¬ c.At plan.roles 2 ∧ (wi z lx).takes (plan.roles 2) plan) from hc)]
    exact res_same e _

theorem HookTied.adopt' (T : HookTied c Rel Known g g' h h') {z lx s t s' t'} (e : Rel z lx s t s' t') (hz : z.Good c)
    (i : ℕ) (n₂ : B32) :
    Match (Res Rel) (lawWith g (engineWith c (Ops.ofHook h A c pc) (.inr (.adopt i n₂)) (wi z lx, s)) t)
      (lawWith g' (engineWith c (Ops.ofHook h' A c pc) (.inr (.adopt i n₂)) (z, s')) t') := by
  simp only [engineWith, wi_runs]
  cases hr : z.runs[i]? with
  | none => exact res_same e _
  | some r =>
    dsimp only
    by_cases hc : r.me = 0 ∧ r.other = none
    · rw [if_pos hc, if_pos hc]
      refine match_seq (T.sid e hz.names ⟨r.plan, r.own, n₂⟩) fun q _ q' _ ⟨e1, e2⟩ => ?_
      obtain ⟨⟨sd, s₁⟩, t₁⟩ := q
      obtain ⟨⟨sd', s₁'⟩, t₁'⟩ := q'
      obtain rfl : sd = sd' := e1
      dsimp only at e2 ⊢
      rw [wi_named]
      by_cases hl : (z.named ⟨r.plan, r.own, n₂⟩ sd).Live
      · refine match_seq (T.seedsZ (e2 hl) (RState.named_names _ _ _)
          (named_read _ _ _ (hz.honest r (List.mem_of_getElem? hr)).2.2)) fun q _ q' _ ⟨e3, _, e4, _, _, e5⟩ => ?_
        obtain ⟨⟨seed, z₂, s₂⟩, t₂⟩ := q
        obtain ⟨⟨seed', z₂', s₂'⟩, t₂'⟩ := q'
        dsimp only at e3 e4 e5 ⊢
        subst e3 e4
        exact match_ret (Res.of rfl (T.congr e5 _ rfl (fun _ x => x) rfl rfl))
      · refine match_dead (z := wi _ lx) hl hl ?_ ?_ _ _
        · exact leaves_bind_of ((ofHook_addsSlips h A c pc).seeds _ _ _ _) fun q hq => leaves_pure hq
        · exact leaves_bind_of ((ofHook_addsSlips h' A c pc).seeds _ _ _ _) fun q hq => leaves_pure hq
    · rw [if_neg hc, if_neg hc]
      exact res_same e _

theorem HookTied.deal' (T : HookTied c Rel Known g g' h h') {z lx s t s' t'} (e : Rel z lx s t s' t') (hz : z.Names)
    (rq : Request) (t₁ t₂ : B32) (hok : rq.plan.Ok) :
    Match (Res Rel) (lawWith g ((Ops.ofHook h A c pc).deal rq t₁ t₂ (wi z lx, s)) t)
      (lawWith g' ((Ops.ofHook h' A c pc).deal rq t₁ t₂ (z, s')) t') := by
  refine match_seq (T.sid e hz rq) fun q _ q' _ ⟨e1, e2⟩ => ?_
  obtain ⟨⟨sd, s₁⟩, u₁⟩ := q
  obtain ⟨⟨sd', s₁'⟩, u₁'⟩ := q'
  obtain rfl : sd = sd' := e1
  dsimp only at e2 ⊢
  rw [wi_named]
  by_cases hl : (z.named rq sd).Live
  · refine match_seq (T.seedsZ (e2 hl) (RState.named_names _ _ _) (named_read _ _ _ hok))
      fun q _ q' _ ⟨e3, _, e4, _, _, e5⟩ => ?_
    obtain ⟨⟨seed, z₂, s₂⟩, u₂⟩ := q
    obtain ⟨⟨seed', z₂', s₂'⟩, u₂'⟩ := q'
    dsimp only at e3 e4 e5 ⊢
    subst e3 e4
    split_ifs
    · refine match_seq (T.run (Bound.dealer_notSid _ _ _ _ _ _ _) e5) fun q _ q' _ ⟨e6, e7⟩ => ?_
      obtain ⟨⟨out, s₃⟩, u₃⟩ := q
      obtain ⟨⟨out', s₃'⟩, u₃'⟩ := q'
      dsimp only at e6 e7 ⊢
      subst e6
      exact match_ret (Res.of rfl (T.congr e7 _ rfl (fun _ x => x) rfl rfl))
    · exact res_same e5 _
  · refine match_dead (z := wi (z.named rq sd) lx) (z' := z.named rq sd) hl hl ?_ ?_ _ _
    · refine leaves_bind_of ((ofHook_addsSlips h A c pc).seeds _ _ _ _) fun q hq => ?_
      split_ifs
      · exact leaves_bind_all _ fun _ => leaves_pure hq
      · exact leaves_pure hq
    · refine leaves_bind_of ((ofHook_addsSlips h' A c pc).seeds _ _ _ _) fun q hq => ?_
      split_ifs
      · exact leaves_bind_all _ fun _ => leaves_pure hq
      · exact leaves_pure hq

theorem HookTied.part' (T : HookTied c Rel Known g g' h h') {z lx s t s' t'} (e : Rel z lx s t s' t')
    (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) (hn : (rq, sd) ∈ z.names)
    (hr : ∀ o ∈ rq.plan.old, o.1 ∈ z.read) :
    Match (Res Rel) (lawWith g ((Ops.ofHook h A c pc).part i r rq sd x mac (wi z lx, s)) t)
      (lawWith g' ((Ops.ofHook h' A c pc).part i r rq sd x mac (z, s')) t') := by
  rcases x with p | p
  all_goals
    refine match_seq (T.seedsZ e hn hr) fun q _ q' _ ⟨e3, _, e4, _, _, e5⟩ => ?_
    obtain ⟨⟨seed, z₂, s₂⟩, u₂⟩ := q
    obtain ⟨⟨seed', z₂', s₂'⟩, u₂'⟩ := q'
    dsimp only at e3 e4 e5 ⊢
    subst e3 e4
    refine match_seq (T.run (mac_notSid _ _) e5) fun q _ q' _ ⟨e6, e7⟩ => ?_
    obtain ⟨⟨m, s₃⟩, u₃⟩ := q
    obtain ⟨⟨m', s₃'⟩, u₃'⟩ := q'
    dsimp only at e6 e7 ⊢
    subst e6
    rw [wi_dealt, wi_slip]
    generalize hz₃ : RState.slip z₂' SlipKind.part _ = z₃
    have e8 : Rel z₃ lx s₃ u₃ s₃' u₃' := hz₃ ▸ T.slip e7 _ _
    split_ifs
    · refine match_seq (T.run (Bound.digests_notSid _ _) e8) fun q _ q' _ ⟨e9, e10⟩ => ?_
      obtain ⟨⟨gs, s₄⟩, u₄⟩ := q
      obtain ⟨⟨gs', s₄'⟩, u₄'⟩ := q'
      dsimp only at e9 e10 ⊢
      subst e9
      refine match_seq (T.run (Bound.send_notSid _ _ _) e10) fun q _ q' _ ⟨e11, e12⟩ => ?_
      obtain ⟨⟨⟨out, st⟩, s₅⟩, u₅⟩ := q
      obtain ⟨⟨⟨out', st'⟩, s₅'⟩, u₅'⟩ := q'
      dsimp only at e11 e12 ⊢
      cases e11
      exact match_ret (Res.of rfl (T.congr e12 _ rfl (fun _ x => x) rfl rfl))
    · refine match_seq (T.run (Bound.digests_notSid _ _) e8) fun q _ q' _ ⟨e9, e10⟩ => ?_
      obtain ⟨⟨gs, s₄⟩, u₄⟩ := q
      obtain ⟨⟨gs', s₄'⟩, u₄'⟩ := q'
      dsimp only at e9 e10 ⊢
      subst e9
      exact match_ret (Res.of rfl (T.congr e10 _ rfl (fun _ x => x) rfl rfl))
    · exact match_ret (Res.of rfl (T.congr e8 _ rfl (fun _ x => x) rfl rfl))

theorem HookTied.take' (T : HookTied c Rel Known g g' h h') {z lx s t s' t'} (e : Rel z lx s t s' t') (hz : z.Good c)
    (i : ℕ) (r : Run F M) (b : Body F) (hi : z.runs[i]? = some r) :
    Match (Res Rel) (lawWith g ((Ops.ofHook h A c pc).take i r b (wi z lx, s)) t)
      (lawWith g' ((Ops.ofHook h' A c pc).take i r b (z, s')) t') := by
  show Match _ (lawWith g ((wi z lx).takeBody h A c pc i r b s) t) (lawWith g' (z.takeBody h' A c pc i r b s') t')
  unfold RState.takeBody
  cases hq : r.request with
  | none => exact res_same e _
  | some rq =>
  cases hs : r.sid with
  | none => exact res_same e _
  | some sd =>
  cases hP : r.st.part with
  | none => exact res_same e _
  | some P =>
  dsimp only
  by_cases hg : ¬ r.st.failed ∧ ¬ r.done
  swap
  · rw [if_neg hg, if_neg hg]; exact res_same e _
  rw [if_pos hg, if_pos hg]
  have hr := List.mem_of_getElem? hi
  obtain ⟨hn, hok, hrd⟩ := good_reads hz hr hq hs
  refine match_seq (T.seedsZ e hn hrd) fun q _ q' _ ⟨e3, hK, e4, hF, _, e5⟩ => ?_
  obtain ⟨⟨seed, z₂, s₂⟩, u₂⟩ := q
  obtain ⟨⟨seed', z₂', s₂'⟩, u₂'⟩ := q'
  dsimp only at e3 hK e4 hF e5 ⊢
  subst e3 e4
  refine match_seq (T.run (Bound.take_notSid _ _ _ _) e5) fun q _ q' _ ⟨e6, e7⟩ => ?_
  obtain ⟨⟨⟨out, st⟩, s₃⟩, u₃⟩ := q
  obtain ⟨⟨⟨out', st'⟩, s₃'⟩, u₃'⟩ := q'
  dsimp only at e6 e7 ⊢
  cases e6
  have g1 : z₂'.Good c := hF.good hz
  rw [wi_slip, wi_slip, wi_slip, show falseDealerAt c A (wi z₂' lx) = falseDealerAt c A z₂' from rfl]
  generalize hz₃ : RState.slip (RState.slip (RState.slip z₂' SlipKind.coin _) SlipKind.dealerRel _) SlipKind.signerRel _ = z₃
  have e8 : Rel z₃ lx s₃ u₃ s₃' u₃' := hz₃ ▸ T.slip (T.slip (T.slip e7 _ _) _ _) _ _
  have g3 : z₃.Good c := hz₃ ▸ ((g1.slip _ _).slip _ _).slip _ _
  have hi3 : z₃.runs[i]? = some r := by rw [← hz₃]; simp [hF.1, hi]
  rcases out with _ | o
  · dsimp only
    split_ifs
    · exact match_ret (Res.of rfl (T.congr e8 _ rfl (fun _ x => x) rfl rfl))
    · exact match_ret (Res.of rfl (T.congr e8 _ rfl (fun _ x => x) rfl rfl))
  · dsimp only
    by_cases hdel : st.delivered
    · rw [if_pos hdel, if_pos hdel]
      generalize hz₄ : RState.keep (z₃.setRun i { r with st := st, done := decide (st.delivered ∧ ¬ st.failed), sid := some sd })
        { r with st := st, done := decide (st.delivered ∧ ¬ st.failed), sid := some sd } (Run.inputs F M A r rq sd seed) = z₄
      have w4 : RState.keep ((wi z₃ lx).setRun i { r with st := st, done := decide (st.delivered ∧ ¬ st.failed), sid := some sd })
        { r with st := st, done := decide (st.delivered ∧ ¬ st.failed), sid := some sd } (Run.inputs F M A r rq sd seed) = wi z₄ lx := by
        rw [← hz₄]; rfl
      rw [w4]
      have e9 : Rel z₄ lx s₃ u₃ s₃' u₃' := hz₄ ▸ T.congr e8 _ rfl (fun _ x => x) rfl rfl
      by_cases hready : z₄.ready c rq sd
      · rw [if_pos hready, if_pos (show (wi z₄ lx).ready c rq sd from hready)]
        have hN : z₄.Names := by
          rw [← hz₄]
          exact (g3.namesRuns_set (r' := { r with st := st, done := decide (st.delivered ∧ ¬ st.failed), sid := some sd }) hi3
            ⟨rfl, rfl, rfl, rfl, rfl, hs.symm⟩ (by rfl) (by rfl) (by rfl)).1
        have hJ : JoinOk z₄ rq sd := good_joinOk g3 (List.mem_of_getElem? hi3) hq hs hN (by rw [← hz₄]; rfl)
          (by rw [← hz₄]; rfl) (by rw [← hz₄]; rfl) hready.1
        refine match_seq (T.settle e9 seed rq sd hK hJ) fun q _ q' _ e10 => ?_
        obtain ⟨⟨s₅, idx⟩, u₅⟩ := q
        obtain ⟨⟨s₅', idx'⟩, u₅'⟩ := q'
        exact match_ret (Res.of rfl e10)
      · rw [if_neg hready, if_neg (show ¬ (wi z₄ lx).ready c rq sd from hready)]
        exact match_ret (Res.of rfl e9)
    · rw [if_neg hdel, if_neg hdel]
      exact match_ret (Res.of rfl (T.congr e8 _ rfl (fun _ x => x) rfl rfl))

/-- **Each step of the two engines is matched**, from tied states whose second engine's state is good. -/
theorem HookTied.step (T : HookTied c Rel Known g g' h h') {z lx s t s' t'} (e : Rel z lx s t s' t') (hz : z.Good c)
    (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) :
    Match (Res Rel) (lawWith g (engineWith c (Ops.ofHook h A c pc) x (wi z lx, s)) t)
      (lawWith g' (engineWith c (Ops.ofHook h' A c pc) x (z, s')) t') := by
  rcases x with y | x
  · exact T.ora' A pc e hz.names y
  cases x with
  | start plan => exact T.start' A pc e plan
  | join plan n₁ => exact T.join' A pc e hz plan n₁
  | adopt i n₂ => exact T.adopt' A pc e hz i n₂
  | deal rq t₁ t₂ =>
    simp only [engineWith]
    split_ifs with hc
    · exact T.deal' A pc e hz.names rq t₁ t₂ hc.2
    · exact res_same e _
  | part i x mac =>
    simp only [engineWith, wi_runs]
    cases hr : z.runs[i]? with
    | none => exact res_same e _
    | some r =>
      dsimp only
      cases hq : r.request with
      | none => exact res_same e _
      | some rq =>
        cases hs : r.sid with
        | none => exact res_same e _
        | some sd =>
          dsimp only
          obtain ⟨hn, -, hrd⟩ := good_reads hz (List.mem_of_getElem? hr) hq hs
          split_ifs
          · exact T.part' A pc e i r rq sd x mac hn hrd
          · exact res_same e _
  | body i b =>
    simp only [engineWith, wi_runs]
    cases hr : z.runs[i]? with
    | none => exact res_same e _
    | some r =>
      dsimp only
      cases r.request with
      | none => exact res_same e _
      | some rq =>
        dsimp only
        split_ifs
        · exact T.take' A pc e hz i r b hr
        · exact res_same e _
  | relay i =>
    simp only [engineWith, wi_runs]
    cases hr : z.runs[i]? with
    | none => exact res_same e _
    | some r =>
      dsimp only
      cases r.request with
      | none => exact res_same e _
      | some rq =>
        cases r.sid with
        | none => exact res_same e _
        | some sd =>
          dsimp only
          split_ifs
          · exact res_same e _
          · cases z.runs.find? fun r' => r'.me = 1 - r.me ∧ r'.sid = some sd with
            | none => exact res_same e _
            | some r' =>
              dsimp only
              cases r'.st.mine[r.st.theirs.length]? with
              | none => exact res_same e _
              | some b =>
                dsimp only
                split_ifs
                · exact T.take' A pc e hz i r b hr
                · rw [wi_failRun]
                  refine res_same (T.congr e _ ?_ ?_ ?_ ?_) _ <;> unfold RState.failRun <;> split_ifs <;>
                    first | rfl | exact fun _ x => x
  | sign x =>
    have key : IsStep x → Match (Res Rel) (lawWith g ((fun r => (r.1, (wi z lx, r.2))) <$> h.sign x s) t)
        (lawWith g' ((fun r => (r.1, (z, r.2))) <$> h'.sign x s') t') := fun hx => by
      rw [lawWith_map, lawWith_map]
      exact (T.sign e x hx).map fun r _ r' _ ⟨e1, e2⟩ => Or.inl ⟨e1, rfl, e2⟩
    cases x
    all_goals first | exact res_same e _ | exact key trivial
  | spoil i =>
    simp only [engineWith, wi_runs]
    cases hr : z.runs[i]? with
    | none => exact res_same e _
    | some r =>
      dsimp only
      split_ifs
      · rw [wi_failRun]
        refine res_same (T.congr e _ ?_ ?_ ?_ ?_) _ <;> unfold RState.failRun <;> split_ifs <;>
          first | rfl | exact fun _ x => x
      · exact res_same e _
  | view i => exact res_same e _
  | onlineKey i =>
    simp only [engineWith, wi_runs]
    cases hr : z.runs[i]? with
    | none => exact res_same e _
    | some r =>
      dsimp only
      cases hq : r.request with
      | none => exact res_same e _
      | some rq =>
        cases hs : r.sid with
        | none => exact res_same e _
        | some sd =>
          dsimp only
          obtain ⟨hn, -, hrd⟩ := good_reads hz (List.mem_of_getElem? hr) hq hs
          refine match_seq (T.seedsZ e hn hrd) fun q _ q' _ ⟨e3, _, e4, _, _, e5⟩ => ?_
          obtain ⟨⟨seed, z₂, s₂⟩, u₂⟩ := q
          obtain ⟨⟨seed', z₂', s₂'⟩, u₂'⟩ := q'
          dsimp only at e3 e4 e5 ⊢
          subst e3 e4
          exact res_same e5 _

/-- The tie of whole states of the two hosts: the engine's states agree but for the index, the second is live and good, and
the hooks' and hosts' states are tied. -/
def Tie (c : Corruption) (Rel : RState F M → Index → σ → τ → σ' → τ' → Prop) (u : (RState F M × σ) × τ)
    (u' : (RState F M × σ') × τ') : Prop :=
  u.1.1 = wi u'.1.1 u.1.1.index ∧ u'.1.1.Live ∧ u'.1.1.Good c ∧ Rel u'.1.1 u.1.1.index u.1.2 u.2 u'.1.2 u'.2

/-- **Runs of the two engines are matched**, if the second hook gives one index for each fresh nonce of a batch that joins. -/
theorem HookTied.matchRun (T : HookTied c Rel Known g g' h h') (hset : Settles (W := W) c h'.settle) {α : Type}
    (p : Prog ((W.Q ⊕ Call F M) ⊕ RAsk F M) (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) α) {u u'} (e : Tie c Rel u u') :
    Match (Step (Tie c Rel) (fun u => u.1.1.slips ≠ []) (fun u => u.1.1.slips ≠ []))
      (lawWith (under g (engineWith c (Ops.ofHook h A c pc))) p u)
      (lawWith (under g' (engineWith c (Ops.ofHook h' A c pc))) p u') := by
  refine match_run ?_ ?_ ?_ p e
  · intro x u d r hr e
    refine d ?_
    have := mem_under_of_leaves (P := fun _ r => u.1.1.slips <+: r.2.1.slips) g _ x u
      (engineWith_slips c _ (ofHook_addsSlips h A c pc) x u.1.1 u.1.2) r hr
    exact List.prefix_nil.1 (e ▸ this)
  · intro x u d r hr e
    refine d ?_
    have := mem_under_of_leaves (P := fun _ r => u.1.1.slips <+: r.2.1.slips) g' _ x u
      (engineWith_slips c _ (ofHook_addsSlips h' A c pc) x u.1.1 u.1.2) r hr
    exact List.prefix_nil.1 (e ▸ this)
  · intro x u u' e
    obtain ⟨⟨z₁, s⟩, t⟩ := u
    obtain ⟨⟨z, s'⟩, t'⟩ := u'
    obtain ⟨e1, -, hz, e2⟩ := e
    dsimp only at e1 hz e2
    generalize z₁.index = lx at e1 e2
    subst e1
    refine (T.step A pc e2 hz x).map fun r _ r' hr' rr => ?_
    have hg := lawWith_leaves (engineWith_good c _ (ofHook_keepsGood h' A c pc hset) x z s' hz) t' r' hr'
    rcases rr with ⟨a1, a2, a3⟩ | d
    · by_cases hl : r'.1.2.1.Live
      · exact Or.inl ⟨a1, a2, hl, hg hl, a3⟩
      · exact Or.inr ⟨fun e => hl (by rw [a2] at e; exact e), hl⟩
    · exact Or.inr d
end Walk
end Nunatak.Engine.SimHop
