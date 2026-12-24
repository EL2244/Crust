import Nunatak.Engine.Proof.Delivers.Dealer
/-! # The engine's steps over the real hook

Each step of the engine that the schedule asks, as a short program: a draw of fresh bytes, calls of the engine's oracles,
and the next state. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000

variable {F : Field₂} {M : EtaMac}

/-! ## Notes of the engine -/
section Notes
variable (z : RState F M) (k : SlipKind) (b : Prop) (rq : Request) (sd : Sid)
@[simp] theorem slip_runs : (z.slip k b).runs = z.runs := by unfold RState.slip; split <;> rfl
@[simp] theorem slip_kept : (z.slip k b).kept = z.kept := by unfold RState.slip; split <;> rfl
@[simp] theorem slip_dropped : (z.slip k b).dropped = z.dropped := by unfold RState.slip; split <;> rfl
@[simp] theorem slip_index : (z.slip k b).index = z.index := by unfold RState.slip; split <;> rfl
@[simp] theorem slip_settled : (z.slip k b).settled = z.settled := by unfold RState.slip; split <;> rfl
@[simp] theorem slip_dealt : (z.slip k b).dealt = z.dealt := by unfold RState.slip; split <;> rfl
@[simp] theorem slip_names : (z.slip k b).names = z.names := by unfold RState.slip; split <;> rfl
@[simp] theorem slip_read : (z.slip k b).read = z.read := by unfold RState.slip; split <;> rfl
theorem slip_not {b : Prop} (h : ¬ b) : z.slip k b = z := if_neg h
theorem slip_mem {b : Prop} (h : b) : k ∈ (z.slip k b).slips := by simp [RState.slip, h]
theorem slip_grows {k' : SlipKind} (h : k' ∈ z.slips) : k' ∈ (z.slip k b).slips := by
  unfold RState.slip; split <;> simp [h]
theorem slip_prefix : z.slips <+: (z.slip k b).slips := by
  unfold RState.slip; split
  exacts [List.prefix_append _ _, List.prefix_refl _]
theorem slip_count {b : Prop} (h : b) : z.slips.count k < (z.slip k b).slips.count k := by simp [RState.slip, h]
theorem named_prefix : z.slips <+: (z.named rq sd).slips := by
  unfold RState.named; split
  exacts [slip_prefix (z.reads rq.plan) _ _, slip_prefix z _ _]
@[simp] theorem keyCheck_nil : z.keyCheck [] = z := slip_not _ _ (by simp)
@[simp] theorem named_runs : (z.named rq sd).runs = z.runs := by unfold RState.named; split <;> simp [RState.reads]
@[simp] theorem named_kept : (z.named rq sd).kept = z.kept := by unfold RState.named; split <;> simp [RState.reads]
@[simp] theorem named_dropped : (z.named rq sd).dropped = z.dropped := by
  unfold RState.named; split <;> simp [RState.reads]
@[simp] theorem named_index : (z.named rq sd).index = z.index := by unfold RState.named; split <;> simp [RState.reads]
@[simp] theorem named_settled : (z.named rq sd).settled = z.settled := by
  unfold RState.named; split <;> simp [RState.reads]
@[simp] theorem named_names : (z.named rq sd).names = z.names ++ [(rq, sd)] := by
  unfold RState.named; split <;> simp [RState.reads]
theorem named_read {x : Sid} (h : x ∈ (z.named rq sd).read) : x ∈ z.read ∨ x ∈ rq.plan.old.map (·.1) := by
  unfold RState.named at h; split at h
  · simpa [RState.reads] using h
  · left; simpa using h
theorem named_slips (h1 : ∀ x ∈ z.names, x.2 = sd → x.1 = rq) (h2 : sd ∉ z.read) (h3 : sd ∉ rq.plan.old.map (·.1)) :
    (z.named rq sd).slips = z.slips := by
  unfold RState.named
  split <;> dsimp only
  · rw [slip_not]
    · rfl
    · rintro (⟨x, hx, e, ne⟩ | ⟨h, -⟩)
      · exact ne (h1 x hx e)
      · exact (List.mem_append.1 h).elim h2 h3
  · rw [slip_not]
    rintro (⟨x, hx, e, ne⟩ | ⟨h, -⟩)
    · exact ne (h1 x hx e)
    · exact h2 h
end Notes

theorem three_eta {α : Type} (f : Fin 3 → α) : ![f 0, f 1, f 2] = f := by
  funext K; fin_cases K <;> rfl

/-- The seeds that a party reads for a request from a function `f` of names. -/
def fetched (f : Sid → Seed F M) (rq : Request) (sd : Sid) : Sid → Seed F M := fun s' =>
  if s' = sd then f sd else (((rq.plan.old.map fun x => (x.1, f x.1)).find? (·.1 = s')).map (·.2)).getD (f sd)
theorem fetched_here (f : Sid → Seed F M) (rq : Request) (sd : Sid) : fetched f rq sd sd = f sd := if_pos rfl
theorem fetched_old (f : Sid → Seed F M) (rq : Request) (sd : Sid) {x : Sid × Fin cap} (hx : x ∈ rq.plan.old) :
    fetched f rq sd x.1 = f x.1 := by
  unfold fetched
  split
  · next h => rw [h]
  · cases e : (rq.plan.old.map fun x => (x.1, f x.1)).find? (·.1 = x.1) with
    | none => exact absurd (List.find?_eq_none.1 e _ (List.mem_map_of_mem hx)) (by simp)
    | some y =>
      obtain ⟨x', -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
      have := List.find?_some e
      simp only [decide_eq_true_eq] at this
      simp [this]
theorem oldAt_mem {p : Plan} {j : ℕ} {x : Sid × Fin cap} (h : p.oldAt j = some x) : x ∈ p.old := by
  unfold Plan.oldAt at h
  split at h
  · exact absurd h (by simp)
  · exact List.mem_of_getElem? h
theorem noncePiece_fetched (f : Sid → Seed F M) (rq : Request) (sd : Sid) (j : ℕ) :
    noncePiece (fetched f rq sd) sd rq.plan j = noncePiece f sd rq.plan j := by
  unfold noncePiece
  cases e : rq.plan.oldAt j with
  | none => simp only [fetched_here]
  | some x => simp only [fetched_old f rq sd (oldAt_mem e)]

/-- The parameters of a game: the corruption, the public matrix, the key and its pieces, the PRF and the pair keys. -/
structure Ctx (F : Field₂) (M : EtaMac) where
  (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (Fpr : PairKey → Sid → Seed F M)
  (key : Party → PairKey)

/-- The notes of the engine at a call of one of its oracles by the network. -/
def noted (z : RState F M) : (y : Call F M) → Call.Reply F M y → RState F M
  | .sid rq, sd => z.named rq sd
  | .digest salt _ _, _ => { z with forgerKeys := z.forgerKeys ++ [salt] }
  | .mac k _, _ => { z with forgerKeys := z.forgerKeys ++ [k] }
  | _, _ => z
/-- The exchange of a run that has not begun. -/
def blank : RunState F M := ⟨none, [], [], false⟩

namespace Ctx
variable [EarlyRule] (G : Ctx F M) (W : World)
/-- The real hook. -/
abbrev hk := Hook.real W G.c G.a G.s G.piece G.Fpr G.key
/-- The engine over the real hook. -/
abbrev eng := engine (G.hk W) G.a.2 G.c G.piece
/-- A program of the engine's oracles as a program of the host. -/
def up {α : Type} (p : Ask F M α) : HostProg (F := F) (M := M) W α :=
  p.via fun y => call (R := Two W.R (Call.Reply F M)) (Sum.inr y)
/-- The seeds of each piece that the engine reads for a request. -/
def seeds (rq : Request) (sd : Sid) : Piece → Sid → Seed F M :=
  fun K => fetched (seedOf F M G.Fpr G.key rq.plan.roles K) rq sd
/-- The state once the seeds of a request are read. -/
def kn (rq : Request) (sd : Sid) (z : RState F M) : RState F M := z.known G.c rq sd (G.seeds rq sd)

theorem run_eq {α : Type} (p : Ask F M α) (st : Protocol.State M) : (G.hk W).run p st = (·, st) <$> up W p :=
  serve_still _ p st
theorem fetch_eq (p : Party) (rq : Request) (sd : Sid) (st : Protocol.State M) :
    (G.hk W).fetch p rq sd st = pure (fetched (G.Fpr (G.key p)) rq sd, st) := by
  have key (l : List (Sid × Fin cap)) (acc : List (Sid × Seed F M)) :
      l.foldlM (fun (acc : List (Sid × Seed F M) × Protocol.State M) x => do
        let (v, s) ← (G.hk W).src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) (acc, st) = pure (acc ++ l.map fun x => (x.1, G.Fpr (G.key p) x.1), st) := by
    induction l generalizing acc with
    | nil => simp
    | cons x l ih =>
      rw [List.foldlM_cons]
      refine Eq.trans (ih (acc ++ [(x.1, G.Fpr (G.key p) x.1)])) ?_
      simp
  unfold Hook.fetch
  rw [show (G.hk W).src p (some rq) sd st = pure (G.Fpr (G.key p) sd, st) from rfl, pure_bind]
  dsimp only
  rw [key]
  rfl
theorem seedsZ_eq (rq : Request) (sd : Sid) (z : RState F M) (st : Protocol.State M) :
    (G.hk W).seedsZ G.c rq sd z st = pure (G.seeds rq sd, G.kn rq sd z, st) := by
  unfold Hook.seedsZ Hook.seeds
  simp only [fetch_eq, pure_bind]
  rw [show ![fetched (G.Fpr (G.key (rq.plan.roles (lacking 0)))) rq sd, fetched (G.Fpr (G.key (rq.plan.roles (lacking 1)))) rq sd,
    fetched (G.Fpr (G.key (rq.plan.roles (lacking 2)))) rq sd] = G.seeds rq sd from three_eta (G.seeds rq sd)]
  exact congrArg (fun x => pure (G.seeds rq sd, x, st)) (keyCheck_nil _)

theorem eng_call (y : Call F M) (z : RState F M) (st : Protocol.State M) :
    G.eng W (.inl (.inr y)) (z, st) = (fun v => (v, noted z y v, st)) <$> call (R := Two W.R (Call.Reply F M)) (Sum.inr y) := by
  show Prog.ask _ _ = Prog.ask _ _
  congr 1
  funext v
  cases y <;> exact congrArg (fun x => Prog.ret (v, x, st)) (keyCheck_nil _)

/-- The run that `E₁` starts, and the one with which `E₂` joins. -/
def runOne (z : RState F M) (plan : Plan) (n : B32) : Run F M :=
  ⟨plan.roles 1, 0, plan, n, none, none, z.gOf (plan.roles 1) plan, blank, false, none⟩
def runTwo (z : RState F M) (rq : Request) (sd : Sid) : Run F M :=
  ⟨rq.plan.roles 2, 1, rq.plan, rq.n₂, some rq.n₁, some sd, z.gOf (rq.plan.roles 2) rq.plan, blank, false, none⟩
/-- Appends a run. -/
def push (z : RState F M) (r : Run F M) : RState F M := { z with runs := z.runs ++ [r] }
omit [EarlyRule] in
theorem gOf_congr {z z' : RState F M} (h : z'.kept = z.kept) : z'.gOf = z.gOf := by
  funext p plan j; unfold RState.gOf; rw [h]
theorem eng_start {plan : Plan} {z : RState F M} (st : Protocol.State M) (h1 : ¬ G.c.At plan.roles 1)
    (h2 : z.takes (plan.roles 1) plan) :
    G.eng W (.inr (.start plan)) (z, st) = (fun n => (some n,
      push ((z.slip .fresh (∃ r ∈ z.runs, r.own = n)).reads plan) (runOne z plan n), st)) <$> sample (unif B32) := by
  simp only [engine, if_pos (And.intro h1 h2)]
  show Prog.draw _ _ = Prog.draw _ _
  congr 1
  funext n
  unfold runOne
  rw [← gOf_congr (z := z) (z' := (z.slip .fresh (∃ r ∈ z.runs, r.own = n)).reads plan) (by simp [RState.reads])]
  rfl
theorem eng_join {plan : Plan} {z : RState F M} (st : Protocol.State M) (n₁ : B32) (h1 : ¬ G.c.At plan.roles 2)
    (h2 : z.takes (plan.roles 2) plan) :
    G.eng W (.inr (.join plan n₁)) (z, st) = sample (unif B32) >>= fun n =>
      (fun sd => (some (n, (G.seeds ⟨plan, n₁, n⟩ sd 1 sd).requestTag 1),
        push (G.kn ⟨plan, n₁, n⟩ sd ((z.slip .fresh (∃ r ∈ z.runs, r.own = n)).named ⟨plan, n₁, n⟩ sd))
          (runTwo z ⟨plan, n₁, n⟩ sd), st)) <$> call (R := Two W.R (Call.Reply F M)) (Sum.inr (.sid ⟨plan, n₁, n⟩)) := by
  simp only [engine, if_pos (And.intro h1 h2), seedsZ_eq, pure_bind]
  congr 1
  funext n
  show Prog.ask _ _ = Prog.ask _ _
  congr 1
  funext sd
  unfold runTwo
  rw [← gOf_congr (z := z) (z' := G.kn ⟨plan, n₁, n⟩ sd ((z.slip .fresh (∃ r ∈ z.runs, r.own = n)).named ⟨plan, n₁, n⟩ sd))
    (by simp [kn, RState.known])]
  rfl
theorem eng_adopt {z : RState F M} (st : Protocol.State M) {i : ℕ} {r : Run F M} (n₂ : B32) (hi : z.runs[i]? = some r)
    (h1 : r.me = 0) (h2 : r.other = none) :
    G.eng W (.inr (.adopt i n₂)) (z, st) =
      (fun sd => (some ((G.seeds ⟨r.plan, r.own, n₂⟩ sd 0 sd).requestTag 0),
        (G.kn ⟨r.plan, r.own, n₂⟩ sd (z.named ⟨r.plan, r.own, n₂⟩ sd)).setRun i { r with other := some n₂, sid := some sd },
        st)) <$> call (R := Two W.R (Call.Reply F M)) (Sum.inr (.sid ⟨r.plan, r.own, n₂⟩)) := by
  simp only [engine, hi, if_pos (And.intro h1 h2), seedsZ_eq, pure_bind]
  rfl
theorem eng_relay {z : RState F M} (st : Protocol.State M) {i : ℕ} {r r' : Run F M} {rq : Request} {sd : Sid}
    (hi : z.runs[i]? = some r) (hrq : r.request = some rq) (hsd : r.sid = some sd)
    (hc : ¬ G.c.At rq.plan.roles (roleOf (1 - r.me)))
    (hf : (z.runs.find? fun r' => r'.me = 1 - r.me ∧ r'.sid = some sd) = some r') :
    G.eng W (.inr (.relay i)) (z, st) = match r'.st.mine[r.st.theirs.length]? with
      | some b => if r'.gs = r.gs then z.takeBody (G.hk W) G.a.2 G.c G.piece i r b st else pure (none, (z.failRun i r, st))
      | none => pure (none, (z, st)) := by
  simp only [engine, hi, hrq, hsd, if_neg hc, hf]
  rfl

variable (o : (x : Call F M) → Call.Reply F M x)
omit [EarlyRule] in
theorem on_up {α : Type} {P : α → Prop} {p : Ask F M α} (hp : NoDraw p) : On o P (up W p) ↔ P (ev o p) := by
  induction p with
  | ret a => rfl
  | draw l k _ => exact hp.elim
  | ask x k ih =>
    show On o P (call (R := Two W.R (Call.Reply F M)) (Sum.inr x) >>= fun r => up W (k r)) ↔ _
    rw [on_bind, on_call]
    exact ih _ (hp _)
theorem on_run {α β : Type} {P : β → Prop} {p : Ask F M α} (hp : NoDraw p) (st : Protocol.State M)
    (f : α × Protocol.State M → HostProg (F := F) (M := M) W β) :
    On o P ((G.hk W).run p st >>= f) ↔ On o P (f (ev o p, st)) := by
  rw [on_bind, run_eq, on_map, on_up W o hp]

theorem on_deal (K : Known) {z : RState F M} (st : Protocol.State M) {rq : Request} (h1 : ¬ G.c.At rq.plan.roles 0)
    (h2 : rq.plan.Ok) {P} (d : Deal F M) (hd : d = ⟨0, G.a.2, rq, o (.sid rq), G.seeds rq (o (.sid rq)) 0,
      G.seeds rq (o (.sid rq)) 1, keyPieceAt G.piece rq.plan.roles 0, keyPieceAt G.piece rq.plan.roles 1⟩) :
    On o P (G.eng W (.inr (.deal rq ((d.sA d.sd).requestTag 0) ((d.sB d.sd).requestTag 1))) (z, st)) ↔
      P (some (d.msg o), { G.kn rq d.sd (z.named rq d.sd) with dealt := z.dealt ++ [(rq, d.sd, d.msg o)] }, st) := by
  subst hd
  simp only [engine, if_pos (And.intro h1 h2), seedsZ_eq, pure_bind]
  rw [on_bind]
  refine (on_map o).trans ((on_call o).trans ?_)
  simp only [and_self, if_true]
  rw [← dealerWith_zero K]
  refine (G.on_run W o (Deal.noDraw_prog ⟨0, _, _, _, _, _, _, _⟩) st _).trans ?_
  rw [Deal.ev_prog]
  have : (G.kn rq (o (.sid rq)) (z.named rq (o (.sid rq)))).dealt = z.dealt := by
    simp only [kn, RState.known, RState.named]; split <;> simp [RState.reads]
  simp only [this]
  rfl
end Ctx
end Nunatak.Engine.Delivery
