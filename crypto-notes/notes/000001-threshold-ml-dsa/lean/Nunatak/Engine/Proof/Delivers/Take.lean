import Nunatak.Engine.Proof.Delivers.Steps
/-! # A run takes its part, and a body

The steps `part` and `relay` of the engine over the real hook under fixed oracles, and the two runs of one batch as the last
two entries of the list of runs. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000

variable {F : Field₂} {M : EtaMac}

theorem slip_slips (z : RState F M) (k : SlipKind) {b : Prop} (h : ¬ b) : (z.slip k b).slips = z.slips := by
  rw [slip_not _ _ h]

/-- The notes that only a delivery or a failure changes are as they were. -/
structure Keeps (z z' : RState F M) : Prop where
  (kept : z'.kept = z.kept) (dropped : z'.dropped = z.dropped) (index : z'.index = z.index) (settled : z'.settled = z.settled)
theorem Keeps.refl (z : RState F M) : Keeps z z := ⟨rfl, rfl, rfl, rfl⟩
theorem Keeps.trans {z z' z'' : RState F M} (h : Keeps z z') (h' : Keeps z' z'') : Keeps z z'' :=
  ⟨h'.1.trans h.1, h'.2.trans h.2, h'.3.trans h.3, h'.4.trans h.4⟩
/-- The names, the names read and the slips are as they were. -/
structure Quiet (z z' : RState F M) : Prop where
  (names : z'.names = z.names) (read : z'.read = z.read) (slips : z'.slips = z.slips)
theorem Quiet.refl (z : RState F M) : Quiet z z := ⟨rfl, rfl, rfl⟩
theorem Quiet.trans {z z' z'' : RState F M} (h : Quiet z z') (h' : Quiet z' z'') : Quiet z z'' :=
  ⟨h'.1.trans h.1, h'.2.trans h.2, h'.3.trans h.3⟩

/-- The earlier runs, then the runs of the two signers. -/
def pair (pre : List (Run F M)) (R : Signer → Run F M) : List (Run F M) := pre ++ [R 0, R 1]
theorem pair_get (pre : List (Run F M)) (R : Signer → Run F M) (j : Signer) : (pair pre R)[pre.length + j.val]? = some (R j) := by
  rcases signer_cases j with rfl | rfl <;> simp [pair]
theorem pair_set (pre : List (Run F M)) (R : Signer → Run F M) (j : Signer) (r : Run F M) :
    (pair pre R).set (pre.length + j.val) r = pair pre (update R j r) := by
  rcases signer_cases j with rfl | rfl <;> simp [pair]
theorem pair_find {pre : List (Run F M)} {R : Signer → Run F M} (p : Run F M → Bool) (j : Signer)
    (h0 : ∀ r ∈ pre, ¬ p r) (h1 : p (R j)) (h2 : ¬ p (R (1 - j))) : (pair pre R).find? p = some (R j) := by
  rw [pair, List.find?_append, List.find?_eq_none.2 h0]
  rcases signer_cases j with rfl | rfl
  · simp [h1]
  · rw [sub_self] at h2; simp [h1, h2]
theorem pair_mem {pre : List (Run F M)} {R : Signer → Run F M} {r : Run F M} : r ∈ pair pre R ↔ r ∈ pre ∨ ∃ j, r = R j := by
  simp only [pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  refine or_congr Iff.rfl ⟨fun h => h.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩, fun ⟨j, h⟩ => ?_⟩
  rcases signer_cases j with rfl | rfl
  exacts [.inl h, .inr h]

namespace Ctx
variable [EarlyRule] (G : Ctx F M) (W : World) (o : (x : Call F M) → Call.Reply F M x)

/-- The plain part that `E₁` reads from the padded part `x`. -/
def plainOne (rq : Request) (sd : Sid) (x : PartOne F M) : Part F M :=
  .inl ((x.restrict rq - (G.seeds rq sd 0 sd).padOne).restrict rq)
/-- The plain part that `E₂` reads from the padded part `x`. -/
def plainTwo (rq : Request) (sd : Sid) (x : PartTwo F M) : Part F M :=
  .inr ((x.restrict rq - (G.seeds rq sd 1 sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq)
/-- The run once it refused its part. -/
def refused (r : Run F M) : Run F M := { r with st := { r.st with failed := true } }
/-- The run once it took its part. -/
def holding (r : Run F M) (st : RunState F M) (gs : Fin 6 → B64) : Run F M := { r with st := st, gs := some gs }

theorem on_part_one {z : RState F M} (st : Protocol.State M) {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid}
    (hi : z.runs[i]? = some r) (hrq : r.request = some rq) (hsd : r.sid = some sd) (hst : r.st = blank) (hme : r.me = 0)
    (x : PartOne F M) (mac : B32) :
    On o (fun res => res.2.2 = st ∧ Keeps z res.2.1 ∧ res.2.1.names = z.names ∧ res.2.1.read = z.read ∧
      res.2.1.dealt = z.dealt ∧ z.slips <+: res.2.1.slips ∧
      ((¬ G.c.At rq.plan.roles 0 → ∃ d ∈ z.dealt, d.1 = rq ∧ d.2.1 = sd ∧ d.2.2.1 = (x.restrict rq, mac)) →
        res.2.1.slips = z.slips) ∧
      res.2.1.runs = z.runs.set i
        (if mac = o (.mac (G.seeds rq sd 0 sd).linkMac (.one (x.restrict rq))) ∧ (Part.tags F M (G.plainOne rq sd x)).isSome then
          holding r ⟨some (G.plainOne rq sd x), [next o (Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)) (G.plainOne rq sd x)
              ⟨some (G.plainOne rq sd x), [], [], false⟩], [], false⟩
            (ev o ((Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)).digests (G.plainOne rq sd x)))
        else refused r) ∧
      (G.c.At rq.plan.roles (roleOf (1 - r.me)) → mac = o (.mac (G.seeds rq sd 0 sd).linkMac (.one (x.restrict rq))) ∧
        (Part.tags F M (G.plainOne rq sd x)).isSome → res.1.bind (·.1) = some
          (next o (Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)) (G.plainOne rq sd x) ⟨some (G.plainOne rq sd x), [], [], false⟩)))
      (G.eng W (.inr (.part i (.inl x) mac)) (z, st)) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := r
  dsimp only at hst hme hsd
  subst hst hme hsd
  unfold blank at hi hrq
  simp only [engine, hi, hrq, true_and, Bool.false_eq_true, not_false_eq_true, and_self, if_true, seedsZ_eq, pure_bind]
  refine (G.on_run W o (noDraw_ask' _) st _).2 ?_
  have hk (b : Prop) : Keeps z ((G.kn rq sd z).slip .part b) := ⟨by simp [kn, RState.known], by simp [kn, RState.known],
    by simp [kn, RState.known], by simp [kn, RState.known]⟩
  refine on_ite o (fun h => ?_) fun h => ?_
  · refine (G.on_run W o (noDraw_digests _ _) st _).2 ?_
    refine (G.on_run W o (noDraw_send _ _ _) st _).2 ?_
    rw [ev_send]
    refine (on_pure o _).2 ⟨rfl, ⟨(hk _).1, (hk _).2, (hk _).3, (hk _).4⟩, slip_names _ _ _, slip_read _ _ _, slip_dealt _ _ _,
      slip_prefix (G.kn rq sd z) _ _, fun hg => ?_, ?_, fun hc _ => congrArg some (if_pos (by exact hc))⟩
    · exact slip_slips (G.kn rq sd z) .part fun e => e.2 hg
    · refine Eq.trans (congrArg (List.set · i _) (slip_runs _ _ _)) ?_
      exact congrArg (z.runs.set i) (if_pos h).symm
  · refine (on_pure o _).2 ⟨rfl, ⟨(hk _).1, (hk _).2, (hk _).3, (hk _).4⟩, slip_names _ _ _, slip_read _ _ _, slip_dealt _ _ _,
      slip_prefix (G.kn rq sd z) _ _, fun hg => ?_, ?_, fun _ h' => absurd h' h⟩
    · exact slip_slips (G.kn rq sd z) .part fun e => e.2 hg
    · refine Eq.trans (congrArg (List.set · i _) (slip_runs _ _ _)) ?_
      exact congrArg (z.runs.set i) (if_neg h).symm

theorem on_part_two {z : RState F M} (st : Protocol.State M) {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid}
    (hi : z.runs[i]? = some r) (hrq : r.request = some rq) (hsd : r.sid = some sd) (hst : r.st = blank) (hme : r.me = 1)
    (x : PartTwo F M) (mac : B32) :
    On o (fun res => res.2.2 = st ∧ Keeps z res.2.1 ∧ res.2.1.names = z.names ∧ res.2.1.read = z.read ∧
      z.slips <+: res.2.1.slips ∧
      ((¬ G.c.At rq.plan.roles 0 → ∃ d ∈ z.dealt, d.1 = rq ∧ d.2.1 = sd ∧ d.2.2.2 = (x.restrict rq, mac)) →
        res.2.1.slips = z.slips) ∧
      res.2.1.runs = z.runs.set i
        (if mac = o (.mac (G.seeds rq sd 1 sd).linkMac (.two (x.restrict rq))) ∧ (Part.tags F M (G.plainTwo rq sd x)).isSome then
          holding r ⟨some (G.plainTwo rq sd x), [], [], false⟩
            (ev o ((Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)).digests (G.plainTwo rq sd x)))
        else refused r) ∧ res.1.bind (·.1) = none)
      (G.eng W (.inr (.part i (.inr x) mac)) (z, st)) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := r
  dsimp only at hst hme hsd
  subst hst hme hsd
  unfold blank at hi hrq
  simp only [engine, hi, hrq, true_and, Bool.false_eq_true, not_false_eq_true, and_self, if_true, seedsZ_eq, pure_bind]
  refine (G.on_run W o (noDraw_ask' _) st _).2 ?_
  have hk (b : Prop) : Keeps z ((G.kn rq sd z).slip .part b) := ⟨by simp [kn, RState.known], by simp [kn, RState.known],
    by simp [kn, RState.known], by simp [kn, RState.known]⟩
  refine on_ite o (fun h => ?_) fun h => ?_
  · refine (G.on_run W o (noDraw_digests _ _) st _).2 ?_
    refine on_ite o (fun e => absurd e one_ne_zero) fun _ => ?_
    refine (on_pure o _).2 ⟨rfl, ⟨(hk _).1, (hk _).2, (hk _).3, (hk _).4⟩, slip_names _ _ _, slip_read _ _ _,
      slip_prefix (G.kn rq sd z) _ _, fun hg => ?_, ?_, rfl⟩
    · exact slip_slips (G.kn rq sd z) .part fun e => e.2 hg
    · refine Eq.trans (congrArg (List.set · i _) (slip_runs _ _ _)) ?_
      exact congrArg (z.runs.set i) (if_pos h).symm
  · refine (on_pure o _).2 ⟨rfl, ⟨(hk _).1, (hk _).2, (hk _).3, (hk _).4⟩, slip_names _ _ _, slip_read _ _ _,
      slip_prefix (G.kn rq sd z) _ _, fun hg => ?_, ?_, rfl⟩
    · exact slip_slips (G.kn rq sd z) .part fun e => e.2 hg
    · refine Eq.trans (congrArg (List.set · i _) (slip_runs _ _ _)) ?_
      exact congrArg (z.runs.set i) (if_neg h).symm

section After
variable (z : RState F M) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (P : Part F M) (b : Body F)
  (res : Option (Option (Body F) × Bool) × RunState F M) (st : Protocol.State M)
/-- The coin of the body, if any, is the coin of the seed. -/
def TrueCoin : Prop := ∀ x ∈ b.coin, x.1 =
  shown ((G.seeds rq sd (pieceOf (1 - r.me)) sd).coins r.me) (five (Inputs.coinsIn r.st).length)
/-- The run after the step. -/
def ran : Run F M := { r with st := res.2, done := decide (res.2.delivered ∧ ¬ res.2.failed) }
/-- The engine's state after the step, with its slips and the run, before a delivery is noted. -/
def marked : RState F M :=
  ((((G.kn rq sd z).slip .coin (res.1.isSome ∧ ¬ G.TrueCoin r rq sd b)).slip .dealerRel
    (res.2.delivered ∧ falseDealerAt G.c G.a.2 (G.kn rq sd z) (G.seeds rq sd) rq sd { r with st := res.2 } P)).slip .signerRel
    (res.2.delivered ∧ falseSignerAt G.c G.a.2 (G.seeds rq sd) rq sd { r with st := res.2 })).setRun i (ran r res)
/-- The state once the delivered run keeps its nonces. -/
def keptBy : RState F M := (G.marked z i r rq sd P b res).keep (ran r res) (Run.inputs F M G.a.2 r rq sd (G.seeds rq sd))
/-- The answer and the states after run `i` took or refused the body `b` with the result `res`. -/
def afterTake : Option Bool × RState F M × Protocol.State M :=
  match res.1 with
  | none => (none, if r.st.mine = [] then G.marked z i r rq sd P b res else (G.marked z i r rq sd P b res).drop r.party r.plan, st)
  | some out =>
    if res.2.delivered then
      if (G.keptBy z i r rq sd P b res).ready G.c rq sd then
        (some out.2, (G.keptBy z i r rq sd P b res).join rq sd
          (records G.c G.a G.piece (G.seeds rq sd) rq sd (G.keptBy z i r rq sd P b res) st).2,
          (records G.c G.a G.piece (G.seeds rq sd) rq sd (G.keptBy z i r rq sd P b res) st).1)
      else (some out.2, G.keptBy z i r rq sd P b res, st)
    else (some out.2, G.marked z i r rq sd P b res, st)

omit [EarlyRule] in
theorem marked_runs : (G.marked z i r rq sd P b res).runs = z.runs.set i (ran r res) := by
  simp [marked, RState.setRun, kn, RState.known]
omit [EarlyRule] in
theorem marked_keeps : Keeps z (G.marked z i r rq sd P b res) := by
  constructor <;> simp [marked, RState.setRun, kn, RState.known]
omit [EarlyRule] in
theorem marked_quiet (h1 : G.TrueCoin r rq sd b)
    (h2 : ¬ (res.2.delivered ∧ falseDealerAt G.c G.a.2 (G.kn rq sd z) (G.seeds rq sd) rq sd { r with st := res.2 } P))
    (h3 : ¬ (res.2.delivered ∧ falseSignerAt G.c G.a.2 (G.seeds rq sd) rq sd { r with st := res.2 })) :
    Quiet z (G.marked z i r rq sd P b res) := by
  unfold marked
  rw [slip_not _ _ h3, slip_not _ _ h2, slip_not _ _ fun e => e.2 h1]
  exact ⟨rfl, rfl, rfl⟩
omit [EarlyRule] in
theorem marked_grows : z.slips <+: (G.marked z i r rq sd P b res).slips :=
  ((slip_prefix (G.kn rq sd z) _ _).trans (slip_prefix _ _ _)).trans (slip_prefix _ _ _)
omit [EarlyRule] in
theorem marked_dealer (h : res.2.delivered ∧
    falseDealerAt G.c G.a.2 (G.kn rq sd z) (G.seeds rq sd) rq sd { r with st := res.2 } P) :
    z.slips.count .dealerRel < (G.marked z i r rq sd P b res).slips.count .dealerRel :=
  (((slip_prefix (G.kn rq sd z) _ _).sublist.count_le _).trans_lt (slip_count _ _ h)).trans_le
    ((slip_prefix _ _ _).sublist.count_le _)
theorem after_runs : (G.afterTake z i r rq sd P b res st).2.1.runs = z.runs.set i (ran r res) := by
  rw [← G.marked_runs z i r rq sd P b res]
  unfold afterTake
  split
  · dsimp only; split <;> rfl
  · split
    · split <;> rfl
    · rfl
theorem after_slips : (G.afterTake z i r rq sd P b res st).2.1.slips = (G.marked z i r rq sd P b res).slips := by
  unfold afterTake
  split
  · dsimp only; split <;> rfl
  · split
    · split <;> rfl
    · rfl

theorem after_go {out : Option (Body F) × Bool} (h1 : res.1 = some out) (h2 : ¬ res.2.delivered) :
    G.afterTake z i r rq sd P b res st = (some out.2, G.marked z i r rq sd P b res, st) := by
  unfold afterTake; rw [h1]; exact if_neg h2
theorem after_keep {out : Option (Body F) × Bool} (h1 : res.1 = some out) (h2 : res.2.delivered)
    (h3 : ¬ (G.keptBy z i r rq sd P b res).ready G.c rq sd) :
    G.afterTake z i r rq sd P b res st = (some out.2, G.keptBy z i r rq sd P b res, st) := by
  unfold afterTake; rw [h1]; exact (if_pos h2).trans (if_neg h3)
theorem after_join {out : Option (Body F) × Bool} (h1 : res.1 = some out) (h2 : res.2.delivered)
    (h3 : (G.keptBy z i r rq sd P b res).ready G.c rq sd) :
    G.afterTake z i r rq sd P b res st = (some out.2, (G.keptBy z i r rq sd P b res).join rq sd
      (records G.c G.a G.piece (G.seeds rq sd) rq sd (G.keptBy z i r rq sd P b res) st).2,
      (records G.c G.a G.piece (G.seeds rq sd) rq sd (G.keptBy z i r rq sd P b res) st).1) := by
  unfold afterTake; rw [h1]; exact (if_pos h2).trans (if_pos h3)

variable {z i r rq sd P}
theorem on_takeBody (hrq : r.request = some rq) (hsd : r.sid = some sd) (hP : r.st.part = some P) (hf : r.st.failed = false)
    (hd : r.done = false) :
    On o (fun x => (x.1.map (·.2), x.2) =
        G.afterTake z i r rq sd P b (ev o ((Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)).take P r.st b)) st)
      (z.takeBody (G.hk W) G.a.2 G.c G.piece i r b st) := by
  unfold RState.takeBody
  simp only [hrq, hsd, hP, hf, hd, Bool.false_eq_true, not_false_eq_true, and_self, if_true, seedsZ_eq, pure_bind]
  refine (G.on_run W o (noDraw_take _ _ _ _) st _).2 ?_
  generalize ev o ((Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)).take P r.st b) = res
  obtain ⟨out, st'⟩ := res
  unfold afterTake
  rw [← hsd, ← hd]
  cases out with
  | none => rfl
  | some out =>
    dsimp only
    split
    · split
      · next h => rw [if_pos (by exact h)]; rfl
      · next h => rw [if_neg (by exact h)]; rfl
    · rfl
theorem on_takeBody_reply (hrq : r.request = some rq) (hsd : r.sid = some sd) (hP : r.st.part = some P)
    (hf : r.st.failed = false) (hd : r.done = false) (hc : G.c.At rq.plan.roles (roleOf (1 - r.me))) :
    On o (fun x => x.1 = (ev o ((Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)).take P r.st b)).1)
      (z.takeBody (G.hk W) G.a.2 G.c G.piece i r b st) := by
  unfold RState.takeBody
  simp only [hrq, hsd, hP, hf, hd, Bool.false_eq_true, not_false_eq_true, and_self, if_true, seedsZ_eq, pure_bind]
  refine (G.on_run W o (noDraw_take _ _ _ _) st _).2 ?_
  generalize ev o ((Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)).take P r.st b) = res
  obtain ⟨out, st'⟩ := res
  have seen (z' : RState F M) : z'.seen G.c rq (Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)) = id :=
    funext fun _ => if_pos hc
  cases out with
  | none => rfl
  | some out =>
    dsimp only
    rw [seen, Option.map_id]
    split
    · split <;> rfl
    · rfl
end After
end Ctx
end Nunatak.Engine.Delivery
