import Nunatak.Engine.Proof.Delivers.Relay
/-! # The schedule up to the relays

The first four steps of the schedule as one short program, the notes that they leave, and the two parts. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000

variable {F : Field₂} {M : EtaMac}

/-- The schedule from the dealer's message on. -/
def afterDeal {W : World} (base : ℕ) (rq : Request) (sd : Sid) (m : Message F M) : Net W F M (Option (Request × Sid × Bool)) := do
  let _ ← Net.ask (.part base (.inl m.1.1) m.1.2)
  let _ ← Net.ask (.part (base + 1) (.inr m.2.1) m.2.2)
  let ok ← relays 43 (base + 1) base false
  pure (some (rq, sd, ok))
/-- The schedule from the name of the request on. -/
def afterName {W : World} (deal : Dealing W F M) (base : ℕ) (rq : Request) (sd : Sid) (t₁ t₂ : B32) :
    Net W F M (Option (Request × Sid × Bool)) := do
  match ← deal rq sd t₁ t₂ with
  | none => pure none
  | some m => afterDeal base rq sd m

/-- The name is new: no request has it, and no plan read it. -/
def Unmet (z : RState F M) (rq : Request) (sd : Sid) : Prop :=
  (∀ e ∈ z.names, e.2 ≠ sd) ∧ sd ∉ z.read ∧ sd ∉ rq.plan.old.map (·.1)
/-- The fresh bytes of both signers are new and differ. -/
def NewBytes (z : RState F M) (rq : Request) : Prop := (∀ r ∈ z.runs, r.own ≠ rq.n₁ ∧ r.own ≠ rq.n₂) ∧ rq.n₁ ≠ rq.n₂
/-- Since `z₀` the engine named this request alone, read its old names alone, and noted no slip if the name is new and the
fresh bytes meet `new`. -/
structure Notes (new : Prop) (z₀ : RState F M) (rq : Request) (sd : Sid) (z : RState F M) : Prop where
  names : ∀ x ∈ z.names, x ∈ z₀.names ∨ x = (rq, sd)
  read : ∀ x ∈ z.read, x ∈ z₀.read ∨ x ∈ rq.plan.old.map (·.1)
  slips : new → Unmet z₀ rq sd → z.slips = z₀.slips
theorem Notes.quiet {new : Prop} {z₀ z z' : RState F M} {rq : Request} {sd : Sid} (h : Notes new z₀ rq sd z) (q : Quiet z z') :
    Notes new z₀ rq sd z' := ⟨q.names ▸ h.names, q.read ▸ h.read, fun b c => q.slips.trans (h.slips b c)⟩
theorem Notes.named {new : Prop} {z₀ z : RState F M} {rq : Request} {sd : Sid} (h : Notes new z₀ rq sd z) :
    Notes new z₀ rq sd (z.named rq sd) := by
  refine ⟨fun x hx => ?_, fun x hx => (named_read _ _ _ hx).elim (h.read x) .inr, fun b c => ?_⟩
  · rw [named_names, List.mem_append, List.mem_singleton] at hx
    exact hx.elim (h.names x) .inr
  · refine (named_slips _ _ _ (fun x hx e => ?_) (fun hx => ?_) c.2.2).trans (h.slips b c)
    · rcases h.names x hx with h1 | rfl
      · exact absurd e (c.1 x h1)
      · rfl
    · exact (h.read _ hx).elim c.2.1 c.2.2

/-- The roundings that each signer kept of the old nonces of a plan. -/
def keptOf (z : RState F M) (plan : Plan) (j : Signer) : ℕ → Vec 5 (ZMod 8) := z.gOf (plan.roles (roleOf j)) plan

namespace Ctx
variable [EarlyRule] (G : Ctx F M) (W : World)
/-- The state after the start. -/
def zOne (z : RState F M) (rq : Request) : RState F M :=
  push ((z.slip .fresh (∃ r ∈ z.runs, r.own = rq.n₁)).reads rq.plan) (runOne z rq.plan rq.n₁)
/-- The state after the join. -/
def zTwo (z : RState F M) (rq : Request) (sd : Sid) : RState F M :=
  push (G.kn rq sd (((zOne z rq).slip .fresh (∃ r ∈ (zOne z rq).runs, r.own = rq.n₂)).named rq sd)) (runTwo (zOne z rq) rq sd)
/-- The state after the adoption and the network's call of the name oracle, with the three names that the calls gave. -/
def zHead (z : RState F M) (rq : Request) (s₁ s₂ s₃ : Sid) : RState F M :=
  ((G.kn rq s₂ ((G.zTwo z rq s₁).named rq s₂)).setRun z.runs.length
    { runOne z rq.plan rq.n₁ with other := some rq.n₂, sid := some s₂ }).named rq s₃
/-- A call of the name oracle. -/
def nameOf (rq : Request) : HostProg (F := F) (M := M) W Sid := call (R := Two W.R (Call.Reply F M)) (Sum.inr (.sid rq))

omit [EarlyRule] in
theorem zOne_runs (z : RState F M) (rq : Request) : (zOne z rq).runs = z.runs ++ [runOne z rq.plan rq.n₁] := by
  simp [zOne, push, RState.reads]
omit [EarlyRule] in
theorem zOne_keeps (z : RState F M) (rq : Request) : Keeps z (zOne z rq) := by
  constructor <;> simp [zOne, push, RState.reads]
omit [EarlyRule] in
theorem zTwo_runs (z : RState F M) (rq : Request) (sd : Sid) :
    (G.zTwo z rq sd).runs = z.runs ++ [runOne z rq.plan rq.n₁, runTwo (zOne z rq) rq sd] := by
  simp [zTwo, push, kn, RState.known, zOne_runs]

theorem serve_head (deal : Dealing W F M) {plan : Plan} {z : RState F M} (st : Protocol.State M)
    (h1 : ¬ G.c.At plan.roles 1) (h2 : ¬ G.c.At plan.roles 2) (t1 : z.takes (plan.roles 1) plan)
    (t2 : z.takes (plan.roles 2) plan) :
    (schedule deal plan z.runs.length).serve (G.eng W) (z, st) =
      sample (unif B32) >>= fun n₁ => sample (unif B32) >>= fun n₂ => nameOf W ⟨plan, n₁, n₂⟩ >>= fun s₁ =>
        nameOf W ⟨plan, n₁, n₂⟩ >>= fun s₂ => nameOf W ⟨plan, n₁, n₂⟩ >>= fun s₃ =>
          (afterName deal z.runs.length ⟨plan, n₁, n₂⟩ s₃ ((G.seeds ⟨plan, n₁, n₂⟩ s₂ 0 s₂).requestTag 0)
            ((G.seeds ⟨plan, n₁, n₂⟩ s₁ 1 s₁).requestTag 1)).serve (G.eng W) (G.zHead z ⟨plan, n₁, n₂⟩ s₁ s₂ s₃, st) := by
  unfold schedule
  rw [serve_seq, Net.ask, serve_call, G.eng_start W st h1 t1, bind_map_left]
  refine congrArg (_ >>= ·) (funext fun n₁ => ?_)
  have t2' : (push ((z.slip .fresh (∃ r ∈ z.runs, r.own = n₁)).reads plan) (runOne z plan n₁)).takes (plan.roles 2) plan := by
    have k := zOne_keeps z ⟨plan, n₁, 0⟩
    unfold RState.takes
    rw [show (push _ _).kept = z.kept from k.kept, show (push _ _).dropped = z.dropped from k.dropped]
    exact t2
  dsimp only
  rw [serve_seq, Net.ask, serve_call, G.eng_join W st n₁ h2 t2', bind_assoc]
  refine congrArg (_ >>= ·) (funext fun n₂ => ?_)
  rw [bind_map_left]
  refine congrArg (_ >>= ·) (funext fun s₁ => ?_)
  dsimp only
  have hi : (G.zTwo z ⟨plan, n₁, n₂⟩ s₁).runs[z.runs.length]? = some (runOne z plan n₁) := by simp [zTwo_runs]
  rw [serve_seq, Net.ask, serve_call]
  refine (congrArg (· >>= _) (G.eng_adopt W st n₂ hi rfl rfl)).trans ?_
  rw [bind_map_left]
  refine congrArg (_ >>= ·) (funext fun s₂ => ?_)
  dsimp only
  rw [serve_seq, Net.hash, ask', via_call, serve_call, eng_call, bind_map_left]
  refine congrArg (_ >>= ·) (funext fun s₃ => ?_)
  unfold afterName
  rw [serve_seq, serve_seq]
  refine congrArg (_ >>= ·) (funext fun x => ?_)
  obtain ⟨_ | ⟨one, two⟩, u⟩ := x <;> rfl

omit [EarlyRule] in
theorem zHead_runs (z : RState F M) (e : Ex F M) (hg : e.g = keptOf z e.rq.plan) :
    (G.zHead z e.rq e.sd e.sd e.sd).runs = pair z.runs fun j => e.run j blank false none := by
  have : (runTwo (zOne z e.rq) e.rq e.sd).gOld = keptOf z e.rq.plan 1 := by
    rw [runTwo, gOf_congr (zOne_keeps z e.rq).kept]; rfl
  simp only [zHead, named_runs, RState.setRun, kn, RState.known, zTwo_runs, pair, Ex.run, hg, ← this]
  simp only [List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
  rfl
omit [EarlyRule] in
theorem zHead_keeps (z : RState F M) (rq : Request) (s₁ s₂ s₃ : Sid) : Keeps z (G.zHead z rq s₁ s₂ s₃) := by
  have k := zOne_keeps z rq
  constructor <;> simp [zHead, zTwo, push, RState.setRun, kn, RState.known, k.1, k.2, k.3, k.4]
omit [EarlyRule] in
theorem zHead_grows (z : RState F M) (rq : Request) (s₁ s₂ s₃ : Sid) : z.slips <+: (G.zHead z rq s₁ s₂ s₃).slips := by
  have h1 : z.slips <+: (zOne z rq).slips := slip_prefix z _ _
  have h2 : (zOne z rq).slips <+: (G.zTwo z rq s₁).slips := (slip_prefix (zOne z rq) _ _).trans (named_prefix _ rq s₁)
  exact ((h1.trans h2).trans (named_prefix _ rq s₂)).trans (named_prefix ((G.kn rq s₂ ((G.zTwo z rq s₁).named rq s₂)).setRun _ _) rq s₃)
omit [EarlyRule] in
theorem zHead_notes (z : RState F M) (rq : Request) (sd : Sid) : Notes (NewBytes z rq) z rq sd (G.zHead z rq sd sd sd) := by
  have n1 : Notes (NewBytes z rq) z rq sd (zOne z rq) := by
    refine ⟨fun x hx => .inl (by simpa [zOne, push, RState.reads] using hx),
      fun x hx => by simpa [zOne, push, RState.reads] using hx, fun c _ => ?_⟩
    exact slip_slips z .fresh fun ⟨r, hr, e⟩ => (c.1 r hr).1 e
  have n2 : Notes (NewBytes z rq) z rq sd ((zOne z rq).slip .fresh (∃ r ∈ (zOne z rq).runs, r.own = rq.n₂)) := by
    refine ⟨by simpa using n1.names, by simpa using n1.read, fun c u => (slip_slips _ _ ?_).trans (n1.slips c u)⟩
    rintro ⟨r, hr, e⟩
    rw [zOne_runs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact (c.1 r hr).2 e
    · exact c.2 e
  have n3 : Notes (NewBytes z rq) z rq sd (G.zTwo z rq sd) := n2.named.quiet ⟨rfl, rfl, rfl⟩
  exact (n3.named.quiet (z' := (G.kn rq sd ((G.zTwo z rq sd).named rq sd)).setRun _ _) ⟨rfl, rfl, rfl⟩).named

variable (o : (x : Call F M) → Call.Reply F M x)
theorem on_head (deal : Dealing W F M) {plan : Plan} {z : RState F M} (st : Protocol.State M)
    (h1 : ¬ G.c.At plan.roles 1) (h2 : ¬ G.c.At plan.roles 2) (t1 : z.takes (plan.roles 1) plan)
    (t2 : z.takes (plan.roles 2) plan) {Φ : Option (Request × Sid × Bool) × RState F M × Protocol.State M → Prop}
    (h : ∀ rq sd, rq.plan = plan → sd = o (.sid rq) → On o Φ ((afterName deal z.runs.length rq sd ((G.seeds rq sd 0 sd).requestTag 0)
      ((G.seeds rq sd 1 sd).requestTag 1)).serve (G.eng W) (G.zHead z rq sd sd sd, st))) :
    On o Φ ((schedule deal plan z.runs.length).serve (G.eng W) (z, st)) := by
  rw [G.serve_head W deal st h1 h2 t1 t2]
  intro n₁ n₂
  refine (on_bind o).2 ((on_call o).2 ((on_bind o).2 ((on_call o).2 ((on_bind o).2 ((on_call o).2 ?_)))))
  exact h ⟨plan, n₁, n₂⟩ _ rfl rfl

/-- `E₁` takes its part of the message `m`. -/
def GoodOne (rq : Request) (sd : Sid) (m : Message F M) : Prop :=
  m.1.2 = o (.mac (G.seeds rq sd 0 sd).linkMac (.one (m.1.1.restrict rq))) ∧ (Part.tags F M (G.plainOne rq sd m.1.1)).isSome
/-- `E₂` takes its part of the message `m`. -/
def GoodTwo (rq : Request) (sd : Sid) (m : Message F M) : Prop :=
  m.2.2 = o (.mac (G.seeds rq sd 1 sd).linkMac (.two (m.2.1.restrict rq))) ∧ (Part.tags F M (G.plainTwo rq sd m.2.1)).isSome
/-- The run of signer `j` once it took or refused its part. -/
def parted (e : Ex F M) (good : Signer → Prop) (j : Signer) : Run F M :=
  if good j then e.run j (e.stAt o 0 j) false (some (ev o ((e.I j).digests (e.P j)))) else e.run j ⟨none, [], [], true⟩ false none

variable {G}
theorem on_parts {e : Ex F M} {pre : List (Run F M)} (fit : Fit G e pre) {m : Message F M}
    (p0 : e.P 0 = G.plainOne e.rq e.sd m.1.1) (p1 : e.P 1 = G.plainTwo e.rq e.sd m.2.1) {z : RState F M}
    (hz : z.runs = pair pre fun j => e.run j blank false none) (st : Protocol.State M)
    {Φ : Option (Request × Sid × Bool) × RState F M × Protocol.State M → Prop}
    (h : ∀ z' : RState F M, Keeps z z' → z'.names = z.names → z'.read = z.read → z.slips <+: z'.slips →
      ((¬ G.c.At e.rq.plan.roles 0 → (e.rq, e.sd, (m.1.1.restrict e.rq, m.1.2), (m.2.1.restrict e.rq, m.2.2)) ∈ z.dealt) →
        z'.slips = z.slips) →
      z'.runs = pair pre (parted o e ![G.GoodOne o e.rq e.sd m, G.GoodTwo o e.rq e.sd m]) →
      On o (fun x => Φ (some (e.rq, e.sd, x.1), x.2))
        ((relays (W := W) 43 (pre.length + 1) pre.length false).serve (G.eng W) (z', st))) :
    On o Φ ((afterDeal pre.length e.rq e.sd m).serve (G.eng W) (z, st)) := by
  unfold afterDeal
  rw [serve_seq, Net.ask, serve_call]
  have hi : z.runs[pre.length]? = some (e.run 0 blank false none) := hz ▸ pair_get pre _ 0
  refine on_seq o (G.on_part_one W o st hi (e.run_request _ _ _ _) rfl rfl rfl m.1.1 m.1.2) ?_
  rintro ⟨x₁, z₁, st₁⟩ ⟨e1, k1, a1, b1, d1, g1, s1, r1, -⟩
  dsimp only at e1 k1 a1 b1 d1 g1 s1 r1 ⊢
  subst e1
  rw [hz, show pre.length = pre.length + (0 : Signer).val from rfl, pair_set] at r1
  have hi : z₁.runs[pre.length + 1]? = some (e.run 1 blank false none) := by
    rw [r1]; exact (pair_get pre _ 1).trans (congrArg some (update_of_ne one_ne_zero _ _))
  rw [serve_seq, Net.ask, serve_call]
  refine on_seq o (G.on_part_two W o st₁ hi (e.run_request _ _ _ _) rfl rfl rfl m.2.1 m.2.2) ?_
  rintro ⟨x₂, z₂, st₂⟩ ⟨e2, k2, a2, b2, g2, s2, r2, -⟩
  dsimp only at e2 k2 a2 b2 g2 s2 r2 ⊢
  subst e2
  rw [r1, show pre.length + 1 = pre.length + (1 : Signer).val from rfl, pair_set] at r2
  rw [serve_seq]
  refine (on_bind o).2 (h z₂ (k1.trans k2) (a2.trans a1) (b2.trans b1) (g1.trans g2) (fun hg => ?_)
    (r2.trans (congrArg (pair pre) ?_)))
  · exact (s2 fun hc => ⟨_, d1 ▸ hg hc, rfl, rfl, rfl⟩).trans (s1 fun hc => ⟨_, hg hc, rfl, rfl, rfl⟩)
  · funext j
    rw [inputs_eq fit, inputs_eq fit, ← p0, ← p1]
    rcases signer_cases j with rfl | rfl
    · rw [update_of_ne zero_ne_one, update_self, parted]
      refine if_congr (by rw [p0]; rfl) rfl rfl
    · rw [update_self, parted]
      refine if_congr (by rw [p1]; rfl) rfl rfl
end Ctx
end Nunatak.Engine.Delivery
