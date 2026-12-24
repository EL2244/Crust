import Nunatak.Engine.Proof.Labels.Reads
import Common.Tools.Coupled
/-! # Two runs of the engine on seeds that agree under the roles of their names

The engine runs over one hook under two hosts. The hosts answer the calls for hidden seeds with pairs of seeds, one for each
side, and a new pair can be drawn to agree on all that one chosen request reads. A name has one request until a clash, so the
pair at each name is drawn for that request, and the two runs show the forger the same until the second run notes a slip. -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

/-! ## Programs under two hosts -/
section Cp
variable {Q τ₁ τ₂ α β α' β' γ : Type} {R : Q → Type}
theorem leaves_with {P : β → Prop} {P' : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P' p)
    (hf : ∀ a, P' a → Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_all {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hf : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b
  | ask x k ih => exact fun r => ih r
theorem leaves_ret {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem leaves_ite {P : α → Prop} {c : Prop} [Decidable c] {a b : Prog Q R α} (h : c → Leaves P a) (h' : ¬ c → Leaves P b) :
    Leaves P (if c then a else b) := by
  split_ifs with hc
  · exact h hc
  · exact h' hc
variable (G₁ : (x : Q) → τ₁ → PMF (R x × τ₁)) (G₂ : (x : Q) → τ₂ → PMF (R x × τ₂))
/-- Two programs, each under its host, are coupled along a relation of results and states. -/
def Cp (Rel : α × τ₁ → β × τ₂ → Prop) (ε : ℝ≥0∞) (p₁ : Prog Q R α) (t₁ : τ₁) (p₂ : Prog Q R β) (t₂ : τ₂) : Prop :=
  Coupled Rel 1 ε (lawWith G₁ p₁ t₁) (lawWith G₂ p₂ t₂)
variable {G₁ G₂} {Rel : α × τ₁ → β × τ₂ → Prop} {Rel' : α' × τ₁ → β' × τ₂ → Prop} {ε ε' : ℝ≥0∞} {t₁ : τ₁} {t₂ : τ₂}
theorem Cp.mono {Rel₂ : α × τ₁ → β × τ₂ → Prop} {p₁ : Prog Q R α} {p₂ : Prog Q R β} (h : Cp G₁ G₂ Rel ε p₁ t₁ p₂ t₂)
    (hR : ∀ a b, Rel a b → Rel₂ a b) (he : ε ≤ ε') : Cp G₁ G₂ Rel₂ ε' p₁ t₁ p₂ t₂ := Coupled.mono h hR le_rfl he
theorem Cp.seq {p₁ : Prog Q R α} {p₂ : Prog Q R β} {f₁ : α → Prog Q R α'} {f₂ : β → Prog Q R β'} (h : Cp G₁ G₂ Rel ε p₁ t₁ p₂ t₂)
    (h' : ∀ a u₁ b u₂, Rel (a, u₁) (b, u₂) → Cp G₁ G₂ Rel' ε' (f₁ a) u₁ (f₂ b) u₂) :
    Cp G₁ G₂ Rel' (ε + ε') (p₁ >>= f₁) t₁ (p₂ >>= f₂) t₂ := by
  unfold Cp
  rw [lawWith_seq, lawWith_seq]
  simpa using Coupled.bind h fun r r' c => h' r.1 r.2 r'.1 r'.2 c
theorem Cp.seq0 {p₁ : Prog Q R α} {p₂ : Prog Q R β} {f₁ : α → Prog Q R α'} {f₂ : β → Prog Q R β'} (h : Cp G₁ G₂ Rel 0 p₁ t₁ p₂ t₂)
    (h' : ∀ a u₁ b u₂, Rel (a, u₁) (b, u₂) → Cp G₁ G₂ Rel' ε' (f₁ a) u₁ (f₂ b) u₂) :
    Cp G₁ G₂ Rel' ε' (p₁ >>= f₁) t₁ (p₂ >>= f₂) t₂ := by simpa using h.seq h'
theorem Cp.seq1 {p₁ : Prog Q R α} {p₂ : Prog Q R β} {f₁ : α → Prog Q R α'} {f₂ : β → Prog Q R β'} (h : Cp G₁ G₂ Rel ε p₁ t₁ p₂ t₂)
    (h' : ∀ a u₁ b u₂, Rel (a, u₁) (b, u₂) → Cp G₁ G₂ Rel' 0 (f₁ a) u₁ (f₂ b) u₂) :
    Cp G₁ G₂ Rel' ε (p₁ >>= f₁) t₁ (p₂ >>= f₂) t₂ := by simpa using h.seq h'
theorem Cp.ret {a : α} {b : β} (r : Rel (a, t₁) (b, t₂)) : Cp G₁ G₂ Rel ε (pure a) t₁ (pure b) t₂ :=
  (Coupled.pure r).mono (fun _ _ r => r) le_rfl zero_le
theorem Cp.draw (d : PMF γ) {f₁ : γ → Prog Q R α} {f₂ : γ → Prog Q R β} (h : ∀ c, Cp G₁ G₂ Rel ε (f₁ c) t₁ (f₂ c) t₂) :
    Cp G₁ G₂ Rel ε (sample d >>= f₁) t₁ (sample d >>= f₂) t₂ := by
  unfold Cp
  rw [lawWith_sample_seq, lawWith_sample_seq]
  simpa using Coupled.bind (Coupled.refl d) (f := fun c => lawWith G₁ (f₁ c) t₁) (f' := fun c => lawWith G₂ (f₂ c) t₂)
    fun c c' e => e ▸ h c
theorem Cp.ite {c : Prop} [Decidable c] {a₁ b₁ : Prog Q R α} {a₂ b₂ : Prog Q R β} (h : c → Cp G₁ G₂ Rel ε a₁ t₁ a₂ t₂)
    (h' : ¬ c → Cp G₁ G₂ Rel ε b₁ t₁ b₂ t₂) : Cp G₁ G₂ Rel ε (if c then a₁ else b₁) t₁ (if c then a₂ else b₂) t₂ := by
  split_ifs with hc
  · exact h hc
  · exact h' hc
theorem Cp.of_leaves {P : β → Prop} {p₁ : Prog Q R α} {p₂ : Prog Q R β} (h : Leaves P p₂) (hR : ∀ a b, P b.1 → Rel a b) :
    Cp G₁ G₂ Rel ε p₁ t₁ p₂ t₂ :=
  (Coupled.of_forall _ fun b hb a => hR a b (lawWith_leaves h t₂ b hb)).mono (fun _ _ r => r) le_rfl zero_le
theorem Cp.map {p₁ : Prog Q R α} {p₂ : Prog Q R β} {f₁ : α → α'} {f₂ : β → β'}
    (h : Cp G₁ G₂ (fun a b => Rel' (f₁ a.1, a.2) (f₂ b.1, b.2)) ε p₁ t₁ p₂ t₂) : Cp G₁ G₂ Rel' ε (f₁ <$> p₁) t₁ (f₂ <$> p₂) t₂ := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.seq1 fun _ _ _ _ r => Cp.ret r
end Cp

/-! ## The invariant -/
variable {F : Field₂} {M : EtaMac}
/-- The pairs of seeds drawn so far, by the party that lacks the key and the name. -/
abbrev Pairs (F : Field₂) (M : EtaMac) := Party × Sid → Option (Seed F M × Seed F M)
/-- A run has a well-formed plan whose old names were read, and its name was given to its request. -/
def RunOk (N : List (Request × Sid)) (Rd : List Sid) (r : Run F M) : Prop :=
  r.plan.Ok ∧ (∀ o ∈ r.plan.old, o.1 ∈ Rd) ∧ ∀ sd, r.sid = some sd → ∃ rq, r.request = some rq ∧ (rq, sd) ∈ N
/-- A pair of seeds agrees as each well-formed request with its name reads it. -/
def PairOk (N : List (Request × Sid)) (p : Party) (sd : Sid) (v v' : Seed F M) : Prop :=
  Plain v v' ∧ ∀ rq, (rq, sd) ∈ N → rq.plan.Ok → Alike (pieceLackedBy rq.plan.roles p) rq v v'
/-- Each name has one request, and each pair lies at a name that was given or read, and agrees as its request reads it. -/
structure Good (N : List (Request × Sid)) (Rd : List Sid) (T : Pairs F M) : Prop where
  one : ∀ x ∈ N, ∀ y ∈ N, x.2 = y.2 → x.1 = y.1
  table : ∀ p sd v v', T (p, sd) = some (v, v') → (sd ∈ Rd ∨ ∃ rq, (rq, sd) ∈ N) ∧ PairOk N p sd v v'
/-- The invariant of the engine's state and the pairs. -/
def Fine (z : RState F M) (T : Pairs F M) : Prop := Good z.names z.read T ∧ ∀ r ∈ z.runs, RunOk z.names z.read r
/-- A slip came. -/
def Dead (z : RState F M) : Prop := z.slips ≠ []
theorem Run.request_plan {r : Run F M} {rq : Request} (h : r.request = some rq) : rq.plan = r.plan := by
  unfold Run.request at h
  obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h
  split_ifs <;> rfl
section Ops
variable {z z' : RState F M} {T : Pairs F M}
theorem slip_names (k : SlipKind) (b : Prop) : (z.slip k b).names = z.names := by unfold RState.slip; split_ifs <;> rfl
theorem slip_read (k : SlipKind) (b : Prop) : (z.slip k b).read = z.read := by unfold RState.slip; split_ifs <;> rfl
theorem slip_runs (k : SlipKind) (b : Prop) : (z.slip k b).runs = z.runs := by unfold RState.slip; split_ifs <;> rfl
theorem Fine.same (h : Fine z T) (h1 : z'.names = z.names) (h2 : z'.read = z.read) (h3 : z'.runs = z.runs) : Fine z' T := by
  unfold Fine; rw [h1, h2, h3]; exact h
theorem Fine.slip (h : Fine z T) (k : SlipKind) (b : Prop) : Fine (z.slip k b) T :=
  h.same (slip_names _ _) (slip_read _ _) (slip_runs _ _)
theorem Fine.setRun (h : Fine z T) (i : ℕ) {r : Run F M} (hr : RunOk z.names z.read r) : Fine (z.setRun i r) T :=
  ⟨h.1, fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h.2 x) fun e => e ▸ hr⟩
theorem Fine.add (h : Fine z T) {r : Run F M} (hr : RunOk z.names z.read r) : Fine { z with runs := z.runs ++ [r] } T :=
  ⟨h.1, fun x hx => (List.mem_append.1 hx).elim (h.2 x) fun e => List.mem_singleton.1 e ▸ hr⟩
theorem Fine.failRun (h : Fine z T) (i : ℕ) {r : Run F M} (hr : RunOk z.names z.read r) : Fine (z.failRun i r) T := by
  unfold RState.failRun
  split_ifs
  · exact h.setRun i hr
  · exact h.setRun i hr
theorem Fine.reads (h : Fine z T) (plan : Plan) : Fine (z.reads plan) T :=
  ⟨⟨h.1.one, fun p sd v v' e => ⟨(h.1.table p sd v v' e).1.imp_left (List.mem_append_left _), (h.1.table p sd v v' e).2⟩⟩,
    fun r hr => ⟨(h.2 r hr).1, fun o ho => List.mem_append_left _ ((h.2 r hr).2.1 o ho), (h.2 r hr).2.2⟩⟩
theorem Dead.slip (h : Dead z) (k : SlipKind) (b : Prop) : Dead (z.slip k b) := by
  unfold RState.slip; split_ifs
  · exact List.append_ne_nil_of_left_ne_nil h _
  · exact h
theorem Dead.ite {c : Prop} [Decidable c] (h : Dead z) (h' : Dead z') : Dead (if c then z else z') := by
  split_ifs
  · exact h
  · exact h'
theorem Dead.named (h : Dead z) (rq : Request) (sd : Sid) : Dead (z.named rq sd) := by
  unfold RState.named
  refine Dead.slip (z := if rq.plan.Ok then z.reads rq.plan else z) ?_ _ _
  split_ifs <;> exact h
theorem Dead.failRun (h : Dead z) (i : ℕ) (r : Run F M) : Dead (z.failRun i r) := by
  unfold RState.failRun; split_ifs <;> exact h
/-- A request is named, and its old names are read. -/
def Named (z : RState F M) (rq : Request) (sd : Sid) : Prop := (rq, sd) ∈ z.names ∧ rq.plan.Ok ∧ ∀ o ∈ rq.plan.old, o.1 ∈ z.read
/-- A name either clashes or keeps the invariant. -/
theorem Fine.named (h : Fine z T) (rq : Request) (sd : Sid) : Dead (z.named rq sd) ∨ (Fine (z.named rq sd) T ∧
    (rq.plan.Ok → Named (z.named rq sd) rq sd) ∧ ∀ r : Run F M, RunOk z.names z.read r → RunOk (z.named rq sd).names (z.named rq sd).read r) := by
  unfold RState.named
  set z₁ := if rq.plan.Ok then z.reads rq.plan else z with e₁
  have h₁ : Fine z₁ T := by rw [e₁]; split_ifs; exacts [h.reads _, h]
  have n₁ : z₁.names = z.names := by rw [e₁]; split_ifs <;> rfl
  have r₁ : ∀ s ∈ z.read, s ∈ z₁.read := by rw [e₁]; split_ifs; exacts [fun s hs => List.mem_append_left _ hs, fun _ hs => hs]
  have o₁ : rq.plan.Ok → ∀ o ∈ rq.plan.old, o.1 ∈ z₁.read := fun ok o ho => by
    rw [e₁, if_pos ok]; exact List.mem_append_right _ (List.mem_map_of_mem ho)
  by_cases c : z₁.clash rq sd
  · left
    show (z₁.slip .clash _).slips ≠ []
    unfold RState.slip; rw [if_pos c]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  right
  have e : z₁.slip .clash (z₁.clash rq sd) = z₁ := if_neg c
  simp only [e]
  have c1 : ∀ x ∈ z₁.names, x.2 = sd → x.1 = rq := fun x hx hs => by_contra fun ne => c (.inl ⟨x, hx, hs, ne⟩)
  have c2 : sd ∈ z₁.read → ∃ rq', (rq', sd) ∈ z₁.names := fun hs => by_contra fun ne =>
    c (.inr ⟨hs, fun x hx hs' => ne ⟨x.1, hs' ▸ hx⟩⟩)
  have up : ∀ r : Run F M, RunOk z₁.names z₁.read r → RunOk (z₁.names ++ [(rq, sd)]) z₁.read r := fun r hr =>
    ⟨hr.1, hr.2.1, fun a b => (hr.2.2 a b).imp fun _ d => ⟨d.1, List.mem_append_left _ d.2⟩⟩
  refine ⟨⟨⟨fun x hx y hy xy => ?_, fun p s v v' t => ?_⟩, fun r hr => up r (h₁.2 r hr)⟩,
    fun ok => ⟨List.mem_append_right _ (List.mem_singleton_self _), ok, o₁ ok⟩,
    fun r hr => up r ⟨hr.1, fun o ho => r₁ _ (hr.2.1 o ho), n₁ ▸ hr.2.2⟩⟩
  · rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy
    · exact h₁.1.one x hx y hy xy
    · rw [List.mem_singleton.1 hy] at xy ⊢; exact c1 x hx xy
    · rw [List.mem_singleton.1 hx] at xy ⊢; exact (c1 y hy xy.symm).symm
    · rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]
  · obtain ⟨a, b, d⟩ := h₁.1.table p s v v' t
    refine ⟨a.imp_right fun ⟨x, hx⟩ => ⟨x, List.mem_append_left _ hx⟩, b, fun rq' hq => d rq' ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact hq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 hq)
      obtain ⟨x, hx⟩ := a.elim c2 id
      exact c1 _ hx rfl ▸ hx
end Ops

/-! ## A dead state stays dead -/
section Dead
variable {W : World} {Q σ : Type} {R : Q → Type} (h : Hook F M W Q R σ) {z : RState F M}
theorem dead_seedsZ (d : Dead z) (c : Corruption) (rq : Request) (sd : Sid) (s : σ) :
    Leaves (fun r => Dead r.2.1) (h.seedsZ c rq sd z s) :=
  leaves_all fun _ => leaves_ret (Dead.slip (z := z.known c rq sd _) d _ _)
theorem dead_takeBody (d : Dead z) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i : ℕ) (r : Run F M) (b : Body F) (s : σ) :
    Leaves (fun r => Dead r.2.1) (z.takeBody h A c piece i r b s) := by
  unfold RState.takeBody
  split
  · refine leaves_ite (fun _ => leaves_with (dead_seedsZ h d _ _ _ _) fun x hx => leaves_all fun y => ?_) fun _ => d
    dsimp only
    split
    · exact Dead.ite (((hx.slip _ _).slip _ _).slip _ _) (((hx.slip _ _).slip _ _).slip _ _)
    · exact leaves_ite (fun _ => leaves_ite (fun _ => leaves_all fun _ => ((hx.slip _ _).slip _ _).slip _ _)
        fun _ => ((hx.slip _ _).slip _ _).slip _ _) fun _ => ((hx.slip _ _).slip _ _).slip _ _
  · exact d
theorem dead_engine (d : Dead z) (A : Mat) (c : Corruption) (piece : Party → ModPair) (x : FAsk F M W) (s : σ) :
    Leaves (fun r => Dead r.2.1) (engine h A c piece x (z, s)) := by
  rcases x with y | x
  · refine leaves_all fun r => leaves_ret (Dead.slip ?_ _ _)
    split
    · exact d.named _ _
    all_goals exact d
  cases x with
  | start plan => exact leaves_ite (fun _ => leaves_all fun _ => d.slip _ _) fun _ => d
  | join plan n₁ =>
    exact leaves_ite (fun _ => leaves_all fun _ => leaves_all fun _ =>
      leaves_with (dead_seedsZ h ((d.slip _ _).named _ _) _ _ _ _) fun _ hx => hx) fun _ => d
  | adopt i n₂ =>
    simp only [engine]
    split
    · exact leaves_ite (fun _ => leaves_all fun _ => leaves_with (dead_seedsZ h (d.named _ _) _ _ _ _) fun _ hx => hx) fun _ => d
    · exact d
  | deal rq t₁ t₂ =>
    exact leaves_ite (fun _ => leaves_all fun _ => leaves_with (dead_seedsZ h (d.named _ _) _ _ _ _) fun _ hx =>
      leaves_ite (fun _ => leaves_all fun _ => hx) fun _ => hx) fun _ => d
  | part i x mac =>
    simp only [engine]
    split
    · split
      · exact leaves_ite (fun _ => leaves_with (dead_seedsZ h d _ _ _ _) fun _ hx => leaves_all fun _ =>
          leaves_ite (fun _ => leaves_all fun _ => leaves_ite (fun _ => leaves_all fun _ => hx.slip _ _) fun _ => hx.slip _ _)
            fun _ => hx.slip _ _) fun _ => d
      · exact d
    · exact d
  | body i b =>
    simp only [engine]
    split
    · split
      · exact leaves_ite (fun _ => dead_takeBody h d _ _ _ _ _ _ _) fun _ => d
      · exact d
    · exact d
  | relay i =>
    simp only [engine]
    split
    · split
      · refine leaves_ite (fun _ => d) fun _ => ?_
        split
        · split
          · exact leaves_ite (fun _ => dead_takeBody h d _ _ _ _ _ _ _) fun _ => d.failRun _ _
          · exact d
        · exact d
      · exact d
    · exact d
  | sign x => cases x <;> first | exact d | exact leaves_all fun _ => d
  | spoil i =>
    simp only [engine]
    split
    · exact leaves_ite (fun _ => d.failRun _ _) fun _ => d
    · exact d
  | view i => exact d
  | onlineKey i =>
    simp only [engine]
    split
    · split
      · exact leaves_with (dead_seedsZ h d _ _ _ _) fun _ hx => hx
      · exact d
    · exact d
end Dead
end Nunatak.Engine.Labels
