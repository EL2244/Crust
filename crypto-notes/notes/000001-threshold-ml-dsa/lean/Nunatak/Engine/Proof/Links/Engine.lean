import Nunatak.Engine.Proof.Links.Match
import Nunatak.Engine.Proof.Hosts.Slips
/-! # Two engines over matched operations

Let two engines run over operations `o` and `o'`, on states that a relation ties, where the second engine's runs hold the
first's parts changed by a map that reads the run's plan and role. If the operations are matched and the relation passes
through the engine's own small changes of state, then each step of the two engines is matched: equal answers and tied states,
or two states whose first slips are of one kind. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts

variable {F : Field₂} {M : EtaMac}

/-- A map of parts that reads the plan and the role of the run that holds the part. -/
abbrev PartMap (F : Field₂) (M : EtaMac) := Plan → Signer → Part F M → Part F M
/-- The run with its part changed by `φ`. -/
def mapRun (φ : PartMap F M) (r : Run F M) : Run F M := { r with st := { r.st with part := r.st.part.map (φ r.plan r.me) } }
/-- The engine's state with the part of each run changed by `φ`. -/
def mapParts (φ : PartMap F M) (z : RState F M) : RState F M := { z with runs := z.runs.map (mapRun φ) }
/-- Both states are dead, and their first slips are of one kind. -/
def First (z z' : RState F M) : Prop := z.slips ≠ [] ∧ z.slips.head? = z'.slips.head?

section Parts
variable (φ : PartMap F M) (z : RState F M)
theorem mapParts_slip (k : SlipKind) (b : Prop) : mapParts φ (z.slip k b) = (mapParts φ z).slip k b := by
  unfold RState.slip; split_ifs <;> rfl
theorem mapParts_named (rq : Request) (sd : Sid) : mapParts φ (z.named rq sd) = (mapParts φ z).named rq sd := by
  have e : ∀ y : RState F M, mapParts φ { y.slip .clash (y.clash rq sd) with names := y.names ++ [(rq, sd)] } =
      { (mapParts φ y).slip .clash ((mapParts φ y).clash rq sd) with names := (mapParts φ y).names ++ [(rq, sd)] } :=
    fun y => by rw [← mapParts_slip]; rfl
  unfold RState.named
  split_ifs
  · exact e _
  · exact e _
theorem slip_runs (k : SlipKind) (b : Prop) : (z.slip k b).runs = z.runs := by unfold RState.slip; split_ifs <;> rfl
theorem named_runs (rq : Request) (sd : Sid) : (z.named rq sd).runs = z.runs := by
  unfold RState.named; split_ifs <;> exact slip_runs _ _ _
theorem mapParts_setRun (i : ℕ) (r : Run F M) : mapParts φ (z.setRun i r) = (mapParts φ z).setRun i (mapRun φ r) := by
  simp only [mapParts, RState.setRun, List.map_set]
theorem mapParts_drop (p : Party) (plan : Plan) : mapParts φ (z.drop p plan) = (mapParts φ z).drop p plan := rfl
theorem mapParts_failRun (i : ℕ) (r : Run F M) : mapParts φ (z.failRun i r) = (mapParts φ z).failRun i (mapRun φ r) := by
  unfold RState.failRun
  by_cases h : r.st.mine = []
  · rw [if_pos h, if_pos (show (mapRun φ r).st.mine = [] from h), mapParts_setRun]; rfl
  · rw [if_neg h, if_neg (show ¬ (mapRun φ r).st.mine = [] from h), mapParts_drop, mapParts_setRun]; rfl
theorem mapParts_get (i : ℕ) : (mapParts φ z).runs[i]? = (z.runs[i]?).map (mapRun φ) := List.getElem?_map ..
theorem mapParts_own (n : B32) : (∃ r ∈ (mapParts φ z).runs, r.own = n) ↔ ∃ r ∈ z.runs, r.own = n := by
  simp only [mapParts, List.mem_map]
  exact ⟨fun ⟨_, ⟨r, hr, e⟩, h⟩ => ⟨r, hr, by subst e; exact h⟩, fun ⟨r, hr, h⟩ => ⟨_, ⟨r, hr, rfl⟩, h⟩⟩
theorem mapParts_find (p : Run F M → Bool) (hp : ∀ r, p (mapRun φ r) = p r) :
    (mapParts φ z).runs.find? p = (z.runs.find? p).map (mapRun φ) := by
  rw [mapParts, List.find?_map]
  exact congrArg (fun q => (z.runs.find? q).map (mapRun φ)) (funext hp)
theorem mapRun_isSome (r : Run F M) : (mapRun φ r).st.part.isSome = r.st.part.isSome := Option.isSome_map
theorem mapRun_none (r : Run F M) : (mapRun φ r).st.part = none ↔ r.st.part = none := Option.map_eq_none_iff
theorem mapRun_of_none {r : Run F M} (h : r.st.part = none) : mapRun φ r = r := by
  obtain ⟨_, _, _, _, _, _, _, ⟨P, _, _, _⟩, _, _⟩ := r
  obtain rfl : P = none := h
  rfl
theorem mapParts_ready (c : Corruption) (rq : Request) (sd : Sid) : (mapParts φ z).ready c rq sd ↔ z.ready c rq sd := by
  unfold RState.ready
  refine and_congr Iff.rfl (and_congr ?_ (forall_congr' fun i => imp_congr_right fun _ => ?_))
  · simp only [mapParts, List.mem_map]
    exact ⟨fun ⟨_, ⟨r, hr, e⟩, h⟩ => ⟨r, hr, by subst e; exact h⟩, fun ⟨r, hr, h⟩ => ⟨_, ⟨r, hr, rfl⟩, h⟩⟩
  · simp only [mapParts, List.mem_map]
    exact ⟨fun ⟨_, ⟨r, hr, e⟩, h⟩ => ⟨r, hr, by subst e; rwa [mapRun_isSome] at h⟩,
      fun ⟨r, hr, h⟩ => ⟨_, ⟨r, hr, rfl⟩, by rwa [mapRun_isSome]⟩⟩
theorem mapRun_id (r : Run F M) : mapRun (fun _ _ P => P) r = r := by
  simp only [mapRun, Option.map_id']
theorem mapParts_id : mapParts (fun _ _ P => P) z = z := by
  simp only [mapParts, funext mapRun_id, List.map_id']
end Parts

theorem First.of_eq {z z' : RState F M} (h : z.slips ≠ []) (e : z'.slips = z.slips) : First z z' := ⟨h, by rw [e]⟩
theorem First.grow {z z' y y' : RState F M} (h : First z z') (p : z.slips <+: y.slips) (p' : z'.slips <+: y'.slips) :
    First y y' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨l, e⟩ := p
  obtain ⟨l', e'⟩ := p'
  have h3 : z'.slips ≠ [] := fun e => h1 (List.head?_eq_none_iff.1 (by rw [h2, e]; rfl))
  refine ⟨by rw [← e]; simp [h1], ?_⟩
  rw [← e, ← e', List.head?_append_of_ne_nil _ h1, List.head?_append_of_ne_nil _ h3, h2]

section Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {W : World} {Q : Type} {R : Q → Type} {σ σ' τ τ' : Type}

/-- The results of a step of two engines: equal answers, the second state with the first's parts changed by `φ`, and tied
states; or first slips of one kind. -/
def Res (φ : PartMap F M) (Rel : RState F M → σ → τ → σ' → τ' → Prop) {α : Type} (r : (α × (RState F M × σ)) × τ)
    (r' : (α × (RState F M × σ')) × τ') : Prop :=
  (r.1.1 = r'.1.1 ∧ r'.1.2.1 = mapParts φ r.1.2.1 ∧ Rel r.1.2.1 r.1.2.2 r.2 r'.1.2.2 r'.2) ∨ First r.1.2.1 r'.1.2.1

variable {φ : PartMap F M} {Rel : RState F M → σ → τ → σ' → τ' → Prop} {g : (y : Q) → τ → PMF (R y × τ)}
  {g' : (y : Q) → τ' → PMF (R y × τ')}
/-- From two states with first slips of one kind, two programs that only add slips are matched. -/
theorem match_first {α : Type} {z z' : RState F M} (h : First z z') {p : Prog Q R (α × (RState F M × σ))}
    {p' : Prog Q R (α × (RState F M × σ'))} (hp : Leaves (fun r => z.slips <+: r.2.1.slips) p)
    (hp' : Leaves (fun r => z'.slips <+: r.2.1.slips) p') (t : τ) (t' : τ') :
    Match (Res φ Rel) (lawWith g p t) (lawWith g' p' t') :=
  Match.of_forall fun a ha b hb => Or.inr (h.grow (lawWith_leaves hp t a ha) (lawWith_leaves hp' t' b hb))

/-- What a read of the seeds shows the engine: the two signers' tags on the request and the key of signing's link. -/
def Shows (sd : Sid) (seed seed' : Piece → Sid → Seed F M) : Prop :=
  (seed 0 sd).requestTag 0 = (seed' 0 sd).requestTag 0 ∧ (seed 1 sd).requestTag 1 = (seed' 1 sd).requestTag 1 ∧
    (seed 2 sd).onlineMac = (seed' 2 sd).onlineMac

variable (φ Rel g g') in
/-- The operations `o` under the host `g` and `o'` under `g'` are matched from tied states, and the tie passes through the
engine's own changes of state. -/
structure Tied (c : Corruption) (o : Ops F M W Q R σ) (o' : Ops F M W Q R σ') : Prop where
  adds : o.AddsSlips
  adds' : o'.AddsSlips
  live : ∀ {z s t s' t'}, Rel z s t s' t' → z.slips = []
  start : ∀ {z s t s' t'}, Rel z s t s' t' → ∀ (r : Run F M), r.st.part = none → r.sid = none →
    ¬ c.At r.plan.roles (roleOf r.me) → Rel { z.reads r.plan with runs := z.runs ++ [r] } s t s' t'
  named : ∀ {z s t s' t'}, Rel z s t s' t' → ∀ rq sd, (z.named rq sd).slips = [] → Rel (z.named rq sd) s t s' t'
  joined : ∀ {z s t s' t'}, Rel z s t s' t' → ∀ (r : Run F M) rq sd, r.st.part = none → r.request = some rq →
    r.sid = some sd → (rq, sd) ∈ z.names → ¬ c.At r.plan.roles (roleOf r.me) → Rel { z with runs := z.runs ++ [r] } s t s' t'
  adopted : ∀ {z s t s' t'}, Rel z s t s' t' → ∀ i r n₂ sd, z.runs[i]? = some r → r.me = 0 → r.other = none →
    (⟨r.plan, r.own, n₂⟩, sd) ∈ z.names → Rel (z.setRun i { r with other := some n₂, sid := some sd }) s t s' t'
  failed : ∀ {z s t s' t'}, Rel z s t s' t' → ∀ i r, z.runs[i]? = some r → Rel (z.failRun i r) s t s' t'
  ora : ∀ {z s t s' t'}, Rel z s t s' t' → ∀ y,
    Match (Res φ Rel) (lawWith g (o.ora y (z, s)) t) (lawWith g' (o'.ora y (mapParts φ z, s')) t')
  sid : ∀ {z s t s' t'}, Rel z s t s' t' → ∀ rq,
    Match (fun r r' => r.1.1 = r'.1.1 ∧ Rel z r.1.2 r.2 r'.1.2 r'.2)
      (lawWith g (o.sid rq (z, s)) t) (lawWith g' (o'.sid rq (mapParts φ z, s')) t')
  runName : ∀ {z s t s' t'}, Rel z s t s' t' → ∀ r ∈ z.runs, ∀ rq sd, r.request = some rq → r.sid = some sd → (rq, sd) ∈ z.names
  seeds : ∀ {z s t s' t'}, Rel z s t s' t' → ∀ rq sd, (rq, sd) ∈ z.names →
    Match (fun r r' => (Shows sd r.1.1 r'.1.1 ∧ r'.1.2.1 = mapParts φ r.1.2.1 ∧ Rel r.1.2.1 r.1.2.2 r.2 r'.1.2.2 r'.2 ∧
        r.1.2.1.runs = z.runs ∧ r.1.2.1.names = z.names) ∨ First r.1.2.1 r'.1.2.1)
      (lawWith g (o.seeds rq sd (z, s)) t) (lawWith g' (o'.seeds rq sd (mapParts φ z, s')) t')
  deal : ∀ {z s t s' t'}, Rel z s t s' t' → ∀ rq t₁ t₂, ¬ c.At rq.plan.roles 0 → rq.plan.Ok →
    Match (Res φ Rel) (lawWith g (o.deal rq t₁ t₂ (z, s)) t) (lawWith g' (o'.deal rq t₁ t₂ (mapParts φ z, s')) t')
  part : ∀ {z s t s' t'}, Rel z s t s' t' → ∀ i r rq sd x mac, z.runs[i]? = some r → r.request = some rq →
    r.sid = some sd → r.st.part = none → (match x with | .inl _ => r.me = 0 | .inr _ => r.me = 1) →
    Match (Res φ Rel) (lawWith g (o.part i r rq sd x mac (z, s)) t)
      (lawWith g' (o'.part i r rq sd x mac (mapParts φ z, s')) t')
  take : ∀ {z s t s' t'}, Rel z s t s' t' → ∀ i r b, z.runs[i]? = some r →
    Match (Res φ Rel) (lawWith g (o.take i r b (z, s)) t) (lawWith g' (o'.take i (mapRun φ r) b (mapParts φ z, s')) t')
  sign : ∀ {z s t s' t'}, Rel z s t s' t' → ∀ x,
    Match (fun r r' => r.1.1 = r'.1.1 ∧ Rel z r.1.2 r.2 r'.1.2 r'.2)
      (lawWith g (o.sign x (z, s)) t) (lawWith g' (o'.sign x (mapParts φ z, s')) t')

variable {c : Corruption} {o : Ops F M W Q R σ} {o' : Ops F M W Q R σ'}
theorem res_same {α : Type} {z : RState F M} {s : σ} {t : τ} {s' : σ'} {t' : τ'} (h : Rel z s t s' t') (a : α) :
    Match (Res φ Rel) (lawWith g (pure (a, (z, s))) t) (lawWith g' (pure (a, (mapParts φ z, s'))) t') :=
  match_ret (Or.inl ⟨rfl, rfl, h⟩)
theorem names_named (z : RState F M) (rq : Request) (sd : Sid) : (rq, sd) ∈ (z.named rq sd).names := by
  simp [RState.named]
theorem slip_of_nil {z : RState F M} {k : SlipKind} {b : Prop} (h : (z.slip k b).slips = []) : z.slip k b = z := by
  unfold RState.slip at *
  split_ifs at h ⊢
  · simp at h
  · rfl
theorem nil_of_prefix {l l' : List SlipKind} (h : l <+: l') (e : l' = []) : l = [] := List.prefix_nil.1 (e ▸ h)

theorem Tied.start' (T : Tied φ Rel g g' c o o') {z s t s' t'} (h : Rel z s t s' t') (plan : Plan) :
    Match (Res φ Rel) (lawWith g (engineWith c o (.inr (.start plan)) (z, s)) t)
      (lawWith g' (engineWith c o' (.inr (.start plan)) (mapParts φ z, s')) t') := by
  simp only [engineWith]
  by_cases hc : ¬ c.At plan.roles 1 ∧ z.takes (plan.roles 1) plan
  · rw [if_pos hc, if_pos (show ¬ c.At plan.roles 1 ∧ (mapParts φ z).takes (plan.roles 1) plan from hc)]
    refine match_sample _ fun n _ => match_ret ?_
    rw [mapParts_own]
    by_cases hb : ∃ r ∈ z.runs, r.own = n
    · exact Or.inr (First.of_eq (by simp [RState.slip, hb, RState.reads]) (by simp [RState.slip, hb, RState.reads, mapParts]))
    · refine Or.inl ⟨rfl, ?_, ?_⟩
      · simp only [RState.slip, if_neg hb, mapParts, RState.reads, List.map_append, List.map_cons, List.map_nil]; rfl
      · simp only [RState.slip, if_neg hb]
        exact T.start h ⟨_, 0, plan, n, none, none, _, ⟨none, [], [], false⟩, false, none⟩ rfl rfl hc.1
  · rw [if_neg hc, if_neg (show ¬ (¬ c.At plan.roles 1 ∧ (mapParts φ z).takes (plan.roles 1) plan) from hc)]
    exact res_same h _

theorem Tied.join' (T : Tied φ Rel g g' c o o') {z s t s' t'} (h : Rel z s t s' t') (plan : Plan) (n₁ : B32) :
    Match (Res φ Rel) (lawWith g (engineWith c o (.inr (.join plan n₁)) (z, s)) t)
      (lawWith g' (engineWith c o' (.inr (.join plan n₁)) (mapParts φ z, s')) t') := by
  simp only [engineWith]
  by_cases hc : ¬ c.At plan.roles 2 ∧ z.takes (plan.roles 2) plan
  · rw [if_pos hc, if_pos (show ¬ c.At plan.roles 2 ∧ (mapParts φ z).takes (plan.roles 2) plan from hc)]
    refine match_sample _ fun n _ => match_seq (T.sid h _) fun r _ r' _ ⟨e1, e2⟩ => ?_
    obtain ⟨⟨sd, s₁⟩, t₁⟩ := r
    obtain ⟨⟨sd', s₁'⟩, t₁'⟩ := r'
    obtain rfl : sd = sd' := e1
    dsimp only at e2 ⊢
    rw [mapParts_own, ← mapParts_slip, ← mapParts_named]
    by_cases hl : ((z.slip .fresh (∃ r ∈ z.runs, r.own = n)).named ⟨plan, n₁, n⟩ sd).slips = []
    · have e0 := slip_of_nil (nil_of_prefix (RState.slips_named _ _ _) hl)
      rw [e0] at hl ⊢
      refine match_seq (T.seeds (T.named e2 _ _ hl) _ _ (names_named _ _ _)) fun r _ r' _ rr => match_ret ?_
      rcases rr with ⟨⟨-, e3, -⟩, e4, e5, -, e6⟩ | f
      · refine Or.inl ⟨by rw [e3], ?_, ?_⟩
        · simp only [e4, mapParts, List.map_append, List.map_cons, List.map_nil]; rfl
        · exact T.joined e5 ⟨_, 1, plan, n, some n₁, some sd, _, ⟨none, [], [], false⟩, false, none⟩ ⟨plan, n₁, n⟩ sd rfl rfl
            rfl (e6 ▸ names_named _ _ _) hc.1
      · exact Or.inr f
    · refine match_first (First.of_eq hl rfl) ?_ ?_ _ _
      · exact leaves_bind_of (T.adds.seeds _ _ _ _) fun q hq => leaves_pure hq
      · exact leaves_bind_of (T.adds'.seeds _ _ _ _) fun q hq => leaves_pure hq
  · rw [if_neg hc, if_neg (show ¬ (¬ c.At plan.roles 2 ∧ (mapParts φ z).takes (plan.roles 2) plan) from hc)]
    exact res_same h _

theorem Tied.adopt' (T : Tied φ Rel g g' c o o') {z s t s' t'} (h : Rel z s t s' t') (i : ℕ) (n₂ : B32) :
    Match (Res φ Rel) (lawWith g (engineWith c o (.inr (.adopt i n₂)) (z, s)) t)
      (lawWith g' (engineWith c o' (.inr (.adopt i n₂)) (mapParts φ z, s')) t') := by
  simp only [engineWith, mapParts_get]
  cases hr : z.runs[i]? with
  | none => exact res_same h _
  | some r =>
    simp only [Option.map_some]
    by_cases hc : r.me = 0 ∧ r.other = none
    · rw [if_pos hc, if_pos (show (mapRun φ r).me = 0 ∧ (mapRun φ r).other = none from hc)]
      refine match_seq (T.sid h _) fun q _ q' _ ⟨e1, e2⟩ => ?_
      obtain ⟨⟨sd, s₁⟩, t₁⟩ := q
      obtain ⟨⟨sd', s₁'⟩, t₁'⟩ := q'
      obtain rfl : sd = sd' := e1
      dsimp only at e2 ⊢
      rw [show (mapRun φ r).plan = r.plan from rfl, show (mapRun φ r).own = r.own from rfl, ← mapParts_named]
      by_cases hl : (z.named ⟨r.plan, r.own, n₂⟩ sd).slips = []
      · refine match_seq (T.seeds (T.named e2 _ _ hl) _ _ (names_named _ _ _)) fun q _ q' _ rr => match_ret ?_
        rcases rr with ⟨⟨e3, -, -⟩, e4, e5, e7, e6⟩ | f
        · refine Or.inl ⟨by rw [e3], ?_, ?_⟩
          · simp only [e4, mapParts_setRun]; rfl
          · refine T.adopted e5 i r n₂ sd ?_ hc.1 hc.2 (e6 ▸ names_named _ _ _)
            rw [e7, named_runs, hr]
        · exact Or.inr f
      · refine match_first (First.of_eq hl rfl) ?_ ?_ _ _
        · exact leaves_bind_of (T.adds.seeds _ _ _ _) fun q hq => leaves_pure hq
        · exact leaves_bind_of (T.adds'.seeds _ _ _ _) fun q hq => leaves_pure hq
    · rw [if_neg hc, if_neg (show ¬ ((mapRun φ r).me = 0 ∧ (mapRun φ r).other = none) from hc)]
      exact res_same h _

theorem Tied.part' (T : Tied φ Rel g g' c o o') {z s t s' t'} (h : Rel z s t s' t') (i : ℕ) (x : Part F M) (mac : B32) :
    Match (Res φ Rel) (lawWith g (engineWith c o (.inr (.part i x mac)) (z, s)) t)
      (lawWith g' (engineWith c o' (.inr (.part i x mac)) (mapParts φ z, s')) t') := by
  simp only [engineWith, mapParts_get]
  cases hr : z.runs[i]? with
  | none => exact res_same h _
  | some r =>
    simp only [Option.map_some]
    by_cases hp : r.st.part = none
    · rw [mapRun_of_none φ hp]
      cases hq : r.request with
      | none => exact res_same h _
      | some rq =>
        cases hs : r.sid with
        | none => exact res_same h _
        | some sd =>
          dsimp only
          split_ifs with hc
          · exact T.part h i r rq sd x mac hr hq hs hp hc.2.2
          · exact res_same h _
    · rw [show (mapRun φ r).request = r.request from rfl, show (mapRun φ r).sid = r.sid from rfl]
      cases r.request with
      | none => exact res_same h _
      | some rq =>
        cases r.sid with
        | none => exact res_same h _
        | some sd =>
          dsimp only
          rw [if_neg fun hc => hp hc.1, if_neg fun hc => hp ((mapRun_none φ r).1 hc.1)]
          exact res_same h _

theorem Tied.body' (T : Tied φ Rel g g' c o o') {z s t s' t'} (h : Rel z s t s' t') (i : ℕ) (b : Body F) :
    Match (Res φ Rel) (lawWith g (engineWith c o (.inr (.body i b)) (z, s)) t)
      (lawWith g' (engineWith c o' (.inr (.body i b)) (mapParts φ z, s')) t') := by
  simp only [engineWith, mapParts_get]
  cases hr : z.runs[i]? with
  | none => exact res_same h _
  | some r =>
    simp only [Option.map_some]
    rw [show (mapRun φ r).request = r.request from rfl, show (mapRun φ r).me = r.me from rfl]
    cases r.request with
    | none => exact res_same h _
    | some rq =>
      dsimp only
      split_ifs
      · exact T.take h i r b hr
      · exact res_same h _

theorem Tied.relay' (T : Tied φ Rel g g' c o o') {z s t s' t'} (h : Rel z s t s' t') (i : ℕ) :
    Match (Res φ Rel) (lawWith g (engineWith c o (.inr (.relay i)) (z, s)) t)
      (lawWith g' (engineWith c o' (.inr (.relay i)) (mapParts φ z, s')) t') := by
  simp only [engineWith, mapParts_get]
  cases hr : z.runs[i]? with
  | none => exact res_same h _
  | some r =>
    simp only [Option.map_some]
    rw [show (mapRun φ r).request = r.request from rfl, show (mapRun φ r).me = r.me from rfl,
      show (mapRun φ r).sid = r.sid from rfl]
    cases r.request with
    | none => exact res_same h _
    | some rq =>
      cases r.sid with
      | none => exact res_same h _
      | some sd =>
        dsimp only
        split_ifs
        · exact res_same h _
        · rw [mapParts_find φ z _ fun _ => rfl]
          cases z.runs.find? fun r' => r'.me = 1 - r.me ∧ r'.sid = some sd with
          | none => exact res_same h _
          | some r' =>
            simp only [Option.map_some]
            rw [show (mapRun φ r').st.mine = r'.st.mine from rfl, show (mapRun φ r).st.theirs = r.st.theirs from rfl,
              show (mapRun φ r').gs = r'.gs from rfl, show (mapRun φ r).gs = r.gs from rfl]
            cases r'.st.mine[r.st.theirs.length]? with
            | none => exact res_same h _
            | some b =>
              dsimp only
              split_ifs
              · exact T.take h i r b hr
              · rw [← mapParts_failRun]; exact res_same (T.failed h i r hr) _

theorem Tied.sign' (T : Tied φ Rel g g' c o o') {z s t s' t'} (h : Rel z s t s' t') (x : Protocol.Ask M) :
    Match (Res φ Rel) (lawWith g (engineWith c o (.inr (.sign x)) (z, s)) t)
      (lawWith g' (engineWith c o' (.inr (.sign x)) (mapParts φ z, s')) t') := by
  have key : Match (Res φ Rel) (lawWith g ((fun r => (r.1, (z, r.2))) <$> o.sign x (z, s)) t)
      (lawWith g' ((fun r => (r.1, (mapParts φ z, r.2))) <$> o'.sign x (mapParts φ z, s')) t') := by
    rw [lawWith_map, lawWith_map]
    exact (T.sign h x).map fun r _ r' _ ⟨e1, e2⟩ => Or.inl ⟨e1, rfl, e2⟩
  cases x
  all_goals first | exact key | exact res_same h _

theorem Tied.spoil' (T : Tied φ Rel g g' c o o') {z s t s' t'} (h : Rel z s t s' t') (i : ℕ) :
    Match (Res φ Rel) (lawWith g (engineWith c o (.inr (.spoil i)) (z, s)) t)
      (lawWith g' (engineWith c o' (.inr (.spoil i)) (mapParts φ z, s')) t') := by
  simp only [engineWith, mapParts_get]
  cases hr : z.runs[i]? with
  | none => exact res_same h _
  | some r =>
    simp only [Option.map_some]
    rw [mapRun_isSome, show (mapRun φ r).st.failed = r.st.failed from rfl, show (mapRun φ r).done = r.done from rfl]
    split_ifs
    · rw [← mapParts_failRun]; exact res_same (T.failed h i r hr) _
    · exact res_same h _

theorem view_step {z s t s' t'} (h : Rel z s t s' t') (i : ℕ) :
    Match (Res φ Rel) (lawWith g (engineWith c o (.inr (.view i)) (z, s)) t)
      (lawWith g' (engineWith c o' (.inr (.view i)) (mapParts φ z, s')) t') := by
  simp only [engineWith, mapParts_get]
  cases hr : z.runs[i]? with
  | none => exact res_same h _
  | some r => exact res_same h _

theorem Tied.onlineKey' (T : Tied φ Rel g g' c o o') {z s t s' t'} (h : Rel z s t s' t') (i : ℕ) :
    Match (Res φ Rel) (lawWith g (engineWith c o (.inr (.onlineKey i)) (z, s)) t)
      (lawWith g' (engineWith c o' (.inr (.onlineKey i)) (mapParts φ z, s')) t') := by
  simp only [engineWith, mapParts_get]
  cases hr : z.runs[i]? with
  | none => exact res_same h _
  | some r =>
    simp only [Option.map_some]
    rw [show (mapRun φ r).request = r.request from rfl, show (mapRun φ r).sid = r.sid from rfl]
    split
    · rename_i rq sd hq hs
      refine match_seq (T.seeds h _ _ (T.runName h r (List.mem_of_getElem? hr) rq sd hq hs)) fun q _ q' _ rr => match_ret ?_
      rcases rr with ⟨⟨-, -, e3⟩, e4, e5, -, -⟩ | f
      · exact Or.inl ⟨by rw [e3], e4, e5⟩
      · exact Or.inr f
    · exact res_same h _

/-- **Each step of two engines over tied operations is matched.** -/
theorem Tied.step (T : Tied φ Rel g g' c o o') {z s t s' t'} (h : Rel z s t s' t') (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) :
    Match (Res φ Rel) (lawWith g (engineWith c o x (z, s)) t) (lawWith g' (engineWith c o' x (mapParts φ z, s')) t') := by
  rcases x with y | x
  · exact T.ora h y
  cases x with
  | start plan => exact T.start' h plan
  | join plan n₁ => exact T.join' h plan n₁
  | adopt i n₂ => exact T.adopt' h i n₂
  | deal rq t₁ t₂ =>
    simp only [engineWith]
    split_ifs with hc
    · exact T.deal h rq t₁ t₂ hc.1 hc.2
    · exact res_same h _
  | part i x mac => exact T.part' h i x mac
  | body i b => exact T.body' h i b
  | relay i => exact T.relay' h i
  | sign x => exact T.sign' h x
  | spoil i => exact T.spoil' h i
  | view i => exact view_step h i
  | onlineKey i => exact T.onlineKey' h i

/-- The ends of two runs: equal results, the second state with the first's parts changed by `φ`, and tied states; or first
slips of one kind. -/
def Ends (φ : PartMap F M) (Rel : RState F M → σ → τ → σ' → τ' → Prop) {α : Type} (r : α × (RState F M × σ) × τ)
    (r' : α × (RState F M × σ') × τ') : Prop :=
  (r.1 = r'.1 ∧ r'.2.1.1 = mapParts φ r.2.1.1 ∧ Rel r.2.1.1 r.2.1.2 r.2.2 r'.2.1.2 r'.2.2) ∨ First r.2.1.1 r'.2.1.1

/-- **Runs of two engines over tied operations are matched.** -/
theorem Tied.run (T : Tied φ Rel g g' c o o') {α : Type}
    (p : Prog ((W.Q ⊕ Call F M) ⊕ RAsk F M) (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) α) {z s t s' t'}
    (h : Rel z s t s' t') :
    Match (Ends φ Rel) (lawWith (under g (engineWith c o)) p ((z, s), t))
      (lawWith (under g' (engineWith c o')) p ((mapParts φ z, s'), t')) := by
  have grow : ∀ {σ τ : Type} {g : (y : Q) → τ → PMF (R y × τ)} {o : Ops F M W Q R σ}, o.AddsSlips →
      ∀ (l : List SlipKind) x (u : (RState F M × σ) × τ), l <+: u.1.1.slips →
        ∀ r ∈ (under g (engineWith c o) x u).support, l <+: r.2.1.1.slips := fun ho l x u hu r hr =>
    hu.trans (mem_under_of_leaves (P := fun _ r => u.1.1.slips <+: r.2.1.slips) _ _ x u (engineWith_slips c _ ho x _ _) r hr)
  induction p generalizing z s t s' t' with
  | ret a => exact Match.pure (Or.inl ⟨rfl, rfl, h⟩)
  | draw l k ih => exact Match.draw l fun b _ => ih b h
  | ask x k ih =>
    have m : Match (Ends φ Rel) (under g (engineWith c o) x ((z, s), t)) (under g' (engineWith c o') x ((mapParts φ z, s'), t')) :=
      (T.step h x).map fun _ _ _ _ e => e
    refine m.bind (f := fun r => lawWith (under g (engineWith c o)) (k r.1) r.2)
      (g := fun r => lawWith (under g' (engineWith c o')) (k r.1) r.2) fun r _ r' _ rr => ?_
    rcases rr with ⟨e1, e2, e3⟩ | f
    · obtain ⟨a, ⟨z₁, s₁⟩, t₁⟩ := r
      obtain ⟨a', ⟨z₁', s₁'⟩, t₁'⟩ := r'
      dsimp only at e1 e2 e3 ⊢
      subst e1 e2
      exact ih a e3
    · exact Match.of_forall fun a ha b hb => Or.inr (f.grow
        (lawWith_inv (Inv := fun u => r.2.1.1.slips <+: u.1.1.slips) (grow T.adds _) _ (List.prefix_refl _) a ha)
        (lawWith_inv (Inv := fun u => r'.2.1.1.slips <+: u.1.1.slips) (grow T.adds' _) _ (List.prefix_refl _) b hb))
end Engine
end Nunatak.Engine.Links
