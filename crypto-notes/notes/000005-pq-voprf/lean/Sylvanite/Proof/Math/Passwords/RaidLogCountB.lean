import Sylvanite.Proof.Math.Passwords.RaidLogCountA
/-! The transition relation of the calls, for the count. -/
namespace Sylvanite.Pw.Raid.Count
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden (Par corAfter)
variable [Channel]

/-- The functionality, the record, and whether the simulator knows the corrupt keys. -/
abbrev St₃ := Uc.Fn × Aux × Prop

def Has (f : Uc.Fn) (i : ℕ) (r : Bytes) : Prop := f.keys[i]? = some (some r)

variable (pre : Bytes → Bytes) (π : Par)

def Core (bad : Prop) (Off : List Triple) (s : St₃) : Prop :=
  s.2.2 ∧ CoreL pre π (s.1.answers.map Prod.fst) bad Off s.1 s.2.1

/-- What every call keeps: the keys, the held keys and the started sessions only grow, a held reference does not
become an honest key's, and `used` and `tried` are unchanged. -/
structure Gen (s t : St₃) : Prop where
  keys : s.1.keys <+: t.1.keys
  held : s.1.held <+: t.1.held
  started : ∀ r g p, s.1.started pre r g p → t.1.started pre r g p
  fresh : ∀ r, some r ∈ s.1.held → some r ∈ t.1.keys → some r ∈ s.1.keys
  used : t.2.1.used = s.2.1.used
  tried : t.2.1.tried = s.2.1.tried

def NewA : ∀ q : Pw.Call ℕ St' ℕ, St₃ → q.Ans → Triple × Bytes → Prop
  | .oprf (.evaluate i tag req), _, r, a => a.1 = (i, tag, req) ∧ r.isSome
  | _, _, _, _ => False
def NewC : Pw.Call ℕ St' ℕ → ℕ → Prop
  | .oprf (.corrupt i), k => k = i
  | _, _ => False
def Out : ∀ q : Pw.Call ℕ St' ℕ, q.Ans → St₃ → St₃ → Prop
  | .rand n, r, _, _ => r.length = n
  | .oprf .gen, r, _, t => ∀ k ∈ r, Has t.1 k.1 k.2.2
  | .oprf (.validate _ kref), r, _, t => ∀ k ∈ r, t.1.held[k]? = some (some kref)
  | .oprf (.blind k tag _), r, s, t => ∀ o ∈ r, ∀ ref, s.1.held[k]? = some (some ref) → t.1.started pre ref tag (pre o.1)
  | _, _, _, _ => True

structure Step (q : Pw.Call ℕ St' ℕ) (s : St₃) (r : q.Ans) (t : St₃) : Prop where
  core : ∀ bad Off, Core pre π bad Off s → Core pre π bad Off t
  gen : Gen pre s t
  answers : ∀ a ∈ t.1.answers, a ∈ s.1.answers ∨ NewA q s r a
  corrupt : ∀ k ∈ t.1.corrupt, k ∈ s.1.corrupt ∨ NewC q k
  out : Out pre q r s t

variable {pre π}
theorem Gen.rfl' (s) : Gen pre s s := ⟨List.prefix_rfl, List.prefix_rfl, fun _ _ _ => id, fun _ _ => id, rfl, rfl⟩
theorem Step.rfl' (q s r) (h : Out pre q r s s) : Step pre π q s r s :=
  ⟨fun _ _ => id, .rfl' _, fun _ => .inl, fun _ => .inl, h⟩

theorem started_append {f : Uc.Fn} (o r g p) (h : f.started pre r g p) :
    Uc.Fn.started pre { f with sessions := f.sessions ++ o } r g p := by
  simp only [Uc.Fn.started, List.any_append, Bool.or_eq_true] at h ⊢; exact .inl h
theorem started_close {f : Uc.Fn} {j z} (e : f.sessions[j]?.join = some z) (r g p) (h : f.started pre r g p) :
    Uc.Fn.started pre { f with sessions := f.sessions.set j (some { z with isOpen := false }) } r g p := by
  obtain ⟨x, hx, c⟩ := List.any_eq_true.1 h
  obtain ⟨k, lk, rfl⟩ := List.getElem_of_mem hx
  have e' := Option.join_eq_some_iff.1 e
  by_cases d : j = k
  · subst d
    obtain ⟨_, e''⟩ := List.getElem?_eq_some_iff.1 e'
    exact List.any_eq_true.2 ⟨_, List.mem_set lk _, by rw [e''] at c; exact c⟩
  · exact List.any_eq_true.2 ⟨_, List.mem_of_getElem? ((List.getElem?_set_ne d).trans (List.getElem?_eq_getElem lk)), c⟩

theorem settle_eq {v z r o is} {f g : Uc.Fn} (e : f.settle pre v z r o = some (is, g)) :
    g = { f with tickets := g.tickets } := by
  simp only [Uc.Fn.settle, Option.bind_eq_bind, Uc.Fn.spend] at e
  split_ifs at e
  all_goals
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨ls, -, _, -, e⟩ := e
    split at e
    · split_ifs at e <;> simp at e <;> rw [← e.2]
    · simp at e; rw [← e.2]

theorem has_of_owner {f : Uc.Fn} {r i} (h : f.owner r = some i) : Has f i r := by
  obtain ⟨l, e, -⟩ := List.idxOf?_eq_some_iff.1 h
  exact (List.getElem?_eq_getElem l).trans (congrArg _ e)

theorem CoreL.fn {l bad Off f g a} (h : CoreL pre π l bad Off f a) (hc : g.corrupt = f.corrupt) {l'}
    (hp : ∀ b, Uc.Fn.Paid pre 1 f l b → Uc.Fn.Paid pre 1 g l' b) : CoreL pre π l' bad Off g a :=
  ⟨hc ▸ h.why, let ⟨B, p, t⟩ := h.paid; ⟨B, hp _ p, hc ▸ t⟩⟩

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool}
  {I : X.σ → List ℕ → Prop}

variable (π I) in
def view (s : X.σ × Uc.Fn × Aux) : St₃ := (s.2.1, s.2.2, π.offline → I s.1 s.2.1.corrupt)

omit [Fintype O] [Nonempty O] in
theorem okI {τ} {I : τ → List ℕ → Prop} {t c c'} (e : c = c') (a : π.offline → I t c') : π.offline → I t c := e ▸ a

/-- A call of the simulator, whatever the record was before. -/
theorem sim_any (hI : Knows π X I) (q t) {f a c} (l : List Triple)
    (hc : f.corrupt = corAfter (.inr q : (M.E ⊕ Bytes) ⊕ _) c) :
    S0 (fun o => Same (f, a) o.2.2 ∧ ∀ bad Off, (π.offline → I t c) → CoreL pre π l bad Off f a →
      (π.offline → I o.2.1 f.corrupt) ∧ CoreL pre π l bad Off o.2.2.1 o.2.2.2)
      (simA ef ob blank X π false (.inr q) t (f, a)) := by
  have all : ∀ {ι : Type} {β} {P : ι → β → Prop} {c : MA ef blank β}, (∀ i, S0 (P i) c) → S0 (fun o => ∀ i, P i o) c := by
    intro ι β P c h
    induction c with
    | pure a => exact h
    | query q k ih => exact ⟨le_rfl, fun r e => ih r fun i => (h i).2 r e⟩
    | sample p k ih => exact fun b e => ih b fun i => h i b e
  have sm : S0 (fun o => Same (f, a) o.2.2) (simA ef ob blank X π false (.inr q) t (f, a)) := by
    refine (SP.sim (fit := fun _ _ => True) (Same (f, a)) ?_ (.of_cost (Cost.zero _))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).map (fun _ e => e.2) le_rfl
    have ro : ∀ t g u, Same (f, a) (g, u) → S0 (fun o => Same (f, a) o.2) (readOwn ef blank π false t g u) :=
      fun t g u x => (any0 _).map (fun _ _ => ⟨x.1, x.2, x.3, x.4, x.5, x.6, x.7⟩) le_rfl
    rintro ((e | x | p) | t) u hu
    · exact SP.map (P := fun _ => True) (m := 0) ⟨le_rfl, fun _ _ => trivial⟩ (fun _ _ => ⟨trivial, hu⟩) le_rfl
    · exact (any0 _).map (fun _ _ => ⟨trivial, hu⟩) le_rfl
    · refine .ite (fun _ => ⟨trivial, hu⟩) fun _ => ?_
      rcases p with ⟨_ | _, _⟩
      · exact (ro _ _ _ hu).mono fun _ e => ⟨trivial, e⟩
      · exact (any0 _).map (fun _ _ => ⟨trivial, hu⟩) le_rfl
    · simp only [acc]
      split
      · rename_i g e
        refine (ro _ _ _ ?_).map (fun _ e' => ⟨trivial, e'⟩) le_rfl
        unfold Uc.Fn.spend at e
        split_ifs at e <;> cases e <;> exact ⟨hu.1, hu.2, hu.3, hu.4, hu.5, hu.6, hu.7⟩
      · exact ⟨trivial, hu⟩
  refine sm.and (v := fun _ => 0) (m := 0) (all fun bad => all fun Off => ?_)
  by_cases h : (π.offline → I t c) ∧ CoreL pre π l bad Off f a
  · exact (sim_call hI q t hc h.1 h.2).mono fun _ e _ _ => ⟨e.1, e.2.2⟩
  · exact (SP.of_cost (Cost.zero _)).mono fun _ _ a b => (h ⟨a, b⟩).elim

omit [Fintype O] [Nonempty O] in
/-- A change of the record that keeps `tested`, `used`, `tried` and `spent` is a step, if the answer meets
`Out`. -/
theorem step_log {τ} {I : τ → List ℕ → Prop} {q r t} {g : Uc.Fn} {u u' : Aux} (h₁ : u'.tested = u.tested) (h₂ : u'.used = u.used)
    (h₃ : u'.tried = u.tried) (h₄ : u'.spent = u.spent) (ho : Out pre q r (g, u, π.offline → I t g.corrupt) (g, u', π.offline → I t g.corrupt)) :
    Step pre π q (g, u, π.offline → I t g.corrupt) r (g, u', π.offline → I t g.corrupt) :=
  ⟨fun _ _ h => ⟨h.1, h.2.why.grow (List.Subset.refl _) (h₁ ▸ List.Subset.refl _) (h₂ ▸ List.Subset.refl _) h₄
      (h₃ ▸ List.Subset.refl _), by simpa only [h₁] using h.2.paid⟩,
    ⟨List.prefix_rfl, List.prefix_rfl, fun _ _ _ => id, fun _ _ => id, h₂, h₃⟩, fun _ => .inl, fun _ => .inl, ho⟩

theorem tcall_step (hI : Knows π X I) (h1 : S.nOut = 1) (q : Pw.Call ℕ St' ℕ) (s : TS ef ob blank X) :
    S0 (fun o => Step S.reqId π q (view π I s.2) o.1 (view π I o.2.2))
      (tcall ef ob blank hard S X ver π false q s) := by
  obtain ⟨l, t, g, u⟩ := s
  have sm := fun q t f a => sim_any (pre := S.reqId) (f := f) (a := a) hI q t (c := f.corrupt) (g.answers.map Prod.fst)
  have r0 := fun q => Step.rfl' (pre := S.reqId) (π := π) q (view π I (t, g, u))
  have st : ∀ {g' : Uc.Fn}, g'.sessions = g.sessions → ∀ r b p, g.started S.reqId r b p → g'.started S.reqId r b p :=
    fun e _ _ _ h => by simpa [Uc.Fn.started, e] using h
  rcases q with _ | _ | _ | _ | i | ⟨i, tg, rq⟩ | _ | ⟨k, tg, x⟩ | ⟨j | (⟨nm, z⟩ | y | ⟨i, x, y⟩ | ⟨i, kr⟩), r⟩ <;>
    simp only [tcall]
  · exact (any0 _).map (fun _ _ => step_log rfl rfl rfl rfl trivial) le_rfl
  · exact .ite (fun e => (any0 _).map (fun _ _ => step_log rfl rfl rfl rfl (first_length e.2 _)) le_rfl) fun _ =>
      (SP.coin _).map fun _ e => r0 _ _ (length_bytes e)
  · exact r0 _ _ trivial
  · refine (sm _ _ _ _ rfl).bind fun ⟨_, t', g', u'⟩ ⟨e, c⟩ => SP.pure' ?_
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := e
    dsimp only at *
    have nw : ∀ {o : Option (Bytes × Bytes)} {r}, r ∈ (o.filter fun k => some k.2 ∉ g'.keys ∧ some k.2 ∉ g'.held ∧
        g'.named.lookup k.1 = none).map Prod.snd → some r ∉ g'.keys ∧ some r ∉ g'.held := fun hr => by
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hr
      have := (Option.filter_eq_some_iff.1 hk).2
      simp only [decide_eq_true_eq] at this
      exact ⟨this.1, this.2.1⟩
    refine ⟨fun bad Off h => ?_, ⟨e₁ ▸ List.prefix_append .., e₂ ▸ List.prefix_rfl, st e₃, fun r a b => ?_, e₆, e₇⟩,
      fun _ m => .inl (e₄ ▸ m), fun _ m => .inl (e₅ ▸ m), fun k hk => ?_⟩
    · obtain ⟨a, b⟩ := c bad Off h.1 h.2
      exact ⟨okI e₅ a, (e₄ ▸ b).fn (by rfl) fun _ p => (p.key _ fun r hr => (nw hr).1).congr (by rfl) (by rfl) (by rfl)⟩
    · rcases List.mem_append.1 b with b | b
      · exact e₁ ▸ b
      · exact ((nw (List.mem_singleton.1 b).symm).2 (e₂ ▸ a)).elim
    · obtain ⟨k, hk', rfl⟩ := Option.map_eq_some_iff.1 hk
      show (g'.keys ++ [_])[g.keys.length]? = _
      rw [hk', ← e₁]; simp
  · refine .ite (fun _ => r0 _ _ trivial) fun _ => (sim_any (pre := S.reqId) hI _ t (c := g.corrupt)
      (g.answers.map Prod.fst) rfl).map fun ⟨_, t', g', u'⟩ ⟨e, c⟩ => ?_
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := e
    dsimp only at *
    refine ⟨fun bad Off h => ?_, ⟨e₁ ▸ List.prefix_rfl, e₂ ▸ List.prefix_rfl, st e₃, fun _ _ b => e₁ ▸ b, e₆, e₇⟩,
      fun _ m => .inl (e₄ ▸ m), fun _ m => (List.mem_cons.1 (e₅ ▸ m)).symm, trivial⟩
    obtain ⟨B, p, ts⟩ := h.2.paid
    obtain ⟨a, b⟩ := c bad Off h.1 ⟨(h.2.why.grow (List.subset_cons_self ..) (List.Subset.refl _)
      (List.Subset.refl _) rfl).recount, B, p.congr (by rfl) (by rfl) (by rfl), fun x m => (ts x m).imp id (.imp_left (.tail _))⟩
    exact ⟨okI e₅ a, e₄ ▸ b⟩
  · refine .ite (fun _ => r0 _ _ trivial) fun hk => (sm _ _ _ _ rfl).bind fun ⟨_, t', g', u'⟩ ⟨e, c⟩ => ?_
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := e
    dsimp only at *
    refine .ite (fun _ => ⟨fun bad Off h => ?_, ⟨e₁ ▸ List.prefix_rfl, e₂ ▸ List.prefix_rfl, st e₃, fun _ _ b => e₁ ▸ b, e₆, e₇⟩,
      fun _ m => .inl (e₄ ▸ m), fun _ m => .inl (e₅ ▸ m), trivial⟩) fun _ => ?_
    · obtain ⟨a, b⟩ := c bad Off h.1 h.2
      exact ⟨okI e₅ a, e₄ ▸ b⟩
    have gr : g'.grant S.reqId S.nOut i tg rq = { g' with tickets := (g'.grant S.reqId S.nOut i tg rq).tickets } := by
      unfold Uc.Fn.grant; split_ifs <;> rfl
    refine (sim_any (pre := S.reqId) hI _ t' (c := g.corrupt) ((i, tg, rq) :: g.answers.map Prod.fst)
      (by rw [gr]; exact e₅)).bind fun ⟨_, t'', g'', u''⟩ ⟨e, c'⟩ => SP.pure' ?_
    rw [gr] at e
    obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩ := e
    dsimp only at *
    refine ⟨fun bad Off h => ?_, ⟨(d₁.trans e₁) ▸ List.prefix_rfl, (d₂.trans e₂) ▸ List.prefix_rfl, st (d₃.trans e₃),
      fun _ _ b => (d₁.trans e₁) ▸ b, d₆.trans e₆, d₇.trans e₇⟩,
      fun _ m => ?_, fun _ m => .inl ((d₅.trans e₅) ▸ m), trivial⟩
    · obtain ⟨a, b⟩ := c bad Off h.1 h.2
      have hi : i < g'.keys.length := by
        by_contra n
        exact hk (by rw [← e₁, List.getElem?_eq_none (not_lt.1 n)]; rfl)
      obtain ⟨a', b'⟩ := c' bad Off a (b.fn (by rw [gr]) fun _ p => by
        rw [← e₄] at p ⊢; rw [h1]; exact p.grant hi tg rq)
      refine ⟨?_, (b'.fn (by rfl) fun _ p => ?_)⟩
      · rw [gr] at a'; exact okI d₅ a'
      · simp only [view, List.map_cons, d₄, e₄]; exact p.congr (by rfl) (by rfl) (by rfl)
    · rcases List.mem_cons.1 m with rfl | m
      exacts [.inr ⟨rfl, rfl⟩, .inl ((d₄.trans e₄) ▸ m)]
  · refine (sm _ _ _ _ rfl).bind fun ⟨⟨_, o⟩, t', g', u'⟩ ⟨e, c⟩ => SP.pure' ?_
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := e
    dsimp only at *
    refine ⟨fun bad Off h => ?_, ⟨e₁ ▸ List.prefix_rfl, e₂ ▸ List.prefix_append .., st e₃, fun _ _ b => e₁ ▸ b, e₆, e₇⟩,
      fun _ m => .inl (e₄ ▸ m), fun _ m => .inl (e₅ ▸ m), fun k hk => ?_⟩
    · obtain ⟨a, b⟩ := c bad Off h.1 h.2
      exact ⟨okI e₅ a, (e₄ ▸ b).fn (by rfl) fun _ p => p.congr (by rfl) (by rfl) (by rfl)⟩
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hk
      have := (Option.filter_eq_some_iff.1 hr).2
      simp [Uc.Fn.wanted] at this
      show (g'.held ++ [_])[g.held.length]? = _
      rw [hr, ← e₂, this.1]; simp
  · split
    · exact ⟨fun bad Off h => ⟨h.1, h.2.fn (by rfl) fun _ p => p.start none (by simp)⟩,
        ⟨List.prefix_rfl, List.prefix_rfl, started_append _, fun _ _ => id, rfl, rfl⟩, fun _ => .inl, fun _ => .inl,
        fun _ e => by cases e⟩
    · rename_i ref hr
      refine (sm _ _ _ _ rfl).bind fun ⟨_, t', g', u'⟩ ⟨e, c⟩ => SP.pure' ?_
      obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := e
      dsimp only at *
      refine ⟨fun bad Off h => ?_, ⟨e₁ ▸ List.prefix_rfl, e₂ ▸ List.prefix_rfl, ?_, fun _ _ b => e₁ ▸ b, e₆, e₇⟩,
        fun _ m => .inl (e₄ ▸ m), fun _ m => .inl (e₅ ▸ m), fun o ho ref' hr' => ?_⟩
      · obtain ⟨a, b⟩ := c bad Off h.1 h.2
        refine ⟨okI e₅ a, (e₄ ▸ b).fn (by rfl) fun _ p => p.start _ fun z hz => ?_⟩
        obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hz
        have := (Option.filter_eq_some_iff.1 hk).2
        simp only [decide_eq_true_eq] at this
        exact this.1
      · intro _ _ _ h; exact started_append _ _ _ _ (st e₃ _ _ _ h)
      · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 ho
        have : ref = ref' := by simp only [view] at hr'; rw [hr'] at hr; exact (Option.some.inj hr).symm
        subst this
        simp only [view, Uc.Fn.started, hk]; simp
  · split
    · exact r0 _ _ trivial
    rename_i z hz
    refine (sm _ _ _ _ rfl).bind fun ⟨⟨_, v⟩, t', g', u'⟩ ⟨e, c⟩ => ?_
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := e
    dsimp only at *
    have hz' : g'.sessions[j]?.join = some z := e₃ ▸ hz
    simp only [Bool.false_eq_true, if_false]
    have fin : ∀ (y) (G : Uc.Fn) (pl), G.keys = g'.keys → G.held = g'.held → G.answers = g'.answers →
        G.corrupt = g'.corrupt → G.sessions = g'.sessions.set j (some { z with isOpen := false }) →
        (∀ l b, Uc.Fn.Paid S.reqId 1 { g' with sessions := g'.sessions.set j (some { z with isOpen := false }) } l b →
          Uc.Fn.Paid S.reqId 1 G l b) →
        Step S.reqId π (.oprf (.finalize (.inl j) r)) (view π I (t, g, u)) y (view π I (t', G, { u' with plog := pl })) := by
      intro y G pl a₁ a₂ a₃ a₄ a₅ a₆
      refine ⟨fun bad Off h => ?_, ⟨(a₁.trans e₁) ▸ List.prefix_rfl, (a₂.trans e₂) ▸ List.prefix_rfl, ?_,
        fun _ _ b => (a₁.trans e₁) ▸ b, e₆, e₇⟩, fun _ m => .inl ((a₃.trans e₄) ▸ m), fun _ m => .inl ((a₄.trans e₅) ▸ m), trivial⟩
      · obtain ⟨a, w, B, p, ts⟩ := c bad Off h.1 h.2
        refine ⟨okI (a₄.trans e₅) a, a₄ ▸ w, B, ?_, ?_⟩
        · simp only [view, a₃, e₄]; exact a₆ _ _ (p.close hz')
        · simp only [view, a₄]; exact ts
      · intro _ _ _ h
        have := started_close (pre := S.reqId) hz' _ _ _ (st e₃ _ _ _ h)
        simpa [view, Uc.Fn.started, a₅] using this
    split
    · exact fin _ _ _ rfl rfl rfl rfl rfl fun _ _ p => p.congr (by rfl) (by rfl) (by rfl)
    · rename_i is G e
      split_ifs at e
      have := settle_eq e
      exact (any0 _).map (fun _ _ => fin _ _ _ (by rw [this]) (by rw [this]) (by rw [this])
        (by rw [this]) (by rw [this]) fun _ _ p => p.settle e) le_rfl
  · split
    · exact .ite (fun _ => r0 _ _ trivial) fun _ => (any0 _).map (fun _ _ => r0 _ _ trivial) le_rfl
    · exact r0 _ _ trivial
  · exact step_log rfl rfl rfl rfl trivial
  · exact r0 _ _ trivial
  · split
    · exact .ite (fun _ => (any0 _).map (fun _ _ => r0 _ _ trivial) le_rfl) fun _ => r0 _ _ trivial
    · exact r0 _ _ trivial

end Sylvanite.Pw.Raid.Count
