import KeyMoves.Proof.BlameShares
import KeyMoves.Proof.LeadGoes

/-! # The code of a coordinator is a course of acts -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {X α β : Type}

/-- The memory of the adversary, the state and the keys. -/
abbrev Stage (T : Sorts) (X : Type) := X × State T × (ℕ → T.V)
/-- From each stage that meets `Pre` the code makes the acts of an environment with `q` replies to round 3. On the table `t` it goes from `Inv` to
`Post`, if all shares on the way are true. -/
def Enacts (D : Design T) (C : Picks T) (q : ℕ) (Pre : Stage T X → Prop) (c : Led T X α) (Inv : (Pos T → Val T) → Stage T X → Prop)
    (Post : (Pos T → Val T) → α → Stage T X → Prop) : Prop :=
  ∃ E : X → State T → Environment T (α × X), (∀ x σ, Law.Calls Act.opensCoin (E x σ) q) ∧ ∀ z l, Pre z →
    c z = (fun b => (b.1.1, b.1.2, b.2.1)) <$> (E z.1 z.2.1.seen).serve (noting (keyed (real D C))) (z.2, l) ∧
    ∀ t b, Leads (On t) ((E z.1 z.2.1.seen).serve (noting (keyed (real D C))) (z.2, l)) b → (∀ s ∈ statesOf b, SharesTrue D s) → Inv t z →
      Post t b.1.1 (b.1.2, b.2.1)
/-- The first part alone. -/
def Acted (D : Design T) (C : Picks T) (q : ℕ) (Pre : Stage T X → Prop) (c : Led T X α) : Prop := Enacts D C q Pre c (fun _ _ => False) fun _ _ _ => True
/-- Any answers of the table. -/
abbrev Any : Pos T → Val T → Prop := fun _ _ => True

variable {q q' : ℕ} {Pre Pre' : Stage T X → Prop} {c c' : Led T X α} {Inv Inv' : (Pos T → Val T) → Stage T X → Prop}
  {Post Post' : (Pos T → Val T) → α → Stage T X → Prop} {End : (Pos T → Val T) → β → Stage T X → Prop}
theorem Enacts.mono (h : Enacts D C q Pre c Inv Post) (le : q ≤ q') (pre : ∀ z, Pre' z → Pre z) (inv : ∀ t z, Pre' z → Inv' t z → Inv t z)
    (post : ∀ t a z, Post t a z → Post' t a z) : Enacts D C q' Pre' c Inv' Post' :=
  let ⟨E, calls, h⟩ := h
  ⟨E, fun x σ => lawCalls_mono (calls x σ) le, fun z l p => ⟨(h z l (pre z p)).1, fun t b e g i => post _ _ _ ((h z l (pre z p)).2 t b e g (inv t z p i))⟩⟩
theorem Enacts.congr (h : Enacts D C q Pre c Inv Post) (e : ∀ z, Pre z → c' z = c z) : Enacts D C q Pre c' Inv Post :=
  let ⟨E, calls, h⟩ := h; ⟨E, calls, fun z l p => ⟨(e z p).trans (h z l p).1, (h z l p).2⟩⟩
theorem Enacts.acted (h : Enacts D C q Pre c Inv Post) : Acted D C q Pre c := h.mono le_rfl (fun _ h => h) nofun fun _ _ _ _ => trivial
theorem Acted.shows (h : Acted D C q Pre c) (go : ∀ t z a z', Pre z → Inv t z → Goes (On t) c z a z' → SharesTrue D z'.2.1 → Post t a z') :
    Enacts D C q Pre c Inv Post :=
  let ⟨E, calls, h⟩ := h
  ⟨E, calls, fun z l p => ⟨(h z l p).1, fun t b e g i => go t z _ _ p i (by rw [Goes, (h z l p).1, leads_map]; exact ⟨b, e, rfl⟩) (g _ (.head _))⟩⟩
theorem Enacts.bind {f : α → Led T X β} {Mid : α → Stage T X → Prop} (h : Enacts D C q Pre c Inv Post) (pre : ∀ z a z', Pre z → Goes Any c z a z' → Mid a z')
    (hf : ∀ a, Enacts D C q' (Mid a) (f a) (Post · a) End) : Enacts D C (q + q') Pre (c >>= f) Inv End := by
  obtain ⟨E, calls, h⟩ := h
  choose F calls' h' using hf
  refine ⟨fun x σ => trail D C (E x σ) σ >>= fun y => F y.1.1 y.1.2 y.2, fun x σ => lawCalls_bind (track_calls (calls x σ) σ) fun _ => calls' .., fun z l p => ?_⟩
  have mid (b) (e : TabCan ((E z.1 z.2.1.seen).serve (noting (keyed (real D C))) (z.2, l)) b) : Mid b.1.1 (b.1.2, b.2.1) :=
    pre z _ _ p (by rw [Goes, (h z l p).1, leads_map]; exact ⟨b, e.leads, rfl⟩)
  simp only [serve_seq, track_serve, bind_map_left]
  refine ⟨?_, fun t b e g i => ?_⟩
  · show (c z >>= fun r => f r.1 r.2) = _
    rw [(h z l p).1, bind_map_left, map_bind]
    exact bind_congr_can fun b e => (h' b.1.1 (b.1.2, b.2.1) b.2.2 (mid b e)).1
  · obtain ⟨b₁, e₁, e₂⟩ := (leads_bind ..).1 e
    exact (h' b₁.1.1 (b₁.1.2, b₁.2.1) b₁.2.2 (mid b₁ e₁.can)).2 t b e₂ g ((h z l p).2 t b₁ e₁ (fun s hs => g s ((leads_noting e₂).1 hs)) i)
theorem Enacts.pure {a : α} (h : ∀ t z, Pre z → Inv t z → Post t a z) : Enacts D C q Pre (pure a) Inv Post :=
  ⟨fun x _ => .ret (a, x), fun _ _ => trivial, fun z _ p => ⟨rfl, fun t _ e _ i => by cases e; exact h t z p i⟩⟩
/-- A premise that does not read the stage. -/
theorem Enacts.given [Nonempty α] {P : Prop} (h : P → Enacts D C q Pre c Inv Post) : Enacts D C q (fun z => P ∧ Pre z) c Inv Post := by
  by_cases e : P
  · exact (h e).mono le_rfl (fun _ p => p.2) (fun _ _ _ i => i) fun _ _ _ p => p
  · exact ⟨fun x _ => .ret (Classical.arbitrary α, x), fun _ _ => trivial, fun _ _ p => (e p.1).elim⟩
theorem Enacts.now {f : State T → Led T X α} (e : ∀ z, Pre z → f z.2.1 z = f z.2.1.seen z)
    (h : ∀ s, Enacts D C q (fun z => Pre z ∧ z.2.1.seen = s) (f s) Inv Post) : Enacts D C q Pre (now >>= f) Inv Post := by
  choose F calls h using h
  exact ⟨fun x σ => F σ x σ, fun _ _ => calls .., fun z l p => ⟨(e z p).trans (h _ z l ⟨p, rfl⟩).1, (h _ z l ⟨p, rfl⟩).2⟩⟩
theorem Enacts.memory {f : X → Led T X α} (h : ∀ x, Enacts D C q (fun z => Pre z ∧ z.1 = x) (f x) Inv Post) : Enacts D C q Pre (memory >>= f) Inv Post := by
  choose F calls h using h
  exact ⟨fun x σ => F x x σ, fun _ _ => calls .., fun z l p => h _ z l ⟨p, rfl⟩⟩
theorem Enacts.ite {P : Prop} {i : Decidable P} (h : P → Enacts D C q Pre c Inv Post) (h' : ¬ P → Enacts D C q Pre c' Inv Post) :
    Enacts D C q Pre (@ite _ P i c c') Inv Post := by split <;> simp only [*, not_false_eq_true, forall_const] at h h' <;> assumption

/-- The chance that code fails after any course. At its start all runs are true, and at its end all points. -/
theorem then_le {e₁ e₂ e₃ : ℝ} (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {B : Environment T X} (hB : Law.Calls Act.opensCoin B q) {c : X → Led T X α}
    {P : X → State T → Prop} {E : X → α → State T × (ℕ → T.V) → Prop} (h : ∀ x, Enacts D C q' (fun _ => True) (c x)
      (fun t z => z.1 = x ∧ (∃ tr, TraceOn D C z.2.2 t (z.2.1 :: tr) ∧ RunsTrue D (z.2.1 :: tr)) ∧ P x z.2.1) fun _ a z => TrueState D C z.2.2 [z.2.1] → E x a z.2) :
    chance (onTable do let (x, s) ← B.serve (keyed (real D C)) ({}, 0); let (r, _, s') ← c x (x, s); pure (P x s.1 ∧ ¬ E x r s')) id ≤
      (q + q') * 128 ^ 2 * e₁ := by
  choose F calls h using h
  let H := course D C B >>= fun a => (a, ·) <$> (F a.1 a.1 a.2.1.1.seen).serve (noting (keyed (real D C))) a.2
  have all : course D C (trail D C B ({} : State T).seen >>= fun y => F y.1 y.1 y.2) = Prod.snd <$> H := by
    simp only [H, course, serve_seq, track_serve B ({}, 0) [], bind_map_left, map_bind, Functor.map_map, id_map']
  have rare := runs_rare_draws hD hC (A := trail D C B ({} : State T).seen >>= fun y => F y.1 y.1 y.2) (q := q + q')
    (lawCalls_bind (track_calls hB _) fun y => calls ..)
  rw [all, chance_eq_mean, mean_lazy_map, Nat.cast_add] at rare
  refine le_trans ?_ rare
  have same : (do let (x, s) ← B.serve (keyed (real D C)) ({}, 0); let (r, _, s') ← c x (x, s); pure (P x s.1 ∧ ¬ E x r s')) =
      H >>= fun w => pure (P w.1.1 w.1.2.1.1 ∧ ¬ E w.1.1 w.2.1.1 w.2.2.1) := by
    rw [serve_noting B _ []]
    simp only [H, bind_map_left, bind_assoc]
    refine congrArg (course D C B >>= ·) (funext fun a => ?_)
    rw [(h a.1 (a.1, a.2.1) a.2.2 trivial).1, bind_map_left]
  rw [onTable, same, chance_eq_mean]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => ind_le_one _)) (lazy_then fun t w b _ e e' won good => ?_)
  obtain ⟨a, e₁, e⟩ := (leads_bind ..).1 e
  obtain ⟨w, e₂, rfl⟩ := (leads_map ..).1 e
  have t₁ := leads_noting_on e₁ .start
  obtain ⟨sub, t₂⟩ := leads_noting (z := a.2.1) (l := a.2.2) e₂
  replace t₂ := t₂ t₁.trace
  cases e'
  exact won.2 ((h a.1 (a.1, a.2.1) a.2.2 trivial).2 t w e₂ (fun _ => shares_true hD hC t₂ good) ⟨rfl, ⟨_, t₁, RunsTrue.within good sub⟩, won.1⟩
    (RowsTrue.last t₂ (rows_of_runs hD hC t₂ good)))

end KeyMoves
