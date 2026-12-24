import ExactSeeds.Robust.Proof.Base
import ExactSeeds.Robust.Proof.FrontsPair
/-! Two orders of acts side by side: if two sides are related act by act, then so are their fronts and all runs against them. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open scoped ENNReal

/-! ## Who holds a task -/

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}
/-- Each task, each refused attempt and each sent round of a party `i` lies under an online set `O` with `D i O`. -/
structure Seated (D : G.H → Finset G.H → Prop) (m : G.Mem ρ) : Prop where
  tasks : ∀ au i u, some u ∈ m.tasks au i → D i u.O
  ended : ∀ i, ∀ z ∈ m.ended i, D i z.1.req.O
  trail : ∀ i, ∀ z ∈ m.trail i, D i z.u.O
namespace Seated
variable {D : G.H → Finset G.H → Prop} {m : G.Mem ρ} (k : Seated D m)
theorem start : Seated D (Mem.start G ρ) := ⟨fun _ _ _ => nofun, fun _ _ => nofun, fun _ _ => nofun⟩
include k
theorem put (au i n) {x : Option G.Sight} (hx : ∀ u ∈ x, D i u.O) : Seated D (m.put au i n x) := by
  refine ⟨fun b j u hu => ?_, k.ended, k.trail⟩
  by_cases e : b = au ∧ j = i
  · obtain ⟨rfl, rfl⟩ := e
    simp only [Mem.put, update_self] at hu
    exact (List.mem_or_eq_of_mem_set hu).elim (k.tasks _ _ _) fun e => hx u e.symm
  · refine k.tasks b j u ?_
    by_cases e' : b = au
    · subst e'; simpa only [Mem.put, update_self, update_of_ne (show j ≠ i from fun c => e ⟨rfl, c⟩)] using hu
    · simpa only [Mem.put, update_of_ne e'] using hu
theorem add (au i) : Seated D (m.add au i) := by
  refine ⟨fun b j u hu => k.tasks b j u ?_, k.ended, k.trail⟩
  by_cases e' : b = au
  · subst e'
    by_cases e : j = i
    · subst e; simpa [Mem.add] using hu
    · simpa [Mem.add, e] using hu
  · simpa [Mem.add, e'] using hu
theorem withTrail (i) {l : List G.Said} (hl : ∀ z ∈ l, D i z.u.O) : Seated D { m with trail := update m.trail i l } := by
  refine ⟨k.tasks, k.ended, fun j z hz => ?_⟩
  by_cases e : j = i
  · subst e; exact hl z (by simpa using hz)
  · exact k.trail j z (by simpa [e] using hz)
theorem withEnded (i) {l} (hl : ∀ z ∈ l, D i z.1.req.O) : Seated D { m with ended := update m.ended i l } := by
  refine ⟨k.tasks, fun j z hz => ?_, k.trail⟩
  by_cases e : j = i
  · subst e; exact hl z (by simpa using hz)
  · exact k.ended j z (by simpa [e] using hz)
theorem restart (i) : Seated D { m with
    tasks := fun au => update (m.tasks au) i ((m.tasks au i).map fun _ => none), ended := update m.ended i []
    trail := update m.trail i [] } := by
  have k' : Seated D { m with tasks := fun au => update (m.tasks au) i ((m.tasks au i).map fun _ => none) } := by
    refine ⟨fun b j u hu => k.tasks b j u ?_, k.ended, k.trail⟩
    by_cases e : j = i
    · subst e; simp at hu
    · simpa [e] using hu
  exact (k'.withEnded i (l := []) nofun).withTrail i (l := []) nofun
end Seated
theorem mem_of_mapM {A B : Type} {f : A → Option B} {l : List A} {r : List B} (e : l.mapM f = some r) : ∀ y ∈ r, ∃ a ∈ l, f a = some y := by
  induction l generalizing r with
  | nil => obtain rfl : [] = r := Option.some.inj e; nofun
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, hb, bs, hbs, rfl⟩ := e
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨a', ha, e⟩ := ih hbs y hy
      exact ⟨a', List.mem_cons_of_mem _ ha, e⟩

/-! ## Sides and fronts -/

variable {Q₀ Q Q' τ τ' σ σ' : Type} {R₀ : Q₀ → Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → PMF (R x × σ))
  (h' : (x : Q') → σ' → PMF (R' x × σ')) (Rel : τ × σ → τ' × σ' → Prop)
/-- Two acts give one answer and related states. -/
abbrev Acts {α : Type} (p : Prog Q R (α × τ)) (s : σ) (p' : Prog Q' R' (α × τ')) (s' : σ') : Prop :=
  Pair h h' (fun r r' => r.1.1 = r'.1.1 ∧ Rel (r.1.2, r.2) (r'.1.2, r'.2)) p s p' s'
/-- Two calls give one answer and keep the states related. -/
abbrev Relayed {α : Type} (p : Prog Q R α) (p' : Prog Q' R' α) : Prop := ∀ x s x' s', Rel (x, s) (x', s') →
  Pair h h' (fun r r' => r.1 = r'.1 ∧ Rel (x, r.2) (x', r'.2)) p s p' s'
/-- Two sides are related act by act. An act of a party `j` on a view `u` may use `D j u.O`, which a start that goes on gives. -/
structure Twin (D : G.H → Finset G.H → Prop) (side : G.Side ρ Q R τ) (side' : G.Side ρ Q' R' τ') : Prop where
  starts : ∀ i r x s x' s', Rel (x, s) (x', s') → ∀ y ∈ (lawWith h (side.rules (.start i r) x) s).support, y.1.1 = .done → D i r.O
  rules : ∀ y x s x' s', Rel (x, s) (x', s') → Acts h h' Rel (side.rules y x) s (side'.rules y x') s'
  sends : ∀ m j u last x s x' s', D j u.O → Rel (x, s) (x', s') → Acts h h' Rel (side.sends m j u last x) s (side'.sends m j u last x') s'
  commits : ∀ m j u y x s x' s', D j u.O → Rel (x, s) (x', s') → Acts h h' Rel (side.commits m j u y x) s (side'.commits m j u y x') s'
  reveals : ∀ j g root x s x' s', Rel (x, s) (x', s') → Acts h h' Rel (side.reveals j g root x) s (side'.reveals j g root x') s'
  passes : ∀ j g E x s x' s', Rel (x, s) (x', s') → Acts h h' Rel (side.passes j g E x) s (side'.passes j g E x') s'
  proves : ∀ m j st S x s x' s', (∃ O, D j O) → Capped S → m.proved j st = none → Rel (x, s) (x', s') →
    Acts h h' Rel (side.proves m j st S x) s (side'.proves m j st S x') s'
  answers : ∀ m l y sm x s x' s', l ∉ G.corrupt → m.Admits y → (y.j ∈ G.corrupt ∨ m.signed y.j sm) → Rel (x, s) (x', s') →
    Acts h h' Rel (side.answers m l y sm x) s (side'.answers m l y sm x') s'
/-- Equal answers and memories, and related states. -/
def Alike (D : G.H → Finset G.H → Prop) {α : Type} (r : (α × G.Mem ρ × τ) × σ) (r' : (α × G.Mem ρ × τ') × σ') : Prop :=
  r.1.1 = r'.1.1 ∧ r.1.2.1 = r'.1.2.1 ∧ Seated D r.1.2.1 ∧ Rel (r.1.2.2, r.2) (r'.1.2.2, r'.2)

variable {h h' Rel} {D : G.H → Finset G.H → Prop} {side : G.Side ρ Q R τ} {side' : G.Side ρ Q' R' τ'} (w : Twin h h' Rel D side side')
  {m : G.Mem ρ} (k : Seated D m) {x : τ} {s : σ} {x' : τ'} {s' : σ'} (e : Rel (x, s) (x', s')) (pk : Online.Key)
include w k e
theorem Twin.closes (i au n) : Pair h h' (Alike Rel D) (closes side m i au n x) s (closes side' m i au n x') s' := by
  refine .map ?_
  cases au
  · exact .map ((w.rules _ _ _ _ _ e).mono fun _ _ c => ⟨rfl, rfl, k.put _ _ _ nofun, c.2⟩)
  · exact .pure ⟨rfl, rfl, k.put _ _ _ nofun, e⟩
theorem Twin.speaks {i} {u : G.Sight} (d : D i u.O) (n last root) :
    Pair h h' (Alike Rel D) (speaks pk side m i n u last root x) s (speaks pk side' m i n u last root x') s' := by
  have note (keep : Prop) (y) {l : List G.Said} (hl : ∀ z ∈ l, D i z.u.O) : Seated D
      { m.put u.au i n (if u.Goes pk.2 ∧ keep then some u else none) with trail := update m.trail i (l ++ [⟨n, u, y, none⟩]) } := by
    refine (k.put u.au i n fun v hv => ?_).withTrail i fun z hz => ?_
    · split at hv
      · cases hv; exact d
      · cases hv
    · exact (List.mem_append.1 hz).elim (hl z) fun c => by cases List.mem_singleton.1 c; exact d
  refine (w.sends m i u last _ _ _ _ d e).bind ?_
  rintro ⟨⟨y, x⟩, s⟩ ⟨⟨_, x'⟩, s'⟩ ⟨rfl, e⟩
  refine .ite (fun _ => (w.reveals _ _ _ _ _ _ _ e).bind ?_) fun _ => ?_
  · rintro ⟨⟨_ | z, x⟩, s⟩ ⟨⟨_, x'⟩, s'⟩ ⟨rfl, e⟩
    · exact w.closes k e _ _ _
    · refine .pure ⟨rfl, rfl, note _ _ fun z hz => ?_, e⟩
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
      split <;> exact k.trail i z' hz'
  · refine Pair.bind (P := fun r r' => r.1.1 = r'.1.1 ∧ Rel (r.1.2, r.2) (r'.1.2, r'.2)) ?_ ?_
    · cases u.check pk.2
      exacts [.pure ⟨rfl, e⟩, w.commits _ _ _ _ _ _ _ _ d e]
    · rintro ⟨⟨z, x⟩, s⟩ ⟨⟨_, x'⟩, s'⟩ ⟨rfl, e⟩
      exact .pure ⟨rfl, rfl, note _ _ (k.trail i), e⟩
omit k in
theorem Twin.replies (i n) (l : List Reply) (a) : Acts h h' Rel (l.foldlM (fun s z => side.rules (.reply i n z) s.2) (a, x)) s
    (l.foldlM (fun s z => side'.rules (.reply i n z) s.2) (a, x')) s' := by
  induction l generalizing a x s x' s' with
  | nil => exact .pure ⟨rfl, e⟩
  | cons z l ih =>
    simp only [List.foldlM_cons]
    refine (w.rules _ _ _ _ _ e).bind ?_
    rintro ⟨⟨y, x⟩, s⟩ ⟨⟨_, x'⟩, s'⟩ ⟨rfl, e⟩
    exact ih e y
variable {oracle : (z : G.Hash) → Prog Q R z.Ans} {oracle' : (z : G.Hash) → Prog Q' R' z.Ans}
  (o : ∀ z, Relayed h h' Rel (oracle z) (oracle' z)) (H : Bytes → Out)
include o
theorem Twin.takes {i} {u : G.Sight} (d : D i u.O) (n y root) :
    Pair h h' (Alike Rel D) (takes oracle (fun y => pure (H y)) pk side m i n u y root x) s
      (takes oracle' (fun y => pure (H y)) pk side' m i n u y root x') s' := by
  refine (o _ _ _ _ _ e).bind ?_
  rintro ⟨g, s⟩ ⟨_, s'⟩ ⟨rfl, e⟩
  refine .ite (fun _ => w.closes k e _ _ _) fun _ => ?_
  obtain ⟨task, view, sub, round, g₀, prev, last, seen⟩ := u
  cases task with
  | audit l => exact .ite (fun _ => w.closes k e _ _ _) fun _ => w.speaks k e pk (by exact d) _ _ _
  | run r l =>
    simp only [challenges_eq pk (fun _ => rfl), pure_bind]
    refine .ite (fun _ => w.closes k e _ _ _) fun _ => (w.replies e _ _ _ _).bind ?_
    rintro ⟨⟨z, x⟩, s⟩ ⟨⟨_, x'⟩, s'⟩ ⟨rfl, e⟩
    have k' (l : List ℕ) (f : ℕ → Refusal Γ × G.Dg × G.Seen) (hf : ∀ a, (f a).1.req = r) :
        Seated D { m with ended := update m.ended i (l.map f ++ m.ended i) } := k.withEnded i fun z hz =>
      (List.mem_append.1 hz).elim (fun c => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 c; rw [hf]; exact d) (k.ended i z)
    exact .ite (fun _ => .pure ⟨rfl, rfl, (k' _ _ fun _ => rfl).put _ _ _ nofun, e⟩) fun _ => w.speaks (k' _ _ fun _ => rfl) e pk (by exact d) _ _ _
/-- One ask gets one answer from both fronts, and leaves one memory and related states. -/
theorem Twin.front {up : (y : Q₀) → Prog Q R (R₀ y)} {up' : (y : Q₀) → Prog Q' R' (R₀ y)} (u₀ : ∀ y, Relayed h h' Rel (up y) (up' y)) (y) :
    Pair h h' (Alike Rel D) (front up oracle (fun y => pure (H y)) pk side y (m, x)) s
      (front up' oracle' (fun y => pure (H y)) pk side' y (m, x')) s' := by
  have no {α : Type} (a : α) : Pair h h' (Alike Rel D) (pure (a, m, x)) s (pure (a, m, x')) s' := .pure ⟨rfl, rfl, k, e⟩
  have same {m' : G.Mem ρ} (a : m'.tasks = m.tasks) (b : m'.ended = m.ended) (c : m'.trail = m.trail) : Seated D m' :=
    ⟨a ▸ k.tasks, b ▸ k.ended, c ▸ k.trail⟩
  rcases y with (y | z) | y
  · exact .map ((u₀ y _ _ _ _ e).mono fun _ _ c => ⟨c.1, rfl, k, c.2⟩)
  · exact .map ((o z _ _ _ _ e).mono fun _ _ c => ⟨c.1, rfl, k, c.2⟩)
  cases y <;> simp only [Engine.front]
  case fix => exact .ite (fun _ => .pure ⟨rfl, rfl, same rfl rfl rfl, e⟩) fun _ => no _
  case plain y =>
    have pass {m' : G.Mem ρ} (k' : Seated D m') : Pair h h' (Alike Rel D)
        ((fun y => (Engine.Answer.plain (G := G) y.1, m', y.2)) <$> side.rules y x) s
        ((fun y => (Engine.Answer.plain y.1, m', y.2)) <$> side'.rules y x') s' :=
      .map ((w.rules _ _ _ _ _ e).mono fun _ _ c => ⟨congrArg _ c.1, rfl, k', c.2⟩)
    cases y
    case closeRun => exact pass (k.put _ _ _ nofun)
    case restart => exact pass (k.restart _)
    case join => exact pass (same rfl rfl rfl)
    case name => exact pass (same rfl rfl rfl)
    case approve => exact pass k
    case spoil => exact pass k
    case closeAttempt => exact pass k
    case drop => exact pass k
    all_goals exact no _
  case offer => exact .ite (fun _ => no _) fun _ => .map ((Pair.sample _).mono (by
    rintro ⟨g, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, same rfl rfl rfl, e⟩))
  case go g =>
    cases m.offers g
    · exact no _
    refine (w.rules _ _ _ _ _ e).bind ?_
    rintro ⟨⟨z, x⟩, s⟩ ⟨⟨_, x'⟩, s'⟩ ⟨rfl, e⟩
    cases z <;> exact .pure ⟨rfl, rfl, same rfl rfl rfl, e⟩
  case verdict =>
    refine (w.rules _ _ _ _ _ e).bind ?_
    rintro ⟨⟨z, x⟩, s⟩ ⟨⟨_, x'⟩, s'⟩ ⟨rfl, e⟩
    cases z
    case done => exact .pure ⟨rfl, rfl, by dsimp only; split <;> exact same rfl rfl rfl, e⟩
    all_goals exact .pure ⟨rfl, rfl, k, e⟩
  case start i r l =>
    refine .ite (fun _ => ((w.rules _ _ _ _ _ e).support (w.starts i r _ _ _ _ e)).bind ?_) fun _ => no _
    rintro ⟨⟨z, x⟩, s⟩ ⟨⟨_, x'⟩, s'⟩ ⟨⟨rfl, e⟩, d⟩
    cases z
    case done =>
      refine (o _ _ _ _ _ e).bind ?_
      rintro ⟨g, s⟩ ⟨_, s'⟩ ⟨rfl, e⟩
      exact w.speaks (k.add _ _) e pk (by exact d rfl) _ _ _
    all_goals exact .pure ⟨rfl, rfl, k, e⟩
  case audit i l =>
    generalize c : List.mapM (m := Option) _ l = found
    rcases found with _ | _ | ⟨y, ys⟩
    · exact no _
    · exact no _
    refine (w.rules _ _ _ _ _ e).bind ?_
    rintro ⟨⟨z, x⟩, s⟩ ⟨⟨_, x'⟩, s'⟩ ⟨rfl, e⟩
    cases z
    case done =>
      refine (o _ _ _ _ _ e).bind ?_
      rintro ⟨g, s⟩ ⟨_, s'⟩ ⟨rfl, e⟩
      obtain ⟨a, -, ha⟩ := mem_of_mapM c y List.mem_cons_self
      exact w.speaks (k.add _ _) e pk (by exact k.ended i y (List.mem_of_find?_eq_some ha)) _ _ _
    all_goals exact .pure ⟨rfl, rfl, k, e⟩
  case reply i au n y root list =>
    rcases c : (m.tasks au i)[n]? with _ | _ | u
    · exact no _
    · exact no _
    have d := k.tasks au i u (List.mem_of_getElem? c)
    refine .ite (fun _ => ?_) fun _ => w.takes k e pk o H d _ _ _
    refine Pair.bind (P := fun r r' => r.1.1 = r'.1.1 ∧ Rel (r.1.2, r.2) (r'.1.2, r'.2)) ?_ ?_
    · cases list
      exacts [.pure ⟨rfl, e⟩, w.passes _ _ _ _ _ _ _ e]
    · rintro ⟨⟨z, x⟩, s⟩ ⟨⟨_, x'⟩, s'⟩ ⟨rfl, e⟩
      exact .ite (fun _ => w.closes k e _ _ _) fun _ =>
        .ite (fun _ => .pure ⟨rfl, rfl, k.put _ _ _ nofun, e⟩) fun _ => w.takes k e pk o H d _ _ _
  case account j l =>
    refine .ite (fun c => (o _ _ _ _ _ e).bind ?_) fun _ => no _
    rintro ⟨st, s⟩ ⟨_, s'⟩ ⟨rfl, e⟩
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ c.1
    rcases c' : m.proved j st with _ | t <;> simp only [c']
    · refine (w.proves _ _ _ _ _ _ _ _ ⟨_, k.trail j z hz⟩ c.2.2 c' e).bind ?_
      rintro ⟨⟨_ | t, x⟩, s⟩ ⟨⟨_, x'⟩, s'⟩ ⟨rfl, e⟩
      · exact .pure ⟨rfl, rfl, same rfl rfl rfl, e⟩
      refine (o _ _ _ _ _ e).bind ?_
      rintro ⟨sm, s⟩ ⟨_, s'⟩ ⟨rfl, e⟩
      exact .pure ⟨rfl, rfl, same rfl rfl rfl, e⟩
    · exact .pure ⟨rfl, rfl, k, e⟩
  case answer l y =>
    refine .ite (fun c => (o _ _ _ _ _ e).bind ?_) fun _ => no _
    rintro ⟨sm, s⟩ ⟨_, s'⟩ ⟨rfl, e⟩
    exact .ite (fun c' => .map ((w.answers _ _ _ _ _ _ _ _ c.2.1 c.2.2 c' e).mono fun _ _ a => ⟨congrArg _ a.1, rfl, k, a.2⟩))
      fun _ => .pure ⟨rfl, rfl, k, e⟩
/-- A whole run against both fronts. -/
theorem Twin.run {up : (y : Q₀) → Prog Q R (R₀ y)} {up' : (y : Q₀) → Prog Q' R' (R₀ y)} (u₀ : ∀ y, Relayed h h' Rel (up y) (up' y))
    {α : Type} (B : Prog ((Q₀ ⊕ G.Hash) ⊕ G.Ask ρ) (Two (Two R₀ Hash.Ans) fun _ => G.Answer ρ) α) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1.1 = r'.2.1.1 ∧ Seated D r.2.1.1 ∧ Rel (r.2.1.2, r.2.2) (r'.2.1.2, r'.2.2)) 1 0
      (lawWith (under h (Engine.front up oracle (fun y => pure (H y)) pk side)) B ((m, x), s))
      (lawWith (under h' (Engine.front up' oracle' (fun y => pure (H y)) pk side')) B ((m, x'), s')) := by
  refine Pair.run (I := fun (a : (G.Mem ρ × τ) × σ) (b : (G.Mem ρ × τ') × σ') => a.1.1 = b.1.1 ∧ Seated D a.1.1 ∧
    Rel (a.1.2, a.2) (b.1.2, b.2)) ?_ B ⟨rfl, k, e⟩
  rintro y ⟨⟨m, x⟩, s⟩ ⟨⟨_, x'⟩, s'⟩ ⟨rfl, k, e⟩
  exact .map (w.front k e pk o H u₀ y)
end ExactSeeds.Robust.Proof
