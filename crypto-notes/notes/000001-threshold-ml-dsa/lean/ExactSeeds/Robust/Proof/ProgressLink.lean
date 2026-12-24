import ExactSeeds.Robust.Proof.ProgressLogic
/-! Progress: the coordinator and the faulty parties as a program with plans, and its paths. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)

section Planner
variable (X : Setup) (E : Rho → Mat) (A : X.G.Cheaters X.ρ) (known : X.G.Streams) (key : X.G.H → X.G.Wires)
  (next : List X.G.Report → X.G.Job X.ρ) (runs : ℕ)
/-- The links of the coordinator to the game and to the faulty parties. -/
def links : (q : (((World.plain X.H E).Q ⊕ X.G.Hash) ⊕ X.G.Ask X.ρ) ⊕ X.G.Cue X.ρ) → A.σ → Planner X
    (Two (Two (Two (World.plain X.H E).R Hash.Ans) fun _ => X.G.Answer X.ρ) (fun _ => X.G.H → X.G.Answer X.ρ) q × A.σ)
  | .inl z, s => (·, s) <$> call (R := Two (In.Ans X) fun _ => Unit) (.inl z)
  | .inr q, s => (A.act q s).via fun z => call (R := Two (In.Ans X) fun _ => Unit) (.inl (.inl (.inr z)))
/-- The coordinator and the faulty parties, with a plan before each job. -/
def planner : Planner X (List X.G.Report) := do
  let s ← (Engine.tell X.H E (.fix known key)).serve (links X E A) A.start
  (·.1.1) <$> (List.range runs).foldlM (fun (z : (List X.G.Report × X.Mem) × A.σ) _ => do
    let _ ← call (R := Two (In.Ans X) fun _ => Unit) (.inr (planOf known key (next z.1.1)))
    (fun y => ((z.1.1 ++ [y.1.1], y.1.2), y.2)) <$> (serve X.H E X.pk z.1.2 (next z.1.1)).serve (links X E A) z.2) (([], Mem.start _ _), s.2)
/-- Calls pass on, and plans are dropped. -/
def drop : (x : X.In ⊕ Plan X) → X.Caller (Two (In.Ans X) (fun _ => Unit) x)
  | .inl z => call (R := In.Ans X) z
  | .inr _ => pure ()
theorem watch_forget {α : Type} (B : Planner X α) (L : Trace X) : Prod.fst <$> B.serve (watch X) L = B.via (drop X) := by
  induction B generalizing L with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b L)
  | ask x k ih =>
    rcases x with (z | q) | p
    · exact congrArg (Prog.ask (.inl z)) (funext fun y => ih y L)
    · exact congrArg (Prog.ask (.inr q)) (funext fun y => ih y _)
    · exact ih () _
theorem serve_fold {Q Q' σ τ ι : Type} {R : Q → Type} {R' : Q' → Type} (K : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : τ → Prog Q R τ)
    (l : List ι) (t : τ) (s : σ) :
    (l.foldlM (fun t _ => f t) t).serve K s = l.foldlM (fun (z : τ × σ) _ => (f z.1).serve K z.2) (t, s) := by
  induction l generalizing t s with
  | nil => rfl
  | cons i l ih => simp only [List.foldlM_cons, serve_seq, ih]
theorem via_fold {Q Q' τ ι : Type} {R : Q → Type} {R' : Q' → Type} (K : (x : Q) → Prog Q' R' (R x)) (f : τ → Prog Q R τ)
    (l : List ι) (t : τ) : (l.foldlM (fun t _ => f t) t).via K = l.foldlM (fun t _ => (f t).via K) t := by
  induction l generalizing t with
  | nil => rfl
  | cons i l ih => simp only [List.foldlM_cons, via_bind, ih]
theorem planner_forget : Prod.fst <$> traced X (planner X E A known key next runs) = beside X.H E A (chair X.H E X.pk known key next runs) := by
  obtain ⟨K, e, eK⟩ : ∃ K, beside X.H E A (chair X.H E X.pk known key next runs) =
      Prod.fst <$> (chair X.H E X.pk known key next runs).serve K A.start ∧ (fun x s => (links X E A x s).via (drop X)) = K := by
    refine ⟨_, rfl, funext₂ fun x s => ?_⟩
    rcases x with z | q
    · rfl
    · exact via_via ..
  rw [traced, watch_forget, e, planner, chair]
  simp only [via_bind, via_map, via_fold, via_serve, serve_seq, serve_map, serve_fold, eK, via_call, drop, pure_bind, map_bind, Functor.map_map]
  rfl
end Planner

/-- A run of positive chance over the oracle is a path on each table that holds the last one. -/
theorem path_of_law {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) {T T' : Tab V} {a : α}
    (h : (a, T') ∈ (lawWith (ro ν) p T).support) : (∀ z y, T z = some y → T' z = some y) ∧
      ∀ T'' : Tab V, (∀ z y, T' z = some y → T'' z = some y) → Path T'' p a := by
  induction p generalizing T with
  | ret b =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_lawWith_pure.1 h)
    exact ⟨fun _ _ => id, fun _ _ => rfl⟩
  | draw l k ih =>
    obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact ⟨(ih b h).1, fun T'' e => ⟨b, (ih b h).2 T'' e⟩⟩
  | ask z k ih =>
    obtain ⟨r, hr, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    have : r.2 z = some r.1 ∧ ∀ z y, T z = some y → r.2 z = some y := by
      rcases e : T z with _ | v
      · rw [ro_none ν e] at hr
        obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        refine ⟨by simp, fun z' y e' => ?_⟩
        have q : z' ≠ z := by
          rintro rfl
          rw [e] at e'
          cases e'
        simp [update_of_ne q, e']
      · rw [ro_some ν e] at hr
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨e, fun _ _ => id⟩
    exact ⟨fun z y e => (ih _ h).1 z y (this.2 z y e), fun T'' e => ⟨r.1, e _ _ ((ih _ h).1 _ _ this.1), (ih _ h).2 T'' e⟩⟩

variable {Y : Scene} {α : Type}
/-- The answers to the calls of a program with plans. -/
def planStep : (q : Y.X.In ⊕ Plan Y.X) → Desk Y → Two (In.Ans Y.X) (fun _ => Unit) q → Desk Y → Prop
  | .inl (.inl (.inl _)), _, _, _ => False
  | .inl (.inl (.inr z)), w, y, w' => Y.T z = some y ∧ w' = w
  | .inl (.inr x), w, y, w' => Asks x w y w'
  | .inr p, w, _, w' => w' = w.planned p
theorem note_drawn {X : Setup} (L : Trace X) (x y) : L.drawn <:+ (L.note x y).drawn := by
  unfold Trace.note
  split <;> first | exact List.suffix_refl _ | exact List.suffix_cons ..
theorem rel_of_path (B : Planner Y.X α) {w w' : Desk Y} {a : α}
    (h : Path Y.T ((B.serve (watch Y.X) w.L).serve (real Y.X Y.μ) (w.m, w.st, w.tl)) ((a, w'.L), w'.m, w'.st, w'.tl)) :
    w.L.drawn <:+ w'.L.drawn ∧ (w'.L.drawn <:+ Y.drawn → Rel planStep B w a w') := by
  induction B generalizing w with
  | ret b =>
    obtain ⟨m, st, tl, L⟩ := w
    obtain ⟨m', st', tl', L'⟩ := w'
    cases (show ((a, L'), m', st', tl') = ((b, L), m, st, tl) from h)
    exact ⟨List.suffix_refl _, fun _ => ⟨rfl, rfl⟩⟩
  | draw l k ih =>
    obtain ⟨b, h⟩ := h
    exact ⟨(ih b h).1, fun d => ⟨b, (ih b h).2 d⟩⟩
  | ask x k ih =>
    rcases x with ((e | z) | q) | p
    · exact e.elim
    · obtain ⟨y, e, h⟩ := h
      exact ⟨(ih y h).1, fun d => ⟨y, w, ⟨e, rfl⟩, (ih y h).2 d⟩⟩
    · obtain ⟨⟨y, m, st, tl⟩, h₁, h₂⟩ := (path_bind (p := real Y.X Y.μ (.inr q) (w.m, w.st, w.tl))
        (f := fun r => ((k r.1).serve (watch Y.X) (w.L.note q r.1)).serve (real Y.X Y.μ) r.2)).1 h
      obtain ⟨i₁, i₂⟩ := ih y (w := ⟨m, st, tl, w.L.note q y⟩) h₂
      exact ⟨(note_drawn ..).trans i₁, fun d => ⟨y, ⟨m, st, tl, w.L.note q y⟩, ⟨h₁, rfl, i₁.trans d⟩, i₂ d⟩⟩
    · obtain ⟨i₁, i₂⟩ := ih () (w := w.planned p) h
      exact ⟨i₁, fun d => ⟨(), _, rfl, i₂ d⟩⟩
theorem rel_hashes (p : Prog Y.G.Hash Hash.Ans α) {w w' : Desk Y} {a : α}
    (h : Rel planStep (p.via fun z => call (R := Two (In.Ans Y.X) fun _ => Unit) (.inl (.inl (.inr z)))) w a w') : w' = w := by
  induction p generalizing w with
  | ret b => exact h.2
  | draw l k ih => exact let ⟨b, h⟩ := h; ih b h
  | ask z k ih => exact let ⟨y, _, ⟨_, e⟩, h⟩ := h; (ih y h).trans e
theorem runs_of_rel (A : Y.G.Cheaters Y.ρ) (P : Chair Y α) {w w' : Desk Y} {s : A.σ} {a : α × A.σ}
    (h : Rel planStep (P.serve (links Y.X Y.E A) s) w a w') : Runs P w a.1 w' := by
  induction P generalizing w s with
  | ret b => exact ⟨congrArg Prod.fst h.1, h.2⟩
  | draw l k ih => exact let ⟨b, h⟩ := h; ⟨b, ih b h⟩
  | ask x k ih =>
    rcases x with ((e | z) | q) | q
    · exact e.elim
    · exact let ⟨y, w₁, e, h⟩ := h; ⟨y, w₁, e, ih y h⟩
    · exact let ⟨y, w₁, e, h⟩ := h; ⟨y, w₁, e, ih y h⟩
    · obtain ⟨r, w₁, h₁, h₂⟩ := (rel_bind (p := links Y.X Y.E A (.inr q) s) (f := fun r => (k r.1).serve (links Y.X Y.E A) r.2)).1 h
      exact ⟨r.1, w₁, rel_hashes _ h₁, ih _ h₂⟩
theorem serving_of_rel (A : Y.G.Cheaters Y.ρ) (next : List Y.G.Report → Y.G.Job Y.ρ) (l : List ℕ) {w w' : Desk Y} {z z'}
    (h : Rel planStep (l.foldlM (fun (z : (List Y.G.Report × Y.X.Mem) × A.σ) _ => do
      let _ ← call (R := Two (In.Ans Y.X) fun _ => Unit) (.inr (planOf Y.known Y.key (next z.1.1)))
      (fun y => ((z.1.1 ++ [y.1.1], y.1.2), y.2)) <$> (serve Y.H Y.E Y.X.pk z.1.2 (next z.1.1)).serve (links Y.X Y.E A) z.2) z) w z' w') :
    Serving next l.length z.1 w z'.1 w' := by
  induction l generalizing w z with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    exact .done ..
  | cons i l ih =>
    obtain ⟨z₁, w₁, h₁, h₂⟩ := rel_bind.1 h
    obtain ⟨_, w₀, e, h₄⟩ := h₁
    obtain rfl : w₀ = _ := e
    obtain ⟨y, w₂, h₃, e₁, e₂⟩ := (rel_bind (f := fun y : (Y.G.Report × Y.X.Mem) × A.σ => pure ((z.1.1 ++ [y.1.1], y.1.2), y.2))).1 h₄
    subst e₁ e₂
    exact .more (runs_of_rel A _ h₃) (ih h₂)
/-- A run of positive chance is a path of the coordinator on the last table. -/
theorem link (Y : Scene) (A : Y.G.Cheaters Y.ρ) (next : List Y.G.Report → Y.G.Job Y.ρ) (runs : ℕ) {l : List Y.G.Report} {w : Desk Y}
    (h : (((l, w.L), w.m, w.st, w.tl), Y.T) ∈ (lawWith (ro Y.G.uniform)
      ((traced Y.X (planner Y.X Y.E A Y.known Y.key next runs)).serve (real Y.X Y.μ) (realStart Y.X)) fun _ => none).support)
    (d : w.L.drawn = Y.drawn) :
    ∃ y w₀ m, Asks (.fix Y.known Y.key) Desk.start y w₀ ∧ Serving next runs ([], Mem.start _ _) w₀ (l, m) w := by
  have r := (rel_of_path (w := Desk.start) _ ((path_of_law _ _ h).2 Y.T fun _ _ => id)).2 (d ▸ List.suffix_refl _)
  obtain ⟨y, w₀, h₁, h₂⟩ := rel_bind.1 r
  obtain ⟨z, w₁, h₃, e₁, e₂⟩ := rel_bind.1 h₂
  subst e₂
  have s := serving_of_rel A next _ h₃
  rw [List.length_range] at s
  exact ⟨y.1, w₀, z.1.2, runs_tell.1 (runs_of_rel A _ h₁), (show l = z.1.1 from e₁) ▸ s⟩
end ExactSeeds.Robust.Proof.Progress
