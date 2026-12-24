import MoulinMajority.Sealed.Adaptive.Witness.Kept
/-! # Falls, copies and End between the turns -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} {V α β : Type} {D : Form G V} {o : Tables G} {z z' z'' : Both D} {i j : Party G} {n p : ℕ} {t : Task G} {E : Finset (Party G)}
  {r : Request (types G V)} {w₀ : Config (layered D)} {s : Store G × Desk G V} {b : Proc G} {T : Times G}

/-- The process takes End. -/
def Stoppable (b : Proc G) : Prop := b.live ∧ b.waits ∧ ¬ ((b.memory.phases 0).isSome ∨ commits b.memory) ∧ b.depth ≠ 0
/-- Its sealed disclosure. -/
def shut (o : Tables G) (s : Store G) (i : Party G) (b : Proc G) : Closed :=
  eval o (Want.real i s.2.1 s.2.2 (.close .failed b.rid b.t.parties true (eval o ((disclosed b i).via (Want.real i s.2.1 s.2.2)))))
theorem stop_eq (h : s.2.procs p = some b) (hb : Stoppable b) : stepAt D o s i (.inr (.give p .stop)) =
    ((.sealed (shut o s.1 i b), some (b.t, b.rid, b.age)), { s.2 with procs := update s.2.procs p (some { b with live := false, age := b.age + 1 }) }) := by
  have e : eval (fun y => eval o (Want.real i s.1.2.1 s.1.2.2 y)) (b.take i D s.1.1 s.2.armed .stop) = some (.sealed (shut o s.1 i b), { b with live := false }) := by
    rw [Proc.take, if_neg (by simp [hb.1]), if_pos hb.2.1, Proc.stop, if_neg hb.2.2.1, shut, eval_via, disclosed, eval_bind, eval_bind, eval_bind, eval_bind, eval_bind]
    rfl
  rw [stepAt, eval_via, Desk.step, h]
  dsimp only
  rw [eval_bind, e]
  exact congrArg₂ (fun x y => ((_, x), ({ s.2 with procs := update s.2.procs p (some { b with live := false, age := y }) } : Desk G V))) (if_neg hb.2.2.2) (if_neg hb.2.2.2)
theorem give_off (x) : (stepAt D o s i (.inr (.give p x))).2.armed = s.2.armed ∧ (∀ q ≠ p, (stepAt D o s i (.inr (.give p x))).2.procs q = s.2.procs q) ∧
    (s.2.procs p = none → stepAt D o s i (.inr (.give p x)) = ((.nothing, none), s.2)) := by
  rcases give_cases (D := D) (o := o) (s := s) (i := i) (p := p) x with e | ⟨a, w, b, ha, -, -, e⟩ <;> rw [e]
  exacts [⟨rfl, fun _ _ => rfl, fun _ => rfl⟩, ⟨rfl, fun _ u => update_of_ne u .., fun u => by rw [u] at ha; cases ha⟩]
/-- Machine i has rested. -/
def Rests (i : Party G) (z z' : Both D) : Prop := Later z z' ∧ z'.held i = z.held i ∧ (z'.d i).isSome = (z.d i).isSome
/-- Programs that each move one machine. -/
theorem runs_apart {n} (e : Fin n → Party G) (inj : Injective e) (f : Fin n → Net D α) {I : Both D → Prop} {L : Party G → α → Both D → Both D → Prop}
    (step : ∀ j z, I z → ∃ a z', runs o (f j) z = (a, z') ∧ I z' ∧ Later z z' ∧ (∀ i ≠ e j, Rests i z z') ∧ L (e j) a z z')
    (pre : ∀ i a z₀ z z', Rests i z₀ z → L i a z z' → L i a z₀ z') (post : ∀ i a z z' z'', L i a z z' → Rests i z' z'' → L i a z z'') (z : Both D) (h : I z) :
    ∃ v z', runs o (each n f) z = (v, z') ∧ I z' ∧ Later z z' ∧ (∀ j, L (e j) (v j) z z') ∧ ∀ i, (∀ j, e j ≠ i) → Rests i z z' := by
  induction n generalizing z with
  | zero => exact ⟨Fin.elim0, z, Prod.ext (Subsingleton.elim _ _) rfl, h, .refl z, nofun, fun _ _ => ⟨.refl z, rfl, rfl⟩⟩
  | succ n ih =>
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun u => Fin.succ_ne_zero j (inj u)
    obtain ⟨a, z₁, r₁, i₁, l₁, off₁, loc⟩ := step 0 z h
    obtain ⟨v, z', r, i', lt, locs, off⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) (fun j => f j.succ) (fun j => step j.succ) z₁ i₁
    refine ⟨Fin.cons a v, z', by rw [each_succ, runs_then o r₁, runs_then o r, runs_pure], i', l₁.trans lt, fun j => ?_, fun i u => ?_⟩
    · exact Fin.cases (post _ _ _ _ _ loc (off _ ne)) (fun j => pre _ _ _ _ _ (off₁ _ (ne j)) (locs j)) j
    · obtain ⟨a₁, a₂, a₃⟩ := off₁ i (u 0).symm
      obtain ⟨b₁, b₂, b₃⟩ := off i fun j => u j.succ
      exact ⟨a₁.trans b₁, b₂.trans a₂, b₃.trans a₃⟩
theorem rests_after {run x} (h : j ≠ i) : Rests j z (z.after o i run x) := ⟨later_after, by rw [held_after, if_neg h], taken_after⟩
theorem Rests.trans (h : Rests i z z') (h' : Rests i z' z'') : Rests i z z'' := ⟨h.1.trans h'.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩
theorem Kept.tell (k : Kept t E r w₀ z) (x) : runs o (tell D i 0 (.inr x)) z = ((stepAt D o (z.held i) i (.inr x)).1.1, z.after o i 0 (.inr x)) :=
  runs_tell fun u => ⟨fun v => u ((k.fell i).1 v), nofun⟩
/-- What the moves before turn n do to machine i. -/
structure Loc (T : Times G) (n : ℕ) (i : Party G) (z z' : Both D) : Prop where
  same : (z'.held i).1 = (z.held i).1 ∧ (z'.held i).2.armed = (z.held i).2.armed ∧ (z'.held i).2.procs 0 = (z.held i).2.procs 0
  taken : (z'.d i).isSome ↔ (z.d i).isSome ∨ T.fall i = some n
  shown : T.fall i = some n → ¬ (z.d i).isSome → z'.w.state i = z.held i
  early : n < 2 → (z.held i).2.procs 1 = none → (z'.held i).2.procs 1 = none
  twin : T.fall i = none → ¬ (z.d i).isSome → ∀ b, Stoppable b →
    (if n = 2 ∧ i ∈ T.copied then (z.held i).2.procs 1 = none ∧ (z.held i).2.procs 0 = some b else (z.held i).2.procs 1 = some b) →
    if T.stop i = some n then ∃ y, .step i 0 (.inr (.give 1 .stop)) (.sealed y, some (b.t, b.rid, b.age)) [] ∈ z'.w.log.events else (z'.held i).2.procs 1 = some b
theorem before_one (k : Kept t T.copied r w₀ z) : ∃ a z', runs o (do
      if T.fall i = some n then discard (fall D i)
      if n = 2 ∧ i ∈ T.copied then discard (tell D i 0 (.inr (.copy 0 1)))
      if T.stop i = some n then discard (tell D i 0 (.inr (.give 1 .stop)))) z = (a, z') ∧ Kept t T.copied r w₀ z' ∧ Later z z' ∧ (∀ j ≠ i, Rests j z z') ∧
    ((T.fall i = some n → ¬ (z.d i).isSome) → Loc T n i z z') := by
  obtain ⟨z₁, k₁, l₁, off₁, h₁, t₁, s₁, e₁⟩ : ∃ z₁, Kept t T.copied r w₀ z₁ ∧ Later z z₁ ∧ (∀ j ≠ i, Rests j z z₁) ∧ z₁.held i = z.held i ∧
      ((z₁.d i).isSome ↔ (z.d i).isSome ∨ T.fall i = some n) ∧ (T.fall i = some n → ¬ (z.d i).isSome → z₁.w.state i = z.held i) ∧
      ∀ q : Unit → Net D Unit, runs o (if T.fall i = some n then discard (fall D i) >>= q else q ()) z = runs o (q ()) z₁ := by
    by_cases u : T.fall i = some n
    swap
    · exact ⟨z, k, .refl z, fun _ _ => ⟨.refl z, rfl, rfl⟩, rfl, by simp [u], fun v => absurd v u, fun _ => by rw [if_neg u]⟩
    by_cases v : (z.d i).isSome
    · refine ⟨z, k, .refl z, fun _ _ => ⟨.refl z, rfl, rfl⟩, rfl, by simp [v], fun _ x => absurd v x, fun q => ?_⟩
      rw [if_pos u]; exact runs_then o (runs_then o (runs_fallen ((k.fell i).2 v)))
    · refine ⟨z.fell i, k.fall v, later_fell, fun j x => ⟨later_fell, held_fell v, by simp only [Both.fell, update_of_ne x]⟩, held_fell v, by simp [u, Both.fell],
        fun _ _ => (held_none v).symm, fun q => ?_⟩
      rw [if_pos u]; exact runs_then o (runs_then o (runs_fall fun x => v ((k.fell i).1 x)))
  obtain ⟨z₂, k₂, l₂, off₂, t₂, h₂, e₂⟩ : ∃ z₂, Kept t T.copied r w₀ z₂ ∧ Later z₁ z₂ ∧ (∀ j ≠ i, Rests j z₁ z₂) ∧ (z₂.d i).isSome = (z₁.d i).isSome ∧
      (z₂.held i = if (n = 2 ∧ i ∈ T.copied) ∧ (z.held i).2.procs 1 = none then ((z.held i).1, { (z.held i).2 with procs := update (z.held i).2.procs 1 ((z.held i).2.procs 0) })
        else z.held i) ∧ ∀ q : Unit → Net D Unit, runs o (if n = 2 ∧ i ∈ T.copied then discard (tell D i 0 (.inr (.copy 0 1))) >>= q else q ()) z₁ = runs o (q ()) z₂ := by
    by_cases u : n = 2 ∧ i ∈ T.copied
    swap
    · exact ⟨z₁, k₁, .refl _, fun _ _ => ⟨.refl _, rfl, rfl⟩, rfl, by rw [if_neg fun v => u v.1, h₁], fun _ => by rw [if_neg u]⟩
    refine ⟨z₁.after o i 0 (.inr (.copy 0 1)), k₁.after ⟨u.2, one_ne_zero⟩, later_after, fun _ => rests_after, taken_after, ?_,
      fun q => by rw [if_pos u]; exact runs_then o (runs_then o (k₁.tell _))⟩
    rw [held_after, if_pos rfl, copy_eq, h₁]; simp only [u, true_and]; split_ifs <;> rfl
  have same : (z₂.held i).1 = (z.held i).1 ∧ (z₂.held i).2.armed = (z.held i).2.armed ∧ (z₂.held i).2.procs 0 = (z.held i).2.procs 0 := by
    rw [h₂]; split_ifs
    exacts [⟨rfl, rfl, by simp⟩, ⟨rfl, rfl, rfl⟩]
  have one {b} (m : if n = 2 ∧ i ∈ T.copied then (z.held i).2.procs 1 = none ∧ (z.held i).2.procs 0 = some b else (z.held i).2.procs 1 = some b) :
      (z₂.held i).2.procs 1 = some b := by
    rw [h₂]
    by_cases u : n = 2 ∧ i ∈ T.copied
    · rw [if_pos u] at m; rw [if_pos ⟨u, m.1⟩]; simpa using m.2
    · rw [if_neg u] at m; rwa [if_neg fun v => u v.1]
  have early (u : n < 2) : z₂.held i = z.held i := by rw [h₂, if_neg (by omega)]
  have shown (x y) : z₂.w.state i = z.held i := (l₂.frozen i (t₁.2 (.inr x))).1.trans (s₁ x y)
  by_cases u : T.stop i = some n
  · have g := give_off (D := D) (o := o) (s := z₂.held i) (i := i) (p := 1) .stop
    refine ⟨(), z₂.after o i 0 (.inr (.give 1 .stop)), (e₁ _).trans ((e₂ _).trans (by rw [if_pos u]; exact runs_then o (k₂.tell _))), k₂.after trivial,
      l₁.trans (l₂.trans later_after), fun j x => (off₁ j x).trans ((off₂ j x).trans (rests_after x)), fun _ => ⟨?_, by rw [taken_after, t₂, t₁],
      fun x y => (later_after.frozen i (t₂ ▸ t₁.2 (.inr x))).1.trans (shown x y), fun x y => ?_, fun x y b s m => ?_⟩⟩
    · rw [held_after, if_pos rfl]; exact ⟨same.1, g.1.trans same.2.1, (g.2.1 0 zero_ne_one).trans same.2.2⟩
    · rw [held_after, if_pos rfl, g.2.2 (early x ▸ y), early x]; exact y
    · rw [if_pos u, events_after, if_neg (by rw [t₂, t₁]; simp [x, y]), stop_eq (one m) s]; exact ⟨_, .head _⟩
  · exact ⟨(), z₂, (e₁ _).trans ((e₂ _).trans (by rw [if_neg u]; rfl)), k₂, l₁.trans l₂, fun j x => (off₁ j x).trans (off₂ j x), fun _ => ⟨same, by rw [t₂, t₁], shown,
      fun x y => early x ▸ y, fun _ _ b _ m => by rw [if_neg u]; exact one m⟩⟩
theorem before_runs (k : Kept t T.copied r w₀ z) (h : ∀ i, T.fall i = some n → ¬ (z.d i).isSome) :
    ∃ v z', runs o (before D T n) z = (v, z') ∧ Kept t T.copied r w₀ z' ∧ Later z z' ∧ ∀ i, Loc T n i z z' := by
  obtain ⟨v, z', a, b, c, d, -⟩ := runs_apart (o := o) id injective_id (fun i => do
      if T.fall i = some n then discard (fall D i)
      if n = 2 ∧ i ∈ T.copied then discard (tell D i 0 (.inr (.copy 0 1)))
      if T.stop i = some n then discard (tell D i 0 (.inr (.give 1 .stop)))) (I := fun y => Kept t T.copied r w₀ y)
    (L := fun i (_ : Unit) z z' => (T.fall i = some n → ¬ (z.d i).isSome) → Loc T n i z z') (fun i z k => before_one k)
    (fun i _ z₀ z z' u l v => by
      obtain ⟨a, b, c, d, e⟩ := l (u.2.2 ▸ v)
      rw [u.2.1] at a c d e; rw [u.2.2] at b c e; exact ⟨a, b, c, d, e⟩)
    (fun i _ z z' z'' l u v => by
      obtain ⟨a, b, c, d, e⟩ := l v
      refine ⟨u.2.1 ▸ a, u.2.2 ▸ b, fun x y => (u.1.frozen i (b.2 (.inr x))).1.trans (c x y), u.2.1 ▸ d, fun x y b s m => ?_⟩
      have := e x y b s m
      split_ifs at this ⊢
      exacts [this.imp fun _ m => u.1.events.subset m, u.2.1 ▸ this]) z k
  exact ⟨v, z', a, b, c, fun i => d i (h i)⟩
end MoulinMajority.Adaptive.Sealed.Witness
