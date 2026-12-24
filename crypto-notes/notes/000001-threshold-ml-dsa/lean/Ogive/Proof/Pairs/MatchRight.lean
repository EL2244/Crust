import Ogive.Proof.Pairs.MatchBase
import Ogive.Proof.Shared.EvalPairs
/-! # Values of the front's code at fixed cells, and quiet code on names -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α β σ ι : Type} (A : Mat) (s : Pair) (c : Cells slots Γ) (t : Shade slots Γ) (κ : Named.Deep slots Γ)

/-! ## The right run -/
theorem evR_bind (q : Named.Below slots Γ α) (f : α → Named.Below slots Γ β) : evR A s c (q >>= f) κ = evR A s c (f (evR A s c q κ).1) (evR A s c q κ).2 := by
  unfold evR; rw [bind_eq, Law.serve_bind, ← bind_eq, eval_bind]
section
variable (x : Named.Code slots Γ α)
@[simp] theorem evR_pure (a : α) : evR A s c ((pure a : Named.Code slots Γ α) t) κ = ((a, t), κ) := rfl
@[simp] theorem evR_codeBind (f : α → Named.Code slots Γ β) :
    evR A s c ((x >>= f) t) κ = evR A s c (f (evR A s c (x t) κ).1.1 (evR A s c (x t) κ).1.2) (evR A s c (x t) κ).2 := evR_bind ..
@[simp] theorem evR_map (j : α → β) : evR A s c ((j <$> x) t) κ = ((j (evR A s c (x t) κ).1.1, (evR A s c (x t) κ).1.2), (evR A s c (x t) κ).2) := evR_bind ..
@[simp] theorem evR_discard : evR A s c (discard x t) κ = (((), (evR A s c (x t) κ).1.2), (evR A s c (x t) κ).2) := evR_bind ..
@[simp] theorem evR_get : evR A s c ((get : Named.Code slots Γ _) t) κ = ((t, t), κ) := rfl
@[simp] theorem evR_modify (j) : evR A s c ((modify j : Named.Code slots Γ _) t) κ = (((), j t), κ) := rfl
theorem evR_low (y : Named.Low slots Γ) : evR (β := no_index (y.Reply × _)) A s c (Named.low y t) κ =
    (((eval c (Named.host A s y κ)).1, t), (eval c (Named.host A s y κ)).2) := eval_bind c (Named.host A s y κ) _
@[simp] theorem evR_cell (z : Cell slots Γ) : evR (β := no_index (z.Ans × _)) A s c (Named.low (.cell z) t) κ = ((c z, t), κ.1, z :: κ.2) := rfl
@[simp] theorem evR_write (y v) : evR A s c (Named.write y v t) κ = (((), { t with table := update t.table (.inl y) (some v) }), κ) := rfl
theorem evR_ite (p : Prop) [Decidable p] (y : Named.Code slots Γ α) : evR A s c ((if p then x else y) t) κ = if p then evR A s c (x t) κ else evR A s c (y t) κ := by
  split_ifs <;> rfl
theorem evR_elim (o : Option β) (y : β → Named.Code slots Γ α) : evR A s c ((o.elim x y) t) κ = o.elim (evR A s c (x t) κ) fun b => evR A s c (y b t) κ := by
  cases o <;> rfl
end
section
variable (x : OptionT (Named.Code slots Γ) α)
theorem evR_stepBind (f : α → OptionT (Named.Code slots Γ) β) : evR A s c ((x >>= f).run t) κ = (evR A s c (x.run t) κ).1.1.elim
    ((none, (evR A s c (x.run t) κ).1.2), (evR A s c (x.run t) κ).2) fun a => evR A s c ((f a).run (evR A s c (x.run t) κ).1.2) (evR A s c (x.run t) κ).2 := by
  refine (evR_bind A s c κ (x.run t) _).trans ?_
  rcases evR A s c (x.run t) κ with ⟨⟨_ | a, t'⟩, κ'⟩ <;> rfl
@[simp] theorem evR_stepPure (a : α) : evR A s c ((pure a : OptionT (Named.Code slots Γ) α).run t) κ = ((some a, t), κ) := rfl
@[simp] theorem evR_stepFail : evR A s c ((failure : OptionT (Named.Code slots Γ) α).run t) κ = ((none, t), κ) := rfl
@[simp] theorem evR_stepNeed (o : Option α) : evR A s c ((need o : OptionT (Named.Code slots Γ) α).run t) κ = ((o, t), κ) := rfl
@[simp] theorem evR_stepTest (p : Prop) : evR A s c ((test p : OptionT (Named.Code slots Γ) Unit).run t) κ = ((if p then some () else none, t), κ) := rfl
@[simp] theorem evR_stepLift (y : Named.Code slots Γ α) :
    evR A s c ((OptionT.lift y).run t) κ = ((some (evR A s c (y t) κ).1.1, (evR A s c (y t) κ).1.2), (evR A s c (y t) κ).2) := evR_bind ..
@[simp] theorem evR_stepMk (y : Named.Code slots Γ (Option α)) : evR A s c ((OptionT.mk y).run t) κ = evR A s c (y t) κ := rfl
@[simp] theorem evR_orElse (u : σ) (y : OptionT (Named.Code slots Γ) (α × σ)) : evR A s c (orElse u y t) κ =
    (((evR A s c (y.run t) κ).1.1.elim (none, u) fun r => (some r.1, r.2), (evR A s c (y.run t) κ).1.2), (evR A s c (y.run t) κ).2) := evR_bind ..
end
/-- The front's code draws nothing, from any shadow. -/
def Firm (x : Named.Code slots Γ α) : Prop := ∀ t, NoDraw (x t)
namespace Firm
variable {x y : Named.Code slots Γ α}
theorem pure (a : α) : Firm (Pure.pure a : Named.Code slots Γ α) := fun _ => trivial
theorem bind {f : α → Named.Code slots Γ β} (h : Firm x) (h' : ∀ a, Firm (f a)) : Firm (x >>= f) := fun t => noDraw_bind (h t) fun r => h' r.1 r.2
theorem map (j : α → β) (h : Firm x) : Firm (j <$> x) := fun t => noDraw_bind (h t) fun _ => trivial
theorem discard (h : Firm x) : Firm (Functor.discard x) := fun t => noDraw_bind (h t) fun _ => trivial
theorem get : Firm (MonadState.get : Named.Code slots Γ _) := fun _ => trivial
theorem modify (j) : Firm (_root_.modify j : Named.Code slots Γ _) := fun _ => trivial
theorem low (z : Named.Low slots Γ) : Firm (Named.low z) := fun _ _ => trivial
theorem write (z v) : Firm (Named.write (slots := slots) (Γ := Γ) z v) := fun _ => trivial
theorem ite {p : Prop} [Decidable p] (h : Firm x) (h' : Firm y) : Firm (if p then x else y) := by split_ifs <;> assumption
theorem elim {o : Option β} {f : β → Named.Code slots Γ α} (h : Firm x) (h' : ∀ b, Firm (f b)) : Firm (o.elim x f) := by cases o; exacts [h, h' _]
theorem each {n : ℕ} {f : Fin n → Named.Code slots Γ α} (h : ∀ i, Firm (f i)) : Firm (Common.each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure _
theorem look (z : Ora slots Γ) : Firm (Named.look z) := by
  rcases z with y | z
  exacts [low _, get.bind fun _ => elim ((low _).bind fun _ => (modify _).bind fun _ => pure _) fun _ => pure _]
theorem run {p : Pairs.Code slots Γ α} (h : NoDraw p) : Firm (Named.run p) := fun t => noDraw_serve h (fun z s => look z s) t
theorem optionBind {x : OptionT (Named.Code slots Γ) α} {f : α → OptionT (Named.Code slots Γ) β} (h : Firm x.run) (h' : ∀ a, Firm (f a).run) :
    Firm (x >>= f).run := fun t => noDraw_bind (h t) fun | (some a, t') => h' a t' | (none, _) => trivial
theorem lift (h : Firm x) : Firm (OptionT.lift x).run := h.bind fun _ => pure _
theorem need (o : Option α) : Firm (Ogive.need o : OptionT (Named.Code slots Γ) α).run := pure _
theorem test (p : Prop) : Firm (Ogive.test p : OptionT (Named.Code slots Γ) Unit).run := pure _
theorem orElse {u : σ} {x : OptionT (Named.Code slots Γ) (α × σ)} (h : Firm x.run) : Firm (Ogive.orElse u x) := h.map _
end Firm

/-! ## The table of the front -/
/-- A point that may be written: a commitment of a party of B, or a shift. -/
def Writes : Ora slots Γ → Prop | .inr (.inl (.commit _ _ _ i _)) => InB i | .inr (.inl (.shift ..)) => True | _ => False
/-- The table of the front against the written values T. -/
structure Tabs (T : Written slots Γ) (t : Shade slots Γ) : Prop where
  some : ∀ z y, t.table z = some y → y = shown c T (.inr z)
  none : ∀ z, t.table z = none → T (.inr z) = none
  kind : ∀ z, ¬ Writes z → T z = Option.none
variable {T : Written slots Γ}
theorem Tabs.grown {t} (h : Tabs c T t) (l) : Tabs c T (grown (shown c T) t l) :=
  ⟨fun z y e => by rw [grown_table] at e; split_ifs at e; exacts [(Option.some.inj e).symm, h.some z y e],
    fun z e => by rw [grown_table] at e; split_ifs at e; exact h.none z e, h.kind⟩
theorem Tabs.shown_eq {t} (h : Tabs c T t) {z} (n : ¬ Writes z) : shown c T z = base c z := by rw [shown, h.kind z n]; rfl
theorem not_writes {z : Ora slots Γ} (h : Unwritten z) : ¬ Writes z := by
  rcases z with y | x | x
  · exact id
  · cases x <;> first | exact id | exact h.elim
  · exact id
/-- The held values solve on the public oracle, but for commitments and shifts. -/
theorem Tabs.fits {t} (h : Tabs c T t) {x : Hd slots Γ} (n : ¬ x.late) : Fits (shown c T) (held A s c) x := by
  have w : ¬ Writes (x.point (held A s c)) := by
    rcases x with _ | _ | _ | _ | _ | _ | ⟨_, _, _, _, _ | _ | _⟩ | _ | _ | ⟨_, _, _, _ | _ | _⟩ | _ | _ | _ <;> first | exact id | exact (n trivial).elim
  rw [Fits, h.shown_eq c w, held_early A s c n, early_eq]
  exact Terms.cast_point (𝒯 := terms slots Γ A s) (base c) fun d m => (held_early A s c (late_needs m)).symm
theorem Tabs.keeps {t} (h : Tabs c T t) : Keeps (shown c T) (held A s c) := fun x o => h.fits A s c fun n => by
  cases x <;> first | exact n | exact Bool.noConfusion o
/-- Code that calls no written point has one value on all these oracles. -/
theorem Tabs.congr {t t' T'} (h : Tabs c T t) (h' : Tabs c T' t') {p : Pairs.Code slots Γ α} (o : Only Unwritten p) :
    eval (shown c T) p = eval (shown c T') p ∧ asked (shown c T) p = asked (shown c T') p :=
  o.congr fun _ m => (h.shown_eq c (not_writes m)).trans (h'.shown_eq c (not_writes m)).symm
/-- The cells that real code adds to the log are cells of points that come into the table. -/
def Adds (t t' : Shade slots Γ) (u u' : List (Cell slots Γ)) : Prop := ∃ new, u' = new ++ u ∧ new.Nodup ∧
  ∀ x ∈ new, ∃ z, x = .base (.inr z) ∧ t.table z = none ∧ t'.table z ≠ none
theorem evR_run {t} (h : Tabs c T t) (p : Pairs.Code slots Γ α) (κ : Named.Deep slots Γ) : ∃ u, Adds t (grown (shown c T) t (asked (shown c T) p)) κ.2 u ∧
    evR A s c (Named.run p t) κ = ((eval (shown c T) p, grown (shown c T) t (asked (shown c T) p)), κ.1, u) := by
  induction p generalizing t κ with
  | ret a => exact ⟨κ.2, ⟨[], rfl, .nil, nofun⟩, by simp only [asked, grown_nil]; rfl⟩
  | draw q k ih => exact ih _ h κ
  | ask z k ih =>
    have step : ∃ u, Adds t (grown (shown c T) t [z]) κ.2 u ∧ evR A s c (Named.look z t) κ = ((shown c T z, grown (shown c T) t [z]), κ.1, u) := by
      rcases z with y | z
      · refine ⟨κ.2, ⟨[], rfl, .nil, nofun⟩, ?_⟩
        rw [h.shown_eq c (z := .inl y) id, show grown (shown c T) t [.inl y] = t by simp [grown]]; rfl
      have g (y) (e : y = shown c T (.inr z)) : ({ t with table := update t.table z (some y) } : Shade slots Γ) = grown (shown c T) t [.inr z] := by
        simp only [grown]; congr 1; funext x; by_cases m : x = z
        · subst m; simp [e]
        · simp [m]
      rcases e : t.table z with _ | y
      · have v : c (.base (.inr z)) = shown c T (.inr z) := by rw [shown, h.none z e]; rfl
        refine ⟨.base (.inr z) :: κ.2, ⟨[_], rfl, List.nodup_singleton _, fun x m => ⟨z, List.mem_singleton.1 m, e, by simp [grown_table]⟩⟩, ?_⟩
        simp only [Named.look, evR_codeBind, evR_get, e, Option.elim_none, evR_cell, evR_modify, evR_pure, g _ v]; rw [v]
      · refine ⟨κ.2, ⟨[], rfl, .nil, nofun⟩, ?_⟩
        simp only [Named.look, evR_codeBind, evR_get, e, Option.elim_some, evR_pure]
        rw [← g y (h.some z y e), ← e, update_eq_self, h.some z y e]
    obtain ⟨u, ⟨n, rfl, d, m⟩, e⟩ := step
    obtain ⟨u', ⟨n', rfl, d', m'⟩, e'⟩ := ih (shown c T z) (h.grown c [z]) (κ.1, n ++ κ.2)
    rw [grown_grown] at e' m'
    refine ⟨_, ⟨n' ++ n, (List.append_assoc ..).symm, List.nodup_append.2 ⟨d', d, fun x a y b i => ?_⟩, fun x a => ?_⟩,
      (evR_bind A s c κ (Named.look z t) _).trans (by rw [e]; exact e')⟩
    · obtain ⟨w, rfl, a, -⟩ := m' x a; obtain ⟨w', e, -, b⟩ := m y b
      cases i.trans e; exact b a
    · rcases List.mem_append.1 a with a | a
      · obtain ⟨w, rfl, a, b⟩ := m' x a
        refine ⟨w, rfl, ?_, b⟩
        rw [grown_table] at a; split_ifs at a; exact a
      · obtain ⟨w, rfl, a, b⟩ := m x a
        refine ⟨w, rfl, a, ?_⟩
        simp only [grown_table, asked, List.mem_append] at b ⊢; split_ifs at b ⊢ <;> simp_all

/-! ## Quiet code on names -/
theorem Quiet.bind {p : Below slots Γ α} {f : α → Below slots Γ β} (h : Quiet p) (h' : ∀ a, Quiet (f a)) : Quiet (p >>= f) := by
  show Quiet (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw => exact h
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- The code on names is quiet, from any shadow. -/
def Hush (x : Code slots Γ α) : Prop := ∀ t, Quiet (x t)
namespace Hush
variable {x y : Code slots Γ α}
theorem pure (a : α) : Hush (Pure.pure a : Code slots Γ α) := fun _ => trivial
theorem bind {f : α → Code slots Γ β} (h : Hush x) (h' : ∀ a, Hush (f a)) : Hush (x >>= f) := fun t => (h t).bind fun r => h' r.1 r.2
theorem map (j : α → β) (h : Hush x) : Hush (j <$> x) := fun t => (h t).bind fun _ => trivial
theorem discard (h : Hush x) : Hush (Functor.discard x) := fun t => (h t).bind fun _ => trivial
theorem get : Hush (MonadState.get : Code slots Γ _) := fun _ => trivial
theorem modify (j) : Hush (_root_.modify j : Code slots Γ _) := fun _ => trivial
theorem op (z : Op slots Γ) (h : Soft z := by trivial) : Hush (Sym.op z) := fun _ => ⟨h, fun _ => trivial⟩
theorem mark (e : Event slots Γ) : Hush (Sym.mark e) := op _
theorem check (p : Prop) : Hush (Sym.check p : Code slots Γ _) := op _
theorem ite {p : Prop} [Decidable p] (h : Hush x) (h' : Hush y) : Hush (if p then x else y) := by split_ifs <;> assumption
theorem elim {o : Option β} {f : β → Code slots Γ α} (h : Hush x) (h' : ∀ b, Hush (f b)) : Hush (o.elim x f) := by cases o; exacts [h, h' _]
theorem each {n : ℕ} {f : Fin n → Code slots Γ α} (h : ∀ i, Hush (f i)) : Hush (Common.each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure _
theorem forM {l : List ι} {f : ι → Code slots Γ Unit} (h : ∀ i, Hush (f i)) : Hush (l.forM f) := by
  induction l with
  | nil => exact pure _
  | cons i l ih => exact (h i).bind fun _ => ih
theorem look (z : Ora slots Γ) : Hush (Sym.look z) := by
  rcases z with y | z
  exacts [op _, (op _).bind fun _ => (modify _).bind fun _ => pure _]
theorem run {p : Pairs.Code slots Γ α} (h : NoDraw p) : Hush (Sym.run p) := fun t => by
  induction p generalizing t with
  | ret a => trivial
  | draw => exact h.elim
  | ask z k ih => exact (look z t).bind fun r => ih r.1 (h r.1) r.2
theorem optionBind {x : OptionT (Code slots Γ) α} {f : α → OptionT (Code slots Γ) β} (h : Hush x.run) (h' : ∀ a, Hush (f a).run) : Hush (x >>= f).run :=
  fun t => (h t).bind fun | (some a, t') => h' a t' | (none, _) => trivial
theorem lift (h : Hush x) : Hush (OptionT.lift x).run := h.bind fun _ => pure _
theorem need (o : Option α) : Hush (Ogive.need o : OptionT (Code slots Γ) α).run := pure _
theorem test (p : Prop) : Hush (Ogive.test p : OptionT (Code slots Γ) Unit).run := pure _
theorem orElse {u : σ} {x : OptionT (Code slots Γ) (α × σ)} (h : Hush x.run) : Hush (Ogive.orElse u x) := h.map _
theorem seated (i : Γ.Party) (pid S p) : Hush (seated (slots := slots) i pid S p) := (check _).bind fun _ => mark _
theorem via (pid) (S : Seats slots Γ) (p x u) : Hush (via pid S p x u) :=
  ite (run (noDraw_bind (noDraw_taken _ _ _ _) fun _ => by cases u <;> exact noDraw_H _))
    ((op _).bind fun _ => ite ((mark _).bind fun _ => op _) (op _))
theorem pairOf (pid) (S : Seats slots Γ) (u) : Hush (pairOf pid S u) := (op _).bind fun _ => (op _).bind fun _ => pure _
theorem pieceOf (pid) (S : Seats slots Γ) (d) : Hush (pieceOf pid S d) := (op _).bind fun _ => (op _).bind fun _ => (pairOf _ _ _).bind fun _ => pure _
end Hush
end Ogive.Pairs.Sym.Fit
