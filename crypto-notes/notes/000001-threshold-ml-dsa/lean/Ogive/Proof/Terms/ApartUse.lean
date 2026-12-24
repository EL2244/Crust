import Ogive.Proof.Terms.Apart
import Ogive.Proof.Terms.PlayRuns
/-! # Terms at fixed tables: forms for callers -/
noncomputable section
namespace Ogive.Terms
open Classical Function Common Common.Hop
open scoped ENNReal
variable {𝒯 : Terms} {late : Bool} {G : 𝒯.Table} {s : 𝒯.State} {α : Type} {z z' : 𝒯.Z} {h h' : 𝒯.H} {d : 𝒯.D}

theorem State.not_stop_of_step {x : 𝒯.Call} (n : ¬ (step late G x s).2.Stop) : ¬ s.Stop := fun k => n (k.next _ _ _).1
variable (late G) in
/-- It holds on all states of a run. -/
def State.Calm (s : 𝒯.State) : Prop := ¬ s.Stop → s.Sound late G
theorem State.calm_start : (State.start : 𝒯.State).Calm late G := fun _ => sound_start
theorem State.Calm.next (c : s.Calm late G) (x : 𝒯.Call) : (step late G x s).2.Calm late G := fun n => (c (not_stop_of_step n)).next n
theorem calm_steps (p : Prog 𝒯.Call Call.Reply α) (c : s.Calm late G) : ∀ r ∈ (lawWith (steps late G) p s).support, r.2.Calm late G :=
  steps_inv G (fun x _ c => c.next x) p c
theorem State.Calm.runs (c : s.Calm late G) (p : Prog 𝒯.Call Call.Reply α) : (runs late G p s).2.Calm late G := runs_inv G (fun x _ c => c.next x) p c

/-! ## Equal marks -/
namespace State.Sound
variable (c : s.Sound late G)
include c
theorem asked_apart (m : z ∈ s.asked) (m' : z' ∈ s.asked) (e : 𝒯.mark z (s.now late G z) = some d) (e' : 𝒯.mark z' (s.now late G z') = some d) : z = z' :=
  c.apart z z' d (.inl ⟨m, e⟩) (.inl ⟨m', e'⟩)
theorem mixed_apart (m : z ∈ s.asked) (m' : h ∈ s.made) (e : 𝒯.mark z (s.now late G z) = some d) (e' : 𝒯.stamp h (val late G h) = some d) :
    𝒯.point h (val late G) = z := c.apart _ z d (.inr ⟨h, m', rfl, e'⟩) (.inl ⟨m, e⟩)
theorem made_apart (m : h ∈ s.made) (m' : h' ∈ s.made) (e : 𝒯.stamp h (val late G h) = some d) (e' : 𝒯.stamp h' (val late G h') = some d) :
    𝒯.point h (val late G) = 𝒯.point h' (val late G) := c.apart _ _ d (.inr ⟨h, m, rfl, e⟩) (.inr ⟨h', m', rfl, e'⟩)
/-- No public answer has the mark of a shut handle. -/
theorem shut_asked (m : z ∈ s.asked) (m' : h ∈ s.shut) (e : 𝒯.mark z (s.now late G z) = some d) : 𝒯.stamp h (val late G h) ≠ some d :=
  fun e' => (c.lone h m').1 (c.mixed_apart m (c.tidy.sub.subset m') e e' ▸ m)
/-- No other handle has the mark of a shut handle. -/
theorem shut_made (m : h ∈ s.shut) (m' : h' ∈ s.made) (e : 𝒯.stamp h (val late G h) = some d) (e' : 𝒯.stamp h' (val late G h') = some d) : h' = h :=
  (c.lone h m).2 h' m' (c.made_apart m' (c.tidy.sub.subset m) e' e)
/-- The answer at a point stays unless a shut handle has this point. -/
theorem now_step (x : 𝒯.Call) (n : ∀ y ∈ s.shut, 𝒯.point y (val late G) ≠ z) : (step late G x s).2.now late G z = s.now late G z := by
  cases x with
  | unlock P => exact c.now_unlock P n
  | _ => exact State.now_congr (by simp)
theorem now_asked (x : 𝒯.Call) (m : z ∈ s.asked) : (step late G x s).2.now late G z = s.now late G z :=
  c.now_step x fun y r e => (c.lone y r).1 (e ▸ m)
/-- A point with no written value reads the table. -/
theorem now_pub (n : ∀ y ∈ s.made, 𝒯.own y → 𝒯.point y (val late G) ≠ z) : s.now late G z = G.pub z :=
  State.now_of_none fun w => by obtain ⟨y, m, -, o, e⟩ := c.written z w; exact n y m o e
theorem marked_step (x : 𝒯.Call) (m : s.Marked late G z d) : (step late G x s).2.Marked late G z d :=
  m.imp (fun ⟨m, e⟩ => ⟨State.asked_subset _ _ _ _ z m, by rwa [c.now_asked x m]⟩) fun ⟨y, m, e⟩ => ⟨y, State.made_subset _ _ _ _ y m, e⟩
end State.Sound

/-! ## Noted values -/
variable (late G) in
/-- The value d is noted, and until a stop each cell with this mark lies in Old. -/
def State.Since (s : 𝒯.State) (d : 𝒯.D) (Old : 𝒯.Z → Prop) : Prop := d ∈ s.noted ∧ (¬ s.Stop → ∀ z, s.Marked late G z d → Old z)
/-- At the note, Old holds the cells that have the mark. -/
theorem State.since_note (d : 𝒯.D) : (step late G (.note d) s).2.Since late G d (s.Marked late G · d) := ⟨List.mem_cons_self .., fun _ _ m => m⟩
theorem State.Since.mono {Old Old' : 𝒯.Z → Prop} (i : s.Since late G d Old) (e : ∀ z, Old z → Old' z) : s.Since late G d Old' :=
  ⟨i.1, fun n z m => e z (i.2 n z m)⟩
theorem State.Since.next {Old : 𝒯.Z → Prop} (c : s.Calm late G) (i : s.Since late G d Old) (x : 𝒯.Call) : (step late G x s).2.Since late G d Old :=
  ⟨State.noted_subset _ _ _ _ d i.1, fun n z m => ((c (not_stop_of_step n)).marked_next n m).elim (i.2 (not_stop_of_step n) z)
    fun k => (k.1 (List.mem_append_left _ (List.mem_append_right _ i.1))).elim⟩
theorem State.Since.runs {Old : 𝒯.Z → Prop} (c : s.Calm late G) (i : s.Since late G d Old) (p : Prog 𝒯.Call Call.Reply α) :
    (runs late G p s).2.Since late G d Old :=
  (runs_inv G (Inv := fun s => s.Calm late G ∧ s.Since late G d Old) (fun x _ c => ⟨c.1.next x, State.Since.next c.1 c.2 x⟩) p ⟨c, i⟩).2
/-- A public call whose answer has a noted mark goes to a cell of Old. -/
theorem State.Since.ask {Old : 𝒯.Z → Prop} (c : s.Calm late G) (i : s.Since late G d Old) (n : ¬ (step late G (.ask z) s).2.Stop)
    (e : 𝒯.mark z (s.now late G z) = some d) : Old z := (State.Since.next c i (.ask z)).2 n z (.inl ⟨List.mem_cons_self .., e⟩)
/-- A new cell has no old mark. -/
theorem State.fresh_ask (n : ¬ (step late G (.ask z) s).2.hit) (f : s.Fresh (val late G) z) (e : 𝒯.mark z (s.now late G z) = some d) :
    d ∉ s.marks (val late G) := fun k => n (.inr (.inr ⟨f, d, e, k⟩))
theorem State.fresh_make (n : ¬ (step late G (.make h) s).2.hit) (m : h ∉ s.made) (e : 𝒯.stamp h (val late G h) = some d) :
    d ∉ s.marks (val late G) := fun k =>
  n (.inr (.inr ⟨m, ⟨fun r => n (.inr (.inl ⟨m, .inl r⟩)), fun y r e => n (.inr (.inl ⟨m, .inr ⟨y, r, e.symm⟩⟩))⟩, d, e, k⟩))
theorem State.noted_marks {a : 𝒯.Vals} (m : d ∈ s.noted) : d ∈ s.marks a := List.mem_append_left _ (List.mem_append_right _ m)

/-! ## The ledger at fixed tables -/
theorem books_steps : Books (val late G) (steps late G) := books_step late G
theorem paid_steps {τ : 𝒯.Tariff} {p : Prog 𝒯.Call Call.Reply α} {E : α → 𝒯.State → Prop}
    (a : Along (steps late G) (fun s x => ¬ s.hit → τ.Fair s x) p s E) (i : s.Paid τ) : ∀ r ∈ (lawWith (steps late G) p s).support, E r.1 r.2 ∧ r.2.Paid τ :=
  paid_along books_steps a i
theorem along_runs {ok : 𝒯.State → 𝒯.Call → Prop} {p : Prog 𝒯.Call Call.Reply α} {E : α → 𝒯.State → Prop} (n : NoDraw p)
    (a : Along (steps late G) ok p s E) : E (runs late G p s).1 (runs late G p s).2 :=
  a.support _ (by rw [← fixed_serve_steps, fixed_runs G n]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
theorem along_step {ok : 𝒯.State → 𝒯.Call → Prop} {x : 𝒯.Call} {E : x.Reply → 𝒯.State → Prop} :
    Along (steps late G) ok (call x) s E ↔ ok s x ∧ E (step late G x s).1 (step late G x s).2 :=
  along_call.trans (and_congr_right fun _ => by simp only [steps, PMF.support_pure, Set.mem_singleton_iff, forall_eq])
/-- For code with no draw, the condition on the result can be read off the run. -/
theorem Along.runs {ok : 𝒯.State → 𝒯.Call → Prop} {p : Prog 𝒯.Call Call.Reply α} {E E' : α → 𝒯.State → Prop} (n : NoDraw p)
    (a : Along (steps late G) ok p s E) (e : E' (runs late G p s).1 (runs late G p s).2) :
    Along (steps late G) ok p s E' := by
  induction p generalizing s with
  | ret b => exact e
  | draw q f ih => exact n.elim
  | ask x f ih =>
    have := runs_bind (late := late) (s := s) G (call x) f
    rw [runs_call] at this
    refine ⟨a.1, fun r m => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    exact ih _ (n _) (a.2 _ m) (this ▸ e)
end Ogive.Terms
