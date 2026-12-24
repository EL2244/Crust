import Glaze.Game.Statement.Generated
/-! # At most `R₀` views get a number

A run signs at most once on a view of three steps, and an honest party starts at most `R₀` runs. Each numbered view holds such a signature of one fixed
honest party. The bound holds on every path of the game, so the two games are one program. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

namespace Views
section Paths
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem bind_of {P : α → Prop} {P' : β → Prop} {c : Prog Q R α} {f : α → Prog Q R β} (hc : Leaves P c)
    (h : ∀ a, P a → Leaves P' (f a)) : Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact h a hc
  | draw l k ih => exact fun b => ih b (hc b)
  | ask x k ih => exact fun r => ih r (hc r)
theorem any (c : Prog Q R α) : Leaves (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem seq {P : β → Prop} {c : Prog Q R α} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) :=
  bind_of (any c) fun a _ => h a
theorem map_of {P : α → Prop} {P' : β → Prop} {c : Prog Q R α} {f : α → β} (hc : Leaves P c) (h : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> c) := bind_of hc h
theorem mapped {P : β → Prop} {c : Prog Q R α} {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> c) := seq h
theorem within {P P' : α → Prop} {c : Prog Q R α} (h : Leaves P c) (i : ∀ a, P a → P' a) : Leaves P' c := by
  induction c with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem served {P : α → Prop} {c : Prog Q R α} (h : Leaves P c) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun y => P y.1) (c.serve k s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw l k' ih => exact fun b => ih b (h b) s
  | ask x k' ih => exact seq fun r => ih r.1 (h r.1) r.2
theorem kept {I : σ → Prop} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (hk : ∀ x s, I s → Leaves (fun y => I y.2) (k x s))
    (c : Prog Q R α) {s : σ} (hs : I s) : Leaves (fun y => I y.2) (c.serve k s) := by
  induction c generalizing s with
  | ret a => exact hs
  | draw l k' ih => exact fun b => ih b hs
  | ask x k' ih => exact bind_of (hk x s hs) fun r hr => ih r.1 hr
theorem same {P : α → Prop} {c : Prog Q R α} (h : Leaves P c) {F G : α → Prog Q R β} (e : ∀ a, P a → F a = G a) :
    c >>= F = c >>= G := by
  induction c with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem branch {P : α → Prop} {a : Prop} [Decidable a] {c c' : Prog Q R α} (h : a → Leaves P c) (h' : ¬ a → Leaves P c') :
    Leaves P (if a then c else c') := by
  split
  exacts [h ‹_›, h' ‹_›]
end Paths

/-! ## One step of a run -/
variable {Γ : Setting} {test : Pair → Prop} {binds : Prop}
/-- The run may still sign on a view of three steps. -/
def Pending (r : Option (Run Γ.ρ)) : Prop := ∃ s, r = some s ∧ (s.trail.length < 3 ∨ s.dealt)
/-- The party signs on a view of three steps. -/
def Opens : Said₅ Γ → Prop | .signed (.inl (t, _)) => t.length = 3 | _ => False
/-- A step that starts no run makes no run pending, and a signature on a view of three steps ends the pending. -/
def Moves (r : Option (Run Γ.ρ)) (y : Said₅ Γ × Option (Run Γ.ρ)) : Prop :=
  (Pending y.2 → Pending r) ∧ (Opens y.1 → Pending r ∧ ¬ Pending y.2)

theorem not_pending : ¬ Pending (Γ := Γ) none := fun ⟨_, e, _⟩ => nomatch e
theorem pending_some {s : Run Γ.ρ} : Pending (some s) ↔ s.trail.length < 3 ∨ s.dealt :=
  ⟨fun ⟨_, e, h⟩ => Option.some.inj e ▸ h, fun h => ⟨s, rfl, h⟩⟩
theorem stops (r : Option (Run Γ.ρ)) : Leaves (Moves r) (pure (.quiet, none) : Code₅ Γ _) :=
  ⟨fun h => (not_pending h).elim, False.elim⟩
theorem posts {r : Option (Run Γ.ρ)} {t : Trail Γ.ρ} (h : t.length ≤ 3 → Pending r) (b : Body Γ.ρ) : Leaves (Moves r) (post t b) := by
  refine seq fun _ => ⟨fun p => h ?_, fun (o : t.length = 3) => ⟨h o.le, fun p => ?_⟩⟩ <;>
    · simp only [pending_some, Bool.false_eq_true, or_false] at p; omega

theorem advances (i : Party Γ.ρ) (r : Run Γ.ρ) (es : Entries Γ.ρ) : Leaves (Moves (some r)) (advance binds i r es) := by
  have h : (r.trail ++ [es]).length ≤ 3 → Pending (some r) := fun h => pending_some.2 (.inl (by simp at h; omega))
  unfold advance
  refine seq fun ok => branch (fun _ => stops _) fun _ => ?_
  split
  · rename_i e
    exact seq fun _ => ⟨fun _ => h (by omega), False.elim⟩
  · refine seq fun d => ?_
    cases d
    exacts [stops _, posts h _]
  · exact branch (fun _ => seq fun _ => posts h _) fun _ => stops _
  · exact seq fun _ => branch (fun _ => seq fun _ => seq fun _ => posts h _) fun _ => stops _
  · exact posts h _
  · exact seq fun _ => posts h _
  · rename_i e
    refine seq fun _ => branch (fun _ => seq fun _ => seq fun _ => branch (fun _ => seq fun _ => ⟨fun p => ?_, False.elim⟩) fun _ => stops _)
      fun _ => stops _
    simp only [pending_some, Bool.false_eq_true, or_false] at p; omega
  · exact stops _

/-- The command starts key generation. -/
def Starts : Command (types₅ Γ) ⊕ In₅ Γ → Prop | .inl (.keygen ..) => True | _ => False
theorem controls (i : Party Γ.ρ) (x : Command (types₅ Γ) ⊕ In₅ Γ) (r : Option (Run Γ.ρ)) :
    Leaves (fun y => Starts x ∧ ¬ Opens y.1 ∨ ¬ Starts x ∧ Moves r y) (control₅ binds i x r) := by
  have right {c : Code₅ Γ _} (n : ¬ Starts x) (h : Leaves (Moves r) c) : Leaves (fun y => Starts x ∧ ¬ Opens y.1 ∨ ¬ Starts x ∧ Moves r y) c := by
    simpa only [n, false_and, false_or, not_false_eq_true, true_and] using h
  have inner (x y) : Leaves (Moves r) ((fun o => (o.elim .quiet .inner, r)) <$> op₅ (.session x y)) :=
    mapped fun o => ⟨id, by cases o <;> exact False.elim⟩
  rcases x with (_ | _ | _ | _ | _) | (es | tag | _ | _)
  · exact seq fun _ => seq fun _ => .inl ⟨trivial, fun (h : 0 = 3) => nomatch h⟩
  · exact right id ⟨id, False.elim⟩
  · exact right id (inner _ _)
  · exact right id ⟨id, False.elim⟩
  · exact right id ⟨id, False.elim⟩
  · refine right id ?_
    cases r
    exacts [stops _, advances _ _ _]
  · refine right id ?_
    show Leaves _ ((r.filter (·.dealt)).elim _ _)
    generalize e : r.filter _ = o
    rcases o with _ | s
    · exact stops _
    · obtain ⟨rfl, d⟩ := Option.filter_eq_some_iff.1 e
      exact posts (fun _ => pending_some.2 (.inr d)) _
  · refine right id ?_
    show Leaves _ ((r.bind (·.ident)).elim _ _)
    cases r.bind (·.ident)
    · exact stops _
    · exact seq fun _ => branch (fun _ => seq fun _ => ⟨fun h => (not_pending h).elim, False.elim⟩) fun _ => stops _
  · exact right id (inner _ _)

/-! ## The invariant of the game -/
/-- The party and the view of step 1 of a signature on a view of three steps. -/
def opening : Event (scheme₅ Γ test binds) → Option (Party Γ.ρ × Entries Γ.ρ)
  | .step i _ _ (.signed (.inl (t, _))) _ => if t.length = 3 then some (i, t.step 1) else none | _ => none
/-- The number of such signatures of `i`. -/
def opens (i : Party Γ.ρ) (w : Log (scheme₅ Γ test binds)) : ℕ := (w.events.filterMap opening).countP (·.1 = i)
/-- The number of runs of key generation that `i` started. -/
def starts (i : Party Γ.ρ) (w : Log (scheme₅ Γ test binds)) : ℕ :=
  w.events.countP fun | .step l _ (.inl (.keygen ..)) _ _ => l = i | _ => false

theorem numbered_le {i : Party Γ.ρ} {w : Log (scheme₅ Γ test binds)} (h : ¬ w.Corrupt i) : #(numbered w) ≤ opens i w := by
  have e : numbered w = {v ∈ ((w.events.filterMap opening).map (·.2)).toFinset | ∀ i, ¬ w.Corrupt i → (i, v) ∈ w.events.filterMap opening} := rfl
  rw [e, opens]
  generalize w.events.filterMap opening = L
  calc _ ≤ #((L.filter (·.1 = i)).map (·.2)).toFinset := card_le_card fun v hv => by
        simpa using (mem_filter.1 hv).2 i h
    _ ≤ _ := (List.toFinset_card_le _).trans (by rw [List.length_map, List.countP_eq_length_filter])

section Add
variable (i l : Party Γ.ρ) (w : Log (scheme₅ Γ test binds)) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₅ Γ) (y : Said₅ Γ) (notes : List (Note (types₅ Γ)))
theorem opens_add : opens i (w.add (.step l run x y notes)) = opens i w + if l = i ∧ Opens y then 1 else 0 := by
  unfold opens Log.add
  rcases y with _ | (⟨t, b⟩ | _) | _ | _ <;> simp only [List.filterMap_cons, opening, Opens, and_false, if_false, add_zero]
  by_cases h : t.length = 3 <;> simp [h, List.countP_cons]
theorem starts_add : starts i (w.add (.step l run x y notes)) = starts i w + if l = i ∧ Starts x then 1 else 0 := by
  unfold starts Log.add
  rcases x with (_ | _ | _ | _ | _) | _ <;> simp [List.countP_cons, Starts]
end Add

/-- The party `i` is honest and has started at most `R₀` runs. Its pending runs and its signatures on views of three steps are no more than these. -/
def Inv (R₀ : ℕ) (i : Party Γ.ρ) (w : Log (scheme₅ Γ test binds)) (s : (scheme₅ Γ test binds).State) : Prop :=
  ¬ w.Corrupt i ∧ starts i w ≤ R₀ ∧ ∃ P : Finset ℕ, (∀ run, Pending (s.1 run).1 → run ∈ P) ∧ #P + opens i w ≤ starts i w

variable {R₀ Qa Qs Qr : ℕ} {i : Party Γ.ρ}
/-- What a step does to the runs of its party. -/
def Step (run : ℕ) (x : Command (types₅ Γ) ⊕ In₅ Γ) (s : (scheme₅ Γ test binds).State) (y : Said₅ Γ) (s' : (scheme₅ Γ test binds).State) : Prop :=
  (Starts x ∧ ¬ Opens y ∨ ¬ Starts x ∧ Moves (s.1 run).1 (y, (s'.1 run).1)) ∧ ∀ n ≠ run, s'.1 n = s.1 n
theorem steps (l : Party Γ.ρ) (run x c) (s : (scheme₅ Γ test binds).State) :
    Leaves (fun y => Step run x s y.1.1 y.2) ((scheme₅ Γ test binds).step l run x c s) :=
  map_of (served (controls l x (s.1 run).1) _ _) fun r h => ⟨by simpa only [update_self] using h, fun n hn => update_of_ne hn _ _⟩

section Kept
variable {w : Log (scheme₅ Γ test binds)} {s s' : (scheme₅ Γ test binds).State} {run : ℕ} {x : Command (types₅ Γ) ⊕ In₅ Γ} {y : Said₅ Γ}
  {notes : List (Note (types₅ Γ))}
theorem honest_add {l : Party Γ.ρ} (h : ¬ w.Corrupt i) : ¬ (w.add (.step l run x y notes)).Corrupt i :=
  fun c => h (by simpa [Log.Corrupt, Log.add] using c)
theorem Inv.other {l : Party Γ.ρ} (h : Inv R₀ i w s) (e : l ≠ i) : Inv R₀ i (w.add (.step l run x y notes)) s := by
  refine ⟨honest_add h.1, ?_⟩
  simpa only [opens_add, starts_add, e, false_and, if_false, add_zero] using h.2
theorem Inv.own (h : Inv R₀ i w s) (lt : Starts x → starts i w < R₀) (step : Step run x s y s') :
    Inv R₀ i (w.add (.step i run x y notes)) s' := by
  obtain ⟨honest, cap, P, pending, count⟩ := h
  obtain ⟨step, rest⟩ := step
  refine ⟨honest_add honest, ?_⟩
  simp only [opens_add, starts_add, true_and]
  rcases step with ⟨start, closed⟩ | ⟨start, down, opened⟩
  · rw [if_pos start, if_neg closed]
    refine ⟨lt start, insert run P, fun n hn => ?_, by have := card_insert_le run P; omega⟩
    by_cases e : n = run
    exacts [e ▸ mem_insert_self _ _, mem_insert_of_mem (pending n (rest n e ▸ hn))]
  · rw [if_neg start]
    by_cases o : Opens y
    · rw [if_pos o]
      refine ⟨cap, P.erase run, fun n hn => ?_, by have := card_erase_add_one (pending run (opened o).1); omega⟩
      have e : n ≠ run := fun e => (opened o).2 (e ▸ hn)
      exact mem_erase.2 ⟨e, pending n (rest n e ▸ hn)⟩
    · rw [if_neg o]
      refine ⟨cap, P, fun n hn => ?_, count⟩
      by_cases e : n = run
      exacts [e ▸ pending run (down (e ▸ hn)), pending n (rest n e ▸ hn)]
end Kept

theorem answers (x : Move (scheme₅ Γ test binds)) (g : Config (scheme₅ Γ test binds)) (h : Inv R₀ i g.log (g.state i)) :
    Leaves (fun y => Inv R₀ i y.2.log (y.2.state i)) ((model₅ Γ test binds R₀ Qa Qs Qr).answer x g) := by
  rcases x with z | ⟨l, run, x⟩ | l | ⟨c, x⟩ <;> rw [Model.answer]
  · exact mapped fun _ => h
  · split
    swap
    · exact h
    rename_i ok
    refine seq fun c => bind_of (served (steps l run x c (g.state l)) _ _) ?_
    rintro ⟨⟨⟨y, notes⟩, s⟩, z⟩ step
    show Inv R₀ i (g.log.add (.step l run x y notes)) (@update _ _ (_) g.state l s i)
    by_cases e : l = i
    · subst e
      simp only [update_self]
      refine h.own (fun start => ?_) step
      rcases x with (_ | _ | _ | _ | _) | _
      exacts [ok.2.1, start.elim, start.elim, start.elim, start.elim, start.elim]
    · rw [@update_of_ne _ _ (_) _ _ (Ne.symm e)]
      exact h.other e
  · split
    · rename_i c; exact c.1.elim
    · exact h
  · split
    exacts [mapped fun _ => h, h]

theorem plays {α : Type} {C : Finset (Party Γ.ρ)} (hi : i ∉ C) (A : Adversary (scheme₅ Γ test binds) α) :
    Leaves (fun y => #(numbered y.2.log) ≤ R₀) ((model₅ Γ test binds R₀ Qa Qs Qr).play C A) := by
  have start : Inv (test := test) (binds := binds) R₀ i ⟨(), C.toList.map .corrupt⟩ (fun _ => (none, {}), fun _ => none) := by
    refine ⟨by simpa [Log.Corrupt] using hi, ?_, ∅, fun _ h => (not_pending h).elim, ?_⟩ <;>
      simp [starts, opens, List.countP_map, List.filterMap_map, Function.comp_def, opening]
  refine within (kept (I := fun g => Inv R₀ i g.log (g.state i)) answers _ start) ?_
  exact fun y ⟨honest, cap, P, _, count⟩ => (numbered_le honest).trans (by omega)
end Views

/-- At `R = R₀` the clause on `R` never binds, if some party is honest. -/
theorem allViews : AllViews := by
  intro Γ test C n Qr R₀ A hC
  obtain ⟨i, hi⟩ : ∃ i, i ∉ C := by simpa [eq_univ_iff_forall] using hC
  refine congrArg (fun p => (world₃ Γ).Pr (aside Ora₅.law p)) (Views.same (Views.plays hi A) ?_)
  rintro ⟨⟨x, M, σ⟩, g⟩ h
  simp only [forged, le_refl, eq_true h]

end Glaze.Game.Generated
