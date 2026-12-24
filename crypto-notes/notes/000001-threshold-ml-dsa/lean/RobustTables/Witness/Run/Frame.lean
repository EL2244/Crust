import RobustTables.Witness.Run.Rules
import RobustTables.Witness.Controls.Frame

/-! # The run for `u`: scripts under fixed oracles

All oracles and the hidden streams are fixed, and `Ends` says what holds at each end of a script. What holds for all fixed values holds at each end of the game. -/
noncomputable section
namespace RobustTables.Witness.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying Committing holding)

section Back
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}
/-- Two functions as one. -/
def joined (g : (z : Z) → V z) (g' : (z : Z') → V' z) : (z : Z ⊕ Z') → Two V V' z | .inl z => g z | .inr z => g' z
theorem of_keeps {ν : (z : Z') → PMF (V' z)} {g : (z : Z) → V z} (m : Prog (Z ⊕ Z') (Two V V') α) {T : (z : Z') → Option (V' z)} {y}
    (hy : y ∈ (fixed g (m.serve (keeps ν) T)).support) : ∃ g', (∀ z v, T z = some v → g' z = v) ∧ y.1 ∈ (fixed (joined g g') m).support := by
  induction m generalizing T with
  | ret a => exact ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z v e => by simp [e], by rw [(PMF.mem_support_pure_iff _ _).1 hy]; simp [fixed]⟩
  | draw l k ih =>
    obtain ⟨b, hb, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    exact (ih b hy).imp fun _ x => ⟨x.1, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, x.2⟩⟩
  | ask z k ih =>
    rcases z with z | z
    · exact ih _ hy
    · replace hy : y ∈ (fixed g (keeps ν (.inr z) T >>= fun r => (k r.1).serve (keeps ν) r.2)).support := hy
      rw [keeps] at hy
      cases hv : T z with
      | some v =>
        simp only [hv, pure_bind] at hy
        exact (ih _ hy).imp fun g' x => ⟨x.1, by show _ ∈ (fixed _ (k (g' z))).support; rw [x.1 z v hv]; exact x.2⟩
      | none =>
        simp only [hv, bind_map_left, fixed_bind, fixed_sample, PMF.mem_support_bind_iff] at hy
        obtain ⟨v, -, hy⟩ := hy
        refine (ih _ hy).imp fun g' x => ⟨fun z' w e => x.1 z' w ?_, by show _ ∈ (fixed _ (k (g' z))).support; rw [x.1 z v (update_self ..)]; exact x.2⟩
        rwa [update_of_ne (by rintro rfl; simp [hv] at e)]
/-- Each end under private random oracles is an end under some fixed functions. -/
theorem of_aside {ν : (z : Z') → PMF (V' z)} {g : (z : Z) → V z} {m : Prog (Z ⊕ Z') (Two V V') α} {a} (h : a ∈ (fixed g (aside ν m)).support) :
    ∃ g', a ∈ (fixed (joined g g') m).support := by
  rw [aside, fixed_map, PMF.mem_support_map_iff] at h
  obtain ⟨y, hy, rfl⟩ := h
  exact (of_keeps m hy).imp fun _ x => x.2
end Back

variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {α β : Type}
variable (Y C) in
/-- Fixed functions for all oracles but `H₊`, and the hidden streams of words and tallies. -/
structure Fixed where
  (G : Controls.Fix X) (g : (z : Y.Extra C) → z.Val) (w : (Y.words C).Table) (t : (Y.tallying C).Table)
variable (Y C) in
/-- The state of the game and the state of the tallies. -/
abbrev World := (X.State × Y.Track × Prop) × (Y.tallying C).commits.State
variable (Y C) in
/-- The first state. -/
def World.first : World Y C := ((({}, {}, {}), {}, False), .start _)
namespace Fixed
variable (E : Fixed Y C)
def all : (z : Oracle X ⊕ Y.Extra C) → Two Oracle.Val Extra.Val z := joined E.G.all E.g
/-- The hash of tallies. -/
def hash (z : (Y.tallying C).commits.Hash) : Y.Dg := E.g (.inr z)
/-- The oracles and the true tools. -/
def tools : (z : (Oracle X ⊕ Y.Extra C) ⊕ Y.Tool C) → (Y.tallying C).commits.State →
    PMF (Two (Two Oracle.Val Extra.Val) Tool.Reply z × (Y.tallying C).commits.State)
  | .inl z, s => .pure (E.all z, s)
  | .inr z, s => (fixed E.all (trueTools E.w E.t z (s, ()))).map fun y => (y.1, y.2.1)
end Fixed

variable (r : Rules) (U : Sets p.Party p.f) (N : ℕ) (key : Key) (E : Fixed Y C)
/-- One call of the adversary. -/
def answer (x : Y.Calls C) (s : World Y C) : PMF (x.Reply × World Y C) := under E.tools (hostBy r U N key) x s
/-- Each end of the script, from the state `s`, meets `P`. -/
def Ends (P : α → World Y C → Prop) (A : Y.Player C α) (s : World Y C) : Prop := ∀ y ∈ (lawWith (answer r U N key E) A s).support, P y.1 y.2
/-- A step of the run, and a move of the game below. -/
def turn (x : Y.Turn C) : Y.Player C x.Reply := call (R := Calls.Reply) (.inr (.inr x))
def mv (x : X.Move) : Y.Player C x.Reply := call (R := Calls.Reply) (.inr (.inl x))
/-- Runs `f j` for the listed parties in order, and notes the results. -/
def gather (f : p.Party → Y.Player C β) : List p.Party → (p.Party → β) → Y.Player C (p.Party → β)
  | [], m => pure m
  | j :: L, m => do gather f L (update m j (← f j))

variable {r U N key E} {P : β → World Y C → Prop} {s : World Y C}
theorem ends_pure {a : β} (h : P a s) : Ends r U N key E P (pure a) s := fun y hy => by rw [mem_lawWith_pure.1 hy]; exact h
theorem ends_seq {A : Y.Player C α} {f : α → Y.Player C β} (h : Ends r U N key E (fun a s => Ends r U N key E P (f a) s) A s) :
    Ends r U N key E P (A >>= f) s := fun y hy => let ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy; h z hz y hy
theorem ends_then {T : α → World Y C → Prop} {A : Y.Player C α} {f : α → Y.Player C β} (h : Ends r U N key E T A s)
    (nx : ∀ a s, T a s → Ends r U N key E P (f a) s) : Ends r U N key E P (A >>= f) s := ends_seq fun y hy => nx _ _ (h y hy)
theorem Ends.mono {P' : β → World Y C → Prop} {A : Y.Player C β} (h : Ends r U N key E P A s) (i : ∀ a s, P a s → P' a s) : Ends r U N key E P' A s :=
  fun y hy => i _ _ (h y hy)
theorem ends_map {A : Y.Player C α} {f : α → β} (h : Ends r U N key E (fun a => P (f a)) A s) : Ends r U N key E P (f <$> A) s := fun y hy => by
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy; exact h z hz
theorem ends_call {x : Y.Calls C} {P : x.Reply → World Y C → Prop} (h : ∀ y ∈ (answer r U N key E x s).support, P y.1 y.2) :
    Ends r U N key E P (call (R := Calls.Reply) x) s := fun y hy => h y (lawWith_call (answer r U N key E) x s ▸ hy)
/-- A loop over parties, with an invariant on the set of those that are done and on the results. -/
theorem ends_gather {f : p.Party → Y.Player C β} {Inv : Finset p.Party → (p.Party → β) → World Y C → Prop} {L : List p.Party} (nd : L.Nodup)
    (step : ∀ D m s, ∀ j ∈ L, j ∉ D → Inv D m s → Ends r U N key E (fun x s' => Inv (insert j D) (update m j x) s') (f j) s)
    {D m} (new : ∀ j ∈ L, j ∉ D) (h : Inv D m s) : Ends r U N key E (Inv (D ∪ L.toFinset)) (gather f L m) s := by
  induction L generalizing D m s with
  | nil => exact ends_pure (by simpa using h)
  | cons j L ih =>
    obtain ⟨hj, nd⟩ := List.nodup_cons.1 nd
    refine ends_then (step D m s j List.mem_cons_self (new j List.mem_cons_self) h) fun x s' h' => ?_
    have e : D ∪ (j :: L).toFinset = insert j D ∪ L.toFinset := by ext; simp [or_assoc, or_left_comm]
    refine e ▸ ih nd (fun D m s l hl => step D m s l (List.mem_cons_of_mem _ hl)) (fun l hl c => ?_) h'
    exact (mem_insert.1 c).elim (fun e => hj (e ▸ hl)) (new l (List.mem_cons_of_mem _ hl))
/-- The same over a set of parties, from the empty set. -/
theorem ends_all {f : p.Party → Y.Player C β} {Inv : Finset p.Party → (p.Party → β) → World Y C → Prop} {S : Finset p.Party}
    (step : ∀ D m s, ∀ j ∈ S, j ∉ D → Inv D m s → Ends r U N key E (fun x s' => Inv (insert j D) (update m j x) s') (f j) s) {m} (h : Inv ∅ m s) :
    Ends r U N key E (Inv S) (gather f S.toList m) s := by
  simpa using ends_gather S.nodup_toList (fun D m s j hj => step D m s j (mem_toList.1 hj)) (D := ∅) (by simp) h

/-- **From fixed values to the game.** What holds at each end for all values of the further oracles and all hidden streams holds at each end of the run. -/
theorem Ends.ranBy {G : Controls.Fix X} {A : Y.Player C α} {P : α → X.State × Y.Track × Prop → Prop}
    (h : ∀ E : Fixed Y C, E.G = G → Ends r U N key E (fun a s => P a s.1) A (World.first Y C)) :
    ∀ y ∈ (fixed G.all (ranBy r U N key A)).support, P y.1 y.2 := fun y hy => by
  simp only [Run.ranBy, fixed_bind, fixed_sample, PMF.mem_support_bind_iff] at hy
  obtain ⟨w, -, t, -, hy⟩ := hy
  obtain ⟨g, hy⟩ := of_aside hy
  rw [fixed_map, MoulinTables.Wire.Witness.Controls.fixed_serve, PMF.mem_support_map_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  let E : Fixed Y C := ⟨G, g, w, t⟩
  have a : (z.1, z.2.1) ∈ (lawWith E.tools (A.serve (hostBy r U N key) (({}, {}, {}), {}, False)) (.start _)).support := by
    refine lawWith_abs (h' := E.tools) Prod.fst (fun x s => ?_) _ (_, ()) ▸ (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩
    cases x; exacts [PMF.pure_map _ _, rfl]
  have b : (lawWith E.tools (A.serve (hostBy r U N key) (({}, {}, {}), {}, False)) (.start _)).map (fun y => (y.1.1, y.1.2, y.2)) =
      lawWith (answer r U N key E) A (World.first Y C) := ext_mean fun φ => by rw [mean_map, mean_lawWith_serve]; rfl
  exact h E rfl (z.1.1, z.1.2, z.2.1) (b ▸ (PMF.mem_support_map_iff ..).2 ⟨(z.1, z.2.1), a, rfl⟩)

end RobustTables.Witness.Run
