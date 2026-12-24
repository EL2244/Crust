import Common.Hops.Proof.On
import Common.Hops.Proof.HiddenBase
import Graupel.Turns.Crew.Proof.BoxPlan
/-! # The box: reads of its cells, at fixed tables and at drawn tables -/
noncomputable section
namespace Graupel.Turns.Crew.Sealed
open Classical Function Common Common.Hop
open Common.Hop.Key (avg_bind' avg_mono)
open scoped ENNReal
variable {S : Setting} {α β α' β' : Type} {μ : ℝ}

abbrev Table (S : Setting) := Tab (Cell.Ans S)
/-- Reads the oracle at a key, or the cell of its own. -/
def rd : Option S.K → S.X → Code S S.Y
  | some k, x => call (R := Cell.Ans S) (Cell.base k x)
  | none, x => call (R := Cell.Ans S) (Cell.own x)
def get (T : Table S) : Option S.K → S.X → Option S.Y
  | some k, x => T (.base k x)
  | none, x => T (.own x)
def put (T : Table S) : Option S.K → S.X → S.Y → Table S
  | some k, x, y => update T (.base k x) (some y)
  | none, x, y => update T (.own x) (some y)
theorem get_put (T : Table S) (o x y o' x') : get (put T o x y) o' x' = if o' = o ∧ x' = x then some y else get T o' x' := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; cases o' <;> simp only [get, put, update_self]
  · cases o <;> cases o' <;> simp only [get, put] <;> rw [update_of_ne] <;> intro e <;> cases e <;> exact h ⟨rfl, rfl⟩
theorem put_piece (T : Table S) (o x y c) : put T o x y (.piece c) = T (.piece c) := by
  cases o <;> simp only [put] <;> rw [update_of_ne] <;> exact nofun
theorem put_other (T : Table S) (o x y z) : put T o x y (.other z) = T (.other z) := by
  cases o <;> simp only [put] <;> rw [update_of_ne] <;> exact nofun
theorem avg_call (c : Cell S) (T : Table S) (F : c.Ans S × Table S → ℝ≥0∞) : avg (lazyT (Cell.dist S) (call c) T) F =
    (T c).elim (avg (Cell.dist S c) fun v => F (v, update T c (some v))) fun v => F (v, T) := by
  cases h : T c with
  | some v => exact (congrArg (avg · F) (lazyT_ask_some _ h)).trans (avg_pure ..)
  | none => exact (congrArg (avg · F) (lazyT_ask_none _ h)).trans ((avg_bind' ..).trans (congrArg _ (funext fun v => avg_pure ..)))
theorem avg_rd (o : Option S.K) (x) (T : Table S) (F) : avg (lazyT (Cell.dist S) (rd o x) T) F =
    (get T o x).elim (avg (unif S.Y) fun y => F (y, put T o x y)) fun y => F (y, T) := by
  cases o
  exacts [avg_call (.own x) T F, avg_call (.base _ x) T F]

/-! ## Two runs side by side -/
/-- The run of p from T is below that of p' from T', if the ends that Q relates are. -/
def Tied (p : Code S α) (T : Table S) (p' : Code S α') (T' : Table S) (Q : α × Table S → α' × Table S → Prop) : Prop :=
  ∀ F F', (∀ r r', Q r r' → F r ≤ F' r') → avg (lazyT (Cell.dist S) p T) F ≤ avg (lazyT (Cell.dist S) p' T') F'
theorem Tied.done {a : α} {a' : α'} {T T' : Table S} {Q} (h : Q (a, T) (a', T')) : Tied (pure a) T (pure a') T' Q := fun _ _ le =>
  (avg_pure ..).trans_le ((le _ _ h).trans_eq (avg_pure ..).symm)
theorem Tied.bind {p : Code S α} {p' : Code S α'} {f : α → Code S β} {f' : α' → Code S β'} {T T' P Q} (h : Tied p T p' T' P)
    (h' : ∀ r r', P r r' → Tied (f r.1) r.2 (f' r'.1) r'.2 Q) : Tied (p >>= f) T (p' >>= f') T' Q := fun F F' le => by
  rw [lazyT_bind, lazyT_bind, avg_bind', avg_bind']
  exact h _ _ fun r r' u => h' r r' u F F' le
theorem Tied.mono {p : Code S α} {p' : Code S α'} {T T' P Q} (h : Tied p T p' T' P) (u : ∀ r r', P r r' → Q r r') :
    Tied p T p' T' Q := fun F F' le => h F F' fun r r' e => le r r' (u r r' e)
theorem Tied.map {p : Code S α} {p' : Code S α'} {f : α → β} {f' : α' → β'} {T T' Q}
    (h : Tied p T p' T' fun r r' => Q (f r.1, r.2) (f' r'.1, r'.2)) : Tied (f <$> p) T (f' <$> p') T' Q :=
  h.bind fun _ _ u => .done u
/-- One cell that both tables hold alike. -/
theorem tied_call (c : Cell S) {T T' : Table S} (e : T c = T' c) {Q : c.Ans S × Table S → c.Ans S × Table S → Prop}
    (old : ∀ v, T c = some v → Q (v, T) (v, T'))
    (new : T c = none → ∀ v, Q (v, update T c (some v)) (v, update T' c (some v))) : Tied (call c) T (call c) T' Q := fun F F' le => by
  rw [avg_call, avg_call, ← e]
  cases h : T c with
  | some v => exact le _ _ (old v h)
  | none => exact avg_mono _ fun v => le _ _ (new h v)

/-! ## The key -/
def pieces (l : List S.C) : Code S (List (S.C × S.N)) := l.mapM fun c => (c, ·) <$> call (R := Cell.Ans S) (Cell.piece c)
def lookup (l : List (S.C × S.N)) (c : S.C) : S.N := ((l.find? (·.1 = c)).map (·.2)).getD (Classical.arbitrary _)
theorem look_eq (ω x) : look S ω x = (fun l => S.key ω x (lookup l)) <$> pieces (S.needs ω x) := rfl
theorem pieces_cons (c : S.C) (l) : pieces (c :: l) =
    call (R := Cell.Ans S) (Cell.piece c) >>= fun v => pieces l >>= fun r => pure ((c, v) :: r) := by
  rw [pieces, List.mapM_cons]; rfl
theorem lookup_map (g : S.C → S.N) {l : List S.C} {c} (h : c ∈ l) : lookup (l.map fun c => (c, g c)) c = g c := by
  induction l with
  | nil => cases h
  | cons d l ih =>
    by_cases e : d = c
    · subst e; simp [lookup]
    · rw [← ih ((List.mem_cons.1 h).resolve_left (Ne.symm e))]; simp [lookup, e]
theorem noDraw_bind {p : Code S α} {f : α → Code S β} (h : NoDraw p) (h' : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact h.elim
  | ask z k ih => exact fun v => ih v (h v)
theorem noDraw_pieces (l : List S.C) : NoDraw (pieces l) := by
  induction l with
  | nil => trivial
  | cons c l ih => rw [pieces_cons]; exact fun _ => noDraw_bind (p := pieces l) ih fun _ => trivial
theorem noDraw_look (ω x) : NoDraw (look S ω x) := noDraw_bind (noDraw_pieces _) fun _ => trivial
theorem noDraw_rd (o : Option S.K) (x) : NoDraw (rd o x) := by cases o <;> exact fun _ => trivial
theorem fixed_pieces (g : (c : Cell S) → c.Ans S) (l : List S.C) : fixed g (pieces l) = .pure (l.map fun c => (c, g (.piece c))) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [pieces_cons]
    refine (fixed_bind g (pieces l) _).trans ?_
    rw [ih, PMF.pure_bind]; rfl
theorem fixed_look (fit : S.Fits μ) (g : (c : Cell S) → c.Ans S) (ω x) (f : Option S.K → Code S α) :
    fixed g (look S ω x >>= f) = fixed g (f (S.key ω x fun c => g (.piece c))) := by
  rw [fixed_bind, look_eq, fixed_map, fixed_pieces, PMF.pure_map, PMF.pure_bind,
    fit.reads ω x _ _ fun c m => lookup_map (fun c => g (.piece c)) m]
/-- On a table that holds all pieces, they are read at once. -/
theorem lazyT_pieces {T : Table S} (g : S.C → S.N) (l : List S.C) (h : ∀ c ∈ l, T (.piece c) = some (g c)) :
    lazyT (Cell.dist S) (pieces l) T = .pure (l.map fun c => (c, g c), T) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [pieces_cons]
    refine (lazyT_ask_some _ (h c List.mem_cons_self)).trans ((lazyT_bind (pieces l) ..).trans ?_)
    rw [ih fun d m => h d (List.mem_cons_of_mem _ m), PMF.pure_bind]; rfl
/-- A key of which one piece was not drawn meets a fixed value with chance μ at most. -/
theorem look_rare (fit : S.Fits μ) (ω x k) {c} (m : c ∈ S.needs ω x) (T : Table S) (new : T (.piece c) = none) :
    lazy (Cell.dist S) ((fun k' => decide (k' = some k)) <$> look S ω x) T true ≤ .ofReal μ := by
  suffices all : ∀ (l : List S.C) (T : Table S), T (.piece c) = none →
      (∀ d ∈ S.needs ω x, d = c ∨ d ∈ l ∨ T (.piece d) ≠ none) →
      lazy (Cell.dist S) ((fun k' => decide (k' = some k)) <$> look S ω x) T true ≤ .ofReal μ from
    all _ T new fun d m => .inr (.inl m)
  intro l
  induction l with
  | nil =>
    intro T new full
    let g (d : S.C) : S.N := (T (.piece d)).getD (Classical.arbitrary _)
    rw [← fill _ new, bind_true]
    refine le_of_eq_of_le ?_ (fit.spread ω x g k c m)
    have one (v : S.N) : lazy (Cell.dist S) ((fun k' => decide (k' = some k)) <$> look S ω x) (update T (.piece c) (some v)) true =
        indB (decide (S.key ω x (update g c v) = some k)) := by
      rw [lazy_map, look_eq, lazy_map, lazy_eq_map, lazyT_pieces (update g c v) _ fun d md => ?_, PMF.pure_map, PMF.pure_map,
        map_true, avg_pure, fit.reads ω x _ _ fun d md => lookup_map _ md]
      by_cases e : d = c
      · subst e; rw [update_self, update_self]
      · rw [update_of_ne (fun u => e (by cases u; rfl)), update_of_ne e]
        rcases full d md with u | u | u
        · exact (e u).elim
        · cases u
        · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 u
          simp only [g, hw, Option.getD_some]
    refine (congrArg _ (funext one)).trans ?_
    rw [PMF.map_apply, avg]
    refine tsum_congr fun v => ?_
    by_cases e : S.key ω x (update g c v) = some k <;> simp [indB, e, Cell.dist]
  | cons d l ih =>
    intro T new full
    by_cases old : d = c ∨ T (.piece d) ≠ none
    · refine ih T new fun d' m' => ?_
      rcases full d' m' with u | u | u
      · exact .inl u
      · rcases List.mem_cons.1 u with rfl | u
        exacts [old.imp_right .inr, .inr (.inl u)]
      · exact .inr (.inr u)
    · obtain ⟨ne, empty⟩ := not_or.1 old
      rw [← fill _ (not_not.1 empty), bind_true]
      refine (avg_mono _ fun v => ih _ ?_ fun d' m' => ?_).trans_eq (avg_const ..)
      · rw [update_of_ne (fun u => ne (by cases u; rfl)), new]
      · by_cases e : d' = d
        · subst e; exact .inr (.inr (by rw [update_self]; nofun))
        · rw [update_of_ne fun u => e (by cases u; rfl)]
          exact (full d' m').imp_right (.imp_left fun u => (List.mem_cons.1 u).resolve_left e)
theorem countable (fit : S.Fits μ) : ∀ c : Cell S, Countable (c.Ans S) := by
  rintro (z | _ | _ | _)
  exacts [fit.countable z, inferInstance, inferInstance, inferInstance]
end Graupel.Turns.Crew.Sealed
