import MoulinTables.Proof.Two.Wire.Locks.Base
import MoulinTables.Proof.Wire.Locks.Rare.Tools

/-! # All cells of the garblers of an attempt, read at once -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Tables
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (coupled_binds coupled_seq coupled_maps)
open scoped ENNReal

section General
variable {Z ι : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} (c : ι → Z)
def grab : List ι → Prog Z V Unit
  | [] => pure ()
  | i :: l => call (R := V) (c i) >>= fun _ => grab l
def put (w : (i : ι) → V (c i)) : List ι → Tab V → Tab V
  | [], K => K
  | i :: l, K => put w l (update K (c i) (some (w i)))
theorem put_off (w) (l : List ι) (K : Tab V) {z : Z} (h : ∀ i ∈ l, z ≠ c i) : put c w l K z = K z := by
  induction l generalizing K with
  | nil => rfl
  | cons i l ih => rw [put, ih _ fun j m => h j (List.mem_cons_of_mem _ m), update_of_ne (h i List.mem_cons_self)]
theorem put_on (inj : Injective c) (w) (l : List ι) (K : Tab V) {i : ι} (h : i ∈ l) : put c w l K (c i) = some (w i) := by
  induction l generalizing K with
  | nil => cases h
  | cons j l ih =>
    rw [put]
    by_cases m : i ∈ l
    · exact ih _ m
    · obtain rfl := (List.mem_cons.1 h).resolve_right m
      rw [put_off c w l _ fun j hj e => m (by rwa [inj e]), update_self]
theorem put_congr {w w'} (l : List ι) (K : Tab V) (h : ∀ i ∈ l, w i = w' i) : put c w l K = put c w' l K := by
  induction l generalizing K with
  | nil => rfl
  | cons i l ih => rw [put, put, h i List.mem_cons_self, ih _ fun j m => h j (List.mem_cons_of_mem _ m)]
theorem grab_drawn (l : List ι) (K : Tab V) (h : ∀ i ∈ l, K (c i) ≠ none) : lawWith (ro ν) (grab c l) K = .pure ((), K) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (h i List.mem_cons_self)
    rw [grab, lawWith_seq, lawWith_call, ro_some _ e, PMF.pure_bind, ih fun j m => h j (List.mem_cons_of_mem _ m)]
variable [∀ i, Fintype (V (c i))] [∀ i, Nonempty (V (c i))] [Fintype ((i : ι) → V (c i))]
theorem grab_new (inj : Injective c) (law : ∀ i, ν (c i) = unif _) (l : List ι) (nd : l.Nodup) (K : Tab V) (h : ∀ i ∈ l, K (c i) = none) :
    lawWith (ro ν) (grab c l) K = (unif ((i : ι) → V (c i))).map fun w => ((), put c w l K) := by
  induction l generalizing K with
  | nil => exact ext_mean fun g => by rw [mean_map]; exact (mean_pure _ _).trans (mean_const _ _).symm
  | cons i l ih =>
    obtain ⟨n, nd⟩ := List.nodup_cons.1 nd
    refine ext_mean fun g => ?_
    have split (φ : ((i : ι) → V (c i)) → ℝ≥0∞) :
        mean (unif (V (c i))) (fun v => mean (unif ((i : ι) → V (c i))) fun w => φ (update w i v)) = mean (unif ((i : ι) → V (c i))) φ := by
      let e : Equiv.Perm (V (c i) × ((i : ι) → V (c i))) := Involutive.toPerm (fun x => (x.2 i, update x.2 i x.1)) fun x => by simp
      have := mean_unif_equiv e fun x => φ x.2
      rw [mean_unif_prod, mean_unif_prod] at this
      exact this.trans (mean_const (unif (V (c i))) (mean (unif ((i : ι) → V (c i))) φ))
    rw [grab, lawWith_seq, lawWith_call, ro_none _ (h i List.mem_cons_self), PMF.bind_map, mean_bind, law, mean_map, ← split]
    refine mean_congr _ fun v _ => ?_
    dsimp only [comp_def]
    rw [ih nd _ fun j m => (update_of_ne (fun e => n (by rwa [← inj e])) _ _).trans (h j (List.mem_cons_of_mem _ m)), mean_map]
    refine mean_congr _ fun w _ => congrArg g (Prod.ext rfl ?_)
    dsimp only
    rw [put, update_self]
    exact put_congr c l _ fun j m => (update_of_ne (fun e : j = i => n (e ▸ m)) _ _).symm
end General

variable {p : Profile} (R : Rings p)
/-- The cells of one garbler. -/
inductive Ent | first (i : Fin 5) (x : Res p i) | last (d : R.Digit) | bundle (b : Bool) | row (t : Cell p) (k : p.Party) | tables | rows
instance : Finite (Ent R) := Finite.of_surjective (α := ((i : Fin 5) × Res p i) ⊕ R.Digit ⊕ Bool ⊕ (Cell p × p.Party) ⊕ Bool)
  (fun | .inl x => .first x.1 x.2 | .inr (.inl d) => .last d | .inr (.inr (.inl b)) => .bundle b | .inr (.inr (.inr (.inl x))) => .row x.1 x.2
       | .inr (.inr (.inr (.inr b))) => if b then .tables else .rows) fun
  | .first i x => ⟨.inl ⟨i, x⟩, rfl⟩ | .last d => ⟨.inr (.inl d), rfl⟩ | .bundle b => ⟨.inr (.inr (.inl b)), rfl⟩
  | .row t k => ⟨.inr (.inr (.inr (.inl (t, k)))), rfl⟩ | .tables => ⟨.inr (.inr (.inr (.inr true))), rfl⟩
  | .rows => ⟨.inr (.inr (.inr (.inr false))), rfl⟩
instance : Fintype (Ent R) := Fintype.ofFinite _
variable {R}
def place (a : Name) : p.Party × Ent R → Slot R
  | (g, .first i x) => .spot (.first a g i x) | (g, .last d) => .spot (.last a g d) | (g, .bundle b) => .spot (.bundle a g b)
  | (g, .row t k) => .spot (.row a g t k) | (g, .tables) => .tables a g | (g, .rows) => .rows a g
/-- The attempt whose garblers own a cell. -/
def owner : Slot R → Option Name
  | .spot (.first a ..) | .spot (.last a ..) | .spot (.bundle a ..) | .spot (.row a ..) | .tables a _ | .rows a _ => some a
  | _ => none
theorem owner_place (a : Name) (i : p.Party × Ent R) : owner (place a i) = some a := by obtain ⟨g, e⟩ := i; cases e <;> rfl
theorem place_inj (a : Name) : Injective (place (R := R) a) := by
  rintro ⟨g, e⟩ ⟨g', e'⟩ h
  cases e <;> cases e' <;> simp only [place] at h <;> cases h <;> rfl
instance (a : Name) (i : p.Party × Ent R) : Fintype (place a i).Val := match i with
  | (_, .first ..) => inferInstanceAs (Fintype (Exit R)) | (_, .last _) | (_, .row ..) => inferInstanceAs (Fintype R.K)
  | (_, .bundle _) => inferInstanceAs (Fintype (Bunch R)) | (_, .tables) => inferInstanceAs (Fintype (Garbled R))
  | (_, .rows) => inferInstanceAs (Fintype (Rows R))
instance (a : Name) (i : p.Party × Ent R) : Nonempty (place a i).Val := match i with
  | (_, .first ..) => ⟨(0 : Exit R)⟩ | (_, .last _) | (_, .row ..) => ⟨(0 : R.K)⟩
  | (_, .bundle _) => ⟨(0 : Bunch R)⟩ | (_, .tables) => ⟨(0 : Garbled R)⟩ | (_, .rows) => ⟨(0 : Rows R)⟩
theorem law_place (a : Name) (i : p.Party × Ent R) : Slot.law (place a i) = unif _ := by
  obtain ⟨g, e⟩ := i
  cases e <;> exact congrArg (fun i => @unif _ i _) (Subsingleton.elim _ _)
abbrev Whole (a : Name) := (i : p.Party × Ent R) → (place a i).Val
def garbledOf {a : Name} (w : Whole (R := R) a) (g : p.Party) : Garbled R := (fun i x => w (g, .first i x), fun d => w (g, .last d), fun b => w (g, .bundle b))
def tablesOf {a : Name} (w : Whole (R := R) a) (g : p.Party) : Garbled R := w (g, .tables)
def rowsOf {a : Name} (w : Whole (R := R) a) (g : p.Party) : Rows R := w (g, .rows)
def rowOf {a : Name} (w : Whole (R := R) a) (g : p.Party) (t : Cell p) (k : p.Party) : R.K := w (g, .row t k)
/-- The covers become the plain values plus the streams. -/
def turn {a : Name} (P : p.Party → Garbled R) (Q : p.Party → Rows R) (w : Whole (R := R) a) : Whole (R := R) a
  | (g, .first i x) => (tablesOf w g).1 i x | (g, .last d) => (tablesOf w g).2.1 d | (g, .bundle b) => (tablesOf w g).2.2 b
  | (g, .row t k) => (if k ∈ R.garblers a then rowsOf w g t k else rowOf w g t k : R.K)
  | (g, .tables) => P g + garbledOf w g
  | (g, .rows) => (fun t k => if k ∈ R.garblers a then Q g t k + rowOf w g t k else rowsOf w g t k : Rows R)
theorem turn_inj {a : Name} (P Q) : Injective (turn (R := R) (a := a) P Q) := fun w w' h => by
  have e (i) := congrFun h i
  have t (g) : garbledOf w g = garbledOf w' g := add_left_cancel (e (g, .tables))
  have r (g t k) : rowOf w g t k = rowOf w' g t k ∧ rowsOf w g t k = rowsOf w' g t k := by
    have x : (if k ∈ R.garblers a then rowsOf w g t k else rowOf w g t k) = if k ∈ R.garblers a then rowsOf w' g t k else rowOf w' g t k :=
      e (g, .row t k)
    have y : (if k ∈ R.garblers a then Q g t k + rowOf w g t k else rowsOf w g t k) =
        if k ∈ R.garblers a then Q g t k + rowOf w' g t k else rowsOf w' g t k := congrFun (congrFun (e (g, .rows)) t) k
    split_ifs at x y
    exacts [⟨add_left_cancel y, x⟩, ⟨x, y⟩]
  funext ⟨g, x⟩
  cases x with
  | first i x => exact congrArg (·.1 i x) (t g)
  | last d => exact congrArg (·.2.1 d) (t g)
  | bundle b => exact congrArg (·.2.2 b) (t g)
  | row t k => exact (r g t k).1
  | rows => exact funext fun t => funext fun k => (r g t k).2
  | tables =>
    exact Prod.ext (funext fun i => funext fun x => e (g, .first i x)) (Prod.ext (funext fun d => e (g, .last d)) (funext fun b => e (g, .bundle b)))

/-- Reads all cells of the garblers of an attempt. -/
def grabAll (a : Name) : Code R Unit := grab (place a) univ.toList
/-- The cells on the left hold `w`, and those on the right hold the turned values. -/
def Tied (a : Name) (P : p.Party → Garbled R) (Q : p.Party → Rows R) (K K' : Cells R) : Prop :=
  ∃ w : Whole a, ∀ i, K (place a i) = some (w i) ∧ K' (place a i) = some (turn P Q w i)
theorem grab_tied {a : Name} {P Q} {K K' : Cells R} (h : Tied a P Q K K') : lawWith (ro Slot.law) (grabAll a) K = .pure ((), K) ∧
    lawWith (ro Slot.law) (grabAll a) K' = .pure ((), K') :=
  let ⟨_, h⟩ := h; ⟨grab_drawn _ _ _ fun i _ => (h i).1 ▸ Option.some_ne_none _, grab_drawn _ _ _ fun i _ => (h i).2 ▸ Option.some_ne_none _⟩
theorem grab_fresh (a : Name) (P Q) {K K' : Cells R} (h : ∀ i, K (place a i) = none ∧ K' (place a i) = none) :
    Coupled (fun r r' => Tied a P Q r.2 r'.2 ∧ ∀ z, owner z ≠ some a → r.2 z = K z ∧ r'.2 z = K' z) 1 0
      (lawWith (ro Slot.law) (grabAll a) K) (lawWith (ro Slot.law) (grabAll a) K') := by
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (turn_inj (R := R) (a := a) P Q))
  rw [grabAll, grab_new _ (place_inj a) (law_place a) _ (nodup_toList _) K fun i _ => (h i).1,
    grab_new _ (place_inj a) (law_place a) _ (nodup_toList _) K' fun i _ => (h i).2]
  conv_rhs => rw [← unif_map_equiv e, PMF.map_comp]
  refine coupled_maps _ fun w _ => ⟨⟨w, fun i => ⟨put_on _ (place_inj a) _ _ _ (by simp), put_on _ (place_inj a) _ _ _ (by simp)⟩⟩, fun z hz => ?_⟩
  have n (i) (_ : i ∈ (univ : Finset (p.Party × Ent R)).toList) : z ≠ place a i := fun e => hz (e ▸ owner_place a i)
  exact ⟨put_off _ _ _ _ n, put_off _ _ _ _ n⟩

end MoulinTables.Two.Wire.Locks.Tables
