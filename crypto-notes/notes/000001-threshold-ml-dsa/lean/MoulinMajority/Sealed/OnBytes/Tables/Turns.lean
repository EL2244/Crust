import Common.Hops.Proof.Table
import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Threshold.Proof.AverageFrom
/-! # A table read through an involution that acts group by group keeps its distribution -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Turn
open Classical Function Common Common.Hop Common.Threshold.Witness
open scoped ENNReal
variable {O Z I α : Type} {VO : O → Type} {V : Z → Type}

theorem fixed_via {Z' : Type} {V' : Z' → Type} (g : (z : Z') → V' z) (r : (z : Z) → Prog Z' V' (V z)) (hr : ∀ z, NoDraw (r z)) (p : Prog Z V α) :
    fixed g (p.via r) = fixed (fun z => eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask z k ih =>
    refine (fixed_bind (g := g) (r z) fun y => (k y).via r).trans ?_
    rw [fixed_eval g (hr z), PMF.pure_bind]; exact ih _
theorem unif_turned {A : Type} [Fintype A] [Nonempty A] {φ : A → A} (h : Involutive φ) : (unif A).map φ = unif A := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (φ b) fun a ha => if_neg fun e => ha (by rw [e, h])]
  simp [PMF.uniformOfFintype_apply, h b]
variable [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] [∀ z, Countable (VO z)] (νO : (z : O) → PMF (VO z)) (γ : Z → I) [∀ i, Fintype {z // γ z = i}]
theorem turned (Φ : ((z : Z) → V z) → (z : Z) → V z) (twice : Involutive Φ) (near : ∀ g g' z, (∀ y, γ y = γ z → g y = g' y) → Φ g z = Φ g' z)
    (rd : (z : O ⊕ Z) → Prog (O ⊕ Z) (Two VO V) (Two VO V z)) (still : ∀ z, NoDraw (rd z)) (left : ∀ g z, eval g (rd (.inl z)) = g (.inl z))
    (right : ∀ g z, eval g (rd (.inr z)) = Φ (fun y => g (.inr y)) z) (p : Prog (O ⊕ Z) (Two VO V) Prop) :
    lazy (laws νO fun z => unif (V z)) (p.via rd) (fun _ => none) True = lazy (laws νO fun z => unif (V z)) p (fun _ => none) True := by
  let W (i : I) := {z // γ z = i}
  let U (i : I) (w : W i) := V w.1
  let e : O ⊕ Z → O ⊕ (i : I) × W i := Sum.map id fun z => ⟨γ z, z, rfl⟩
  let m : (z : O ⊕ Z) → Two VO (fun c : (i : I) × W i => U c.1 c.2) (e z) → Two VO V z := fun | .inl _ => id | .inr _ => id
  have he : Injective e := Sum.map_injective.2 ⟨injective_id, fun a b c => congrArg (fun y : (i : I) × W i => y.2.1) c⟩
  let F (i : I) := (w : W i) → U i w
  let ν₂ : (z : O ⊕ I) → PMF (Two VO F z) := laws νO fun _ => unif _
  let grouped (q : Prog (O ⊕ Z) (Two VO V) Prop) : Prog (O ⊕ I) (Two VO F) Prop := (q.via fun z => m z <$> call (e z)).via curried
  have one (q) : lazy ν₂ (grouped q) (fun _ => none) = lazy (laws νO fun z => unif (V z)) q fun _ => none :=
    Eq.trans (by convert Moment.tables.2.1 O I Prop VO νO W U (q.via fun z => m z <$> call (e z)))
      (Moment.tables.1 _ _ _ _ _ (laws νO fun z => unif (V z)) (laws νO fun c => unif (U c.1 c.2)) e m q he fun z => by cases z <;> exact PMF.map_id _)
  let ext (i : I) (f : F i) : (z : Z) → V z := fun z => if h : γ z = i then f ⟨z, h⟩ else Classical.arbitrary _
  let φ (i : I) (f : F i) : F i := fun w => Φ (ext i f) w.1
  have hφ (i) : Involutive (φ i) := fun f => funext fun w => by
    show Φ (ext i (φ i f)) w.1 = _
    rw [near _ (Φ (ext i f)) w.1 fun y c => dif_pos (c.trans w.2), twice]; exact dif_pos w.2
  let m' : (z : O ⊕ I) → Two VO F (id z) → Two VO F z := fun | .inl _ => id | .inr i => φ i
  have two := Moment.tables.1 _ _ _ _ _ ν₂ ν₂ id m' (grouped p) injective_id fun z => by
    cases z; exacts [PMF.map_id _, unif_turned (A := F _) (hφ _)]
  have : ∀ z, Countable (Two VO F z) := fun z => by cases z <;> infer_instance
  have same (h : (z : O ⊕ I) → Two VO F z) : fixed h ((grouped p).via fun z => m' z <$> call (id z)) = fixed h (grouped (p.via rd)) := by
    have nc : ∀ c, NoDraw (curried (O := O) (VO := VO) (W := W) (U := U) c) := fun c => by cases c <;> exact fun _ => trivial
    simp only [grouped]
    rw [fixed_via _ _ fun _ => noDraw_map _ (noDraw_call _), fixed_via _ _ nc, fixed_via _ _ fun _ => noDraw_map _ (noDraw_call _),
      fixed_via _ _ nc, fixed_via _ _ fun _ => noDraw_map _ (noDraw_call _), fixed_via _ _ still]
    refine congrArg (fixed · p) (funext fun z => ?_)
    cases z with
    | inl z => rw [left]; rfl
    | inr z =>
      rw [right]
      refine near _ _ z fun y c => ?_
      show (if h' : γ y = γ z then h (.inr (γ z)) ⟨y, h'⟩ else _) = h (.inr (γ y)) ⟨y, rfl⟩
      rw [dif_pos c]
      generalize γ z = i at c ⊢
      subst c; rfl
  rw [← one, ← one, ← two]
  exact le_antisymm (lazy_le_lazy _ _ _ _ fun h => (congrArg (· True) (same h)).ge) (lazy_le_lazy _ _ _ _ fun h => (congrArg (· True) (same h)).le)
/-- Reads the points of l into the table u. -/
def readAll : List Z → ((z : Z) → V z) → Prog (O ⊕ Z) (Two VO V) ((z : Z) → V z)
  | [], u => .ret u
  | z :: l, u => .ask (.inr z) fun v => readAll l (update u z v)
omit [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] [∀ z, Countable (VO z)] in
theorem readAll_at (g : (z : O ⊕ Z) → Two VO V z) (l : List Z) (u) :
    NoDraw (readAll (VO := VO) l u) ∧ ∀ y, y ∈ l ∨ u y = g (.inr y) → eval g (readAll l u) y = g (.inr y) := by
  induction l generalizing u with
  | nil => exact ⟨trivial, fun y h => h.elim nofun id⟩
  | cons z l ih =>
    refine ⟨fun v => (ih _).1, fun y h => (ih _).2 y ?_⟩
    by_cases c : y = z
    · subst c; exact .inr (update_self ..)
    · exact h.imp (fun m => (List.mem_cons.1 m).resolve_left c) fun e => (update_of_ne c ..).trans e
/-- The same with a reader that takes the whole group. -/
theorem turns (Φ : ((z : Z) → V z) → (z : Z) → V z) (twice : Involutive Φ) (near : ∀ g g' z, (∀ y, γ y = γ z → g y = g' y) → Φ g z = Φ g' z) :
    ∃ rd : (z : O ⊕ Z) → Prog (O ⊕ Z) (Two VO V) (Two VO V z), (∀ z, NoDraw (rd z)) ∧ (∀ g z, eval g (rd (.inl z)) = g (.inl z)) ∧
      (∀ g z, eval g (rd (.inr z)) = Φ (fun y => g (.inr y)) z) ∧ ∀ p : Prog (O ⊕ Z) (Two VO V) Prop,
      lazy (laws νO fun z => unif (V z)) (p.via rd) (fun _ => none) True = lazy (laws νO fun z => unif (V z)) p (fun _ => none) True := by
  let l (z : Z) : List Z := (Finset.univ : Finset {y // γ y = γ z}).toList.map (·.1)
  let rd : (z : O ⊕ Z) → Prog (O ⊕ Z) (Two VO V) (Two VO V z) := fun
    | .inl z => call (Sum.inl z) | .inr z => (Φ · z) <$> readAll (l z) fun _ => Classical.arbitrary _
  have a : ∀ z, NoDraw (rd z) := fun z => by
    cases z with
    | inl z => exact noDraw_call _
    | inr z =>
      have (l : List Z) (u) : NoDraw (readAll (O := O) (VO := VO) (V := V) l u) := by
        induction l generalizing u with
        | nil => trivial
        | cons z l ih => exact fun v => ih _
      exact noDraw_map _ (this ..)
  have c : ∀ g z, eval g (rd (.inr z)) = Φ (fun y => g (.inr y)) z := fun g z =>
    (eval_map ..).trans (near _ _ z fun y e => (readAll_at g _ _).2 y (.inl (List.mem_map.2 ⟨⟨y, e⟩, by simp, rfl⟩)))
  exact ⟨rd, a, fun _ _ => rfl, c, turned νO γ Φ twice near rd a (fun _ _ => rfl) c⟩
end MoulinMajority.Sealed.OnBytes.Turn
