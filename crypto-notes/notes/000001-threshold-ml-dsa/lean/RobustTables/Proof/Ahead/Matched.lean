import RobustTables.Proof.Ahead.Rematch

/-! # The two readings of a program on matched pairs have one law -/
noncomputable section
namespace RobustTables.Ahead
open Common Function Classical
namespace Matched
variable {K I α : Type} {Y : K → Type} (μ : (k : K) → PMF (Y k))

/-- The table with one more value. -/
def put {Z : Type} {V : Z → Type} (T : (z : Z) → Option (V z)) (z : Z) (v : V z) : (z : Z) → Option (V z) := update T z (some v)
theorem put_self {Z : Type} {V : Z → Type} (T : (z : Z) → Option (V z)) (z : Z) (v : V z) : put T z v z = some v := by simp only [put, update_self]
theorem put_ne {Z : Type} {V : Z → Type} (T : (z : Z) → Option (V z)) {z y : Z} (v : V z) (e : y ≠ z) : put T z v y = T y := update_of_ne e _ T
abbrev Cells (I : Type) (Y : K → Type) := (c : K × I) → Option (Y c.1)
/-- The table after a read. -/
def grow (T : Cells I Y) (k : K) : Option I → Y k → Cells I Y
  | none, _ => T
  | some i, v => put T (k, i) v
/-- The read is a draw. -/
def New (T : Cells I Y) (k : K) (a : Option I) : Prop := ∀ i ∈ a, T (k, i) = none
theorem lazy_new {T : Cells I Y} {k : K} {a : Option I} (n : New T k a) (f : Y k → Prog (K × I) (fun c => Y c.1) α) :
    lazy (fun c : K × I => μ c.1) ((side μ k a).bind f) T = (μ k).bind fun v => lazy (fun c : K × I => μ c.1) (f v) (grow T k a v) := by
  cases a with
  | none => rfl
  | some i =>
    show lazy _ (.ask (k, i) f) T = _
    rw [lazy, n i rfl]; rfl
theorem lazy_old {T : Cells I Y} {k : K} {i : I} {v : Y k} (n : T (k, i) = some v) (f : Y k → Prog (K × I) (fun c => Y c.1) α) :
    lazy (fun c : K × I => μ c.1) ((side μ k (some i)).bind f) T = lazy (fun c : K × I => μ c.1) (f v) T := by
  show lazy _ (.ask (k, i) f) T = _
  rw [lazy, n]
theorem grow_keeps {T : Cells I Y} {k : K} {a : Option I} (n : New T k a) (v : Y k) {c : K × I} {y} (e : T c = some y) : grow T k a v c = some y := by
  cases a with
  | none => exact e
  | some i =>
    have : c ≠ (k, i) := fun x => by subst x; rw [n i rfl] at e; cases e
    exact (put_ne T v this).trans e
theorem grow_drawn {T : Cells I Y} {k : K} {a : Option I} {v : Y k} {c : K × I} (e : grow T k a v c ≠ none) : T c ≠ none ∨ c.1 = k ∧ a = some c.2 := by
  cases a with
  | none => exact .inl e
  | some i =>
    by_cases x : c = (k, i)
    · subst x; exact .inr ⟨rfl, rfl⟩
    · exact .inl (by rwa [grow, put_ne _ _ x] at e)
theorem grow_self (T : Cells I Y) (k : K) (i : I) (v : Y k) : grow T k (some i) v (k, i) = some v := put_self T (k, i) v

/-- Each drawn cell stands in a pair, and the cells of a pair hold one value. -/
structure Rel (S : Set (Twin K I)) (T T' : Cells I Y) : Prop where
  left : ∀ k i, T (k, i) ≠ none → ∃ b, (k, some i, b) ∈ S
  right : ∀ k i, T' (k, i) ≠ none → ∃ a, (k, a, some i) ∈ S
  both : ∀ k i i', (k, some i, some i') ∈ S → ∃ v, T (k, i) = some v ∧ T' (k, i') = some v
variable {μ} {S : Set (Twin K I)} {T T' : Cells I Y} {k : K} {a b : Option I}
/-- A pair that fits is new on both sides, or drawn on both sides with one value. -/
theorem Rel.cases (h : Rel S T T') (f : Fits S (k, a, b)) :
    (New T k a ∧ New T' k b) ∨ ∃ i i' v, a = some i ∧ b = some i' ∧ T (k, i) = some v ∧ T' (k, i') = some v := by
  by_cases n : New T k a
  · by_cases n' : New T' k b
    · exact .inl ⟨n, n'⟩
    simp only [New, not_forall] at n'
    obtain ⟨i', rfl, d⟩ := n'
    obtain ⟨a', m⟩ := h.right k i' d
    obtain ⟨e, ne⟩ := (f _ m rfl).2 ⟨rfl, nofun⟩
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 ne
    cases e
    obtain ⟨v, x, y⟩ := h.both k i i' m
    exact .inr ⟨i, i', v, rfl, rfl, x, y⟩
  · simp only [New, not_forall] at n
    obtain ⟨i, rfl, d⟩ := n
    obtain ⟨b', m⟩ := h.left k i d
    obtain ⟨e, ne⟩ := (f _ m rfl).1 ⟨rfl, nofun⟩
    obtain ⟨i', rfl⟩ := Option.ne_none_iff_exists'.1 ne
    cases e
    obtain ⟨v, x, y⟩ := h.both k i i' m
    exact .inr ⟨i, i', v, rfl, rfl, x, y⟩
theorem Rel.new (h : Rel S T T') (n : New T k a) (n' : New T' k b) (v : Y k) : Rel (insert (k, a, b) S) (grow T k a v) (grow T' k b v) := by
  refine ⟨fun l i d => ?_, fun l i d => ?_, fun l i i' m => ?_⟩
  · rcases grow_drawn d with d | ⟨rfl, rfl⟩
    · exact (h.left l i d).imp fun _ m => .inr m
    · exact ⟨b, .inl rfl⟩
  · rcases grow_drawn d with d | ⟨rfl, rfl⟩
    · exact (h.right l i d).imp fun _ m => .inr m
    · exact ⟨a, .inl rfl⟩
  · rcases m with m | m
    · cases m; exact ⟨v, grow_self .., grow_self ..⟩
    · exact (h.both l i i' m).imp fun _ x => ⟨grow_keeps n v x.1, grow_keeps n' v x.2⟩
theorem Rel.old (h : Rel S T T') {i i' : I} {v : Y k} (x : T (k, i) = some v) (y : T' (k, i') = some v) : Rel (insert (k, some i, some i') S) T T' := by
  refine ⟨fun l j d => (h.left l j d).imp fun _ m => .inr m, fun l j d => (h.right l j d).imp fun _ m => .inr m, fun l j j' m => ?_⟩
  rcases m with m | m
  · cases m; exact ⟨v, x, y⟩
  · exact h.both l j j' m

/-- The values `g` agree with the table. -/
def Ext (T : Cells I Y) (g : (c : K × I) → Y c.1) : Prop := ∀ c v, T c = some v → g c = v
theorem ext_exists (μ : (k : K) → PMF (Y k)) (T : Cells I Y) : ∃ g, Ext T g :=
  ⟨fun c => (T c).getD (μ c.1).support_nonempty.some, fun c v e => by simp only [e, Option.getD_some]⟩

theorem agree {P : K → Prop} (q : Prog (Twin K I) (fun w => Y w.1) α) {S T T'} (h : Rel S T T') (w : ∀ g, Ext T g → Walk P g q S fun _ _ => True) :
    lazy (fun c : K × I => μ c.1) (left μ q) T = lazy (fun c : K × I => μ c.1) (right μ q) T' := by
  induction q generalizing S T T' with
  | ret a => rfl
  | draw l f ih =>
    show l.bind _ = l.bind _
    refine PMF.ext fun y => ?_
    simp only [PMF.bind_apply]
    refine tsum_congr fun c => ?_
    by_cases m : c ∈ l.support
    · exact congrArg (fun r : PMF α => l c * r y) (ih c h fun g e => w g e c m)
    · rw [not_not.1 (mt (PMF.mem_support_iff l c).2 m), zero_mul, zero_mul]
  | ask x f ih =>
    obtain ⟨k, a, b⟩ := x
    obtain ⟨g₀, e₀⟩ := ext_exists μ T
    have next {T₁ : Cells I Y} {v : Y k} (m : ∀ c y, T c = some y → T₁ c = some y) (s : ∀ i ∈ a, T₁ (k, i) = some v) (g) (e : Ext T₁ g) :
        Walk P g (f v) (insert (k, a, b) S) fun _ _ => True := by
      have := w g fun c y d => e c y (m c y d)
      by_cases p : P k
      · obtain ⟨i, d, r⟩ := this.2.1 p
        rwa [e (k, i) v (s i (congrArg Prod.fst d))] at r
      · exact this.2.2 p v
    show lazy _ ((side μ k a).bind fun r => left μ (f r)) T = lazy _ ((side μ k b).bind fun r => right μ (f r)) T'
    rcases h.cases (w g₀ e₀).1 with ⟨n, n'⟩ | ⟨i, i', v, rfl, rfl, x, y⟩
    · rw [lazy_new μ n, lazy_new μ n']
      refine congrArg _ (funext fun v => ih v (h.new n n' v) (next (fun c y d => grow_keeps n v d) ?_))
      rintro i rfl; exact grow_self ..
    · rw [lazy_old μ x, lazy_old μ y]
      exact ih v (h.old x y) (next (fun _ _ d => d) fun j d => by cases d; exact x)
end Matched

theorem rematch : Rematch := fun _ _ _ _ _ _ q h =>
  Matched.agree q (S := ∅) ⟨fun _ _ d => absurd rfl d, fun _ _ d => absurd rfl d, nofun⟩ fun g _ => h g

end RobustTables.Ahead
