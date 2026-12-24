import ExactSeeds.Proof.ReduceTape
/-! # Draws beside reads that fill empty cells -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {Z α β γ δ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

theorem laysSeq {Rel : α → β → Prop} {Rel₂ : γ → δ → Prop} {p : PMF α} {p' : PMF β} {f : α → PMF γ} {f' : β → PMF δ}
    (c : Coupled Rel 1 0 p p') (c₂ : ∀ a b, Rel a b → Coupled Rel₂ 1 0 (f a) (f' b)) :
    Coupled Rel₂ 1 0 (p.bind f) (p'.bind f') := by
  simpa using c.bind c₂
/-- `T'` holds all that `T` holds. -/
def TabWithin (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Extends.refl' (S : Set Z) (T : Tab V) : Extends S T T := ⟨fun _ _ h => h, fun _ _ => rfl⟩
theorem Extends.join {S S' : Set Z} {T T' T'' : Tab V} (h : Extends S T T') (h' : Extends S' T' T'') :
    Extends (S ∪ S') T T'' :=
  ⟨fun z v e => h'.1 z v (h.1 z v e), fun z hz => (h'.2 z fun m => hz (.inr m)).trans (h.2 z fun m => hz (.inl m))⟩
theorem Extends.wider {S S' : Set Z} {T T' : Tab V} (h : Extends S T T') (hS : S ⊆ S') : Extends S' T T' :=
  ⟨h.1, fun z hz => h.2 z fun m => hz (hS m)⟩
/-- A fact on a value and a table that stays true on larger tables. -/
def TabLasting (Post : α → Tab V → Prop) : Prop := ∀ a T T', Post a T → TabWithin T T' → Post a T'
/-- On a table whose cells in `S` are empty, the reads of `p` give the draws of `q`, fill cells of `S` only, and leave a table that
meets `Post`. -/
def Lays (ν : (z : Z) → PMF (V z)) (S : Set Z) (q : Prog Empty (fun _ => Unit) α) (p : Prog Z V α) (Post : α → Tab V → Prop) :
    Prop := ∀ T : Tab V, (∀ z ∈ S, T z = none) →
  Coupled (fun l r => l.1 = r.1 ∧ Extends S T r.2 ∧ Post l.1 r.2) 1 0 (lawWith noHost q ()) (lawWith (ro ν) p T)
namespace Lays
theorem call (z : Z) : Lays ν {z} (sample (ν z)) (call z) fun v T => T z = some v := fun T h => by
  rw [lawWith_sample, lawWith_call, ro_none ν (h z rfl)]
  refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
  rintro v _ rfl
  refine ⟨rfl, ⟨fun y w e => ?_, fun y hy => update_of_ne hy _ _⟩, update_self z (some v) T⟩
  have : y ≠ z := by rintro rfl; rw [h y rfl] at e; cases e
  exact (update_of_ne this _ _).trans e
theorem mono {S S' : Set Z} {q p} {Post Post' : α → Tab V → Prop} (h : Lays ν S q p Post) (hS : S ⊆ S')
    (hP : ∀ a T, Post a T → Post' a T) : Lays ν S' q p Post' := fun T e =>
  (h T fun z m => e z (hS m)).mono (fun _ _ r => ⟨r.1, r.2.1.wider hS, hP _ _ r.2.2⟩) le_rfl le_rfl
theorem pure (a : α) : Lays ν ∅ (Pure.pure a) (Pure.pure a : Prog Z V α) fun b _ => b = a := fun _ _ =>
  Coupled.pure ⟨rfl, Extends.refl' _ _, rfl⟩
theorem bind {S S' : Set Z} {q p} {Post : α → Tab V → Prop} {g : α → Prog Empty (fun _ => Unit) β} {f : α → Prog Z V β}
    {Post' : α → β → Tab V → Prop} (d : Disjoint S S') (l : TabLasting Post) (h : Lays ν S q p Post)
    (h' : ∀ a, Lays ν S' (g a) (f a) (Post' a)) :
    Lays ν (S ∪ S') (q >>= g) (p >>= f) fun b T => ∃ a, Post a T ∧ Post' a b T := fun T e => by
  rw [lawWith_seq, lawWith_seq]
  refine laysSeq (h T fun z m => e z (.inl m)) ?_
  rintro ⟨a, ⟨⟩⟩ ⟨_, T'⟩ ⟨rfl, x, y⟩
  refine (h' a T' fun z m => (x.2 z fun m' => Set.disjoint_left.1 d m' m).trans (e z (.inr m))).mono ?_ le_rfl le_rfl
  exact fun _ _ r => ⟨r.1, x.join r.2.1, a, l _ _ _ y r.2.1.1, r.2.2⟩
theorem map {S : Set Z} {q p} {Post : α → Tab V → Prop} (h : Lays ν S q p Post) (f : α → β) :
    Lays ν S (f <$> q) (f <$> p) fun b T => ∃ a, b = f a ∧ Post a T := fun T e => by
  rw [lawWith_map, lawWith_map]
  exact Coupled.map ((h T e).mono (fun _ _ r => ⟨congrArg f r.1, r.2.1, _, rfl, r.2.2⟩) le_rfl le_rfl)
theorem each {n : ℕ} {g : Fin n → Prog Empty (fun _ => Unit) α} {f : Fin n → Prog Z V α} {Post : Fin n → α → Tab V → Prop}
    (S : Fin n → Set Z) (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (l : ∀ i, TabLasting (Post i))
    (h : ∀ i, Lays ν (S i) (g i) (f i) (Post i)) :
    Lays ν (⋃ i, S i) (Common.each n g) (Common.each n f) fun v T => ∀ i, Post i (v i) T := by
  induction n with
  | zero => exact (pure _).mono (Set.empty_subset _) fun _ _ _ i => i.elim0
  | succ n ih =>
    have ih := ih (fun i => S i.succ) (fun i j e => hS _ _ fun e' => e (Fin.succ_injective _ e')) (fun i => l _) fun i => h _
    have d : Disjoint (S 0) (⋃ i : Fin n, S i.succ) := Set.disjoint_iUnion_right.2 fun i => hS _ _ (Fin.succ_ne_zero i).symm
    have b := bind (Post' := fun a (b : Fin (n + 1) → α) T => ∃ w : Fin n → α, b = Fin.cons a w ∧ ∀ i, Post i.succ (w i) T)
      d (l 0) (h 0) fun a => ih.map fun w => (Fin.cons a w : Fin (n + 1) → α)
    rw [each_succ, each_succ]
    simp only [bind_pure_comp]
    refine b.mono ?_ ?_
    · exact Set.union_subset (Set.subset_iUnion S 0) (Set.iUnion_subset fun i => Set.subset_iUnion S i.succ)
    · rintro v T ⟨a, ha, w, rfl, hw⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using ha
      · simpa only [Fin.cons_succ] using hw j
/-- `n` such steps, each on cells of its own. -/
theorem many {n : ℕ} {g : ℕ → Prog Empty (fun _ => Unit) α} {f : ℕ → Prog Z V α} {Post : ℕ → α → Tab V → Prop} (d : α)
    (S : ℕ → Set Z) (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (l : ∀ i, TabLasting (Post i))
    (h : ∀ i, Lays ν (S i) (g i) (f i) (Post i)) :
    Lays ν (⋃ i, S i) (readMany n g d) (readMany n f d) fun v T => ∀ i, if i < n then Post i (v i) T else v i = d := by
  refine ((each (fun i : Fin n => S i) (fun i j e => hS _ _ fun e' => e (Fin.ext e')) (fun i => l _) fun i => h _).map _).mono
    (Set.iUnion_subset fun i => Set.subset_iUnion S i.val) ?_
  rintro v T ⟨w, rfl, hw⟩ i
  split_ifs with c
  · simpa only [dif_pos c] using hw ⟨i, c⟩
  · exact dif_neg c
/-- A step of this kind at the head of two programs. -/
theorem step {S : Set Z} {q p} {Post : α → Tab V → Prop} (h : Lays ν S q p Post) {T : Tab V} (e : ∀ z ∈ S, T z = none)
    {g : α → Prog Empty (fun _ => Unit) β} {f : α → Prog Z V γ} {Rel : β × Unit → γ × Tab V → Prop}
    (k : ∀ a T', Extends S T T' → Post a T' → Coupled Rel 1 0 (lawWith noHost (g a) ()) (lawWith (ro ν) (f a) T')) :
    Coupled Rel 1 0 (lawWith noHost (q >>= g) ()) (lawWith (ro ν) (p >>= f) T) := by
  rw [lawWith_seq, lawWith_seq]
  refine laysSeq (h T e) ?_
  rintro ⟨a, ⟨⟩⟩ ⟨_, T'⟩ ⟨rfl, x, y⟩
  exact k a T' x y
end Lays
theorem Gives.stepT {T : Tab V} {p : Prog Z V α} {a : α} (h : Gives ν T p a) (f : α → Prog Z V β) :
    lawWith (ro ν) (p >>= f) T = lawWith (ro ν) (f a) T := by
  rw [lawWith_seq, h, PMF.pure_bind]
theorem Gives.manyT {T : Tab V} {n : ℕ} {f : ℕ → Prog Z V α} {v : ℕ → α} {d : α}
    (h : ∀ i, if i < n then Gives ν T (f i) (v i) else v i = d) : Gives ν T (readMany n f d) v := by
  have g := (Gives.each (f := fun i : Fin n => f i) (v := fun i => v i) fun i => (if_pos i.2).mp (h i)).map
    fun v i => if h : i < n then v ⟨i, h⟩ else d
  have e : (fun i => if h : i < n then v (⟨i, h⟩ : Fin n) else d) = v := by
    funext i
    split_ifs with c
    · rfl
    · exact ((if_neg c).mp (h i)).symm
  exact e ▸ g
end ExactSeeds.Proof.Reduce
