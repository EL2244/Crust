import Common.Tools.OracleTable
import Common.Tools.Coupled
/-! # Reads of full and of empty cells of a table -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}


/-- The program gives `a` from the table `T` and leaves it as it is. -/
def Gives (ν : (z : Z) → PMF (V z)) (T : Tab V) (p : Prog Z V α) (a : α) : Prop := lawWith (ro ν) p T = .pure (a, T)
theorem Gives.pure (T : Tab V) (a : α) : Gives ν T (pure a) a := rfl
theorem Gives.call {T : Tab V} {z : Z} {v : V z} (h : T z = some v) : Gives ν T (call z) v := (lawWith_call _ z T).trans (ro_some ν h)
theorem Gives.bind {T : Tab V} {p : Prog Z V α} {f : α → Prog Z V β} {a : α} {b : β} (h : Gives ν T p a)
    (h' : Gives ν T (f a) b) : Gives ν T (p >>= f) b := by
  unfold Gives at h h' ⊢
  rw [lawWith_seq, h, PMF.pure_bind, h']
theorem Gives.map {T : Tab V} {p : Prog Z V α} {a : α} (h : Gives ν T p a) (f : α → β) : Gives ν T (f <$> p) (f a) := by
  rw [← bind_pure_comp]
  exact h.bind (Gives.pure T _)
theorem Gives.each {T : Tab V} {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} (h : ∀ i, Gives ν T (f i) (v i)) :
    Gives ν T (each n f) v := by
  induction n with
  | zero => exact (Subsingleton.elim Fin.elim0 v) ▸ Gives.pure T _
  | succ n ih =>
    rw [each_succ]
    refine (h 0).bind ((ih fun i => h i.succ).bind ?_)
    rw [show (Fin.cons (v 0) fun i => v i.succ : Fin (n + 1) → α) = v from Fin.cons_self_tail v]
    exact Gives.pure T v
/-- `T'` holds all that `T` holds, and differs from it only on `S`. -/
def Extends (S : Set Z) (T T' : Tab V) : Prop := (∀ z v, T z = some v → T' z = some v) ∧ ∀ z, z ∉ S → T' z = T z
theorem Extends.refl (S : Set Z) (T : Tab V) : Extends S T T := ⟨fun _ _ h => h, fun _ _ => rfl⟩
theorem Extends.mono {S S' : Set Z} {T T' : Tab V} (h : Extends S T T') (hS : S ⊆ S') : Extends S' T T' :=
  ⟨h.1, fun z hz => h.2 z fun m => hz (hS m)⟩
theorem Extends.trans {S S' : Set Z} {T T' T'' : Tab V} (h : Extends S T T') (h' : Extends S' T' T'') :
    Extends (S ∪ S') T T'' :=
  ⟨fun z v e => h'.1 z v (h.1 z v e), fun z hz => (h'.2 z fun m => hz (.inr m)).trans (h.2 z fun m => hz (.inl m))⟩
theorem Extends.univ {S : Set Z} {T T' : Tab V} (h : Extends S T T') : Extends Set.univ T T' := h.mono (Set.subset_univ _)
theorem Extends.next {T T' T'' : Tab V} (h : Extends Set.univ T T') (h' : Extends Set.univ T' T'') : Extends Set.univ T T'' :=
  (h.trans h').univ
/-- On a table whose cells in `S` are empty, the program draws from `l`, fills cells of `S` only, and gives the same value on each
larger table. -/
def Fills (ν : (z : Z) → PMF (V z)) (S : Set Z) (p : Prog Z V α) (l : PMF α) : Prop := ∀ T : Tab V, (∀ z ∈ S, T z = none) →
  ∃ μ : PMF (α × Tab V), lawWith (ro ν) p T = μ ∧ μ.map Prod.fst = l ∧
    ∀ r ∈ μ.support, Extends S T r.2 ∧ ∀ T', Extends Set.univ r.2 T' → Gives ν T' p r.1
theorem Fills.call (z : Z) : Fills ν {z} (call z) (ν z) := fun T hT => by
  refine ⟨_, (lawWith_call _ z T).trans (ro_none ν (hT z rfl)), ?_, fun r hr => ?_⟩
  · rw [PMF.map_comp]; exact PMF.map_id _
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨⟨fun y w e => ?_, fun y hy => update_of_ne hy _ _⟩, fun T' h => Gives.call (h.1 z v (update_self z (some v) T))⟩
    have n : y ≠ z := fun e' => by subst e'; rw [hT y rfl] at e; cases e
    exact (update_of_ne n _ _).trans e
theorem Fills.mono {S S' : Set Z} {p : Prog Z V α} {l : PMF α} (h : Fills ν S p l) (hS : S ⊆ S') : Fills ν S' p l := fun T hT => by
  obtain ⟨μ, e, m, s⟩ := h T fun z hz => hT z (hS hz)
  exact ⟨μ, e, m, fun r hr => ⟨(s r hr).1.mono hS, (s r hr).2⟩⟩
theorem Fills.pure (a : α) : Fills ν ∅ (pure a : Prog Z V α) (.pure a) := fun T _ => by
  refine ⟨_, rfl, PMF.pure_map _ _, fun r hr => ?_⟩
  rw [mem_lawWith_pure.1 hr]
  exact ⟨Extends.refl _ _, fun T' _ => Gives.pure T' a⟩
theorem Fills.bind {S S' : Set Z} {p : Prog Z V α} {f : α → Prog Z V β} {l : PMF α} {l' : α → PMF β} (d : Disjoint S S')
    (h : Fills ν S p l) (h' : ∀ a, Fills ν S' (f a) (l' a)) : Fills ν (S ∪ S') (p >>= f) (l.bind l') := fun T hT => by
  obtain ⟨μ, e, m, s⟩ := h T fun z hz => hT z (.inl hz)
  have n : ∀ r ∈ μ.support, ∀ z ∈ S', r.2 z = none := fun r hr z hz =>
    ((s r hr).1.2 z fun m => Set.disjoint_left.1 d m hz).trans (hT z (.inr hz))
  refine ⟨_, rfl, ?_, fun r hr => ?_⟩
  · refine ext_mean fun g => ?_
    rw [mean_map, mean_lawWith_seq, e, mean_bind, ← m, mean_map]
    refine mean_congr μ fun r hr => ?_
    obtain ⟨μ', e', m', -⟩ := h' r.1 r.2 (n r hr)
    rw [e', ← m', mean_map]
  · obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    rw [e] at hx
    obtain ⟨μ', e', -, s'⟩ := h' x.1 x.2 (n x hx)
    rw [e'] at hr
    exact ⟨(s x hx).1.trans (s' r hr).1, fun T' t => ((s x hx).2 T' ((s' r hr).1.univ.next t)).bind ((s' r hr).2 T' t)⟩
theorem Fills.map {S : Set Z} {p : Prog Z V α} {l : PMF α} (h : Fills ν S p l) (f : α → β) :
    Fills ν S (f <$> p) (l.map f) := by
  rw [← bind_pure_comp]
  exact (Fills.bind (Set.disjoint_empty S) h fun a => Fills.pure (f a)).mono (Set.union_empty S).le
theorem Fills.each {n : ℕ} {f : Fin n → Prog Z V α} {l : Fin n → PMF α} (S : Fin n → Set Z)
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (h : ∀ i, Fills ν (S i) (f i) (l i)) :
    Fills ν (⋃ i, S i) (each n f) (each n l) := by
  induction n with
  | zero => exact (Fills.pure _).mono (Set.empty_subset _)
  | succ n ih =>
    rw [each_succ, each_succ]
    refine (Fills.bind (S' := (⋃ i : Fin n, S i.succ) ∪ ∅) ?_ (h 0) fun a => Fills.bind (Set.disjoint_empty _)
      (ih (fun i => S i.succ) (fun i j e => hS _ _ fun e' => e (Fin.succ_injective _ e')) fun i => h i.succ)
      fun v => Fills.pure _).mono ?_
    · rw [Set.union_empty, Set.disjoint_iUnion_right]
      exact fun i => hS _ _ (Fin.succ_ne_zero i).symm
    · rw [Set.union_empty]
      exact Set.union_subset (Set.subset_iUnion S 0) (Set.iUnion_subset fun i => Set.subset_iUnion S i.succ)
/-- The coupling of a draw with a program that fills empty cells. -/
theorem Fills.coupled {S : Set Z} {p : Prog Z V α} {l : PMF α} (h : Fills ν S p l) {T : Tab V} (hT : ∀ z ∈ S, T z = none) :
    Coupled (fun a r => a = r.1 ∧ Extends S T r.2 ∧ ∀ T', Extends Set.univ r.2 T' → Gives ν T' p a) 1 0 l
      (lawWith (ro ν) p T) ∧
    Coupled (fun r a => a = r.1 ∧ Extends S T r.2 ∧ ∀ T', Extends Set.univ r.2 T' → Gives ν T' p a) 1 0
      (lawWith (ro ν) p T) l := by
  obtain ⟨μ, e, m, s⟩ := h T hT
  rw [e]
  constructor
  · refine Coupled.of_joint (μ.map fun r => (r.1, r)) (by rw [PMF.map_comp, ← m]; rfl)
      (by rw [PMF.map_comp]; exact PMF.map_id _) fun c hc => ?_
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    exact ⟨rfl, s r hr⟩
  · refine Coupled.of_joint (μ.map fun r => (r, r.1)) (by rw [PMF.map_comp]; exact PMF.map_id _)
      (by rw [PMF.map_comp, ← m]; rfl) fun c hc => ?_
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    exact ⟨rfl, s r hr⟩

/-! ## What a run leaves in the table -/

/-- A table only grows. -/
theorem extends_run {p : Prog Z V α} {T : Tab V} : ∀ r ∈ (lawWith (ro ν) p T).support, Extends Set.univ T r.2 :=
  lawWith_inv (h := ro ν) (Inv := Extends Set.univ T) (fun z T' hT r hr => hT.next ⟨fun y v e => by
    obtain ⟨e1, e2⟩ := mem_ro ν hr
    rw [e1]
    by_cases c : y = z
    · subst c; rw [update_self, e2 v e]
    · rw [update_of_ne c, e], fun _ h => absurd (Set.mem_univ _) h⟩) p (Extends.refl _ T)
/-- A read leaves its value in the table. -/
theorem call_holds {z : Z} {T : Tab V} : ∀ r ∈ (lawWith (ro ν) (call z) T).support, r.2 z = some r.1 := fun r hr => by
  rw [lawWith_call] at hr
  rw [(mem_ro ν hr).1, update_self]
/-- Facts that each program leaves in the table, and that larger tables keep, hold after all have run. -/
theorem each_holds {n : ℕ} {f : Fin n → Prog Z V α} {P : Fin n → α → Tab V → Prop}
    (hP : ∀ i a T T', P i a T → Extends Set.univ T T' → P i a T')
    (h : ∀ i T, ∀ r ∈ (lawWith (ro ν) (f i) T).support, P i r.1 r.2) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) (each n f) T).support, ∀ i, P i (r.1 i) r.2 := by
  induction n generalizing T with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro r hr i
    rw [each_succ] at hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hP 0 _ _ _ (h 0 T x hx) (extends_run y hy)
    · exact ih (P := fun i => P i.succ) (fun i => hP i.succ) (fun i => h i.succ) x.2 y hy j
end ExactSeeds.Proof.Reduce
