import ExactSeeds.Proof.ReduceTape
import Common.Ladder.Proof.Convolve
/-! # Programs that only draw, and programs that take cells from a set -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal

/-! ## Programs that only draw -/

section Draws
variable {Q α β : Type} {R : Q → Type}
/-- The program is one draw from `l`, under every host. -/
def Draws (p : Prog Q R α) (l : PMF α) : Prop := p.Same (sample l)
theorem Draws.sample (l : PMF α) : Draws (sample l : Prog Q R α) l := Prog.Same.refl _
theorem Draws.pure (a : α) : Draws (pure a : Prog Q R α) (.pure a) := fun σ h s => by
  rw [lawWith_sample, PMF.pure_map]; rfl
theorem Draws.bind {p : Prog Q R α} {f : α → Prog Q R β} {l : PMF α} {l' : α → PMF β} (h : Draws p l)
    (h' : ∀ a, Draws (f a) (l' a)) : Draws (p >>= f) (l.bind l') := fun σ g s => by
  rw [lawWith_seq, h σ g s, lawWith_sample, lawWith_sample, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun a => (h' a σ g s).trans (lawWith_sample _ _ _))
theorem Draws.map {p : Prog Q R α} {l : PMF α} (h : Draws p l) (f : α → β) : Draws (f <$> p) (l.map f) := by
  rw [← bind_pure_comp]
  exact h.bind fun a => Draws.pure (f a)
theorem Draws.each {n : ℕ} {f : Fin n → Prog Q R α} {l : Fin n → PMF α} (h : ∀ i, Draws (f i) (l i)) :
    Draws (each n f) (each n l) := by
  induction n with
  | zero => exact Draws.pure _
  | succ n ih => exact (h 0).bind fun a => (ih fun i => h i.succ).bind fun v => Draws.pure _
theorem Draws.of_eq {p : Prog Q R α} {l l' : PMF α} (h : Draws p l) (e : l = l') : Draws p l' := e ▸ h
theorem Draws.law {p : Prog Empty (fun _ => Unit) α} {l : PMF α} (h : Draws p l) : LowerBounds.Exact.law p = l :=
  (Prog.Same.env_law h _).trans (Env.law_sample _ l)
/-- `n` values, and a fixed value at the other indices. -/
def pad {n : ℕ} (d : α) (v : Fin n → α) : ℕ → α := fun i => if h : i < n then v ⟨i, h⟩ else d
theorem Draws.readMany {n : ℕ} {p : ℕ → Prog Q R α} {l : ℕ → PMF α} (h : ∀ i, Draws (p i) (l i)) (d : α) :
    Draws (readMany n p d) ((Common.each n fun i : Fin n => l i).map (pad d)) :=
  (Draws.each fun i : Fin n => h i).map (pad d)
theorem severalP_eq (n : ℕ) (l : PMF α) (d : α) : severalP n l d = (each n fun _ => l).map (pad d) :=
  (Draws.readMany (n := n) (p := fun _ => sample l) (fun _ => Draws.sample l) d).law
theorem draws_several (n : ℕ) (l : PMF α) (d : α) : Draws (several n l d : Prog Q R _) (severalP n l d) :=
  (Draws.readMany (n := n) (p := fun _ => sample l) (fun _ => Draws.sample l) d).of_eq (severalP_eq n l d).symm
theorem via_readMany {Q' : Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (n : ℕ) (p : ℕ → Prog Q R α) (d : α) :
    (readMany n p d).via g = readMany n (fun i => (p i).via g) d := by
  simp only [readMany, via_map, via_each]
end Draws

/-- Uniform values stay uniform under a shift. -/
theorem several_shift (n : ℕ) (o : ℕ → Fp) :
    (severalP n (unif Fp) 0).map (fun l j => if j < n then l j + o j else 0) = severalP n (unif Fp) 0 := by
  rw [severalP_eq, Ladder.each_unif, PMF.map_comp]
  conv_rhs => rw [← unif_map_equiv (Equiv.addRight fun i : Fin n => o i), PMF.map_comp]
  congr 1
  funext v j
  by_cases h : j < n <;> simp [pad, h]

/-! ## Programs that take cells from a set -/

section Takes
variable {Z α β : Type} {V : Z → Type} {K : Z → Prop}
/-- The program reads cells of the class `K` only in `S`, each at most once. -/
def Takes (K : Z → Prop) (p : Prog Z V α) (S : Set Z) : Prop := ∀ U, S ⊆ U → Once K p U fun _ => U \ S
theorem Takes.mono {p : Prog Z V α} {S S' : Set Z} (h : Takes K p S) (hS : S ⊆ S') : Takes K p S' := fun U hU =>
  (h U (hS.trans hU)).mono subset_rfl fun _ => Set.sdiff_subset_sdiff_right hS
theorem Takes.pure (a : α) (S : Set Z) : Takes K (pure a : Prog Z V α) S := fun _ _ => Once.pure Set.sdiff_subset
theorem Takes.sample (l : PMF α) (S : Set Z) : Takes K (sample l : Prog Z V α) S := fun U _ =>
  (Once.sample l U).mono subset_rfl fun _ => Set.sdiff_subset
theorem Takes.call_out {z : Z} (h : ¬ K z) (S : Set Z) : Takes K (call z : Prog Z V (V z)) S := fun U _ =>
  (Once.call_out h U).mono subset_rfl fun _ => Set.sdiff_subset
theorem Takes.call_in {z : Z} {S : Set Z} (h : z ∈ S) : Takes K (call z : Prog Z V (V z)) S := fun _ hU =>
  (Once.call_in (hU h)).mono subset_rfl fun _ => Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.2 h)
theorem Takes.bind {p : Prog Z V α} {f : α → Prog Z V β} {S S' : Set Z} (d : Disjoint S S') (h : Takes K p S)
    (h' : ∀ a, Takes K (f a) S') : Takes K (p >>= f) (S ∪ S') := fun U hU =>
  (h U (Set.subset_union_left.trans hU)).bind fun a =>
    (h' a (U \ S) (Set.subset_sdiff.2 ⟨Set.subset_union_right.trans hU, d.symm⟩)).mono subset_rfl fun _ => by
      rw [Set.sdiff_sdiff]
/-- A first step that reads no cell of the class. -/
theorem Takes.then {p : Prog Z V α} {f : α → Prog Z V β} {S : Set Z} (h : Takes K p ∅) (h' : ∀ a, Takes K (f a) S) :
    Takes K (p >>= f) S := (Takes.bind (Set.empty_disjoint S) h h').mono (Set.empty_union S).subset
theorem Takes.map {p : Prog Z V α} {S : Set Z} (h : Takes K p S) (f : α → β) : Takes K (f <$> p) S :=
  fun U hU => Once.map (h U hU)
theorem Takes.each {n : ℕ} {f : Fin n → Prog Z V α} (S : Fin n → Set Z) (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (h : ∀ i, Takes K (f i) (S i)) {S' : Set Z} (hS' : ∀ i, S i ⊆ S') : Takes K (each n f) S' :=
  Takes.mono (S := ⋃ i, S i) (fun _ hU => Once.each S hS h fun i => (Set.subset_iUnion S i).trans hU)
    (Set.iUnion_subset hS')
theorem Takes.each_out {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Takes K (f i) ∅) : Takes K (Common.each n f) ∅ :=
  Takes.each (fun _ => ∅) (fun _ _ _ => Set.empty_disjoint _) h fun _ => subset_rfl
theorem Takes.readMany {n : ℕ} {p : ℕ → Prog Z V α} (S : ℕ → Set Z) (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (h : ∀ i, Takes K (p i) (S i)) {S' : Set Z} (hS' : ∀ i, S i ⊆ S') (d : α) : Takes K (readMany n p d) S' :=
  (Takes.each (fun i : Fin n => S i) (fun i j ne => hS i j (Fin.val_ne_of_ne ne)) (fun i => h i) fun i => hS' i).map _
theorem Takes.readMany_out {n : ℕ} {p : ℕ → Prog Z V α} (h : ∀ i, Takes K (p i) ∅) (d : α) :
    Takes K (Reduce.readMany n p d) ∅ := (Takes.each_out fun i : Fin n => h i).map _
/-- The form that a step on the ledger needs. -/
theorem Takes.once {p : Prog Z V α} {S : Set Z} (h : Takes K p S) {D : Z → Prop} {D' : α → Z → Prop}
    (live : ∀ z ∈ S, ¬ D z) (stay : ∀ a z, D z → D' a z) (die : ∀ a, ∀ z ∈ S, D' a z) :
    Once K p {z | ¬ D z} fun a => {z | ¬ D' a z} :=
  (h _ live).mono subset_rfl fun a z hz => ⟨fun d => hz (stay a z d), fun s => hz (die a z s)⟩
end Takes
end ExactSeeds.Proof.Reduce
