import RobustTables.Statement.Both.Game
import RobustTools.Proof.EntriesForm
import RobustTools.Proof.WordsLaw

/-! # The account of a run: claims under a map of rings, words at their owners, and rows with true inputs -/
noncomputable section
namespace RobustTables.Rowing
open Common SeedEngine Finset Function Classical
open RobustTools (Quad Claim Coeffs word wordPoint only)

/-! ## Folds under a map of rings -/
section Maps
variable {σ Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ') {ν : ℕ → Λ}
/-- The image of a claim. -/
def image (c : Triple σ Λ) : Triple σ Λ' := ⟨fun s k => φ (c.X s k), fun s k => φ (c.Y s k), fun s => φ (c.Z s)⟩
theorem triple_ext {c d : Triple σ Λ} (x : ∀ s k, c.X s k = d.X s k) (y : ∀ s k, c.Y s k = d.Y s k) (z : ∀ s, c.Z s = d.Z s) : c = d := by
  obtain ⟨_, _, _⟩ := c; obtain ⟨_, _, _⟩ := d
  obtain rfl := funext₂ x; obtain rfl := funext₂ y; obtain rfl := funext z
  rfl
theorem map_inverse {a : Λ} (h : IsUnit a) : φ (Ring.inverse a) = Ring.inverse (φ a) := by
  obtain ⟨u, rfl⟩ := h
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map φ.toMonoidHom u)).symm
theorem map_lag (h : Nodes ν) {b m : ℕ} (hb : b ≤ 15) (hm : m < 15) (z : Λ) : lag (φ ∘ ν) b m (φ z) = φ (lag ν b m z) := by
  rw [lag, lag, map_prod]
  refine prod_congr rfl fun k hk => ?_
  have := mem_range.1 (mem_erase.1 hk).2
  rw [map_mul, map_inverse φ (h m hm k (by omega) (mem_erase.1 hk).1.symm), map_sub, map_sub]; rfl
theorem map_fold (h : Nodes ν) {b : ℕ} (hb : b ≤ 15) (B : ℕ) (x : ℕ → Λ) (z : Λ) (k : ℕ) :
    SeedEngine.fold (φ ∘ ν) b B (fun k => φ (x k)) (φ z) k = φ (SeedEngine.fold ν b B x z k) := by
  rw [SeedEngine.fold, SeedEngine.fold, map_sum]
  exact sum_congr rfl fun m hm => by rw [map_mul, map_lag φ h hb (by have := mem_range.1 hm; omega)]
theorem image_next (h : Nodes ν) {b : ℕ} (hb : b ≤ 8) (B : ℕ) (c : Triple σ Λ) (s₀ : σ) (g : ℕ → Λ) (z : Λ) :
    (image φ c).next (φ ∘ ν) b B s₀ (fun m => φ (g m)) (φ z) = image φ (c.next ν b B s₀ g z) := by
  have e {m} (hm : m < 15) := map_lag φ h (show 2 * b - 1 ≤ 15 by omega) hm z
  unfold Triple.next image
  congr 1
  · funext s k; exact map_fold φ h (by omega) ..
  · funext s k; exact map_fold φ h (by omega) ..
  · funext s
    rw [e (by omega), sum_congr rfl fun m hm => by rw [e (show m < 15 by have := (mem_Ico.1 hm).2; omega)]]
    simp only [map_add, map_mul, map_sub, map_sum, map_zero, apply_ite φ]
theorem image_tested (c : Triple σ Λ) (x : σ → Λ) (i s) : (image φ c).tested (fun t => φ (x t)) i s = φ (c.tested x i s) := by
  cases i <;> simp only [Triple.tested, image]
  · rw [map_sub, map_mul]
  · split_ifs <;> simp only [map_sub, map_zero]
theorem getD_map (l : List Λ) (k : ℕ) : (l.map φ).getD k 0 = φ (l.getD k 0) := by
  rw [← map_zero φ, List.getD_map]
end Maps

/-! ## Words -/
section Words
variable {H R S : Type} [Fintype H] [CommRing R] {π : Points H R} (T : Slots π S) {f : ℕ} (P : Finset H) (σ : Finset S)
/-- The point of a word at its owner is the word. -/
theorem wordPoint_self (r : Sets H f → Coeffs H R) (j : H) : wordPoint T P σ r j j = word T P σ r j := by
  obtain ⟨g, -, e, e'⟩ := ((RobustTools.Proof.wordForm H R S π T f P σ r r).2.2 j).2.2
  exact (e' j trivial).symm.trans e
/-- The streams of the family F from the first table, and the others from the second. -/
def mixed {β : Type} (F : Finset (Sets H f)) (hid known : Sets H f → β) (V : Sets H f) : β := if V ∈ F then hid V else known V
theorem mixed_eq {β : Type} (F : Finset (Sets H f)) (hid known : Sets H f → β) (d : ∀ V, Decidable (V ∈ F)) :
    (fun V => if V ∈ F then hid V else known V) = mixed F hid known := funext fun V => by unfold mixed; congr
theorem only_mixed {β : Type} [Zero β] (F : Finset (Sets H f)) (hid known : Sets H f → β) :
    only F (mixed F hid known) = only F hid ∧ only Fᶜ (mixed F hid known) = only Fᶜ known := by
  constructor <;> funext V <;> by_cases h : V ∈ F <;> simp [only, mixed, h]
/-- The word of mixed streams is the known part plus the hidden part. -/
theorem word_mixed (F : Finset (Sets H f)) (hid known : Sets H f → Coeffs H R) (j : H) :
    word T P σ (mixed F hid known) j = word T P σ (only Fᶜ known) j + word T P σ (only F hid) j := by
  have e : mixed F hid known = only Fᶜ known + only F hid := funext fun V => by by_cases h : V ∈ F <;> simp [only, mixed, h]
  rw [e, (RobustTools.Proof.wordForm H R S π T f P σ _ _).1]; rfl
end Words

/-! ## Rows with true inputs -/
section Rows
variable {η K : Type} [CommRing K]
/-- All rows are zero just if the wires of inputs hold the inner forms and the further rows are zero. -/
theorem holds_iff (x : Claim η K) (v : η × (ℕ → K)) :
    x.Holds v ↔ (∀ i (hi : i < x.inner.length), v.2 i = x.inner[i].eval v.1) ∧ ∀ q ∈ x.rows, q.eval v = 0 := by
  have all : x.Holds v ↔ ∀ q ∈ x.inner.mapIdx (fun i q => q.less i) ++ x.rows, q.eval v = 0 := by
    refine ⟨fun e r hr => ?_, fun e y hy => e _ (List.fst_mem_of_mem_zipIdx hy)⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact e (_, i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
  have less (q : Quad η K) (i) : (q.less i).eval v = 0 ↔ v.2 i = q.eval v.1 := by
    simp only [Quad.eval, Quad.less, List.map_map, comp_def, ← add_sub_assoc, sub_eq_zero]; exact eq_comm
  rw [all, List.forall_mem_append]
  refine and_congr_left' ⟨fun e i hi => (less _ i).1 (e _ (List.mem_mapIdx.2 ⟨i, hi, rfl⟩)), fun e q hq => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hq
  exact (less _ i).2 (e i hi)
theorem eval_fst (q : Quad η K) (v : η × (ℕ → K)) :
    Quad.eval ⟨q.prods.map fun y => (y.1 ∘ Prod.fst, y.2 ∘ Prod.fst), q.rest ∘ Prod.fst⟩ v = q.eval v.1 := by
  simp only [Quad.eval, List.map_map, comp_def]
theorem sum_flatMap {α : Type} (l : List α) (g : α → List K) : (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
theorem sum_range' (n : ℕ) (g : ℕ → K) : ((List.range n).map g).sum = ∑ k ∈ range n, g k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ, List.map_singleton, List.sum_singleton]
theorem sum_zipIdx {α : Type} (l : List α) (g : α → ℕ → K) (k : α → K) (h : ∀ i (hi : i < l.length), g l[i] i = k l[i]) :
    (l.zipIdx.map fun y => g y.1 y.2).sum = (l.map k).sum :=
  congrArg List.sum (List.ext_getElem (by simp) fun i h₁ _ => by simpa using h i (by simpa using h₁))
end Rows

end RobustTables.Rowing
