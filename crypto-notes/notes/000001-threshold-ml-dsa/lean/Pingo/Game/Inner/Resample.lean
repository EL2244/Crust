import Common.Tools.Mean

/-! # Cells of a uniform table, drawn afresh

`resample S t` draws the cells of the set `S` afresh and keeps the other cells of the table `t`. The instances of finiteness are
arguments, so the lemmas apply to any instance. `mean_lens` serves any part of any finite type. The file `Resample2` has the same
lemmas for curried tables. -/
noncomputable section
namespace Pingo.Game
open Classical Function
open Common
open scoped ENNReal

section Lens
variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
/-- An involution of pairs keeps two independent uniform values. -/
theorem mean_involutive (f : A × B → A × B) (hf : Involutive f) (g : A × B → ℝ≥0∞) :
    mean (unif A) (fun a => mean (unif B) fun b => g (f (a, b))) = mean (unif A) fun a => mean (unif B) fun b => g (a, b) := by
  rw [← mean_unif_prod, ← mean_unif_prod fun x => g (f x)]; exact mean_unif_equiv hf.toPerm g
/-- A part of a uniform value is uniform, and it may be drawn first. -/
theorem mean_lens (get : A → B) (set : A → B → A) (h1 : ∀ a b, get (set a b) = b) (h2 : ∀ a, set a (get a) = a)
    (h3 : ∀ a b b', set (set a b) b' = set a b') (g : B → A → ℝ≥0∞) :
    mean (unif A) (fun a => g (get a) a) = mean (unif B) fun b => mean (unif A) fun a => g b (set a b) := by
  rw [mean_comm, ← mean_involutive (fun x => (set x.1 x.2, get x.1)) (fun x => by simp [h1, h2, h3]) fun x => g x.2 (set x.1 x.2)]
  simp [h2, h3]
/-- A bijection of a part, chosen by the rest, keeps a uniform value. -/
theorem mean_lens_equiv (get : A → B) (set : A → B → A) (h1 : ∀ a b, get (set a b) = b) (h2 : ∀ a, set a (get a) = a)
    (h3 : ∀ a b b', set (set a b) b' = set a b') (e : A → B ≃ B) (he : ∀ a b, e (set a b) = e a) (g : A → ℝ≥0∞) :
    mean (unif A) (fun a => g (set a (e a (get a)))) = mean (unif A) g := by
  rw [mean_lens get set h1 h2 h3 fun b a => g (set a (e a b)), mean_lens get set h1 h2 h3 fun _ a => g a, mean_comm,
    mean_comm (unif B)]
  simp only [he, h3]
  exact congrArg _ (funext fun a => mean_unif_equiv (e a) fun b => g (set a b))
end Lens

variable {ι : Type} {V : ι → Type}
/-- The cells of `S` from `u`, and the others from `t`. -/
def overlay (S : Set ι) (u t : ∀ i, V i) : ∀ i, V i := fun i => if i ∈ S then u i else t i
section Overlay
variable {S S' : Set ι} (u u' t : ∀ i, V i) {i : ι}
theorem overlay_of_mem (h : i ∈ S) : overlay S u t i = u i := if_pos h
theorem overlay_of_not_mem (h : i ∉ S) : overlay S u t i = t i := if_neg h
@[simp] theorem overlay_empty : overlay ∅ u t = t := funext fun _ => if_neg id
@[simp] theorem overlay_univ : overlay Set.univ u t = u := funext fun _ => if_pos trivial
@[simp] theorem overlay_self : overlay S t t = t := funext fun _ => ite_self _
theorem overlay_overlay : overlay S' u' (overlay S u t) = overlay (S ∪ S') (overlay S' u' u) t := by
  funext i; by_cases i ∈ S <;> by_cases i ∈ S' <;> simp [overlay, *]
theorem overlay_congr {u u' t t' : ∀ i, V i} (hu : ∀ i ∈ S, u i = u' i) (ht : ∀ i ∉ S, t i = t' i) :
    overlay S u t = overlay S u' t' := by
  funext i; by_cases h : i ∈ S <;> simp [overlay, h, hu, ht]
variable [DecidableEq ι]
theorem overlay_update_left (h : i ∈ S) (v : V i) : overlay S (update u i v) t = update (overlay (S \ {i}) u t) i v := by
  funext j; by_cases e : j = i
  · subst e; simp [overlay, h]
  · simp [overlay, update_of_ne e, e]
theorem overlay_update_right (h : i ∉ S) (v : V i) : overlay S u (update t i v) = update (overlay S u t) i v := by
  funext j; by_cases e : j = i
  · subst e; simp [overlay, h]
  · simp [overlay, update_of_ne e]
end Overlay

variable [Fintype (∀ i, V i)] [Nonempty (∀ i, V i)]
/-- The cells of `S` are drawn afresh, and the others are those of `t`. -/
def resample (S : Set ι) (t : ∀ i, V i) : PMF (∀ i, V i) := (unif (∀ i, V i)).map (overlay S · t)
variable {S S' : Set ι} {t t' u : ∀ i, V i} {i : ι}
theorem mean_resample (S : Set ι) (t : ∀ i, V i) (g : (∀ i, V i) → ℝ≥0∞) :
    mean (resample S t) g = mean (unif _) fun u => g (overlay S u t) := mean_map _ _ _
theorem mem_resample : u ∈ (resample S t).support ↔ ∀ i ∉ S, u i = t i := by
  rw [resample, PMF.mem_support_map_iff]
  exact ⟨fun ⟨w, _, e⟩ i h => e ▸ overlay_of_not_mem w t h, fun h => ⟨u, by simp,
    (overlay_congr (fun _ _ => rfl) fun i n => (h i n).symm).trans (overlay_self u)⟩⟩
/-- The old cells of the set are ignored. -/
theorem resample_congr (h : ∀ i ∉ S, t i = t' i) : resample S t = resample S t' :=
  congrArg (PMF.map · _) (funext fun _ => overlay_congr (fun _ _ => rfl) h)
@[simp] theorem resample_empty (t : ∀ i, V i) : resample ∅ t = .pure t := ext_mean fun g => by simp [mean_resample]
@[simp] theorem resample_univ (t : ∀ i, V i) : resample Set.univ t = unif _ := ext_mean fun g => by simp [mean_resample]
/-- A value that ignores the cells of the set is unchanged. -/
theorem mean_resample_blind {g : (∀ i, V i) → ℝ≥0∞} (h : ∀ u, (∀ i ∉ S, u i = t i) → g u = g t) : mean (resample S t) g = g t :=
  (mean_congr _ fun u hu => h u (mem_resample.1 hu)).trans (mean_const _ _)
theorem mean_resample_congr {g g' : (∀ i, V i) → ℝ≥0∞} (h : ∀ u, (∀ i ∉ S, u i = t i) → g u = g' u) :
    mean (resample S t) g = mean (resample S t) g' := mean_congr _ fun u hu => h u (mem_resample.1 hu)
/-- A uniform table stays uniform. -/
theorem mean_unif_resample (S : Set ι) (g : (∀ i, V i) → ℝ≥0∞) :
    mean (unif _) (fun t => mean (resample S t) g) = mean (unif _) g := by
  simp only [mean_resample]
  rw [← mean_const (unif (∀ i, V i)) (mean (unif _) g), mean_comm _ _ fun _ t => g t,
    ← mean_involutive (fun x => (overlay S x.2 x.1, overlay S x.1 x.2)) _ fun x => g x.1]
  exact fun x => Prod.ext (funext fun i => by by_cases h : i ∈ S <;> simp [overlay, h])
    (funext fun i => by by_cases h : i ∈ S <;> simp [overlay, h])
theorem unif_bind_resample (S : Set ι) : (unif (∀ i, V i)).bind (resample S) = unif _ :=
  ext_mean fun g => by rw [mean_bind, mean_unif_resample]
/-- Two draws are one draw on the union. -/
theorem mean_resample_resample (S S' : Set ι) (t : ∀ i, V i) (g : (∀ i, V i) → ℝ≥0∞) :
    mean (resample S t) (fun u => mean (resample S' u) g) = mean (resample (S ∪ S') t) g := by
  rw [mean_resample, mean_resample, ← mean_unif_resample S' fun u => g (overlay (S ∪ S') u t)]
  simp only [mean_resample, overlay_overlay]
theorem resample_bind (S S' : Set ι) (t : ∀ i, V i) : (resample S t).bind (resample S') = resample (S ∪ S') t :=
  ext_mean fun g => by rw [mean_bind, mean_resample_resample]
/-- The cells of a subset may be drawn first. -/
theorem mean_resample_subset (h : S' ⊆ S) (t : ∀ i, V i) (g : (∀ i, V i) → ℝ≥0∞) :
    mean (resample S t) g = mean (unif _) fun w => mean (resample (S \ S') (overlay S' w t)) g := by
  rw [← mean_resample S' t fun u => mean (resample (S \ S') u) g, mean_resample_resample, Set.union_diff_cancel h]
/-- The same, where the cells of the subset are laid over the rest. -/
theorem mean_resample_subset' (h : S' ⊆ S) (t : ∀ i, V i) (g : (∀ i, V i) → ℝ≥0∞) :
    mean (resample S t) g = mean (unif _) fun w => mean (resample (S \ S') t) fun u => g (overlay S' w u) := by
  rw [mean_comm, ← Set.diff_union_of_subset h, ← mean_resample_resample, Set.diff_union_of_subset h]
  simp only [mean_resample S']

variable [DecidableEq ι]
theorem resample_update_of_mem (h : i ∈ S) (v : V i) : resample S (update t i v) = resample S t :=
  resample_congr fun j n => update_of_ne (fun e : j = i => n (e.symm ▸ h)) _ _
theorem mean_resample_update (h : i ∉ S) (v : V i) (g : (∀ i, V i) → ℝ≥0∞) :
    mean (resample S (update t i v)) g = mean (resample S t) fun u => g (update u i v) := by
  simp only [mean_resample, overlay_update_right _ _ h]
theorem resample_update_of_not_mem (h : i ∉ S) (v : V i) : resample S (update t i v) = (resample S t).map (update · i v) :=
  ext_mean fun g => by rw [mean_resample_update h, mean_map]
variable [Fintype (V i)] [Nonempty (V i)]
/-- One cell of a uniform table is uniform, and it may be drawn first. -/
theorem mean_unif_cell (i : ι) [Fintype (V i)] [Nonempty (V i)] (g : V i → (∀ i, V i) → ℝ≥0∞) :
    mean (unif (∀ i, V i)) (fun u => g (u i) u) = mean (unif (V i)) fun v => mean (unif _) fun u => g v (update u i v) :=
  mean_lens (· i) (update · i ·) (by simp) (by simp) (by simp) g
/-- Reading a fresh cell gives a uniform value beside the table that is drawn afresh on the smaller set. -/
theorem mean_resample_read (h : i ∈ S) (t : ∀ i, V i) (g : V i → (∀ i, V i) → ℝ≥0∞) :
    mean (resample S t) (fun u => g (u i) u) =
      mean (unif (V i)) fun v => mean (resample (S \ {i}) t) fun u => g v (update u i v) := by
  simp only [mean_resample, overlay_of_mem _ _ h]
  rw [mean_unif_cell i fun v u => g v (overlay S u t)]
  simp only [overlay_update_left _ _ h]
theorem mean_resample_read' (h : i ∈ S) (t : ∀ i, V i) (g : V i → (∀ i, V i) → ℝ≥0∞) :
    mean (resample S t) (fun u => g (u i) u) = mean (unif (V i)) fun v => mean (resample (S \ {i}) (update t i v)) (g v) := by
  rw [mean_resample_read h]; simp only [mean_resample_update (S := S \ {i}) (fun n => n.2 rfl)]
/-- Splitting at one cell. -/
theorem mean_resample_split (h : i ∈ S) (t : ∀ i, V i) (g : (∀ i, V i) → ℝ≥0∞) :
    mean (resample S t) g = mean (unif (V i)) fun v => mean (resample (S \ {i}) (update t i v)) g :=
  mean_resample_read' h t fun _ => g
theorem resample_split (h : i ∈ S) (t : ∀ i, V i) :
    resample S t = (unif (V i)).bind fun v => resample (S \ {i}) (update t i v) :=
  ext_mean fun g => by rw [mean_bind, mean_resample_split h]
/-- Growing the set by one cell. -/
theorem mean_resample_insert (h : i ∉ S) (t : ∀ i, V i) (g : (∀ i, V i) → ℝ≥0∞) :
    mean (resample (insert i S) t) g = mean (unif (V i)) fun v => mean (resample S (update t i v)) g := by
  rw [mean_resample_split (Set.mem_insert i S), Set.insert_diff_self_of_notMem h]
/-- A fresh cell may be drawn once more. -/
theorem mean_resample_again (h : i ∈ S) (t : ∀ i, V i) (g : V i → (∀ i, V i) → ℝ≥0∞) :
    mean (resample S t) (fun u => g (u i) u) = mean (unif (V i)) fun v => mean (resample S t) fun u => g v (update u i v) := by
  simp only [mean_resample, overlay_of_mem _ _ h]
  rw [mean_unif_cell i fun v u => g v (overlay S u t)]
  refine congrArg _ (funext fun v => congrArg _ (funext fun u => congrArg _ (funext fun j => ?_)))
  by_cases e : j = i
  · subst e; simp [overlay, h]
  · simp [overlay, update_of_ne e]
/-- A bijection of a fresh cell, chosen by the other cells, changes nothing. -/
theorem mean_resample_equiv (h : i ∈ S) (t : ∀ i, V i) (e : (∀ i, V i) → V i ≃ V i) (he : ∀ u v, e (update u i v) = e u)
    (g : (∀ i, V i) → ℝ≥0∞) : mean (resample S t) (fun u => g (update u i (e u (u i)))) = mean (resample S t) g := by
  rw [mean_resample_again h t fun v u => g (update u i (e u v)), mean_resample_again h t fun _ u => g u, mean_comm,
    mean_comm (unif (V i))]
  simp only [he, update_idem]
  exact congrArg _ (funext fun u => mean_unif_equiv (e u) fun v => g (update u i v))
/-- A guess at a fresh cell, made from the other cells, is right with chance one over the size of the cell. -/
theorem mean_resample_guess (h : i ∈ S) (t : ∀ i, V i) (x : (∀ i, V i) → V i) (hx : ∀ u v, x (update u i v) = x u) :
    mean (resample S t) (fun u => ind (u i = x u)) = (Fintype.card (V i) : ℝ≥0∞)⁻¹ := by
  rw [mean_resample_again h t fun v u => ind (v = x u), mean_comm]
  simp only [hx, mean_ind_eq, unif_apply, mean_const]
end Pingo.Game
