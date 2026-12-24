import Pingo.Game.Inner.Resample

/-! # Cells of a curried table, drawn afresh

The lemmas of `Resample` for tables `(a : α) → (b : β) → W a b`, as the tapes of groups and the values for hidden sets. A cell is a
pair `(a, b)`, and `put t a b v` writes one cell. -/
noncomputable section
namespace Pingo.Game
open Classical Function
open Common
open scoped ENNReal
variable {α β : Type} {W : α → β → Type}

/-- The cells of `S` from `u`, and the others from `t`. -/
def overlay₂ (S : Set (α × β)) (u t : ∀ a b, W a b) : ∀ a b, W a b := fun a b => if (a, b) ∈ S then u a b else t a b
/-- The table with `v` in the cell `(a, b)`. -/
def put (t : ∀ a b, W a b) (a : α) (b : β) (v : W a b) : ∀ a b, W a b := update t a (update (t a) b v)
section Overlay
variable {S S' : Set (α × β)} (u u' t : ∀ a b, W a b) {a a' : α} {b b' : β}
@[simp] theorem put_self (v : W a b) : put t a b v a b = v := by simp [put]
theorem put_of_ne (h : (a', b') ≠ (a, b)) (v : W a b) : put t a b v a' b' = t a' b' := by
  by_cases e : a' = a
  · subst e; simp only [put, update_self]; exact update_of_ne (fun e => h (by rw [e])) _ _
  · simp only [put, update_of_ne e]
theorem put_of_ne_left (h : a' ≠ a) (v : W a b) : put t a b v a' = t a' := update_of_ne h _ _
theorem put_of_ne_right (h : b' ≠ b) (v : W a b) : put t a b v a' b' = t a' b' := put_of_ne t (fun e => h (Prod.mk.inj e).2) v
@[simp] theorem put_eq_self : put t a b (t a b) = t := by simp [put]
@[simp] theorem put_put (v v' : W a b) : put (put t a b v) a b v' = put t a b v' := by simp [put]
theorem put_eq_update [DecidableEq α] [DecidableEq β] (v : W a b) : put t a b v = update t a (update (t a) b v) := by
  unfold put; congr!
/-- Two tables are equal if they agree at one cell and at all others. -/
theorem ext_cell {u t : ∀ a b, W a b} (a : α) (b : β) (h : u a b = t a b) (h' : ∀ a' b', (a', b') ≠ (a, b) → u a' b' = t a' b') :
    u = t := by
  funext a' b'; by_cases e : (a', b') = (a, b)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h
  · exact h' a' b' e
theorem put_comm (h : (a', b') ≠ (a, b)) (v : W a b) (v' : W a' b') : put (put t a b v) a' b' v' = put (put t a' b' v') a b v := by
  refine ext_cell a b (by rw [put_of_ne _ h.symm, put_self, put_self]) fun x y n => ?_
  rw [put_of_ne _ n]; by_cases e : (x, y) = (a', b')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rw [put_self, put_self]
  · rw [put_of_ne _ e, put_of_ne _ e, put_of_ne _ n]
theorem overlay₂_of_mem (h : (a, b) ∈ S) : overlay₂ S u t a b = u a b := if_pos h
theorem overlay₂_of_not_mem (h : (a, b) ∉ S) : overlay₂ S u t a b = t a b := if_neg h
@[simp] theorem overlay₂_empty : overlay₂ ∅ u t = t := funext₂ fun _ _ => if_neg id
@[simp] theorem overlay₂_univ : overlay₂ Set.univ u t = u := funext₂ fun _ _ => if_pos trivial
@[simp] theorem overlay₂_self : overlay₂ S t t = t := funext₂ fun _ _ => ite_self _
theorem overlay₂_overlay₂ : overlay₂ S' u' (overlay₂ S u t) = overlay₂ (S ∪ S') (overlay₂ S' u' u) t := by
  funext a b; by_cases (a, b) ∈ S <;> by_cases (a, b) ∈ S' <;> simp [overlay₂, *]
theorem overlay₂_congr {u u' t t' : ∀ a b, W a b} (hu : ∀ a b, (a, b) ∈ S → u a b = u' a b)
    (ht : ∀ a b, (a, b) ∉ S → t a b = t' a b) : overlay₂ S u t = overlay₂ S u' t' := by
  funext a b; by_cases h : (a, b) ∈ S <;> simp [overlay₂, h, hu, ht]
theorem overlay₂_put_left (h : (a, b) ∈ S) (v : W a b) : overlay₂ S (put u a b v) t = put (overlay₂ S u t) a b v :=
  ext_cell a b (by simp [overlay₂, h]) fun _ _ n => by simp only [overlay₂, put_of_ne _ n]
theorem overlay₂_put_left' (h : (a, b) ∈ S) (v : W a b) :
    overlay₂ S (put u a b v) t = put (overlay₂ (S \ {(a, b)}) u t) a b v :=
  ext_cell a b (by simp [overlay₂, h]) fun _ _ n => by
    simp only [overlay₂, put_of_ne _ n, Set.mem_diff, Set.mem_singleton_iff, n, not_false_eq_true, and_true]
theorem overlay₂_put_right (h : (a, b) ∉ S) (v : W a b) : overlay₂ S u (put t a b v) = put (overlay₂ S u t) a b v :=
  ext_cell a b (by simp [overlay₂, h]) fun _ _ n => by simp only [overlay₂, put_of_ne _ n]
end Overlay

variable [Fintype (∀ a b, W a b)] [Nonempty (∀ a b, W a b)]
/-- The cells of `S` are drawn afresh, and the others are those of `t`. -/
def resample₂ (S : Set (α × β)) (t : ∀ a b, W a b) : PMF (∀ a b, W a b) := (unif (∀ a b, W a b)).map (overlay₂ S · t)
variable {S S' : Set (α × β)} {t t' u : ∀ a b, W a b} {a : α} {b : β}
theorem mean_resample₂ (S : Set (α × β)) (t : ∀ a b, W a b) (g : (∀ a b, W a b) → ℝ≥0∞) :
    mean (resample₂ S t) g = mean (unif _) fun u => g (overlay₂ S u t) := mean_map _ _ _
theorem mem_resample₂ : u ∈ (resample₂ S t).support ↔ ∀ a b, (a, b) ∉ S → u a b = t a b := by
  rw [resample₂, PMF.mem_support_map_iff]
  exact ⟨fun ⟨w, _, e⟩ a b h => e ▸ overlay₂_of_not_mem w t h, fun h => ⟨u, by simp,
    (overlay₂_congr (fun _ _ _ => rfl) fun a b n => (h a b n).symm).trans (overlay₂_self u)⟩⟩
/-- The old cells of the set are ignored. -/
theorem resample₂_congr (h : ∀ a b, (a, b) ∉ S → t a b = t' a b) : resample₂ S t = resample₂ S t' :=
  congrArg (PMF.map · _) (funext fun _ => overlay₂_congr (fun _ _ _ => rfl) h)
@[simp] theorem resample₂_empty (t : ∀ a b, W a b) : resample₂ ∅ t = .pure t := ext_mean fun g => by simp [mean_resample₂]
@[simp] theorem resample₂_univ (t : ∀ a b, W a b) : resample₂ Set.univ t = unif _ := ext_mean fun g => by simp [mean_resample₂]
/-- A value that ignores the cells of the set is unchanged. -/
theorem mean_resample₂_blind {g : (∀ a b, W a b) → ℝ≥0∞} (h : ∀ u, (∀ a b, (a, b) ∉ S → u a b = t a b) → g u = g t) :
    mean (resample₂ S t) g = g t := (mean_congr _ fun u hu => h u (mem_resample₂.1 hu)).trans (mean_const _ _)
theorem mean_resample₂_congr {g g' : (∀ a b, W a b) → ℝ≥0∞} (h : ∀ u, (∀ a b, (a, b) ∉ S → u a b = t a b) → g u = g' u) :
    mean (resample₂ S t) g = mean (resample₂ S t) g' := mean_congr _ fun u hu => h u (mem_resample₂.1 hu)
/-- A uniform table stays uniform. -/
theorem mean_unif_resample₂ (S : Set (α × β)) (g : (∀ a b, W a b) → ℝ≥0∞) :
    mean (unif _) (fun t => mean (resample₂ S t) g) = mean (unif _) g := by
  simp only [mean_resample₂]
  rw [← mean_const (unif (∀ a b, W a b)) (mean (unif _) g), mean_comm _ _ fun _ t => g t,
    ← mean_involutive (fun x => (overlay₂ S x.2 x.1, overlay₂ S x.1 x.2)) _ fun x => g x.1]
  exact fun x => Prod.ext (funext₂ fun a b => by by_cases h : (a, b) ∈ S <;> simp [overlay₂, h])
    (funext₂ fun a b => by by_cases h : (a, b) ∈ S <;> simp [overlay₂, h])
theorem unif_bind_resample₂ (S : Set (α × β)) : (unif (∀ a b, W a b)).bind (resample₂ S) = unif _ :=
  ext_mean fun g => by rw [mean_bind, mean_unif_resample₂]
/-- Two draws are one draw on the union. -/
theorem mean_resample₂_resample₂ (S S' : Set (α × β)) (t : ∀ a b, W a b) (g : (∀ a b, W a b) → ℝ≥0∞) :
    mean (resample₂ S t) (fun u => mean (resample₂ S' u) g) = mean (resample₂ (S ∪ S') t) g := by
  rw [mean_resample₂, mean_resample₂, ← mean_unif_resample₂ S' fun u => g (overlay₂ (S ∪ S') u t)]
  simp only [mean_resample₂, overlay₂_overlay₂]
theorem resample₂_bind (S S' : Set (α × β)) (t : ∀ a b, W a b) : (resample₂ S t).bind (resample₂ S') = resample₂ (S ∪ S') t :=
  ext_mean fun g => by rw [mean_bind, mean_resample₂_resample₂]
/-- The cells of a subset may be drawn first. -/
theorem mean_resample₂_subset (h : S' ⊆ S) (t : ∀ a b, W a b) (g : (∀ a b, W a b) → ℝ≥0∞) :
    mean (resample₂ S t) g = mean (unif _) fun w => mean (resample₂ (S \ S') (overlay₂ S' w t)) g := by
  rw [← mean_resample₂ S' t fun u => mean (resample₂ (S \ S') u) g, mean_resample₂_resample₂, Set.union_diff_cancel h]
/-- The same, where the cells of the subset are laid over the rest. -/
theorem mean_resample₂_subset' (h : S' ⊆ S) (t : ∀ a b, W a b) (g : (∀ a b, W a b) → ℝ≥0∞) :
    mean (resample₂ S t) g = mean (unif _) fun w => mean (resample₂ (S \ S') t) fun u => g (overlay₂ S' w u) := by
  rw [mean_comm, ← Set.diff_union_of_subset h, ← mean_resample₂_resample₂, Set.diff_union_of_subset h]
  simp only [mean_resample₂ S']
theorem resample₂_put_of_mem (h : (a, b) ∈ S) (v : W a b) : resample₂ S (put t a b v) = resample₂ S t :=
  resample₂_congr fun _ _ n => put_of_ne _ (fun e => n (e.symm ▸ h)) _
theorem mean_resample₂_put (h : (a, b) ∉ S) (v : W a b) (g : (∀ a b, W a b) → ℝ≥0∞) :
    mean (resample₂ S (put t a b v)) g = mean (resample₂ S t) fun u => g (put u a b v) := by
  simp only [mean_resample₂, overlay₂_put_right _ _ h]
theorem resample₂_put_of_not_mem (h : (a, b) ∉ S) (v : W a b) : resample₂ S (put t a b v) = (resample₂ S t).map (put · a b v) :=
  ext_mean fun g => by rw [mean_resample₂_put h, mean_map]
/-- One cell of a uniform table is uniform, and it may be drawn first. -/
theorem mean_unif_cell₂ (a : α) (b : β) [Fintype (W a b)] [Nonempty (W a b)] (g : W a b → (∀ a b, W a b) → ℝ≥0∞) :
    mean (unif (∀ a b, W a b)) (fun u => g (u a b) u) = mean (unif (W a b)) fun v => mean (unif _) fun u => g v (put u a b v) :=
  mean_lens (· a b) (put · a b ·) (by simp) (by simp) (by simp) g
variable [Fintype (W a b)] [Nonempty (W a b)]
/-- Reading a fresh cell gives a uniform value beside the table that is drawn afresh on the smaller set. -/
theorem mean_resample₂_read (h : (a, b) ∈ S) (t : ∀ a b, W a b) (g : W a b → (∀ a b, W a b) → ℝ≥0∞) :
    mean (resample₂ S t) (fun u => g (u a b) u) =
      mean (unif (W a b)) fun v => mean (resample₂ (S \ {(a, b)}) t) fun u => g v (put u a b v) := by
  simp only [mean_resample₂, overlay₂_of_mem _ _ h]
  rw [mean_unif_cell₂ a b fun v u => g v (overlay₂ S u t)]
  simp only [overlay₂_put_left' _ _ h]
theorem mean_resample₂_read' (h : (a, b) ∈ S) (t : ∀ a b, W a b) (g : W a b → (∀ a b, W a b) → ℝ≥0∞) :
    mean (resample₂ S t) (fun u => g (u a b) u) =
      mean (unif (W a b)) fun v => mean (resample₂ (S \ {(a, b)}) (put t a b v)) (g v) := by
  rw [mean_resample₂_read h]; simp only [mean_resample₂_put (S := S \ {(a, b)}) (fun n => n.2 rfl)]
/-- Splitting at one cell. -/
theorem mean_resample₂_split (h : (a, b) ∈ S) (t : ∀ a b, W a b) (g : (∀ a b, W a b) → ℝ≥0∞) :
    mean (resample₂ S t) g = mean (unif (W a b)) fun v => mean (resample₂ (S \ {(a, b)}) (put t a b v)) g :=
  mean_resample₂_read' h t fun _ => g
theorem resample₂_split (h : (a, b) ∈ S) (t : ∀ a b, W a b) :
    resample₂ S t = (unif (W a b)).bind fun v => resample₂ (S \ {(a, b)}) (put t a b v) :=
  ext_mean fun g => by rw [mean_bind, mean_resample₂_split h]
/-- Growing the set by one cell. -/
theorem mean_resample₂_insert (h : (a, b) ∉ S) (t : ∀ a b, W a b) (g : (∀ a b, W a b) → ℝ≥0∞) :
    mean (resample₂ (insert (a, b) S) t) g = mean (unif (W a b)) fun v => mean (resample₂ S (put t a b v)) g := by
  rw [mean_resample₂_split (Set.mem_insert (a, b) S), Set.insert_diff_self_of_notMem h]
/-- A fresh cell may be drawn once more. -/
theorem mean_resample₂_again (h : (a, b) ∈ S) (t : ∀ a b, W a b) (g : W a b → (∀ a b, W a b) → ℝ≥0∞) :
    mean (resample₂ S t) (fun u => g (u a b) u) =
      mean (unif (W a b)) fun v => mean (resample₂ S t) fun u => g v (put u a b v) := by
  simp only [mean_resample₂, overlay₂_of_mem _ _ h]
  rw [mean_unif_cell₂ a b fun v u => g v (overlay₂ S u t)]
  simp only [overlay₂_put_left _ _ h]
/-- A bijection of a fresh cell, chosen by the other cells, changes nothing. -/
theorem mean_resample₂_equiv (h : (a, b) ∈ S) (t : ∀ a b, W a b) (e : (∀ a b, W a b) → W a b ≃ W a b)
    (he : ∀ u v, e (put u a b v) = e u) (g : (∀ a b, W a b) → ℝ≥0∞) :
    mean (resample₂ S t) (fun u => g (put u a b (e u (u a b)))) = mean (resample₂ S t) g := by
  rw [mean_resample₂_again h t fun v u => g (put u a b (e u v)), mean_resample₂_again h t fun _ u => g u, mean_comm,
    mean_comm (unif (W a b))]
  simp only [he, put_put]
  exact congrArg _ (funext fun u => mean_unif_equiv (e u) fun v => g (put u a b v))
/-- A guess at a fresh cell, made from the other cells, is right with chance one over the size of the cell. -/
theorem mean_resample₂_guess (h : (a, b) ∈ S) (t : ∀ a b, W a b) (x : (∀ a b, W a b) → W a b)
    (hx : ∀ u v, x (put u a b v) = x u) : mean (resample₂ S t) (fun u => ind (u a b = x u)) = (Fintype.card (W a b) : ℝ≥0∞)⁻¹ := by
  rw [mean_resample₂_again h t fun v u => ind (v = x u), mean_comm]
  simp only [hx, mean_ind_eq, unif_apply, mean_const]
end Pingo.Game
