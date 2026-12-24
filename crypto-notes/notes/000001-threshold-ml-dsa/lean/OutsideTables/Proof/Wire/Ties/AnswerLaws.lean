import OutsideTables.Proof.Wire.Ties.Order

/-! # Laws of uniform values for the last message of an Answer -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Finset Function Classical
variable {α β ι G X Y : Type}

theorem each_maps {M : Type → Type _} [Monad M] [LawfulMonad M] {n : ℕ} (g : Fin n → α → β) (f : Fin n → M α) :
    each n (fun i => g i <$> f i) = (fun v i => g i (v i)) <$> each n f := by
  induction n with
  | zero => simp only [each, map_pure]; exact congrArg _ (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each, ih (fun i => g i.succ), bind_map_left, map_bind, map_pure]
    refine bind_congr fun a => bind_congr fun w => congrArg _ (funext fun i => ?_)
    cases i using Fin.cases <;> rfl
variable [Fintype G] [AddCommGroup G]
theorem each_mask {n : ℕ} (H : Fin n → Prop) :
    each n (fun t => if H t then unif G else pure 0) = (unif (Fin n → G)).map fun v t => if H t then v t else 0 := by
  rw [unif_pi]
  refine Eq.trans (congrArg _ (funext fun t => ?_)) (each_maps (fun t (x : G) => if H t then x else 0) fun _ => unif G)
  split_ifs
  exacts [(PMF.map_id _).symm, ext_mean fun g => by simp]
/-- One value of a uniform family is hidden under the sum, and the others show. -/
theorem law_covers {n : ℕ} (H : Fin n → Prop) {t₀ : Fin n} {ts : List (Fin n)} (h₀ : H t₀) (n₀ : t₀ ∉ ts) (hs : ∀ t ∈ ts, H t) (c : G) :
    (each n fun t => if H t then unif G else pure 0).map (fun v => (ts.map v, c - ∑ t, v t)) =
      ((unif (Fin n → G)).map ts.map).bind fun w => (unif G).map (w, ·) := by
  rw [each_mask, PMF.map_comp, PMF.bind_map]
  conv_lhs => rw [unif_update t₀, PMF.map_bind]
  refine congrArg _ (funext fun v => ?_)
  let d := c - ∑ t ∈ univ.erase t₀, if H t then v t else 0
  refine Eq.trans ?_ (congrArg (PMF.map _) (unif_map_sub d))
  rw [PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun x => Prod.ext (List.map_congr_left fun t ht => ?_) ?_)
  · simp [hs t ht, update_of_ne fun e : t = t₀ => n₀ (e ▸ ht)]
  · have : ∑ t ∈ univ.erase t₀, (if H t then update v t₀ x t else 0) = ∑ t ∈ univ.erase t₀, if H t then v t else 0 :=
      sum_congr rfl fun t ht => by rw [update_of_ne (ne_of_mem_erase ht)]
    simp only [comp_apply, d]
    rw [← add_sum_erase _ _ (mem_univ t₀), if_pos h₀, update_self, this]
    abel
theorem unif_second [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] : (unif (ι → X × Y)).map (fun u t => (u t).2) = unif (ι → Y) :=
  ext_mean fun g => by
    have := mean_unif_congr (Equiv.arrowProdEquivProdArrow ι (fun _ => X) fun _ => Y) fun x => g x.2
    simp only [mean_unif_prod, mean_const] at this
    rw [mean_map]; exact this
/-- A uniform value in one entry keeps a uniform family uniform. -/
theorem law_entry [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] (b : Bool) (c : ι → G) :
    ((unif (ι → X × (Bool → G))).bind fun u => (unif (ι → Bool → G)).map fun s t => ((u t).1, update (u t).2 b (c t + s t b))) = unif _ :=
  ext_mean fun g => by
    let f : (ι → X × (Bool → G)) × (ι → Bool → G) → (ι → X × (Bool → G)) × (ι → Bool → G) := fun x =>
      (fun t => ((x.1 t).1, update (x.1 t).2 b (c t + x.2 t b)), fun t => update (x.2 t) b ((x.1 t).2 b - c t))
    have inv : Involutive f := fun x => by simp [f]
    have := mean_unif_equiv inv.toPerm fun x => g x.1
    simp only [mean_unif_prod, mean_const] at this
    simp only [mean_bind, mean_map]; exact this

end OutsideTables.Wire.Ties
