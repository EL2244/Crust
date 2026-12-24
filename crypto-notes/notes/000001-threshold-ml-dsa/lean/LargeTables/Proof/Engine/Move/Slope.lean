import LargeTables.Proof.Engine.Move.Affine
import LargeTables.Proof.Engine.Move.Chain

/-! # The change of S under a change of x₀ -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
open scoped TensorProduct
/-- The points of ℓ wires that join to x. -/
def Kind.unjoin {H σ : Type} (k : Kind H σ) (x : k.Wide) : Fin k.ℓ → k.P := surjInv k.join_bijective.2 x
theorem Kind.join_unjoin {H σ : Type} (k : Kind H σ) (x : k.Wide) : k.join (fun t => k.unjoin x t) = x := surjInv_eq k.join_bijective.2 x
theorem Kind.glue_repr {H σ : Type} (k : Kind H σ) (x : k.Λ) : k.glue (fun t => k.whole.repr x t) = x := k.whole.sum_repr x
namespace Setting
variable {G : Setting}
namespace Program
variable (P : G.Program) (ρ : G.Rg) (v : G.Seen)
/-- The weight of entry a after all levels. -/
abbrev top (a : ℕ) : G.Λ ρ := P.coef ρ v a (P.blocks ρ).length 0
/-- The weight of entry a in entry n at node m + 1 of level i. -/
def atNode (a i : ℕ) (m : Fin 14) (n : ℕ) : G.Λ ρ := ∑ m' ∈ range ((P.blocks ρ).getD i 0),
  lag (G.kind ρ).node ((P.blocks ρ).getD i 0) m' ((G.kind ρ).node (m + 1)) * P.coef ρ v a i (m' * ((P.blocks ρ).drop (i + 1)).prod + n)
/-- The factor of x₀ in the true value at a node. -/
def side (y : G.Pts) (i : ℕ) (m : Fin 14) : (G.kind ρ).Wide := ∑ n ∈ range ((P.blocks ρ).drop (i + 1)).prod, P.atNode ρ v (P.atX ρ) i m n •
  (G.kind ρ).fold ((P.blocks ρ).getD i 0) ((P.blocks ρ).drop (i + 1)).prod (P.folded ρ y v i).Y ((G.kind ρ).node (m + 1)) n
variable (w : G.Slotted)
def rise (ξ : G.σ → (G.kind ρ).Wide) (i : ℕ) (m : Fin 14) : G.Λ ρ := ∑ s, (G.kind ρ).T (ξ s * P.side ρ v (w s) i m)
/-- The change of S, for the blind β and the reply o to Open. -/
def slope (β o ξ : G.σ → (G.kind ρ).Wide) : G.Λ ρ := ∑ s, (G.kind ρ).T (β s * (o s * (P.top ρ v (P.atX ρ) • ξ s) -
  (G.kind ρ).eps * P.zsum ρ v (P.rise ρ v w ξ) (P.blocks ρ).length s ⊗ₜ 1))
/-- The change of values that moves x₀ by ξ and keeps the true replies. -/
def slide (ξ : G.σ → (G.kind ρ).Wide) : G.Slotted := fun s => Pi.single ρ fun
  | .x₀ t => (G.kind ρ).unjoin (ξ s) t
  | .level i n t => if i.val < (P.blocks ρ).length then (G.kind ρ).whole.repr (∑ m with G.nodeAt m = (n, s), P.rise ρ v w ξ i m) t else 0
  | _ => 0
variable {ρ}
theorem rise_add (ξ ξ' : G.σ → (G.kind ρ).Wide) : P.rise ρ v w (ξ + ξ') = P.rise ρ v w ξ + P.rise ρ v w ξ' := by
  funext i m; simp [rise, add_mul, sum_add_distrib]
theorem rise_smul (u : G.Λ ρ) (ξ : G.σ → (G.kind ρ).Wide) : P.rise ρ v w (u • ξ) = u • P.rise ρ v w ξ := by
  funext i m; simp [rise, mul_sum]
theorem slope_smul (β o : G.σ → (G.kind ρ).Wide) (u : G.Λ ρ) (ξ : G.σ → (G.kind ρ).Wide) : P.slope ρ v w β o (u • ξ) = u * P.slope ρ v w β o ξ := by
  simp only [slope, rise_smul, zsum_smul, mul_sum, Pi.smul_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [← Kind.T_left, ← mul_one (1 : G.P ρ), ← Algebra.TensorProduct.tmul_mul_tmul, mul_one, smul_comm, Kind.smul_eq _ u]
  congr 1; ring
theorem slope_add (β o ξ ξ' : G.σ → (G.kind ρ).Wide) : P.slope ρ v w β o (ξ + ξ') = P.slope ρ v w β o ξ + P.slope ρ v w β o ξ' := by
  simp only [slope, rise_add, zsum_add, Pi.add_apply, TensorProduct.add_tmul, ← sum_add_distrib, ← map_add]
  exact sum_congr rfl fun s _ => by rw [smul_add]; congr 1; ring
theorem slope_blind (β β' o ξ : G.σ → (G.kind ρ).Wide) : P.slope ρ v w (β + β') o ξ = P.slope ρ v w β o ξ + P.slope ρ v w β' o ξ := by
  simp [slope, add_mul, sum_add_distrib]
theorem slope_open (β o o' ξ : G.σ → (G.kind ρ).Wide) : P.slope ρ v w β o ξ - P.slope ρ v w β o' ξ =
    ∑ s, (G.kind ρ).T (β s * (P.top ρ v (P.atX ρ) • ξ s) * (o s - o' s)) := by
  simp only [slope, ← sum_sub_distrib, ← map_sub]
  exact sum_congr rfl fun s _ => by congr 1; ring
/-- The slope reads Y alone. -/
theorem slope_congr {w w' : G.Slotted} (h : ∀ s i, (P.folded ρ (w s) v i).Y = (P.folded ρ (w' s) v i).Y) : P.rise ρ v w = P.rise ρ v w' ∧ P.slope ρ v w = P.slope ρ v w' := by
  have : P.rise ρ v w = P.rise ρ v w' := by funext ξ i m; simp only [rise, side, h]
  exact ⟨this, by funext β o ξ; simp only [slope, this]⟩
section
variable {d : G.Slotted} (h : ∀ s, Aside (d s)) (hb : ∀ s t, d s ρ (.blind t) = 0) (hy : ∀ s t, d s ρ (.y₀ t) = 0)
include h hy in
theorem folded_Y_keep (s : G.σ) (i : ℕ) : (P.folded ρ ((w + d) s) v i).Y = (P.folded ρ (w s) v i).Y := by
  funext n; simp only [Pi.add_apply, P.folded_Y_aside v (h s), hy, Kind.join_zero, smul_zero, add_zero]
include h hb hy
theorem trueLevel_aside (i : ℕ) (m : Fin 14) : P.trueLevel (w + d) v ρ i m =
    P.trueLevel w v ρ i m + P.rise ρ v w (fun s => (G.kind ρ).join (d s ρ <| .x₀ ·)) i m - mask ρ (d (G.nodeAt m).2) i m := by
  simp only [trueLevel, P.folded_Y_keep v w h hy]
  simp only [Pi.add_apply, funext (P.folded_X_aside v (h _) (hb _) _ i _), fold_add, fold_smul, mask_add, rise, side, add_mul, sum_add_distrib, map_add,
    mul_sum, atNode, smul_mul_assoc, mul_smul_comm]
  ring
theorem blindSum_aside (o : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide) (hs : ∀ i < (P.blocks ρ).length, ∀ m : Fin 14, m.val < 2 * (P.blocks ρ).getD i 0 - 2 →
      P.trueLevel (w + d) v ρ i m = P.trueLevel w v ρ i m) :
    P.blindSum (w + d) v o ρ - P.blindSum w v o ρ = P.slope ρ v w (blindAt w ρ) (o ρ) fun s => (G.kind ρ).join (d s ρ <| .x₀ ·) := by
  have e (s) : blindAt (w + d) ρ s = blindAt w ρ s := by simp only [blindAt, Pi.add_apply, hb, add_zero]
  have z (s) := P.folded_Z_add v (w s) (d s) (P.blocks ρ).length s (μ := P.rise ρ v w fun s => (G.kind ρ).join (d s ρ <| .x₀ ·)) fun j hj m hm lt => by
    have := hs j hj m lt
    rw [P.trueLevel_aside v w h hb hy, hm] at this
    linear_combination -this
  simp only [blindSum, final, e, slope, ← sum_sub_distrib, ← map_sub, Pi.add_apply, z, P.folded_X_aside v (h _) (hb _), TensorProduct.add_tmul]
  exact sum_congr rfl fun s _ => by congr 1; ring
end
theorem Slides.aside {P : G.Program} {w v} {d : G.Slotted} (h : P.Slides w v ρ d) :
    (∀ s, Aside (d s)) ∧ (∀ s t, d s ρ (.blind t) = 0) ∧ ∀ s t, d s ρ (.y₀ t) = 0 := by
  have key (s ρ') (x : G.Held ρ') (a : ∀ t, x ≠ .x₀ t) (b : ∀ i n t, x ≠ .level i n t) : d s ρ' x = 0 := by
    by_contra c
    rcases (h.1 s ρ' x c).2 with ⟨t, e⟩ | ⟨i, n, t, e, -⟩
    exacts [a t e, b i n t e]
  exact ⟨fun s => ⟨fun _ _ => key _ _ _ nofun nofun, fun _ _ => key _ _ _ nofun nofun, fun _ _ => key _ _ _ nofun nofun, fun _ _ => key _ _ _ nofun nofun⟩,
    fun _ _ => key _ _ _ nofun nofun, fun _ _ => key _ _ _ nofun nofun⟩
theorem slide_support (ξ : G.σ → (G.kind ρ).Wide) (s ρ' x) (h : P.slide ρ v w ξ s ρ' x ≠ 0) :
    ρ' = ρ ∧ ((∃ t, x = .x₀ t) ∨ ∃ i n t, x = .level i n t ∧ i.val < (P.blocks ρ).length) := by
  by_cases e : ρ' = ρ
  · subst e
    simp only [slide, Pi.single_eq_same] at h
    cases x <;> simp_all
  · simp [slide, Pi.single_eq_of_ne e] at h
theorem slide_join (ξ : G.σ → (G.kind ρ).Wide) : (fun s => (G.kind ρ).join (P.slide ρ v w ξ s ρ <| .x₀ ·)) = ξ := by
  funext s; simp only [slide, Pi.single_eq_same, Kind.join_unjoin]
theorem slides_slide (inj : Injective G.nodeAt) (top : (P.blocks ρ).length ≤ G.top) (ξ : G.σ → (G.kind ρ).Wide) : P.Slides w v ρ (P.slide ρ v w ξ) := by
  refine ⟨P.slide_support v w ξ, fun i hi m _ => ?_⟩
  have key (s ρ') (x : G.Held ρ') (a : ∀ t, x ≠ .x₀ t) (b : ∀ i n t, x ≠ .level i n t) : P.slide ρ v w ξ s ρ' x = 0 := by
    by_contra c
    rcases (P.slide_support v w ξ s ρ' x c).2 with ⟨t, e⟩ | ⟨i, n, t, e, -⟩
    exacts [a t e, b i n t e]
  rw [P.trueLevel_aside v w (fun s => ⟨fun _ _ => key _ _ _ nofun nofun, fun _ _ => key _ _ _ nofun nofun, fun _ _ => key _ _ _ nofun nofun,
    fun _ _ => key _ _ _ nofun nofun⟩) (fun _ _ => key _ _ _ nofun nofun) (fun _ _ => key _ _ _ nofun nofun), slide_join]
  simp only [mask, dif_pos (hi.trans_le top), slide, Pi.single_eq_same, if_pos hi, Kind.glue_repr]
  rw [sum_eq_single m (fun m' hm ne => absurd (inj (mem_filter.1 hm).2) ne) (by simp)]
  ring
/-- **Stuck** says that the generator is no slope. -/
theorem stuck_iff (inj : Injective G.nodeAt) (top : (P.blocks ρ).length ≤ G.top) (o : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide) (I : Ideal (G.Λ ρ)) :
    P.Stuck w v o ρ I ↔ ∀ ξ, P.slope ρ v w (blindAt w ρ) (o ρ) ξ ≠ gen I := by
  refine ⟨fun h ξ e => h ⟨_, P.slides_slide v w inj top ξ, ?_⟩, fun h ⟨d, s, e⟩ => h _ ((P.blindSum_aside v w s.aside.1 s.aside.2.1 s.aside.2.2 o s.2).symm.trans e)⟩
  have s := P.slides_slide v w inj top ξ
  rw [P.blindSum_aside v w s.aside.1 s.aside.2.1 s.aside.2.2 o s.2, slide_join, e]
/-- Changes that keep all rows and all true replies keep the error. -/
theorem error_keep {w w' : G.Slotted} (hb : ∀ b ∈ P.blocks ρ, 1 ≤ b ∧ b ≤ 8) (h0 : P.error w' v ρ 0 = P.error w v ρ 0)
    (hs : ∀ i < (P.blocks ρ).length, ∀ m : Fin 14, m.val < 2 * (P.blocks ρ).getD i 0 - 2 → P.trueLevel w' v ρ i m = P.trueLevel w v ρ i m)
    {i : ℕ} (hi : i ≤ (P.blocks ρ).length) : P.error w' v ρ i = P.error w v ρ i := by
  induction i with
  | zero => exact h0
  | succ i ih =>
    rw [error_succ hi hb, error_succ hi hb, ih (by omega)]
    exact congrArg _ (sum_congr rfl fun m hm => by rw [hs i hi m (mem_filter.1 hm).2])
theorem error_last (w : G.Slotted) : P.error w v ρ (P.blocks ρ).length =
    ∑ s, ((G.kind ρ).T ((P.final ρ (w s) v).X s 0 * (P.final ρ (w s) v).Y 0) - (P.final ρ (w s) v).Z s) := by simp [error, final]
/-- S with the blind b ⊗ 1 + γ. -/
theorem blindSum_eq (o : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide) : P.blindSum w v o ρ = blindValue w ρ * P.error w v ρ (P.blocks ρ).length -
    ∑ s, (G.kind ρ).T (blindValue w ρ • (P.final ρ (w s) v).X s 0 * P.delta w v o ρ s) +
    ∑ s, (G.kind ρ).T ((o ρ s * (P.final ρ (w s) v).X s 0 - (G.kind ρ).eps * (P.final ρ (w s) v).Z s ⊗ₜ 1) * gamma w ρ s) := by
  simp only [blindSum, error_last, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, gamma, delta]
  refine sum_congr rfl fun s _ => ?_
  rw [← (G.kind ρ).T_eps_left ((P.final ρ (w s) v).Z s), ← map_sub, ← Kind.T_left, ← map_sub, ← map_add, Kind.T_eps_left, Kind.smul_eq]
  congr 1; ring
theorem blindSum_mem (o : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide) :
    P.blindSum w v o ρ - blindValue w ρ * P.error w v ρ (P.blocks ρ).length ∈ P.star w v o ρ := by
  rw [blindSum_eq, show ∀ a b c : G.Λ ρ, a - b + c - a = c - b from fun _ _ _ => by ring]
  exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.sum_mem _ fun s _ => T_mem _ _ _)) (Ideal.mem_sup_left (Ideal.sum_mem _ fun s _ => T_mem _ _ _))
end Program
end Setting
end LargeTables
