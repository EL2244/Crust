import Block.Engine.Proof.FactsMapsQuad
import Moulin.Proof.Engine.FactsCell
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (Fq In_fold In_lift In_sum co_add const_uncell digit55 dot dot_smul fold_add fold_mul lift_add
  lift_mul low_add low_mul q size_uncell strand_add strand_mul sum_dot sum_onCo_digit55)
open Classical Finset
variable {G : Setup} {u : O} (D : Scene G)

theorem weigh_add (l d : ℕ) (J J' : Fin 728 → O) (ph ph' : Fin 656 → O) :
    D.weigh l d (J + J') (ph + ph') = D.weigh l d J ph + D.weigh l d J' ph' := by
  simp only [Scene.weigh, Pi.add_apply, mul_add, sum_add_distrib, ← fold_add]
  congr 1; split_ifs <;> ring
theorem weigh_mul (hu : In 128 u) (l d : ℕ) (J : Fin 728 → O) (ph : Fin 656 → O) :
    D.weigh l d (u • J) (u • ph) = u * D.weigh l d J ph := by
  simp only [Scene.weigh, Pi.smul_apply, smul_eq_mul, mul_left_comm _ u, ← mul_sum,
    ← fold_mul hu]
  refine congrArg fold ?_
  split_ifs <;> ring
theorem const_weigh (l : ℕ) (J : Fin 728 → O) (ph : Fin 656 → O) :
    ((∑ d ∈ range 8, 45 ^ d * co (D.weigh l d J ph) 0 : ℤ) : Fq) =
      ∑ p ∈ D.pairs, ∑ c, (nth D.lane l).1.1 (.inr (p, c)) * cell (J p) c +
        ∑ k ∈ D.cts, ∑ c, (nth D.lane l).1.1 (.inl (k, c)) * cell (ph k) c := by
  obtain ⟨κ, hκ⟩ : ∃ κ : O →+ ℤ, ∀ x, co (fold x) 0 = κ x :=
    ⟨.mk' (fun x => co (fold x) 0) fun x y => by rw [fold_add, co_add], fun x => by rw [AddMonoidHom.mk'_apply]⟩
  have h (v : Cell → Fq) (y : O) : ∑ d ∈ range 8, 45 ^ d * κ (dot (onCo (digit55 d) (uncell v)) y) = κ (dot (uncell v) y) := by
    have hv : size (uncell v) ≤ 8407562695312 :=
      Nat.le_of_mul_le_mul_left ((size_uncell v).le.trans (by norm_num : q ≤ 2 * 8407562695312)) two_pos
    conv_rhs => rw [← sum_onCo_digit55 hv, sum_dot, map_sum]
    exact sum_congr rfl fun d _ => by rw [dot_smul, map_zsmul, smul_eq_mul]
  simp only [← const_uncell, Scene.weigh, hκ, map_add, map_sum, mul_add, sum_add_distrib, mul_sum, apply_ite κ, map_zero,
    mul_ite, mul_zero, sum_ite_eq', mem_range, Nat.ofNat_pos, if_true, pow_zero, one_mul]
  rw [sum_comm, Int.cast_add, Int.cast_sum, Int.cast_sum]
  exact congrArg (· + _) (sum_congr rfl fun p _ => congrArg _ (h _ _))
theorem Ξ_add (c : Fin 36) (ym ym' : Fin 6 → O) (v v' : Slot G → O) (sk sk' : O) (lk lk' : Fin 1 → O) :
    D.Ξ c (ym + ym') (v + v') (sk + sk') (lk + lk') = D.Ξ c ym v sk lk + D.Ξ c ym' v' sk' lk' := by
  unfold Scene.Ξ
  split_ifs
  · simp only [Pi.add_apply, lift_add, sum_add_distrib]; ring
  · rw [← weigh_add]
    exact congrArg₂ (D.weigh _ _) (funext fun p => J_add D p _ _ _ _) (funext fun k => by simp only [Pi.add_apply]; ring)
theorem Ξ_mul (hu : In 128 u) (c : Fin 36) (ym : Fin 6 → O) (v : Slot G → O) (sk : O) (lk : Fin 1 → O) :
    D.Ξ c (u • ym) (u • v) (u * sk) (u • lk) = u * D.Ξ c ym v sk lk := by
  unfold Scene.Ξ
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul, lift_mul _ hu, mul_add, mul_sum]
  · rw [← weigh_mul D hu]
    exact congrArg₂ (D.weigh _ _) (funext fun p => J_mul D (hu.mono (by norm_num) (by norm_num)) p _ _)
      (funext fun k => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
theorem In_Ξ (c : Fin 36) (ym : Fin 6 → O) (v : Slot G → O) (sk : O) (lk : Fin 1 → O) : In 128 (D.Ξ c ym v sk lk) := by
  have h : 128 ∣ 16384 := by norm_num
  unfold Scene.Ξ
  split_ifs
  · exact (In_sum h _ _ fun _ _ => In_lift _ _).add h (In_sum h _ _ fun _ _ => In_lift _ _)
  · exact In_fold _
theorem hide_add (w w' : Part G → O) (g : Fin 42) : D.hide (w + w') g = D.hide w g + D.hide w' g := by
  simp only [Scene.hide, Pi.add_apply, mul_add, low_add]; ring
theorem hide_mul (hu : In 128 u) (w : Part G → O) (g : Fin 42) : D.hide (u • w) g = u * D.hide w g := by
  simp only [Scene.hide, Pi.smul_apply, smul_eq_mul, mul_left_comm _ u, low_mul hu, mul_add]
theorem plain_add (w w' : Part G → O) (l : Relation G) : D.plain (w + w') l = D.plain w l + D.plain w' l := by
  cases l with
  | ub g =>
    simp only [Scene.plain, Pi.add_apply, mul_add, sum_add_distrib]
    split_ifs <;> rw [strand_add, smul_add] <;> ring
  | _ => simp only [Scene.plain, Pi.add_apply, mul_add, sum_add_distrib, low_add, smul_add, add_zero] <;> ring
theorem plain_mul (hu : In 128 u) (w : Part G → O) (l : Relation G) : D.plain (u • w) l = u * D.plain w l := by
  cases l with
  | ub g =>
    have h (y : O) := strand_mul (by norm_num) (Nat.mod_lt g (by norm_num)) (hu.mono (d := 16) (by norm_num) (by norm_num)) y
    simp only [Scene.plain, Pi.smul_apply, smul_eq_mul, mul_left_comm _ u, mul_add, mul_sum, mul_smul_comm]
    split_ifs <;> rw [h]
  | _ => simp only [Scene.plain, Pi.smul_apply, smul_eq_mul, mul_left_comm _ u, mul_add, mul_sum, mul_smul_comm,
      low_mul hu, mul_zero]
theorem secret_add (w w' : Part G → O) : D.secret (w + w') = D.secret w + D.secret w' := funext fun s => by
  cases s <;> simp only [Scene.secret, Pi.add_apply, plain_add, smul_add] <;> ring
theorem secret_mul (hu : In 128 u) (w : Part G → O) : D.secret (u • w) = u • D.secret w := funext fun s => by
  cases s <;> simp only [Scene.secret, Pi.smul_apply, smul_eq_mul, plain_mul D hu, zsmul_eq_mul] <;> ring
theorem lineMap_add (w w' : Part G → O) (l : Relation G) : D.map (w + w') l = D.map w l + D.map w' l := by
  cases l with
  | cl c =>
    have h := Ξ_add D c (fun g => -D.hide w (g.castAdd 36)) (fun g => -D.hide w' (g.castAdd 36)) (D.secret w) (D.secret w')
      (w .sk) (w' .sk) (fun r => w (.lk r)) fun r => w' (.lk r)
    simp only [Scene.map, hide_add, secret_add, neg_add]
    linear_combination h
  | _ => simp only [Scene.map, plain_add]
theorem lineMap_mul (hu : In 128 u) (w : Part G → O) (l : Relation G) : D.map (u • w) l = u * D.map w l := by
  cases l with
  | cl c =>
    have h := Ξ_mul D hu c (fun g => -D.hide w (g.castAdd 36)) (D.secret w) (w .sk) fun r => w (.lk r)
    simp only [Scene.map, hide_mul D hu, secret_mul D hu, ← mul_neg]
    linear_combination h
  | _ => simp only [Scene.map, plain_mul D hu]
end MoulinBlock.Engine
