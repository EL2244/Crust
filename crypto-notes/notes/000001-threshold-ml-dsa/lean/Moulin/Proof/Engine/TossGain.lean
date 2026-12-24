import Moulin.Proof.Engine.TossPlan
import Moulin.Proof.Layer.Prim.Law
open Common Shared.Gauss Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β γ σ Q' : Type} {R : Q' → Type}

section
variable (H : Bytes → Out) (U : Upper F) (h : (x : Q') → σ → Mid F (R x × σ)) (pay : α → U.σ → ℝ≥0∞) (w : σ) (u : U.σ)
theorem gain_ret (a : α) : gain H U h pay (.ret a) w u = pay a u := Tool.Hyb.val_ret ..
theorem gain_draw (p : PMF β) (k : β → Prog Q' R α) : gain H U h pay (.draw p k) w u =
    mean p fun b => gain H U h pay (k b) w u := Tool.Hyb.val_draw ..
theorem gain_ask (x : Q') (k : R x → Prog Q' R α) : gain H U h pay (.ask x k) w u =
    mean (lawU H U (h x w) u) fun r => gain H U h pay (k r.1.1) r.1.2 r.2 :=
  (Tool.Hyb.val_ask ..).trans (Tool.Hyb.avg_map ..)
theorem lawU_unif (β : Type) [Fintype β] [Nonempty β] : lawU H U (Coin.unif β) u = (unif β).map (·, u) := by
  rw [lawU, serve_unif, lawM_map, lawM_unif]
end

theorem mean_flat_involutive [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (e : β × γ → β × γ) (he : Involutive e)
    (g : β → γ → ℝ≥0∞) : mean (unif β) (fun x => mean (unif γ) (g x)) =
      mean (unif β) fun x => mean (unif γ) fun y => g (e (x, y)).1 (e (x, y)).2 := by
  have := mean_flat_equiv he.toPerm fun x => g x.1 x.2
  simp only [mean_flat_prod] at this
  exact this.symm

variable {ρ : Rules G} {o : Lot ρ → Option (Val G)} {k : Lot ρ}
theorem mean_lots_update (k : Lot ρ) (g : Lots ρ → ℝ≥0∞) : mean (unif (Lots ρ)) g =
    mean (unif (Val G)) fun v => mean (unif (Lots ρ)) fun T => g (update T k v) := by
  rw [mean_comm]
  convert mean_flat_update k g
theorem onto_update (h : o k = none) (T : Lots ρ) (v : Val G) : onto o (update T k v) = onto (update o k (some v)) T := by
  funext k'
  by_cases e : k' = k
  · subst e; simp [onto, h]
  · simp [onto, e]
theorem Echo.mix_mix (e : Echo) (v z : Val G) : e.mix (e.mix v z) (e.mix z v) = v := by
  unfold Echo.mix; split <;> rfl
theorem Echo.part_mix (e : Echo) (v z : Val G) : e.part (e.mix v z) = e.part v := by
  cases e <;> simp [Echo.mix, Echo.part]
theorem Echo.mix_part {e : Echo} (he : e ≠ .final) (v z : Val G) : e.mix (e.part v) z = e.mix v z := by
  cases e <;> simp_all [Echo.mix, Echo.part]
theorem mean_lots_mix (k : Lot ρ) (g : Lots ρ → Val G → ℝ≥0∞) :
    mean (unif (Lots ρ)) (fun T => mean (unif (Val G)) (g T)) = mean (unif (Val G)) fun z =>
      mean (unif (Lots ρ)) fun T => g (update T k (k.2.mix (T k) z)) (k.2.mix z (T k)) := by
  rw [mean_comm (unif (Val G))]
  exact mean_flat_involutive (fun x => (update x.1 k (k.2.mix (x.1 k) x.2), k.2.mix x.2 (x.1 k)))
    (fun x => by simp [Echo.mix_mix]) g
theorem parts_mix (h : o k = none) (T : Lots ρ) (z : Val G) :
    parts (onto o (update T k (k.2.mix (T k) z))) = parts (onto o T) := by
  funext k'
  by_cases e : k' = k
  · subst e; simp [parts, onto, h, Echo.part_mix]
  · simp [parts, onto, e]

theorem card_piece : (Fintype.card Piece : ℝ≥0∞) = 2 ^ 512 := by
  rw [ZMod.card]; unfold pieces; rw [Nat.cast_pow, Nat.cast_ofNat]
theorem thin_of_injective {f : Piece → Point G} (hf : Injective f) : Thin f := fun p => by
  rw [picks, PMF.map_comp, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, card_piece, Function.comp_apply, List.mem_singleton, true_iff, eq_iff_iff]
  rw [← sum_filter, sum_const, nsmul_eq_mul, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  refine mul_le_of_le_one_left' ?_
  have : #{a | p = f a} ≤ 1 := card_le_one.2 fun a ha b hb => hf ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2)
  exact_mod_cast this
end Moulin.Engine
