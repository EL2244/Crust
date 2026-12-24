import Aggregate.Inner.Proof.Machine.Rank
import Aggregate.Unregistered.Proof.Inner.MachineC3

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

namespace Aggregate.Iop.Inner.Any

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]

theorem Rm.region_holds (M : Rm K) [Algebra K E] (hM : M.Ok) (b : Tab K) {g₀ : ℕ} (hg : g₀ < 4)
    (p ww wbit : ℕ → E) (y val : E) :
    (M.onC3 (M.region g₀ p ww) wbit y p val).Holds M.β M.grp b ↔
      ∑ w ∈ range 8, ww w * ∑ e ∈ range (2 ^ M.le), eqv M.le p e *
        ((1 + y) * ∑ l : Fin 64, wbit l * bitE M.β (M.c3 b 0 g₀ e w) l +
          y * ∑ l : Fin 64, wbit l * bitE M.β (M.c3 b 1 g₀ e w) l) = val := by
  have hhc := hM.sizes.2.2.1
  rw [onC3_owes M b _ _ _ _ _ hM, sum_eq_single_of_mem g₀ (mem_range.2 hg) fun g _ hne => by
    simp [Rm.region, hne]]
  refine Eq.congr_left (sum_congr rfl fun w _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have := eqv_add (Nat.mod_lt e (show 0 < 2 ^ M.hc by positivity)) (M.le - M.hc) (e / 2 ^ M.hc) p
  rw [Nat.div_add_mod, Nat.add_sub_cancel' hhc] at this
  simp only [Rm.region, if_true, this]
  unfold drop
  ring

theorem Rm.sum_k64 (M : Rm K) [Algebra K E] (w : K) :
    ∑ l : Fin 64, (M.k64 l : E) * bitE M.β w l = algebraMap K E w := by
  conv_rhs => rw [← M.β.sum_repr w, map_sum]
  refine sum_congr rfl fun l _ => ?_
  have h : ∀ z : ZMod 2, z = 1 ∨ z = 0 := by decide
  simp only [Rm.k64, l.2, dif_pos, bitE, bit]
  rcases h (M.β.repr w l) with e | e <;> simp [e]

variable [CharP E 2]

theorem Rm.r8_holds (M : Rm K) [Algebra K E] (hM : M.Ok) (t : Items K) (b : Tab K) (u : E) :
    (M.r8 t u).Holds M.β M.grp b ↔ extHalves M.lclear (fun k => u ^ 2 ^ k) (u ^ 2 ^ M.lclear)
      (fun π j => algebraMap K E (M.c3 b π 3 (j / 8) (j % 8) + M.clearWord t π j)) = 0 := by
  have h3 : 3 ≤ M.lclear := le_max_left _ _
  have hle := hM.sizes.2.2.2.2.2.2.2.1
  simp only [map_add]
  rw [extHalves_add, CharTwo.add_eq_zero, Rm.r8, M.region_holds hM b (by norm_num)]
  refine Eq.congr_left ?_
  simp only [M.sum_k64]
  have e := sum_eqv_add 3 (M.lclear - 3) (fun k => u ^ 2 ^ k) fun x =>
    (1 + u ^ 2 ^ M.lclear) * algebraMap K E (M.c3 b 0 3 (x / 8) (x % 8)) +
      u ^ 2 ^ M.lclear * algebraMap K E (M.c3 b 1 3 (x / 8) (x % 8))
  rw [Nat.add_sub_cancel' h3] at e
  rw [extHalves, e, sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have hw : w < 8 := mem_range.1 hw
  rw [sum_eqv_pad (m := M.lclear - 3) (y := fun k => u ^ 2 ^ (3 + k)) (by omega)
    (fun k hk => if_pos (by omega)) (fun k hk _ => if_neg (by omega)), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [show (2 ^ 3 * x + w) / 8 = x by omega, show (2 ^ 3 * x + w) % 8 = w by omega, mul_assoc]

end Aggregate.Iop.Inner.Any
