import Gyre.Async.Proof.Signing.Check
import Gyre.Async.Proof.Signing.ReduceRest
import Gyre.Async.Statement.Game.Binding
open Common Common.Coin
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
open Common (mean ind mean_congr mean_const mean_comm mean_mono mean_add mean_le ind_le_one)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L]

variable [Fintype L]

def Clash (B : Com) : Prop := ∃ r r', r ≠ r' ∧ ∀ c < 256, nth (B.app (bits r)) c = nth (B.app (bits r')) c
omit [Fintype L] in
theorem binds_of {B : Com} (h : ¬ Clash B) (r r' : V L) (hr : r * r = r) (hr' : r' * r' = r')
    (e : B.part 0 256 r = B.part 0 256 r') : r = r' := by
  have two (r : V L) (hr : r * r = r) : ∃ u : Vec 14 Bool, r = vec (bits u) := by
    refine ⟨fun c => decide (r c = 1), funext fun c => ?_⟩
    have hc : r c * r c = r c := congrFun hr c
    have e1 : vec (L := L) (bits fun c : Fin (14 * 256) => decide (r c = 1)) c =
        algebraMap Fq L (if decide (r c = 1) then 1 else 0) := by simp [vec, nth, bits]
    rw [e1]
    by_cases h1 : r c = 1
    · simp [h1]
    · have h0 : r c = 0 := (mul_eq_zero.1 (show r c * (r c - 1) = 0 by rw [mul_sub, hc, mul_one, sub_self])).resolve_right
        fun h => h1 (sub_eq_zero.1 h)
      simp [h0]
  obtain ⟨u, rfl⟩ := two r hr
  obtain ⟨u', rfl⟩ := two r' hr'
  by_contra hne
  refine h ⟨u, u', fun e => hne (e ▸ rfl), fun c hc => ?_⟩
  have := congrFun e ⟨c, by omega⟩
  rw [part_vec, part_vec, if_pos hc, if_pos hc] at this
  have hq : _root_.Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
  simpa using (algebraMap Fq L).injective this
theorem prob_decide (X : Prop) [Decidable X] (T : Table) : prob (pure (decide X)) T = ind X :=
  (prob_pure _ _).trans (congrArg ind (propext ⟨fun h => of_decide_eq_true (Coin.Prog.ret.inj h),
    fun h => congrArg Coin.Prog.ret (decide_eq_true h)⟩))
theorem unbound_eq : unbound = (mean (Common.unif Com) fun B => ind (Clash B)).toReal := by
  rw [unbound, Pr_eq, prob_unif]
  simp only [prob_decide, Clash]

end Gyre.Async.Base
