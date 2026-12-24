import Honest.Chance
import Honest.CWrapA
/-! Wraps on the blocks, masks that are 0, and hashes that meet. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical Skel
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

theorem wraps_on (o : Ops) (G : List Place) (x : Nat → Int) (P P' : Place → SP) : Wraps o G x P P' ↔
    WrapsOn G x (tieOf (((P' (G.headD 0)).cs.getD []).getD 23 .nil).word)
      fun y => (omOf [o.ro (.key (derive o (P y.1).sv (.seed (P y.1).th y.1 0)) .wide)]).2.2 y := by
  have e : ∀ n, wides o G P n = (G.map fun i => Par.wide (vw (zeroOm.1, zeroOm.2.1,
      fun y => (omOf [o.ro (.key (derive o (P y.1).sv (.seed (P y.1).th y.1 0)) .wide)]).2.2 y) i) n).sum := fun n => rfl
  unfold Wraps WrapsOn
  simp only [e]
theorem masks_le (f n : Nat) (hn : n + 10 ≤ 262144) :
    (batchDraw f 32).Pr (fun d => decide (∀ e, e < 10 → (d.ex (n + e) : FP) = 0)) ≤ 1 / 2 ^ 339 := by
  have c : (0 : Rat) ≤ 1 / 2 ^ 339 := by decide +kernel
  have z := zeros_le 16291530649 262144 n 10 hn
  have b : 1 / ((16291530649 ^ 10 : Nat) : Rat) ≤ 1 / 2 ^ 339 := by decide +kernel
  unfold batchDraw Dist.Pr
  generalize draws (unifNat 16291530649) 0 262144 = D at z ⊢
  simp only [Dist.E_bind, Dist.E_map]
  refine Dist.E_le_const _ c fun _ _ => Dist.E_le_const _ c fun _ _ => Dist.E_le_const _ c fun _ _ => Dist.E_le_const _ c fun _ _ =>
    Rat.le_trans (Dist.E_mono _ fun ex => le_of_eq' (congrArg ind (decide_eq_decide.2 ?_))) (Rat.le_trans z b)
  refine forall_congr' fun e => imp_congr_right fun _ => ⟨fun h => ?_, fun h => Zp.ext ?_⟩
  · rw [← LK.val_natCast, h, Zp.val_zero]
  · rw [LK.val_natCast, h, Zp.val_zero]
theorem meet_le : (unifT Y).E (fun y => (unifT Y).Pr fun y' => decide ((bytesOf y).take 32 = (bytesOf y').take 32)) ≤ 1 / 2 ^ 256 := by
  have c : (0 : Rat) ≤ 1 / 2 ^ 256 := by decide +kernel
  refine Dist.E_le_const _ c fun y _ => ?_
  have t : ∀ y' : Y, (bytesOf y').take 32 = bytesOf fun j : Fin 32 => y' ⟨j, by omega⟩ := fun y' => by
    apply List.ext_getElem <;> simp [bytesOf]
  have d := unif_inj (I := Fin 64) (J := Fin 32) (α := Fin 256) (fun j => ⟨j, by omega⟩)
    (fun a b e => Fin.ext (Fin.mk.inj e)) fun w => ind (decide ((bytesOf y).take 32 = bytesOf w))
  have q := point_le (α := Fin 32 → Fin 256) (fun w => (bytesOf y).take 32 = bytesOf w) fun a b x z => by
    have e := x.symm.trans z
    funext j
    have := congrArg (·[j.val]?) e
    simp [bytesOf] at this
    exact Fin.ext this
  rw [card_fun, card_fin, card_fin] at q
  have b : 1 / ((256 ^ 32 : Nat) : Rat) ≤ 1 / 2 ^ 256 := by decide +kernel
  unfold Dist.Pr at q ⊢
  refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans (le_of_eq' d) (Rat.le_trans (le_of_eq' ?_) (Rat.le_trans q b)))
  · exact Dist.E_congr _ fun y' => congrArg ind (decide_eq_decide.2 (by rw [t y']))
  · exact Dist.E_congr _ fun w => congrArg ind (decide_eq_decide.2 Iff.rfl)
end Threshold.Moulin.Hon
