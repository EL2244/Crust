import Pingo.Statement.Inner
import Pingo.Relation.Proof.Batch

/-! # Pingo: the 37 equations of a proof as a system of the folding -/
noncomputable section
namespace Pingo.Game.Fooling
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family}

theorem dot_seq (X Y : Fin 512 → F) : Folding.dot (2 ^ 9) (seq X) (seq Y) = ∑ p, X p * Y p := by
  rw [Folding.dot, show 2 ^ 9 = 512 by norm_num, ← Fin.sum_univ_eq_sum_range fun i => seq X i * seq Y i]
  exact sum_congr rfl fun p _ => by simp only [seq, p.2, dif_pos]

/-- The equations on the values `s`, with the masks `μ` of the folding. -/
def equations (Γ : Family) (P : Relation.Public) (s : Shared F) (μ : Option (Fin 9 × Bool) → F) : Folding.System F 37 9 where
  gap j := ∑ ρ with Fin.ofNat 37 ρ.index = j, ρ.sign * residue Γ.row P s ρ
  claim := claim (Γ := Γ) P s (μ none)
  weighs w := by
    simp only [claim, dot_seq, batch_holds.2, mul_sum]
    rw [← sum_fiberwise univ fun ρ : Rule => Fin.ofNat 37 ρ.index]
    exact sum_congr rfl fun j _ => sum_congr rfl fun ρ h => by rw [(mem_filter.1 h).2]
  mask := levels μ

theorem equations_holds {P : Relation.Public} {s : Shared F} {μ} (h : (equations Γ P s μ).Holds) : Holds Γ.row P s := fun ρ => by
  have e : (univ.filter fun ρ' : Rule => Fin.ofNat 37 ρ'.index = Fin.ofNat 37 ρ.index) = {ρ} := by
    ext ρ'
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun x => counts_holds.1.injOn trivial trivial ?_, fun x => x ▸ rfl⟩
    have := congrArg Fin.val x
    rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (counts_holds.1.mapsTo trivial),
      Nat.mod_eq_of_lt (counts_holds.1.mapsTo trivial)] at this
  have := h (Fin.ofNat 37 ρ.index)
  simp only [equations, e, sum_singleton] at this
  refine sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ?_)
  rcases batch_holds.1 ρ with x | x <;> rw [x]
  · exact Int.cast_one (R := F) ▸ one_ne_zero
  · rw [Int.cast_neg, Int.cast_one]; exact neg_ne_zero.2 one_ne_zero

/-- The system of the proof named `n` by place `p`, on the public values `P` and the masked values `v`. -/
def system (T : Tapes Γ) (L : Layout Γ) (n : Name Γ) (P : Relation.Public) (p : Place Γ) (v : Sent) : Folding.System F 37 9 :=
  equations Γ P ((Relation.values p (masksAt T L n p) v).map Int.cast) fun m => value (without p (foldsAt T L n m))
/-- The system of an item. -/
def itemSystem (T : Tapes Γ) (L : Layout Γ) (x : Item Γ) : Folding.System F 37 9 :=
  system T L x.name x.P x.p ⟨x.κ, x.π.leaf, x.π.later⟩
theorem system_holds {T : Tapes Γ} {L : Layout Γ} {x : Item Γ} (h : (itemSystem T L x).Holds) : HoldsMod Γ.row x.P (x.values T L) := by
  unfold HoldsMod Item.values
  unfold itemSystem system at h
  exact equations_holds h
theorem delta_eq (T : Tapes Γ) (L : Layout Γ) (x : Item Γ) (y : First Γ) :
    x.delta T L = Folding.delta (S := Γ.shape) (itemSystem T L x) ⟨y, x.π.pairs, x.π.last⟩ x.coins := rfl
end Pingo.Game.Fooling
