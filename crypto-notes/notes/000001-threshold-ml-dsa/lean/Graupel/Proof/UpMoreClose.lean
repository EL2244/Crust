import Graupel.Proof.UpMoreBase
noncomputable section
namespace Graupel.Proof.Up.Sums
open Classical Finset Function Common
open Graupel.Proof.Games
open Graupel (Key)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Sign (Engine Top Fine raised)
open scoped ENNReal
variable {E : Engine} {S : Setup E} {P : Finset Party} {n : ℕ}

theorem symbol_past {j : Party} (h : j ∈ P) (sd : Key) {π : LockPlace} (e : lockPlaces #P ≤ π) : encodeString P j sd π = 0 := by
  have : #{i ∈ P | i < j} < #P := card_lt_card (filter_ssubset.2 ⟨j, h, lt_irrefl j⟩)
  refine if_neg ?_
  unfold lockPlaces at e
  split_ifs at e ⊢ <;> omega
theorem sum_first {M β : Type} [AddCommMonoid M] (h : 0 < n) (X : Fin n → β → M) (v : Fin n → β) (b : β) :
    ∑ i, X i (update v ⟨0, h⟩ b i) = X ⟨0, h⟩ b + ∑ i with i.val ≠ 0, X i (v i) := by
  rw [← add_sum_erase _ _ (mem_univ ⟨0, h⟩), update_self]
  refine congrArg _ (sum_congr (by ext i; simp [Fin.ext_iff]) fun i hi => ?_)
  rw [update_of_ne fun e => (mem_filter.1 hi).2 (congrArg Fin.val e)]
variable (g : (z : Sign.Top) → z.Ans E) {h : Kept (Vec 5 Fq)} (pos : 0 < #(h.x.set \ S.bad))
def joined (S : Setup E) (h : Kept (Vec 5 Fq)) (sd : Fin #(h.x.set \ S.bad) → Key) (y : Fin (lockPlaces #h.x.set) → Lock.Symbol) (x : Fine) : Closed :=
  (fun π => spread y π + ∑ i with i.val ≠ 0, encodeString h.x.set (S.hon h.x.set i) (sd i) π,
    x + ∑ i, if i.val = 0 then 0 else maskOf g h.x.τ (S.hon h.x.set i) (sd i))
theorem shut_first (sd b f z) : let j := S.hon h.x.set ⟨0, pos⟩
    shut g S h (update sd ⟨0, pos⟩ b) f z = joined g S h sd (fun π => f π + encodeString h.x.set j b (.ofNat _ π))
      (raised h.y + fine z + maskOf g h.x.τ j b) := by
  intro j
  refine Prod.ext (funext fun π => ?_) ?_
  · simp only [shut, joined]
    rw [sum_first pos fun i sd => encodeString h.x.set (S.hon h.x.set i) sd π, Nat.cast_add, ← add_assoc]
    refine congrArg (· + _) ?_
    unfold spread; split_ifs with c
    · beta_reduce; rw [Fin.ofNat_val_eq_self]
    · rw [symbol_past (j := j) (mem_sdiff.1 (orderEmbOfFin_mem ..)).1 b (not_lt.1 c), Nat.cast_zero, add_zero]
  · simp only [shut, joined]
    rw [sum_first pos fun i sd => maskOf g h.x.τ (S.hon h.x.set i) sd, ← add_assoc, sum_filter]
    simp only [ite_not]; rfl
end Graupel.Proof.Up.Sums
