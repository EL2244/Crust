import MoulinUnaided.Proof.Whole.Channels.KeyCount
open Common Common.Coin
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.KemCode
open Classical Finset Function
open Common (Game Nothing)
variable {Q β ι : Type} {R : Q → Type} {w v : Q → ℕ} {n m s : ℕ}

theorem wt_add {p : Coin.Prog Q R β} (h : Wt w p n) (h' : Wt v p m) : Wt (fun x => w x + v x) p (n + m) := by
  induction p generalizing n m with
  | ret => trivial
  | coin j k ih => exact fun i => ih i (h i) (h' i)
  | ask x k ih => exact ⟨Nat.add_le_add h.1 h'.1, fun r => (ih r (h.2 r) (h'.2 r)).mono (by have := h.1; have := h'.1; dsimp only; omega)⟩
theorem wt_times {p : Coin.Prog Q R β} (h : Wt w p n) : Wt (fun x => s * w x) p (s * n) := by
  induction p generalizing n with
  | ret => trivial
  | coin j k ih => exact fun i => ih i (h i)
  | ask x k ih => exact ⟨Nat.mul_le_mul_left s h.1, fun r => (ih r (h.2 r)).mono (Nat.mul_sub ..).le⟩
theorem wt_none {p : Coin.Prog Q R β} (h : Pads.Makes (v · = 0) p) : Wt v p 0 := by simpa using wt_quiet (wt_zero p) h
theorem wt_each {j : ℕ} {p : Fin j → Coin.Prog Q R β} {a : Fin j → ℕ} (h : ∀ i, Wt w (p i) (a i)) :
    Wt w (each j p) (∑ i, a i) := by
  induction j with
  | zero => trivial
  | succ j ih => exact Wt.then (h 0) (fun _ => (ih fun i => h i.succ).last) (Fin.sum_univ_succ a).ge
theorem wt_family [Fintype ι] {p : ι → Coin.Prog Q R β} {a : ι → ℕ} (h : ∀ i, Wt w (p i) (a i)) : Wt w (Moulin.Engine.family p) (∑ i, a i) :=
  ((wt_each fun _ => h _).map _).mono (Equiv.sum_comp (Fintype.equivFin ι).symm a).le

def full (y : Bytes) : ℕ := if y = [] then 0 else 1
end MoulinUnaided.Whole.Pairwise.KemCode
