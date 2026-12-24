import Pingo.Seeds.Statement.Lock
import Common.Tools.Mean

/-! # Masks of pairs, moved toward one signer

A table of masks is changed at the pairs with one signer `κ`, so that the signers in `J` get given sums of masks. -/
noncomputable section
namespace Pingo.Game.Pads
open Classical Finset Function Common Seeds
open scoped ENNReal
variable {T : ℕ} {G : Type} [AddCommGroup G]

/-- A uniform value may be moved by a function of a second one, which a bijection ties to the first. -/
theorem mean_move {M Z : Type} [AddCommGroup M] [Fintype M] [Fintype Z] [Nonempty Z] (B : Z → M) (φ : M → Z ≃ Z) (F : M → ℝ≥0∞) :
    mean (unif Z) (fun z => mean (unif M) fun m => F (m + B (φ m z))) = mean (unif M) F := by
  rw [mean_comm]
  simp only [fun m => mean_unif_equiv (φ m) fun z => F (m + B z)]
  rw [mean_comm]
  exact (mean_congr _ fun z _ => mean_unif_equiv (Equiv.addRight (B z)) F).trans (mean_const ..)

/-- The table that adds `δ j` to the sum of `j`, on its pair with `κ`. -/
def toward (κ : WithTop (Fin T)) (δ : Fin T → G) (a b : Fin T) : G :=
  if κ = a then (if κ = b then 0 else -δ b) else if κ = b then δ a else 0
theorem toward_add (κ : WithTop (Fin T)) (δ δ' : Fin T → G) : toward κ (δ + δ') = toward κ δ + toward κ δ' := by
  funext a b; simp only [toward, Pi.add_apply]; split_ifs <;> simp [add_comm]
theorem toward_congr {κ : WithTop (Fin T)} {δ δ' : Fin T → G} (e : ∀ j : Fin T, κ ≠ j → δ j = δ' j) : toward κ δ = toward κ δ' := by
  funext a b; simp only [toward]; split_ifs with h1 h2 h2
  exacts [rfl, by rw [e b h2], e a h1, rfl]
theorem toward_zero (κ : WithTop (Fin T)) : toward κ (0 : Fin T → G) = 0 := by
  funext a b; simp [toward]
theorem pads_add (H : Finset (Fin T)) (m m' : Fin T → Fin T → G) (j : Fin T) : pads H (m + m') j = pads H m j + pads H m' j := by
  simp only [pads, ← sum_add_distrib, Pi.add_apply]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [add_comm]
theorem pads_toward {H : Finset (Fin T)} {k j : Fin T} (hk : k ∈ H) (ne : k ≠ j) (δ : Fin T → G) :
    pads H (toward (k : WithTop (Fin T)) δ) j = δ j := by
  rw [pads, sum_eq_single_of_mem k hk]
  · rcases lt_or_gt_of_ne ne with h | h <;> simp [toward, h, h.not_gt, ne, ne.symm]
  · intro l _ hl; simp [toward, ne, hl.symm]
theorem sum_pads (H : Finset (Fin T)) (m : Fin T → Fin T → G) : ∑ j ∈ H, pads H m j = 0 := by
  have : ∀ j l : Fin T, (if j < l then m j l else if l < j then -m l j else 0) =
      (if j < l then m j l else 0) - if l < j then m l j else 0 := fun j l => by
    rcases lt_trichotomy j l with h | h | h <;> simp [h, h.not_gt]
  simp only [pads, this, sum_sub_distrib]
  rw [sum_comm, sub_self]
theorem pads_sdiff {A H : Finset (Fin T)} (s : H ⊆ A) (m : Fin T → Fin T → G) (j : Fin T) :
    pads A m j = pads (A \ H) m j + pads H m j := (sum_sdiff s).symm

/-- The table after the change: each `j ∈ J` gets the sum `e j`. -/
def fix (κ : WithTop (Fin T)) (H J : Finset (Fin T)) (e : Fin T → G) (m : Fin T → Fin T → G) : Fin T → Fin T → G :=
  m + toward κ fun j => if j ∈ J then e j - pads H m j else 0
theorem fix_empty (κ : WithTop (Fin T)) (H : Finset (Fin T)) (e : Fin T → G) (m) : fix κ H ∅ e m = m := by
  simp only [fix, notMem_empty, if_false]; exact (congrArg _ (toward_zero κ)).trans (add_zero m)
theorem fix_congr {κ : WithTop (Fin T)} {H J : Finset (Fin T)} {e e' : Fin T → G} (h : ∀ j ∈ J, e j = e' j) (m) :
    fix κ H J e m = fix κ H J e' m := by
  unfold fix; congr 2; funext j; split_ifs with hj <;> simp [h, *]
theorem pads_fix {H J : Finset (Fin T)} {k j : Fin T} (hk : k ∈ H) (ne : k ≠ j) (e : Fin T → G) (m) :
    pads H (fix (k : WithTop (Fin T)) H J e m) j = if j ∈ J then e j else pads H m j := by
  rw [fix, pads_add, pads_toward hk ne]; split_ifs <;> simp
/-- A larger set is fixed in two steps. -/
theorem fix_more {H J J' : Finset (Fin T)} {k : Fin T} (hk : k ∈ H) (s : J ⊆ J') {e e' : Fin T → G} (h : ∀ j ∈ J, e j = e' j) (m)
    {δ : Fin T → G} (hδ : ∀ j, k ≠ j → δ j = if j ∈ J' \ J then e' j - pads H m j else 0) :
    fix (k : WithTop (Fin T)) H J e (m + toward k δ) = fix k H J' e' m := by
  rw [fix, fix, add_assoc, ← toward_add]
  refine congrArg _ (toward_congr fun j ne => ?_)
  have ne : k ≠ j := fun e => ne (congrArg _ e)
  rw [Pi.add_apply, pads_add, pads_toward hk ne, hδ j ne]
  by_cases a : j ∈ J
  · simp [a, s a, h j a]
  · simp [a]
/-- The sum of `k` once all others are fixed. -/
theorem pads_fix_self {H J : Finset (Fin T)} {k : Fin T} (hk : k ∈ H) (s : H.erase k ⊆ J) (e : Fin T → G) (m) :
    pads H (fix (k : WithTop (Fin T)) H J e m) k = -∑ j ∈ H.erase k, e j := by
  have := sum_pads H (fix (k : WithTop (Fin T)) H J e m)
  rw [← add_sum_erase _ _ hk, sum_congr rfl fun j hj => (pads_fix hk (ne_of_mem_erase hj).symm e m).trans (if_pos (s hj))] at this
  exact eq_neg_of_add_eq_zero_left this
end Pingo.Game.Pads
