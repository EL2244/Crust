import AllLive.Proof.Plan.Facts
import Rime.Proof.Figures.SampBase
import Common.Tools.Product
/-! # The hidden pieces sum to the secret of the MLWE instance plus the spare part

With stock pieces, swap a new key with the values of the least party that draws each coefficient. The swap keeps the
uniform distribution, and the spare part reads none of the swapped values. -/
noncomputable section
namespace AllLive.Proof
open Classical Common Function
open Finset hiding image pi

theorem each_map_unif {n : ℕ} {β γ : Type} [Fintype β] [Nonempty β] (f : Fin n → β → γ) :
    (each n fun i => (unif β).map (f i)) = (unif (Fin n → β)).map fun a i => f i (a i) := by
  rw [← Subgaussian.pi_eq_each, Subgaussian.pi_map, Subgaussian.pi_eq_each, unif_pi]

theorem splits_narrow (r : Row) (S : Finset r.Party) (hS : #S = r.h) :
    (each r.N fun _ => r.narrowLaw).map (fun x => ∑ i ∈ S, x i) = (each r.h fun _ => r.narrowLaw).map fun x => ∑ i, x i := by
  unfold Row.narrowLaw
  rw [each_map_unif, each_map_unif, ← Rime.Constants.unif_restrict (e := S.orderEmbOfFin hS) (S.orderEmbOfFin hS).injective,
    PMF.map_comp, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun a => ?_)
  simp only [comp]
  conv_lhs => rw [← S.image_orderEmbOfFin_univ hS]
  exact sum_image fun x _ y _ e => (S.orderEmbOfFin hS).injective e

/-! ## Stock pieces -/
/-- Among `h` parties one draws each coefficient. -/
theorem exists_draws (r : Row) (ok : r.Ok) (S : Finset r.Party) (hS : #S = r.h) (j : ℕ) : ∃ i ∈ S, r.Draws i j := by
  by_contra h
  have hN := ok.size
  have : #S ≤ #(Ico r.T r.N) := card_le_card_of_injOn (fun i => (i.val + 1 + j) % r.N)
    (fun i hi => mem_coe.2 (mem_Ico.2 ⟨not_lt.1 fun d => h ⟨i, hi, d⟩, Nat.mod_lt _ (by omega)⟩)) fun a _ b _ e => by
      have : a.val % r.N = b.val % r.N := Nat.ModEq.add_right_cancel' (1 + j) (by simpa only [Nat.ModEq, add_assoc] using e)
      rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
      exact Fin.ext this
  rw [hS, Nat.card_Ico, Row.h] at this
  omega
theorem exists_least (r : Row) (ok : r.Ok) (S : Finset r.Party) (hS : #S = r.h) (j : ℕ) :
    ∃ l, l ∈ S ∧ r.Draws l j ∧ ∀ i ∈ S, r.Draws i j → l ≤ i := by
  obtain ⟨i, hi, d⟩ := exists_draws r ok S hS j
  obtain ⟨l, hl, m⟩ := exists_min_image {i ∈ S | r.Draws i j} id ⟨i, mem_filter.2 ⟨hi, d⟩⟩
  exact ⟨l, (mem_filter.1 hl).1, (mem_filter.1 hl).2, fun i hi d => m i (mem_filter.2 ⟨hi, d⟩)⟩
theorem sum_least {n : ℕ} {S : Finset (Fin n)} {D : Fin n → Prop} {_ : DecidablePred D}
    {_ : DecidablePred fun i => ∃ i' ∈ S, i' < i ∧ D i'} {l : Fin n} (hl : l ∈ S ∧ D l ∧ ∀ i ∈ S, D i → l ≤ i)
    (v v' : Fin n → ℤ) (hv : ∀ i, i ≠ l → v' i = v i) :
    v l + ∑ i ∈ {i ∈ S | ∃ i' ∈ S, i' < i ∧ D i'}, (if D i then v' i else 0) = ∑ i ∈ S, if D i then v i else 0 := by
  have ne : ∀ i ∈ ({i ∈ S | ∃ i' ∈ S, i' < i ∧ D i'} : Finset _), i ≠ l := fun i hi e => by
    obtain ⟨i', a, b, c⟩ := (mem_filter.1 hi).2
    exact absurd (hl.2.2 i' a c) (not_le.2 (e ▸ b))
  rw [← add_sum_erase S _ hl.1, if_pos hl.2.1, sum_congr rfl fun i hi => by rw [hv i (ne i hi)]]
  refine congrArg _ (sum_subset (fun i hi => mem_erase.2 ⟨ne i hi, (mem_filter.1 hi).1⟩) fun i hi no => if_neg fun d => no ?_)
  obtain ⟨a, b⟩ := mem_erase.1 hi
  exact mem_filter.2 ⟨b, l, hl.1, lt_of_le_of_ne (hl.2.2 i b d) (Ne.symm a), hl.2.1⟩

abbrev Digits := Vec 5 (Fin (8 + 1)) × Vec 6 (Fin (8 + 1))
def Digits.key (u : Digits) : Pair := (fun j => -4 + (u.1 j).val, fun j => -4 + (u.2 j).val)
theorem key_eq : Stock.key = (unif Digits).map Digits.key := by
  rw [unif_prod, PMF.map_bind]
  show ((unif _).map _).bind _ = _
  rw [PMF.bind_map]
  refine congrArg _ (funext fun a => ?_)
  show ((unif _).map _).bind _ = _
  rw [PMF.bind_map, PMF.map_comp]; rfl
/-- The swap of a key with the entries at the parties `l j`. -/
def swapped {n : ℕ} (l : ℕ → Fin n) (x : Digits × (Fin n → Digits)) : Digits × (Fin n → Digits) :=
  ((fun j => (x.2 (l j)).1 j, fun j => (x.2 (l (1280 + j))).2 j),
    fun i => (fun j => if i = l j then x.1.1 j else (x.2 i).1 j, fun j => if i = l (1280 + j) then x.1.2 j else (x.2 i).2 j))
theorem swapped_involutive {n : ℕ} (l : ℕ → Fin n) : Involutive (swapped l) := fun x => by
  refine Prod.ext (Prod.ext (funext fun j => if_pos rfl) (funext fun j => if_pos rfl)) (funext fun i =>
    Prod.ext (funext fun j => ?_) (funext fun j => ?_)) <;> simp only [swapped] <;> split_ifs with h
  exacts [by rw [h], rfl, by rw [h], rfl]
theorem map_snd_unif {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : β → γ) :
    (unif (α × β)).map (fun x => f x.2) = (unif β).map f := by
  rw [unif_prod, PMF.map_bind]
  simp only [PMF.map_comp, comp_def, PMF.bind_const]
theorem conv_unif {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α → Pair) (g : β → Pair) :
    conv ((unif α).map f) ((unif β).map g) = (unif (α × β)).map fun x => f x.1 + g x.2 := by
  rw [unif_prod, PMF.map_bind]
  show ((unif _).map _).bind _ = _
  rw [PMF.bind_map]
  refine congrArg _ (funext fun a => ?_)
  show ((unif _).map _).bind _ = _
  rw [PMF.bind_map, PMF.map_comp]; rfl

theorem splits : Splits := by
  intro r S ok hS
  cases e : r.kind
  · simp only [Row.pieceLaw, Row.secretLaw, Row.spareLaw, e]
    rw [splits_narrow r S hS]
    show _ = PMF.bind _ fun a => (PMF.pure (0 : Pair)).bind fun b => PMF.pure (a + b)
    simp only [PMF.pure_bind, add_zero, PMF.bind_pure]
  · choose l hl using exists_least r ok S hS
    simp only [Row.pieceLaw, Row.secretLaw, Row.spareLaw, e, key_eq, PMF.map_comp]
    rw [each_map_unif, PMF.map_comp, PMF.map_comp, conv_unif, ← unif_map_equiv (swapped_involutive l).toPerm, PMF.map_comp,
      ← map_snd_unif (α := Digits)]
    refine congrArg (PMF.map · _) (funext fun x => Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    · simp only [comp, Prod.fst_sum, Finset.sum_apply, Prod.fst_add, Pi.add_apply, Row.window]
      exact (sum_least (hl j) (fun i => (Digits.key (x.2 i)).1 j) _ fun i h => congrArg (fun y : Fin (8 + 1) => -4 + (y.val : ℤ))
        (if_neg h)).symm
    · simp only [comp, Prod.snd_sum, Finset.sum_apply, Prod.snd_add, Pi.add_apply, Row.window]
      exact (sum_least (hl (1280 + j)) (fun i => (Digits.key (x.2 i)).2 j) _ fun i h =>
        congrArg (fun y : Fin (8 + 1) => -4 + (y.val : ℤ)) (if_neg h)).symm
end AllLive.Proof
