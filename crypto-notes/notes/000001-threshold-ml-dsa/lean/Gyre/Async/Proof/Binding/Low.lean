import Gyre.Async.Proof.Binding.Pack
open Common Common.Regularity.Ring
noncomputable section
namespace Gyre.Async.Base.Bind
open Finset Classical

def low (t : ℕ) : Finset (Fin 256 → ℤ) := Fintype.piFinset fun k => if (k : ℕ) < t then Icc (-2) 2 else {0}
def Bad (t : ℕ) (S : Finset (Fin 256)) : Prop := ∃ g ∈ low t, g ≠ 0 ∧ Vanishes S g
def roots (g : Fin 256 → ℤ) : Finset (Fin 256) := univ.filter fun i => ev (rt i) (fun k => (g k : Fq)) = 0
variable {S : Finset (Fin 256)} {g : Fin 256 → ℤ} {t : ℕ}

theorem mem_low : g ∈ low t ↔ ∀ k : Fin 256, -2 ≤ g k ∧ g k ≤ 2 ∧ (t ≤ k → g k = 0) := by
  rw [low, Fintype.mem_piFinset]
  refine forall_congr' fun k => ?_
  split <;> simp only [mem_Icc, mem_singleton] <;> omega
theorem prod_below (c d : ℕ) (ht : t ≤ 256) : (∏ k : Fin 256, if (k : ℕ) < t then c else d) = c ^ t * d ^ (256 - t) := by
  have hp : ∀ s m : ℕ, (∏ k ∈ range (s + m), if k < s then c else d) = c ^ s * d ^ m := fun s m => by
    rw [prod_range_add, prod_congr rfl fun k hk => if_pos (mem_range.1 hk), prod_congr rfl fun k _ => if_neg (by omega)]
    simp
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < t then c else d), ← hp, Nat.add_sub_cancel' ht]
theorem card_low (ht : t ≤ 256) : (low t).card = 5 ^ t := by
  have : ∀ k : Fin 256, (if (k : ℕ) < t then Icc (-2 : ℤ) 2 else {0}).card = if (k : ℕ) < t then 5 else 1 :=
    fun k => by split <;> rfl
  rw [low, Fintype.card_piFinset, prod_congr rfl fun k _ => this k, prod_below _ _ ht, one_pow, mul_one]
theorem sub_roots : S ⊆ roots g ↔ Vanishes S g := by simp [roots, Vanishes, subset_iff]
attribute [local irreducible] ternary zeros low roots

theorem not_bad (h : t ≤ S.card) : ¬ Bad t S := fun ⟨g, hg, h0, hv⟩ => h0 <| funext fun k => by
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 (low_zero hv (fun k hk => (mem_low.1 hg k).2.2 (by omega)) k)
  have := mem_low.1 hg k
  simp only [q] at h1
  rw [Pi.zero_apply]
  omega

theorem card_zeros_good (ht : t ≤ 256) (h : ¬ Bad t S) : (zeros S).card ≤ 3 ^ (256 - t) := by
  let D : Fin 256 → Finset ℤ := fun k => if (k : ℕ) < t then {0} else {-1, 0, 1}
  have hD : (Fintype.piFinset D).card = 3 ^ (256 - t) := by
    have : ∀ k, (D k).card = if (k : ℕ) < t then 1 else 3 := fun k => by simp only [D]; split <;> rfl
    rw [Fintype.card_piFinset, prod_congr rfl fun k _ => this k, prod_below _ _ ht, one_pow, one_mul]
  rw [← hD]
  refine card_le_card_of_injOn (fun a k => if (k : ℕ) < t then 0 else a k) (fun a ha => ?_) fun a ha a' ha' e => ?_
  · have := mem_ternary.1 (mem_zeros.1 ha).1
    refine mem_coe.2 (Fintype.mem_piFinset.2 fun k => ?_)
    simp only [D]
    split
    · simp
    · simpa using this k
  · obtain ⟨u, v⟩ := mem_zeros.1 ha
    obtain ⟨u', v'⟩ := mem_zeros.1 ha'
    by_contra hne
    refine h ⟨a - a', mem_low.2 fun k => ?_, sub_ne_zero.2 hne, v.sub v'⟩
    have h1 := mem_ternary.1 u k
    have h2 := mem_ternary.1 u' k
    have h3 := congrFun e k
    rw [Pi.sub_apply]
    refine ⟨by omega, by omega, fun hk => ?_⟩
    simp only [if_neg (Nat.not_lt.2 hk)] at h3
    omega

theorem card_bad (s : ℕ) (ht : t + 1 ≤ 256) :
    (((univ : Finset (Fin 256)).powersetCard s).filter (Bad (t + 1))).card ≤ 5 ^ (t + 1) * t.choose s := by
  refine (card_le_card (t := ((low (t + 1)).erase 0).biUnion fun g => (roots g).powersetCard s) fun S hS => ?_).trans ?_
  · obtain ⟨h1, g, hg, h0, hv⟩ := mem_filter.1 hS
    exact mem_biUnion.2 ⟨g, mem_erase.2 ⟨h0, hg⟩, mem_powersetCard.2 ⟨sub_roots.2 hv, (mem_powersetCard.1 h1).2⟩⟩
  · refine (card_biUnion_le_card_mul _ _ (t.choose s) fun g hg => ?_).trans
      (Nat.mul_le_mul_right _ (card_erase_le.trans (card_low ht).le))
    rw [card_powersetCard]
    refine Nat.choose_le_choose s (not_lt.1 fun h => not_bad (S := roots g) h ?_)
    exact ⟨g, (mem_erase.1 hg).2, (mem_erase.1 hg).1, sub_roots.1 subset_rfl⟩
end Gyre.Async.Base.Bind
