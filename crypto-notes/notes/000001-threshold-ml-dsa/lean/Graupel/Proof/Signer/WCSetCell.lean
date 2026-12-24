import Graupel.Proof.Signer.WCPlan
import Graupel.Proof.Signer.WCSetCount
open Common Moulin
noncomputable section
namespace Graupel.Proof.Signer.W.Chain.Cell
open Classical Finset
open Graupel (chance)
open scoped ENNReal
attribute [local irreducible] pre least

def even (i : Fin 768) : Fin (6 * 256) := ⟨2 * i, by omega⟩
def odd (i : Fin 768) : Fin (6 * 256) := ⟨2 * i + 1, by omega⟩
def pairs {α : Type} (w : Vec 6 α) (i : Fin 768) : α × α := (w (even i), w (odd i))
theorem pairs_injective {α : Type} : Function.Injective (pairs (α := α)) := fun w w' h => by
  funext k
  have l := k.2
  have e := congrFun h ⟨k / 2, by omega⟩
  by_cases u : k.val % 2 = 0
  · have : even ⟨k / 2, by omega⟩ = k := Fin.ext (by simp only [even]; omega)
    exact this ▸ congrArg Prod.fst e
  · have : odd ⟨k / 2, by omega⟩ = k := Fin.ext (by simp only [odd]; omega)
    exact this ▸ congrArg Prod.snd e
theorem chance_share {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) :
    chance (unif α) E = (#{x | E x} : ℕ) / (Fintype.card α : ℕ) := by
  unfold chance
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype]
  congr!
theorem chance_boxes {Ω ι β κ : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι] [Fintype κ] (pr : Ω → ι → β)
    (inj : Function.Injective pr) (E : Ω → Prop) (T : κ → ι → Finset β) (m k : ℕ) (hk : 0 < k) (hT : ∀ a i, #(T a i) ≤ m)
    (hE : ∀ w, E w → ∃ a, ∀ i, pr w i ∈ T a i) (h : Fintype.card κ * m ^ Fintype.card ι * k ≤ Fintype.card Ω) :
    chance (unif Ω) E ≤ (k : ℝ≥0∞)⁻¹ := by
  have sub : #{w | E w} ≤ #(univ.biUnion fun a => Fintype.piFinset (T a)) :=
    card_le_card_of_injOn pr (fun w hw => by
      obtain ⟨a, ha⟩ := hE w (mem_filter.1 (mem_coe.1 hw)).2
      exact mem_coe.2 (mem_biUnion.2 ⟨a, mem_univ _, Fintype.mem_piFinset.2 ha⟩)) inj.injOn
  have c : #{w | E w} ≤ Fintype.card κ * m ^ Fintype.card ι :=
    sub.trans ((card_biUnion_le_card_mul _ _ (m ^ Fintype.card ι) fun a _ => by
      rw [Fintype.card_piFinset]; exact prod_le_pow_card _ _ _ fun p _ => hT a p).trans (by rw [card_univ]))
  rw [chance_share]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hk.ne')) (.inl (by simp))]
  exact_mod_cast (Nat.mul_le_mul_right _ c).trans h

theorem unpack_even (W : Fin 768 → Fp) (i : Fin 768) : unpack W (even i) = ((W i).val : ℕ) := by
  have e : (⟨(even i).val / 2, by have := (even i).2; omega⟩ : Fin 768) = i := Fin.ext (by simp only [even]; omega)
  have u : (even i).val % 2 = 0 := by simp only [even]; omega
  simp only [unpack, e, if_pos u]
theorem unpack_odd (W : Fin 768 → Fp) (i : Fin 768) : unpack W (odd i) = ((W i).val / 2 ^ 21 : ℕ) := by
  have e : (⟨(odd i).val / 2, by have := (odd i).2; omega⟩ : Fin 768) = i := Fin.ext (by simp only [odd]; omega)
  have u : ¬ (odd i).val % 2 = 0 := by simp only [odd]; omega
  simp only [unpack, e, if_neg u]
theorem pack_eq (w : Vec 6 Fq) (i : Fin 768) :
    pack (roundTo 14 w) i = (((ph (w (even i))).val + 2 ^ 21 * (ph (w (odd i))).val : ℕ) : Fp) := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; rfl
theorem pairs_unpack (w : Vec 6 Fq) (aw : Fin 768 → Fp) (i : Fin 768) :
    pairs (unpack (pack (roundTo 14 w) + aw)) i = pairAt (aw i) (pairs w i) := by
  simp only [pairs, unpack_even, unpack_odd, Pi.add_apply, pack_eq, pairAt, pairOf]
theorem moved_add (A : Mat) (u sh : Rounded) (k : Fin 8192) : offsetPoint A (u + sh) k = u + offsetPoint A sh k := by
  simp only [offsetPoint, add_assoc]
def fits (A : Mat) (aw : Fin 768 → Fp) (sh : Rounded) (b : Vec 6 (ZMod 16)) (k : Fin 8192) (i : Fin 768) : Finset (Fq × Fq) :=
  pre (pairAt (aw i)) (window (offsetPoint A sh k (even i)) (b (even i)) ×ˢ window (offsetPoint A sh k (odd i)) (b (odd i)))
theorem card_fits (A aw sh b k i) : #(fits A aw sh b k i) ≤ 1024 * 1024 * (2 * (512 * 512)) :=
  (card_pairs ..).trans (Nat.mul_le_mul_right _ ((card_product ..).trans_le (Nat.mul_le_mul (card_window ..) (card_window ..))))
theorem mem_fits (A : Mat) (w : Vec 6 Fq) (aw sh k i) : pairs w i ∈ fits A aw sh (roundedHigh (offsetPoint A (digits w aw sh) k)) k i := by
  have one (j) : unpack (pack (roundTo 14 w) + aw) j ∈ window (offsetPoint A sh k j) (roundedHigh (offsetPoint A (digits w aw sh) k) j) :=
    mem_window (by rw [digits, moved_add]; rfl)
  rw [fits, mem_pre, ← pairs_unpack w aw i, mem_product]
  exact ⟨one (even i), one (odd i)⟩

theorem mem_fits' (A : Mat) (w : Vec 6 Fq) (aw sh k i) {b} (h : roundedHigh (offsetPoint A (digits w aw sh) k) = b) :
    pairs w i ∈ fits A aw sh b k i := by subst h; exact mem_fits A w aw sh k i

theorem numbers : 8192 * (1024 * 1024 * (2 * (512 * 512))) ^ 768 * 2 ^ 5360 ≤ 8380417 ^ (6 * 256) := by decide +kernel
theorem moved_counts {a b b₂ c a' b' b₂' c' k m : ℕ} (h1 : a = a') (h2 : b = b') (h3 : b₂ = b₂') (h4 : c = c')
    (h : a' * m ^ b' * k ≤ c' ^ b₂') : a * m ^ b * k ≤ c ^ b₂ := by subst h1 h2 h3 h4; exact h
theorem numbers' : Fintype.card (Fin 8192) * (1024 * 1024 * (2 * (512 * 512))) ^ Fintype.card (Fin 768) * 2 ^ 5360 ≤
    Fintype.card (Vec 6 Fq) :=
  (moved_counts (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _) (ZMod.card _) numbers).trans_eq
    Fintype.card_fun.symm
theorem ofReal_half_pow (n : ℕ) : ENNReal.ofReal (1 / 2 ^ n) = (((2 ^ n : ℕ) : ℝ≥0∞))⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast]
  push_cast; rfl
theorem cells : Cells := by
  intro r A mu aw sh y
  obtain ⟨b, hb⟩ : ∃ b, ∀ b', mu ++ w1Encode b' = y → b' = b := by
    by_cases h : ∃ b, mu ++ w1Encode b = y
    · obtain ⟨b, rfl⟩ := h
      exact ⟨b, fun b' e => w1Encode_injective (List.append_cancel_left e)⟩
    · exact ⟨0, fun b' e => (h ⟨b', e⟩).elim⟩
  rw [eCell, ofReal_half_pow]
  refine chance_boxes (κ := Fin 8192) (fun w => pairs (w + sh.2)) (pairs_injective.comp (add_left_injective _)) _
    (fits A aw sh.1 b) _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)) (card_fits A aw sh.1 b) (fun w hw => ?_) numbers'
  obtain ⟨j, hj⟩ := hw
  exact ⟨_, fun i => mem_fits' A (w + sh.2) aw sh.1 _ i (hb _ hj)⟩
end Graupel.Proof.Signer.W.Chain.Cell
