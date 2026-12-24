import Rime.Proof.Figures.CellCount
import Rime.Proof.Figures.Plan
import Rime.Proof.Functions
open Common
noncomputable section
namespace Rime.Constants
open Classical Finset Shared.Games
open scoped ENNReal
def added (A : Mat) (κ : Fin 4096) (p : Fin (6 * 256)) : ZMod (2 ^ 16) :=
  turn ((phases A 0).a1[·]) (κ / 512) p + (phases A 0).b κ p + 2048
theorem beside_of {v : ZMod (2 ^ 16)} {f : ℤ} {y : ZMod 16} (hf : f = 0 ∨ f = 1 ∨ f = -1)
    (e : ((v.val / 4096 : ℕ) : ZMod 16) + f = y) : Beside v.val y.val := by
  have hv : v.val < 65536 := ZMod.val_lt v
  have hn : v.val / 4096 < 16 := by omega
  unfold Beside
  rw [Nat.mod_eq_of_lt hv]
  generalize v.val / 4096 = n at *
  subst e
  rcases hf with rfl | rfl | rfl <;> interval_cases n <;> decide
theorem w1_beside (A : Mat) (hidden : ℕ) (W : Vec 6 Fq) (j : Fin 8) (p : Fin (6 * 256)) :
    Beside (phase W p + added A ((phases A W).best hidden) p).val ((Rime.cells A hidden W).w1 j p).val := by
  set κ := (phases A W).best hidden
  have e : phase W p + added A κ p = (phases A W).a κ p + (phases A W).b κ p + 2048 := by
    simp only [added, Phases.a, Phases.b, phases, Fin.getElem_fin, Vector.getElem_ofFn]; ring
  rw [e]
  obtain ⟨near, off, h⟩ : ∃ near off, (Rime.cells A hidden W).w1 j p =
      ((((phases A W).a κ p + (phases A W).b κ p + 2048).val / 4096 : ℕ) : ZMod 16) + (flip near off j p : ℤ) :=
    ⟨_, _, by simp only [Rime.cells, Fin.getElem_fin, Vector.getElem_ofFn]; rfl⟩
  refine beside_of ?_ h.symm
  rcases flip_cases near off j p with h | ⟨-, h | h⟩
  exacts [.inl h, .inr (.inl h), .inr (.inr h)]
theorem phase_val {t : ℕ} (ht : 0 < t) (off : Wrap t) (w : Vec 6 Fq) (p : Fin (6 * 256)) (c : ZMod (2 ^ 16)) :
    (phase (dec t (off + (encodeHigh w).wrap)) p + c).val =
      (ph (((off p).val + (w p).val / 8192) % 2 ^ bits t * 8192 + t * 4096) + c.val) % 65536 := by
  have h1 : ((off + (encodeHigh w).wrap : Wrap t) p).val = ((off p).val + (w p).val / 8192) % 2 ^ bits t := by
    rw [Pi.add_apply, ZMod.val_add, wrap_val ht, encodeHigh_val]; rfl
  rw [ZMod.val_add, phase, ZMod.val_natCast, dec, ZMod.val_natCast, h1]
  simp only [ph, q]
  norm_num
theorem beside_mod (n y : ℕ) : Beside (n % 65536) y ↔ Beside n y := by unfold Beside; rw [Nat.mod_mod]
def fits {t : ℕ} (A : Mat) (off : Wrap t) (y : Vec 6 (ZMod 16)) (κ : Fin 4096) (p : Fin (6 * 256)) : Finset Fq :=
  {x | x.val / 8192 ∈ {h ∈ range 1024 | Beside (ph (((off p).val + h) % 2 ^ bits t * 8192 + t * 4096) + (added A κ p).val) (y p).val}}
theorem card_fits {t : ℕ} (ht : 0 < t) (A : Mat) (off : Wrap t) (y κ p) : #(fits A off y κ p) ≤ 3375104 :=
  (count_low _).trans (Nat.mul_le_mul_right 8192
    (count_high _ _ t _ _ (lt_pow_bits ht) (ZMod.val_lt _) (ZMod.val_lt _)))
theorem mem_fits {t : ℕ} (ht : 0 < t) (A : Mat) (hidden : ℕ) (off : Wrap t) (w : Vec 6 Fq) (j : Fin 8) (p : Fin (6 * 256)) :
    w p ∈ fits A off ((Rime.cells A hidden (dec t (off + (encodeHigh w).wrap))).w1 j)
      ((phases A (dec t (off + (encodeHigh w).wrap))).best hidden) p := by
  have a : (w p).val / 8192 < 1024 := by have := val_lt_q (w p); unfold q at this; omega
  have b := w1_beside A hidden (dec t (off + (encodeHigh w).wrap)) j p
  rw [phase_val ht, beside_mod] at b
  unfold fits
  rw [mem_filter, mem_filter, mem_range]
  exact ⟨mem_univ _, a, b⟩
theorem chance_share {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) :
    chance (unif α) E = (#{x | E x} : ℕ) / (Fintype.card α : ℕ) := by
  unfold chance
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype]
  congr!
theorem chance_boxes {ι α κ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [Fintype κ] (E : (ι → α) → Prop)
    (T : κ → ι → Finset α) (m k : ℕ) (hk : 0 < k) (hT : ∀ a p, #(T a p) ≤ m) (hE : ∀ w, E w → ∃ a, ∀ p, w p ∈ T a p)
    (h : Fintype.card κ * m ^ Fintype.card ι * k ≤ Fintype.card α ^ Fintype.card ι) :
    chance (unif (ι → α)) E ≤ (k : ℝ≥0∞)⁻¹ := by
  have sub : ({w | E w} : Finset _) ⊆ univ.biUnion fun a => Fintype.piFinset (T a) := fun w hw => by
    obtain ⟨a, ha⟩ := hE w (mem_filter.1 hw).2
    exact mem_biUnion.2 ⟨a, mem_univ _, Fintype.mem_piFinset.2 ha⟩
  have c : #{w | E w} ≤ Fintype.card κ * m ^ Fintype.card ι :=
    (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ (m ^ Fintype.card ι) fun a _ => by
      rw [Fintype.card_piFinset]; exact prod_le_pow_card _ _ _ fun p _ => hT a p).trans (by rw [card_univ]))
  rw [chance_share, Fintype.card_fun]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hk.ne')) (.inl (by simp))]
  exact_mod_cast (Nat.mul_le_mul_right _ c).trans h
theorem numbers : 4096 * 3375104 ^ (6 * 256) * 2 ^ 2000 ≤ 8380417 ^ (6 * 256) := by decide +kernel
theorem ofReal_two_zpow (n : ℕ) : ENNReal.ofReal (2 ^ (-(n : ℤ))) = (((2 ^ n : ℕ) : ℝ≥0∞))⁻¹ := by
  rw [zpow_neg, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast, zpow_natCast]
  push_cast; rfl
theorem cell_eq : ENNReal.ofReal cell = (((2 ^ 2000 : ℕ) : ℝ≥0∞))⁻¹ := by
  have e : (-2000 : ℤ) = -((2000 : ℕ) : ℤ) := by norm_num
  rw [cell, e, ofReal_two_zpow]
theorem moved_counts {a b c a' b' c' k m : ℕ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h : a' * m ^ b' * k ≤ c' ^ b') :
    a * m ^ b * k ≤ c ^ b := by subst h1 h2 h3; exact h
theorem numbers' : Fintype.card (Fin 4096) * 3375104 ^ Fintype.card (Fin (6 * 256)) * 2 ^ 2000 ≤
    Fintype.card Fq ^ Fintype.card (Fin (6 * 256)) :=
  moved_counts (Fintype.card_fin _) (Fintype.card_fin _) (ZMod.card _) numbers
theorem cells : Cells := by
  intro A hidden t off y h2 _
  have ht : 0 < t := by omega
  rw [cell_eq]
  refine chance_boxes (ι := Fin (6 * 256)) (α := Fq) (κ := Fin 4096) _ (fits A off y) 3375104 _
    (Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)) (card_fits ht A off y) (fun w hw => ?_) numbers'
  obtain ⟨j, hj⟩ := hw
  refine ⟨(phases A (dec t (off + (encodeHigh w).wrap))).best hidden, fun p => ?_⟩
  rw [← hj]; exact mem_fits ht A hidden off w j p
end Rime.Constants
