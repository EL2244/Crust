import Gyre.Online.Proof.LawBackward
/-! # One distribution

For fixed masks and `u`, both sides count the draws that give a result, and `ξ ↦ (y - m, ξ mod 8)` matches the two sets
of draws one to one. The spaces of draws have `q^1280` and `(2^20 · 8)^1280` points. -/
noncomputable section
namespace Gyre.Online
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

variable {α β : Type} {n : ℕ}

/-- Two sets have one size if injective maps send them onto one set. -/
theorem card_eq_of_images {V X Y : Type} [Fintype V] [Fintype X] {g : V → Y} {j : X → Y} (hg : g.Injective)
    (hj : j.Injective) {p : V → Prop} {p' : X → Prop} (fwd : ∀ x, p' x → ∃ v, g v = j x ∧ p v)
    (bwd : ∀ v, p v → ∃ x, j x = g v ∧ p' x) : #{v | p v} = #{x | p' x} := by
  rw [← card_image_of_injective _ hg, ← card_image_of_injective _ hj]
  congr 1
  ext y
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩; obtain ⟨x, hx, h⟩ := bwd v hv; exact ⟨x, h, hx⟩
  · rintro ⟨x, hx, rfl⟩; obtain ⟨v, hv, h⟩ := fwd x hx; exact ⟨v, h, hv⟩
theorem mean_unif_ind [Fintype α] [Nonempty α] (p : α → Prop) :
    mean (unif α) (fun a => ind (p a)) = #{a | p a} / Fintype.card α := by
  rw [mean_unif, card_filter, Nat.cast_sum]
  congr 1
  exact sum_congr rfl fun a _ => by unfold ind; split_ifs <;> simp
theorem mean_unif_scale {V X Y : Type} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] {g : V → Y} {j : X → Y}
    (hg : g.Injective) (hj : j.Injective) {p : V → Prop} {p' : X → Prop} {k : ℝ≥0∞} (k1 : k ≠ ⊤)
    (hk : k * Fintype.card X = Fintype.card V) (fwd : ∀ x, p' x → ∃ v, g v = j x ∧ p v)
    (bwd : ∀ v, p v → ∃ x, j x = g v ∧ p' x) :
    mean (unif X) (fun x => ind (p' x)) = k * mean (unif V) fun v => ind (p v) := by
  have k0 : k ≠ 0 := fun h => by
    rw [h, zero_mul] at hk
    exact Fintype.card_ne_zero (α := V) (by exact_mod_cast hk.symm)
  rw [mean_unif_ind, mean_unif_ind, card_eq_of_images hg hj fwd bwd, ← hk, ← mul_div_assoc,
    ENNReal.mul_div_mul_left _ _ k0 k1]
theorem mean_unif_single [Fintype α] [Nonempty α] {p : α → Prop} (h : ∀ a a', p a → p a' → a = a') :
    mean (unif α) (fun a => ind (p a)) ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  have one : #{a | p a} ≤ 1 := card_le_one.2 fun a ha a' ha' => h a a' (mem_filter.1 ha).2 (mem_filter.1 ha').2
  rw [mean_unif_ind, ← one_div]
  exact ENNReal.div_le_div_right (by exact_mod_cast one) _
theorem card_vec (α : Type) [Fintype α] : (Fintype.card (Vec n α) : ℝ≥0∞) = (Fintype.card α : ℝ≥0∞) ^ (n * 256) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
/-- The integer vector that a draw from a box names. -/
def fromBox (lo' : ℤ) {w : ℕ} (v : Vec n (Fin (w + 1))) : Vec n ℤ := fun i => lo' + (v i).val
theorem mean_boxInt (lo' : ℤ) (w : ℕ) (g : Vec n ℤ → ℝ≥0∞) :
    mean (boxInt n lo' w) g = mean (unif (Vec n (Fin (w + 1)))) fun v => g (fromBox lo' v) := mean_map' _ _ _
theorem fromBox_injective (lo' : ℤ) (w : ℕ) : Function.Injective (fromBox (n := n) lo' (w := w)) := fun v v' h =>
  funext fun i => Fin.ext (by have := congrFun h i; unfold fromBox at this; omega)
theorem fromBox_range (lo' : ℤ) {w : ℕ} (v : Vec n (Fin (w + 1))) (i) : lo' ≤ fromBox lo' v i ∧ fromBox lo' v i ≤ lo' + w := by
  have := (v i).2; unfold fromBox; omega
theorem exists_fromBox {lo' : ℤ} {w : ℕ} {y : Vec n ℤ} (h : ∀ i, lo' ≤ y i ∧ y i ≤ lo' + w) :
    ∃ v : Vec n (Fin (w + 1)), fromBox lo' v = y :=
  ⟨fun i => ⟨(y i - lo').toNat, by have := h i; omega⟩, funext fun i => by have := h i; unfold fromBox; dsimp only; omega⟩
theorem parts_injective (m : Vec 5 ℤ) : Function.Injective fun xi => (nonceOf xi m, lowOf xi) := fun xi xi' h => by
  funext i
  have h1 := congrFun (Prod.mk.inj h).1 i
  have h2 := congrFun (Prod.mk.inj h).2 i
  unfold nonceOf at h1; unfold lowOf at h2
  exact ZMod.val_injective q (by omega)

theorem kappa_eq : ENNReal.ofReal kappa * ((q : ℝ≥0∞) ^ 1280) = (2 ^ 23) ^ 1280 := by
  have hq : (0 : ℝ) < q := by unfold q; norm_num
  rw [← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_pow hq.le, ← ENNReal.ofReal_mul (by unfold kappa; positivity), kappa,
    ← mul_pow, div_mul_cancel₀ _ hq.ne', ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_ofNat]

theorem cards : ENNReal.ofReal kappa * Fintype.card (Vec 5 Fq) =
    Fintype.card (Vec 5 (Fin (1048575 + 1)) × Vec 5 (Fin (7 + 1))) := by
  rw [Fintype.card_prod, Nat.cast_mul, card_vec, card_vec, card_vec, ZMod.card, Fintype.card_fin, Fintype.card_fin,
    ← mul_pow, ← Nat.cast_mul, show (((1048575 + 1) * (7 + 1) : ℕ) : ℝ≥0∞) = 2 ^ 23 by norm_num]
  exact kappa_eq

/-- The count for fixed masks and `u`. -/
theorem count {H A s d mu m u x σ} (hs : Short s) (hm : InRange m) :
    mean (unif (Vec 5 Fq)) (fun xi => ind (tryOut H A s d mu m xi u = (x, some σ))) = .ofReal kappa *
      mean (boxInt 5 (-524287) 1048575) fun y => mean (boxInt 5 0 7) fun l =>
        ind (passOut H A s mu (modq y) = some σ ∧ fitOut H A (image A s) σ m l u = some x) := by
  simp only [mean_boxInt]
  refine Eq.trans ?_ (congrArg _ (mean_unif_prod fun p : Vec 5 (Fin (1048575 + 1)) × Vec 5 (Fin (7 + 1)) =>
    ind (passOut H A s mu (modq (fromBox (-524287) p.1)) = some σ ∧
      fitOut H A (image A s) σ m (fromBox 0 p.2) u = some x)))
  refine mean_unif_scale (g := fun p : Vec 5 (Fin (1048575 + 1)) × Vec 5 (Fin (7 + 1)) =>
      (fromBox (-524287) p.1, fromBox 0 p.2)) (j := fun xi => (nonceOf xi m.1, lowOf xi))
    ((fromBox_injective _ _).prodMap (fromBox_injective _ _)) (parts_injective _) ENNReal.ofReal_ne_top cards ?_ ?_
  · intro xi h
    obtain ⟨h1, h2⟩ := forward hs hm h
    obtain ⟨v, hv⟩ := exists_fromBox (lo' := -524287) (w := 1048575) (y := nonceOf xi m.1) fun i => by
      have := nonce_range xi hm i; omega
    obtain ⟨v', hv'⟩ := exists_fromBox (lo' := 0) (w := 7) (y := lowOf xi) fun i => by unfold lowOf; omega
    exact ⟨(v, v'), by rw [hv, hv'], by rw [hv, hv']; exact ⟨h1, h2⟩⟩
  · rintro ⟨v, v'⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    obtain ⟨xi, e1, e2, e3⟩ := backward (d := d) hs hm (fun i => by have := fromBox_range (-524287) v i; omega)
      (fun i => by have := fromBox_range 0 v' i; omega) h1 h2
    exact ⟨xi, by rw [e1, e2], e3⟩

theorem oneMass : OneMass := by
  intro H A s d mu x σ hs
  rw [← mean_ind_eq, ← mean_ind_eq (pass ..), ← mean_ind_eq (law (fit ..)), law_attempt, pass_eq, law_fit]
  simp only [mean_bind, mean_pure]
  rw [← mean_mul, ← mean_mul]
  refine mean_congr _ fun m hm => ?_
  rw [mean_comm, mean_comm (boxInt 5 0 7), ← mean_mul, ← mean_mul]
  refine mean_congr _ fun u _ => ?_
  rw [count hs (inRange_of_mem hm), ← mean_mul_const]
  simp only [ind_and, mean_mul]

theorem oneLaw : OneLaw := by
  intro H A s d mu x σ h1 h2
  have hk : 0 ≤ kappa := by unfold kappa; positivity
  dsimp only
  rw [pr_eq_law, pr_eq_law, ← mean_ind_true, ← mean_ind_true, law_map, mean_map, mean_ind_eq, oneMass H A s d mu x σ ⟨h1, h2⟩,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hk]
  simp only [law_bind, law_pure, mean_bind, mean_pure, ind_and, mean_mul, mean_mul_const, mean_ind_eq]
  rfl

theorem passMass : PassMass := by
  intro H A s mu σ
  rw [← mean_ind_eq, pass_eq]
  simp only [mean_bind, mean_pure, mean_boxInt]
  have key {y : Vec 5 Fq} (h : passOut H A s mu y = some σ) : y = σ.z - scale (sampleInBall (H σ.ct)) (modq s.1) := by
    unfold passOut at h
    dsimp only at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    exact (add_sub_cancel_right _ _).symm
  refine (mean_unif_single fun v v' hv hv' => fromBox_injective (-524287) _ (funext fun i => ?_)).trans_eq ?_
  · have e := congrFun ((key hv).trans (key hv').symm) i
    have r := fromBox_range (-524287) v i
    have r' := fromBox_range (-524287) v' i
    obtain ⟨k, hk⟩ := dvd_of_cast e
    omega
  · rw [card_vec, Fintype.card_fin, show ((1048575 + 1 : ℕ) : ℝ≥0∞) = 2 ^ 20 by norm_num, ← pow_mul, ENNReal.inv_pow]
end Gyre.Online
