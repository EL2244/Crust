import Ml87.Glaze.Moulin.Proof.Engine.SoundRing
import Ml87.Glaze.Moulin.Proof.Engine.SoundThird
-- A copy of `Moulin.Proof.Engine.SoundSecond`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup}

theorem rows_hit {A K ι κ ρ : Type} [AddCommGroup A] [Fintype A] [_root_.Field K] [Fintype K] [Fintype ι] [Fintype κ]
    [Fintype ρ] [i : Fintype (ι → ρ → A)] (φ : A →+ K) (hφ : Function.Surjective φ) (e : κ → ι) (he : Function.Injective e)
    (d : ρ → K) (hd : d ≠ 0) (t : κ → K) :
    mean (unif (ι → ρ → A)) (fun η => if ∀ k, ∑ r, φ (η (e k) r) * d r = t k then 1 else 0) =
      ((Fintype.card K : ℝ≥0∞) ^ Fintype.card κ)⁻¹ := by
  let f : (ι → ρ → A) →+ (κ → K) := AddMonoidHom.mk' (fun η k => ∑ r, φ (η (e k) r) * d r) fun a b => funext fun k => by
    simp [add_mul, sum_add_distrib]
  obtain ⟨r0, h0⟩ := Function.ne_iff.1 hd
  have hf : Function.Surjective f := fun y => by
    choose g hg using hφ
    let u : κ → ρ → A := fun k => Pi.single r0 (g (y k / d r0))
    refine ⟨Function.extend e u 0, funext fun k => ?_⟩
    show ∑ r, φ (Function.extend e u 0 (e k) r) * d r = y k
    rw [he.extend_apply, sum_eq_single r0 (fun b _ hb => by simp [u, hb]) (by simp), show u k r0 = _ from Pi.single_eq_same .., hg,
      div_mul_cancel₀ _ h0]
  have := mean_flat_onto f hf fun y => if y = t then 1 else 0
  have h1 := mean_flat_point t
  rw [Fintype.card_fun, Nat.cast_pow] at h1
  refine Eq.trans (mean_congr _ fun η _ => ?_) (this.trans (by convert h1))
  exact if_congr funext_iff.symm rfl rfl
def finTo (n p : ℕ) (h : p ∣ n + 1) : Fin (n + 1) →+ ZMod p := AddMonoidHom.mk' (fun a => (a.val : ZMod p)) fun a b => by
  rw [Fin.val_add, ← Nat.cast_add]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.mod_modEq _ _).of_dvd h)
theorem finTo_onto (n p : ℕ) (h : p ∣ n + 1) : Function.Surjective (finTo n p h) := fun y => by
  have : NeZero p := ⟨by rintro rfl; simp at h⟩
  exact ⟨⟨y.val, (ZMod.val_lt y).trans_le (Nat.le_of_dvd (by omega) h)⟩, ZMod.natCast_zmod_val y⟩
theorem bridge_hit {n p M : ℕ} (hp : p.Prime) (hM : p ∣ M) (h : p ∣ n + 1) [Fintype (Fin 12 → Fin 256 → Fin (n + 1))]
    (i : Fin 3) (d : Fin 256 → ℤ) (t : Fin 4 → ℤ) (hd : ∃ r, ¬ (p : ℤ) ∣ d r) :
    mean (unif (Fin 12 → Fin 256 → Fin (n + 1))) (fun η => if ∀ k : Fin 4,
      ∑ r, ((η ⟨4 * i + k, by omega⟩ r).val : ℤ) * d r + t k ≡ 0 [ZMOD M] then 1 else 0) ≤ ((p : ℝ≥0∞) ^ 4)⁻¹ := by
  have := Fact.mk hp
  obtain ⟨r0, h0⟩ := hd
  have key := rows_hit (finTo n p h) (finTo_onto n p h) (fun k : Fin 4 => (⟨4 * i + k, by omega⟩ : Fin 12))
    (fun a b e => Fin.ext (by simpa using e)) (fun r => (d r : ZMod p))
    (fun e => h0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun e r0))) fun k => -(t k : ZMod p)
  rw [ZMod.card, Fintype.card_fin] at key
  rw [← key]
  refine mean_mono _ fun η _ => ?_
  split_ifs with a b
  · rfl
  · refine (b fun k => ?_).elim
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2
      ((Int.natCast_dvd_natCast.2 hM).trans (Int.modEq_zero_iff_dvd.1 (a k)))
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  all_goals exact zero_le
theorem not_dvd_or {m n : ℕ} (h : m.Coprime n) {a : ℤ} (ha : ¬ ((m * n : ℕ) : ℤ) ∣ a) : ¬ (m : ℤ) ∣ a ∨ ¬ (n : ℤ) ∣ a := by
  by_contra! k
  exact ha (by rw [Nat.cast_mul]; exact (Nat.isCoprime_iff_coprime.2 h).mul_dvd k.1 k.2)
theorem three_cases {p : ℕ → Prop} {a b c : ℕ} (ha : p a) (hb : p b) (hc : p c) (i : Fin 3) : p (![a, b, c] i) := by
  fin_cases i
  exacts [ha, hb, hc]
theorem prime_of_not_dvd (i : Fin 3) {a : ℤ} (h : ¬ (modOf i : ℤ) ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p ∣ modOf i ∧ π2 ≤ p ∧ ¬ (p : ℤ) ∣ a := by
  have hQ0 (h : ¬ (Q0 : ℤ) ∣ a) : ∃ p : ℕ, p.Prime ∧ p ∣ Q0 ∧ π2 ≤ p ∧ ¬ (p : ℤ) ∣ a := by
    rcases not_dvd_or (m := π1) (n := π2) (by norm_num) h with k | k
    · exact ⟨π1, prime_π1, Dvd.intro _ rfl, by norm_num, k⟩
    · exact ⟨π2, prime_π2, Dvd.intro_left _ rfl, le_rfl, k⟩
  have hQK (h : ¬ (QK : ℤ) ∣ a) : ∃ p : ℕ, p.Prime ∧ p ∣ QK ∧ π2 ≤ p ∧ ¬ (p : ℤ) ∣ a := by
    rw [show QK = π0 * Q0 from mul_assoc _ _ _] at h
    rcases not_dvd_or (m := π0) (n := Q0) (by norm_num) h with k | k
    · exact ⟨π0, prime_π0, ⟨Q0, mul_assoc _ _ _⟩, by norm_num, k⟩
    · obtain ⟨p, a, b, c⟩ := hQ0 k
      exact ⟨p, a, b.trans Q0_dvd_QK, c⟩
  have hQ (h : ¬ (Q : ℤ) ∣ a) : ∃ p : ℕ, p.Prime ∧ p ∣ Q ∧ π2 ≤ p ∧ ¬ (p : ℤ) ∣ a := by
    rcases not_dvd_or (m := QK) (n := π3) (by norm_num) h with k | k
    · obtain ⟨p, a, b, c⟩ := hQK k
      exact ⟨p, a, b.trans QK_dvd_Q, c⟩
    · exact ⟨π3, prime_π3, Dvd.intro_left _ rfl, by norm_num, k⟩
  rw [modOf] at h ⊢
  exact three_cases (p := fun n => ¬ (n : ℤ) ∣ a → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ π2 ≤ p ∧ ¬ (p : ℤ) ∣ a) hQ hQK hQ0 i h
variable (D : Scene G) (V : Field G → O) (w : Part G → O)
theorem eta_eq (c : Fin 36) (h : c.val < 12) (r : Fin 256) : D.η c r = (D.c2.1 ⟨c, h⟩ r).val := by
  simp only [Scene.η, nth, dif_pos h, dif_pos r.2]
theorem bridge_chance [Fintype (Fin 12 → Fin 256 → Fin (Q - 1 + 1))] (pr : Fin 3 → Fin 256 → ℤ)
    (b : Fin 3 → Fin 192 × Cell ⊕ Fin 2097152 → Fq) : mean (unif (Fin 12 → Fin 256 → Fin (Q - 1 + 1)))
      (fun η => if BadBridge { D with c2 := (η, b) } V w pr then 1 else 0) ≤ 3 / π2 ^ 4 := by
  let ev (i : Fin 3) (η : Fin 12 → Fin 256 → Fin (Q - 1 + 1)) : Prop := (∃ r, ¬ image D V w i r ≡ pr i r [ZMOD modOf i]) ∧
    ∀ k : Fin 4, ∑ r, ((η ⟨4 * i + k, by omega⟩ r).val : ℤ) * (image D V w i r - pr i r) +
      co (mask D V w (Fin.natAdd 6 (⟨4 * i + k, by omega⟩ : Fin 36))) 0 ≡ 0 [ZMOD modOf i]
  have one (i : Fin 3) : mean (unif _) (fun η => if ev i η then 1 else 0) ≤ ((π2 : ℝ≥0∞) ^ 4)⁻¹ := by
    by_cases h : ∃ r, ¬ image D V w i r ≡ pr i r [ZMOD modOf i]
    · obtain ⟨r, hr⟩ := h
      obtain ⟨p, hp, hM, hle, hd⟩ := prime_of_not_dvd i (a := image D V w i r - pr i r) fun e =>
        hr (Int.modEq_iff_dvd.2 e).symm
      have hQ : p ∣ Q - 1 + 1 := by rw [Nat.sub_add_cancel (by norm_num)]; exact hM.trans (modOf_dvd i)
      refine (mean_mono _ fun η _ => ?_).trans ((bridge_hit hp hM hQ i (fun r => image D V w i r - pr i r)
        (fun k => co (mask D V w (Fin.natAdd 6 (⟨4 * i + k, by omega⟩ : Fin 36))) 0) ⟨r, hd⟩).trans (by gcongr))
      split_ifs with a b
      · rfl
      · exact (b a.2).elim
      all_goals exact zero_le
    · exact mean_le _ fun η _ => by rw [if_neg fun e => h e.1]; exact zero_le
  refine (mean_mono _ (g' := fun η => ∑ i, if ev i η then 1 else 0) fun η _ => ?_).trans ?_
  · split_ifs with h
    · obtain ⟨i, h1, h2⟩ := h
      refine le_trans (le_of_eq (if_pos ⟨h1, fun k => ?_⟩).symm)
        (single_le_sum (f := fun i => if ev i η then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) (mem_univ i))
      have := h2 ⟨4 * i + k, by omega⟩ (by simp only; omega)
      simp only [eta_eq _ ⟨4 * i + k, by omega⟩ (by simp only; omega)] at this
      exact this
    · exact zero_le
  · rw [mean_sum]
    refine (sum_le_sum fun i _ => one i).trans (le_of_eq ?_)
    rw [sum_const, card_fin, nsmul_eq_mul, div_eq_mul_inv]; rfl
theorem lane_chance [Fintype (Fin 3 → Fin 192 × Cell ⊕ Fin 2097152 → Fq)] (cells : Fin 192 → Cell → Fq)
    (seen : List (Form × Fq)) (η : Fin 12 → Fin 256 → Fin (Q - 1 + 1)) :
    mean (unif (Fin 3 → Fin 192 × Cell ⊕ Fin 2097152 → Fq))
      (fun b => if BadLane { D with c2 := (η, b) } V w cells seen then 1 else 0) ≤ 1 / q ^ 3 := by
  by_cases h : lapse D V w cells seen = 0
  · exact mean_le _ fun b _ => by rw [if_neg fun e => e.1 h]; exact zero_le
  have := Fact.mk prime_q
  have key := rows_hit (AddMonoidHom.id Fq) Function.surjective_id (id : Fin 3 → Fin 3) Function.injective_id _ h
    (laneMask D V w)
  rw [ZMod.card, Fintype.card_fin] at key
  rw [one_div, ← key]
  refine mean_mono _ fun b _ => ?_
  split_ifs with a c
  · rfl
  · exact (c a.2).elim
  all_goals exact zero_le
theorem secondCoin : SecondCoin := fun G D V w pr cells seen => by
  let : Fintype (Coin1 G) := .ofFinite _
  let : Fintype (Fin 12 → Fin 256 → Fin (Q - 1 + 1)) := .ofFinite _
  let : Fintype (Fin 3 → Fin 192 × Cell ⊕ Fin 2097152 → Fq) := .ofFinite _
  rw [odds, mean_flat_three]
  refine mean_le _ fun _ _ => ?_
  refine (mean_mono _ (g' := fun c => (if BadBridge { D with c2 := c } V w pr then 1 else 0) +
    if BadLane { D with c2 := c } V w cells seen then 1 else 0) fun c _ => mean_le _ fun _ _ => ?_).trans ?_
  · split_ifs <;> simp_all
  · rw [mean_add, mean_flat_prod, mean_flat_prod, mean_comm]
    exact add_le_add (mean_le _ fun b _ => bridge_chance D V w pr b) (mean_le _ fun η _ => lane_chance D V w cells seen η)
end Moulin.Engine.Sound
