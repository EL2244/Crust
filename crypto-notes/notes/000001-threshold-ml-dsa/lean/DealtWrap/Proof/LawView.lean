import DealtWrap.Proof.LawRound
import Gyre.Online.Proof.RateFail
/-! # A uniform sample gives a uniform view, and a uniform view seldom passes -/
noncomputable section
namespace DealtWrap
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (masks maskSample Short Bounds bounds scale_modq_apply InRange inRange_of_mem passOut pass cOf ctOf rest_eq
  rounded_key makeHint_eq law_bind law_sample law_pure law_map challengeOf_fixed)
open scoped BigOperators ENNReal

/-- The view fixes `b`, `ξ` and the digits, for each rule that reads the early part. -/
theorem view_injective (A : Mat) (s : Pair) (k : Kind) (rule : form.Early → Fin 256 → ℤ) :
    Function.Injective fun p : Vec 6 Fq × Vec 5 (ZMod M) × Vec 6 (ZMod 16) =>
      (Drawn.of A p.1 p.2.1 p.2.2).view k s (rule (early k ((Drawn.of A p.1 p.2.1 p.2.2).view k s 0))) := by
  rintro ⟨b, xi, u⟩ ⟨b', xi', u'⟩ h
  dsimp only at h
  have hw : (Drawn.of A b xi u).w1 = (Drawn.of A b' xi' u').w1 := congrArg (·.1) h
  have he : early k ((Drawn.of A b xi u).view k s 0) = early k ((Drawn.of A b' xi' u').view k s 0) := by
    cases k
    · have hV : (Drawn.of A b xi u).V = (Drawn.of A b' xi' u').V := congrArg (·.2.2) h
      change ((Drawn.of A b xi u).w1, some (Drawn.of A b xi u).V) = ((Drawn.of A b' xi' u').w1, some (Drawn.of A b' xi' u').V)
      rw [hw, hV]
    · change ((Drawn.of A b xi u).w1, none) = ((Drawn.of A b' xi' u').w1, none)
      rw [hw]
  rw [← he] at h
  generalize rule _ = c at h
  obtain rfl : xi = xi' := funext fun i => add_right_cancel (congrFun (congrArg (·.2.1) h) i)
  have hV : (Drawn.of A b xi u).V = (Drawn.of A b' xi u').V := by
    cases k
    · exact congrArg (·.2.2) h
    · exact add_left_cancel (a := raised A xi) (sub_left_injective (congrArg (·.2.2) h))
  have hx : (Drawn.of A b xi u).x = (Drawn.of A b' xi u').x := congrArg (raised A xi + ·) hV
  obtain rfl : u = u' := funext fun j => by
    have := congrFun hw j
    change u j - (((Drawn.of A b xi u).x j).val : ZMod 16) = u' j - (((Drawn.of A b' xi u').x j).val : ZMod 16) at this
    rw [hx] at this
    exact sub_left_injective this
  obtain rfl : b = b' := funext fun j => by
    have : ((u j).val : Fq) - 16 * b j = ((u j).val : Fq) - 16 * b' j := congrFun hV j
    linear_combination 523776 * this + (b j - b' j) * q_zero
  rfl

theorem uniformView : UniformView := by
  intro A s k rule
  have bij := (Fintype.bijective_iff_injective_and_card _).2 ⟨view_injective A s k rule,
    Fintype.card_congr ((Equiv.prodComm _ _).trans ((Equiv.prodComm _ _).prodCongr (.refl _) |>.trans (Equiv.prodAssoc _ _ _)))⟩
  refine ext_mean fun g => ?_
  rw [← mean_unif_congr (Equiv.ofBijective _ bij), mean_unif_prod, mean_map, mean_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [mean_unif_prod, draw_eq]
  simp only [mean_bind, mean_pure, Equiv.ofBijective_apply]

/-! ## A uniform view seldom passes -/
theorem card_val_Ico {n a b : ℕ} [NeZero n] (h : b ≤ n) {E : ZMod n → Prop} [DecidablePred E]
    (hE : ∀ v, E v ↔ a ≤ v.val ∧ v.val < b) : #{v | E v} = b - a := by
  rw [← Nat.card_Ico]
  refine card_bij (fun v _ => v.val) (fun v hv => mem_Ico.2 ((hE v).1 (mem_filter.1 hv).2))
    (fun v _ w _ e => ZMod.val_injective n e) fun j hj => ?_
  have := mem_Ico.1 hj
  have e : ((j : ℕ) : ZMod n).val = j := ZMod.val_cast_of_lt (by omega)
  exact ⟨j, mem_filter.2 ⟨mem_univ _, (hE _).2 (by rw [e]; exact this)⟩, e⟩
theorem psi_rate : mean (unif (ZMod M)) (fun x => ind (196 ≤ x.val ∧ x.val < M - 196)) = (1047605 : ℕ) / (M : ℕ) := by
  rw [Gyre.Online.count_mean_unif_ind, ZMod.card, card_val_Ico (a := 196) (b := M - 196) (Nat.sub_le _ _) fun _ => Iff.rfl,
    show M - 196 - 196 = 1047605 by norm_num]
theorem low_rate : mean (unif Fq) (fun x => ind (3137 ≤ x.val ∧ x.val < 8377007)) = (8373870 : ℕ) / (q : ℕ) := by
  rw [Gyre.Online.count_mean_unif_ind, ZMod.card, card_val_Ico (a := 3137) (b := 8377007) (by norm_num [q]) fun _ => Iff.rfl]
set_option exponentiation.threshold 2000 in
theorem rate_le : ((1047605 : ℝ) / M) ^ 1280 * ((8373870 : ℝ) / q) ^ 1536 ≤ 19 / 100 := by
  have : 1047605 ^ 1280 * 8373870 ^ 1536 * 100 ≤ 19 * (1047997 ^ 1280 * 8380417 ^ 1536) := by decide +kernel
  rw [div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast this
/-- What test (b) adds to the third part of a view. -/
def shiftOf (k : Kind) (A : Mat) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (psi : Vec 5 (ZMod M)) : Vec 6 Fq :=
  match k with | .V => raised A psi - 16 • scale c t | .L => 0
theorem window {k A t c} {v : View} (ok : Passes k A t c v) (j) :
    3137 ≤ ((shiftOf k A t c v.2.1 + v.2.2) j).val ∧ ((shiftOf k A t c v.2.1 + v.2.2) j).val < 8377007 := by
  have h := (passes_iff.1 ok).2.1 j
  have e : (shiftOf k A t c v.2.1 + v.2.2) j = lowAt A t c v.2.1 (stored k A t c v) j + ((stored k A t c v j).val % 16 : ℕ) := by
    rw [lowAt_add]
    cases k
    · rfl
    · simp only [shiftOf, stored, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; ring
  have hr : (stored k A t c v j).val % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have hw : (v.1 j).val < 16 := ZMod.val_lt _
  unfold vAt at h
  have := carry_val (l := lowAt A t c v.2.1 (stored k A t c v) j) (w := v.1 j) hr (by omega)
  rw [e]; omega

attribute [local irreducible] Passes shiftOf
theorem rare : Rare := by
  intro k A t rule
  let E (x : ZMod M) : Prop := 196 ≤ x.val ∧ x.val < M - 196
  let F (x : Fq) : Prop := 3137 ≤ x.val ∧ x.val < 8377007
  have h1 : mean (unif (Vec 5 (ZMod M))) (fun p => ind (∀ i, E (p i))) = ((1047605 : ℕ) / (M : ℕ)) ^ 1280 := by
    rw [unif_pi, Gyre.Online.mean_each_all _ fun _ => E]
    simp only [E, psi_rate, prod_const, card_univ, Fintype.card_fin]
  have h2 (e : Vec 6 Fq) : mean (unif (Vec 6 Fq)) (fun p => ind (∀ j, F ((e + p) j))) = ((8373870 : ℕ) / (q : ℕ)) ^ 1536 := by
    refine (mean_unif_equiv (Equiv.addLeft e) fun p => ind (∀ j, F (p j))).trans ?_
    rw [unif_pi, Gyre.Online.mean_each_all _ fun _ => F]
    simp only [F, low_rate, prod_const, card_univ, Fintype.card_fin]
  calc mean (unif View) (fun v => ind (Passes k A t (rule v.1) v))
      ≤ mean (unif View) fun v => ind (∀ i, E (v.2.1 i)) * ind (∀ j, F ((shiftOf k A t (rule v.1) v.2.1 + v.2.2) j)) :=
        mean_mono _ fun v _ => by rw [← ind_and]; exact ind_mono fun h => ⟨(passes_iff.1 h).1, window h⟩
    _ = ((1047605 : ℕ) / (M : ℕ)) ^ 1280 * ((8373870 : ℕ) / (q : ℕ)) ^ 1536 := by
      rw [mean_unif_prod]
      refine (congrArg _ (funext fun w => ?_)).trans (mean_const _ _)
      rw [mean_unif_prod]
      simp only [mean_mul, h2, mean_mul_const, h1]
    _ ≤ .ofReal (19 / 100) := by
      rw [Gyre.Online.ofReal_ratio _ _ (by norm_num), Gyre.Online.ofReal_ratio _ _ (by norm_num [q]),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_ofNat] using rate_le)
theorem zeroFails : ZeroFails := fun _ _ _ _ h => absurd ((passes_iff.1 h).1 0).1 (by simp)
end DealtWrap
