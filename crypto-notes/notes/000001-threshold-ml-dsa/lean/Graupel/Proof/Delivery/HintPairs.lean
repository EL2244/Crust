import Graupel.Proof.Delivery.HintPairsRot
/-! # Graupel: the places at one offset are nearly uniform, and two offsets are nearly independent -/
noncomputable section
namespace Graupel.Luck.Hint.Pairs
open Classical Finset Function Common
open scoped BigOperators

theorem card_place : Fintype.card Place = 1536 := Fintype.card_fin _
/-- The largest ratio of the law of one place to the uniform law. -/
def ratio : ℝ := 8185 * 1024 / 8380417
theorem ratio_pow : ratio ^ 1536 * ratio ^ 1536 ≤ 1.456 := by
  have h : (1000 * 8381440 ^ 3072 : ℕ) ≤ 1456 * 8380417 ^ 3072 := by decide +kernel
  have h' : (1000 * 8381440 ^ 3072 : ℝ) ≤ 1456 * 8380417 ^ 3072 := by exact_mod_cast h
  rw [← pow_add, ratio, show (8185 * 1024 : ℝ) = 8381440 by norm_num, div_pow, div_le_iff₀ (by positivity)]
  generalize (8381440 : ℝ) ^ 3072 = x at h' ⊢
  generalize (8380417 : ℝ) ^ 3072 = y at h' ⊢
  linarith
theorem ind_and (p r : Prop) : ind (p ∧ r) = ind p * ind r := by
  unfold ind; by_cases p <;> by_cases r <;> simp [*]
theorem spots_le (o : Place → ZMod 1024) {F : (Place → Fin 1024) → ℝ} (hF : ∀ d, 0 ≤ F d) :
    𝔼 v : Point, F (fun i => spot (near (v i) + o i)) ≤ ratio ^ 1536 * 𝔼 d, F d := by
  refine (mean_le (fun i x => spot (near x + o i)) hF fun i b => (card_spot (o i) b).2).trans_eq ?_
  rw [card_place, Fintype.card_fin 1024, ZMod.card]
  rfl
theorem nears_le {F : (Place → ZMod 1024) → ℝ} (hF : ∀ d, 0 ≤ F d) :
    𝔼 v : Point, F (fun i => near (v i)) ≤ ratio ^ 1536 * 𝔼 d, F d := by
  refine (mean_le (fun _ x => near x) hF (x := 8185) fun i b => ?_).trans_eq ?_
  · rw [card_near]
    exact_mod_cast (counts _ (ZMod.val_lt b)).2
  · rw [card_place, ZMod.card, ZMod.card]
    rfl
/-- Two different rotations of one uniform column, added to one uniform point. -/
theorem core {g g' : ZMod 512} (h : g ≠ g') (o o' : Place → ZMod 1024) (T : ℕ) :
    𝔼 a : Point, 𝔼 v : Point, ind (∑ i, up (spot (near (v i) + (near (rot g a i) + o i))) ≤ T ∧
      ∑ i, down (spot (near (v i) + (near (rot g' a i) + o' i))) ≤ ∑ i, up (spot (near (v i) + (near (rot g a i) + o i)))) ≤
      1.456 * both T := by
  let G (u : Vec 6 (ZMod 1024)) (d : Place → Fin 1024) : ℝ := ind (∑ i, up (d i) ≤ T) *
    ind (∑ i, down (spot (spot.symm (d i) + (o' i - o i) + (rot g' u i - rot g u i))) ≤ ∑ i, up (d i))
  have hG (u d) : 0 ≤ G u d := mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have pos : 0 ≤ ratio ^ 1536 := by unfold ratio; positivity
  let H (u : Vec 6 (ZMod 1024)) : ℝ := 𝔼 v : Point, G u fun i => spot (near (v i) + (rot g u i + o i))
  calc _ = 𝔼 a : Point, H fun i => near (a i) := by
        refine expect_congr rfl fun a _ => expect_congr rfl fun v _ => ?_
        have e (x y y' : ZMod 1024) (i) : x + (y + o i) + (o' i - o i) + (y' - y) = x + (y' + o' i) := by ring
        simp only [G, ind_and, near_rot, Equiv.symm_apply_apply, e]
    _ ≤ ratio ^ 1536 * 𝔼 u, H u := nears_le fun u => expect_nonneg fun _ _ => hG _ _
    _ ≤ ratio ^ 1536 * 𝔼 u, ratio ^ 1536 * 𝔼 d, G u d :=
        mul_le_mul_of_nonneg_left (expect_le_expect fun u _ => spots_le _ (hG u)) pos
    _ = ratio ^ 1536 * ratio ^ 1536 * 𝔼 d, 𝔼 u, G u d := by rw [← mul_expect, expect_comm, mul_assoc]
    _ ≤ _ := by
        refine mul_le_mul ratio_pow (expect_le_expect fun d _ => ?_)
          (expect_nonneg fun _ _ => expect_nonneg fun _ _ => hG _ _) (by norm_num)
        simp only [G]
        rw [← mul_expect]
        exact mul_le_mul_of_nonneg_left (apart_le h _ _) (ind_nonneg _)

theorem place_digits (S : Finset Party) (m : Model) (k : Fin 8192) (i : Place) : place (digits S m k i) =
    spot (near (m.1 i) + (near (rot (k.val : ZMod 512) m.2.2.1 i) +
      (near (rot (k.val / 512 : ℕ) m.2.2.2.1 i) + reduce ((∑ j ∈ S, round14 (m.2.1 j)) i)))) := by
  rw [place_eq, digits, Pi.add_apply, Pi.add_apply, Pi.add_apply, map_add reduce, map_add reduce, map_add reduce,
    reduce_round, reduce_round, reduce_round]
  exact congrArg spot (by ring)
theorem single : Single := fun S k T => by
  rw [mean_prod, expect_comm]
  refine le_expect univ_nonempty fun r _ => ?_
  simp only [coarse, place_digits]
  refine le_trans ?_ (le_mean (fun i x => spot (near x + _)) (F := fun d => ind (∑ i, up (d i) ≤ T))
    (fun _ => ind_nonneg _) (by norm_num) fun i b => (card_spot _ b).1)
  rw [card_place, Fintype.card_fin 1024, ZMod.card, cdf_eq]
  refine mul_le_mul_of_nonneg_right ?_ (expect_nonneg fun _ _ => ind_nonneg _)
  rw [show (8184 * (1024 : ℕ) / (q : ℕ) : ℝ) = 1 + -1 / 8380417 by norm_num [q]]
  exact le_of_eq_of_le (by norm_num [q]) (one_add_mul_le_pow (a := -1 / 8380417) (by norm_num) 1536)
/-- The model's points, with the first or the second column and the least signer's point put last. -/
def first : ((Party → Point) × Point × Point) × Point × Point ≃ Model :=
  ⟨fun x => (x.2.2, x.1.1, x.2.1, x.1.2.1, x.1.2.2), fun m => ((m.2.1, m.2.2.2.1, m.2.2.2.2), m.2.2.1, m.1),
    fun _ => rfl, fun _ => rfl⟩
def second : ((Party → Point) × Point × Point) × Point × Point ≃ Model :=
  ⟨fun x => (x.2.2, x.1.1, x.1.2.1, x.2.1, x.1.2.2), fun m => ((m.2.1, m.2.2.1, m.2.2.2.2), m.2.2.2.1, m.1),
    fun _ => rfl, fun _ => rfl⟩
theorem pairs : Pairs := fun S k k' T hk => by
  by_cases h : (k.val : ZMod 512) = k'.val
  · have h' : ((k.val / 512 : ℕ) : ZMod 512) ≠ (k'.val / 512 : ℕ) := fun e => hk (Fin.ext (by
      have := k.isLt
      have := k'.isLt
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
      rw [ZMod.natCast_eq_natCast_iff'] at h
      omega))
    rw [← Fintype.expect_equiv second _ _ fun _ => rfl, mean_prod]
    refine expect_le univ_nonempty fun r _ => ?_
    rw [mean_prod]
    refine le_of_eq_of_le ?_ (core h' (fun i => near (rot (k.val : ZMod 512) r.2.1 i) + reduce ((∑ j ∈ S, round14 (r.1 j)) i))
      (fun i => near (rot (k'.val : ZMod 512) r.2.1 i) + reduce ((∑ j ∈ S, round14 (r.1 j)) i)) T)
    simp only [coarse, fine, place_digits, second, Equiv.coe_fn_mk, add_left_comm (near (rot (k.val : ZMod 512) _ _)),
      add_left_comm (near (rot (k'.val : ZMod 512) _ _))]
  · rw [← Fintype.expect_equiv first _ _ fun _ => rfl, mean_prod]
    refine expect_le univ_nonempty fun r _ => ?_
    rw [mean_prod]
    refine le_of_eq_of_le ?_ (core h (fun i => near (rot (k.val / 512 : ℕ) r.2.1 i) + reduce ((∑ j ∈ S, round14 (r.1 j)) i))
      (fun i => near (rot (k'.val / 512 : ℕ) r.2.1 i) + reduce ((∑ j ∈ S, round14 (r.1 j)) i)) T)
    simp only [coarse, fine, place_digits, first, Equiv.coe_fn_mk]
end Graupel.Luck.Hint.Pairs
