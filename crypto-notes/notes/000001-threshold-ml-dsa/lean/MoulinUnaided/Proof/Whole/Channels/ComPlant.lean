import Moulin.Proof.Engine.Bridge
import MoulinUnaided.Proof.Whole.Channels.ComHide
import MoulinUnaided.Proof.Whole.Channels.ComPlantBind
import MoulinUnaided.Proof.Whole.Channels.ComPlantSwap
import MoulinUnaided.Proof.Whole.Channels.ComPlantTail
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.LatticeCommit
open Classical Finset Function
open _root_.Common (each gauss)
open Moulin.Engine.End (belowP)
open _root_.Common (fixed)
open _root_.Common (Closed odds)
open scoped ENNReal
variable {G : Setup}

theorem mean_comKeys (n n' : ℕ) (c : Party G) (h : ∀ j ≠ c, j.val < n ↔ j.val < n')
    (g : ComKeys G → ℝ≥0∞) : mean (distM 0 (comKeys n)) (fun k => g k.1) =
      mean (keyP (c ∈ G.C ∧ c.val < n)) fun x => mean (distM 0 (comKeys n')) fun k => g (update k.1 c x.1) := by
  rw [← lawM_comKey]
  simp only [comKeys, lawM_eq, lawOf_map, mean_map]
  rw [mean_family_apart _ _ (fun j => comKey (j ∈ G.C ∧ j.val < n')) c (fun j hj => by rw [h j hj])]
  refine congrArg _ (funext fun x => congrArg _ (funext fun v => congrArg g (funext fun j => ?_)))
  exact apply_update (fun _ => Prod.fst) v c x j
theorem planted_holds : Planted := by
  intro G
  refine ⟨fun k hk j hj => ?_, ?_⟩
  · rw [lawM_eq, comKeys, lawOf_map, PMF.mem_support_map_iff] at hk
    obtain ⟨v, hv, rfl⟩ := hk
    have := mem_support_family _ |>.1 hv j
    rw [eq_true (⟨hj, j.2⟩ : j ∈ G.C ∧ j.val < G.n), ← lawM_eq] at this
    exact binding _ this
  · simp only [gaps, mean_sum]
    refine (sum_le_card_nsmul _ _ (1 / 2 ^ 257) fun j hj => ?_).trans ?_
    · rw [mean_comKeys G.n G.n j (fun _ _ => .rfl) fun K => .ofReal (gap (K j)),
        eq_false fun h : j ∈ G.C ∧ j.val < G.n => (mem_sdiff.1 hj).2 h.1, ← lawM_comKey]
      simp only [update_self, mean_const]
      exact hiding_holds
    · rw [nsmul_eq_mul, mul_one_div]
      exact ENNReal.div_le_div_right (Nat.cast_le.2 ((card_le_univ _).trans_eq (Fintype.card_fin _))) _
theorem odds_draws {β : Type} (q : M β) (f : β → Closed Bool) :
    odds (draws q >>= f) = (mean (distM 0 q) fun b => fixed (fun _ => ()) (f b) true).toReal := by
  rw [odds, Bridge.fixed_draws, PMF.bind_apply]; rfl

variable (Φ : ComKeys G → Closed Bool)
def upTo (n : ℕ) : ℝ≥0∞ := mean (distM 0 (comKeys n)) fun k => fixed (fun _ => ()) (Φ k.1) true
def atSeat (c : Party G) (K : ComKey) : ℝ≥0∞ := mean (distM 0 (comKeys c)) fun k => fixed (fun _ => ()) (Φ (update k.1 c K)) true
theorem challenged_eq (c : Party G) (x : ComKey) :
    fixed (fun _ => ()) (draws (challenged c x) >>= fun k => Φ k.1) true = atSeat Φ c x := by
  rw [Bridge.fixed_draws, challenged, lawM_map, PMF.bind_map, PMF.bind_apply]; rfl
attribute [local irreducible] each elt rowP matP in
theorem step (c : Party G) : (upTo Φ c).toReal ≤ (upTo Φ (c + 1)).toReal +
    ((if c ∈ G.C then learning 64 p 6 142 (fun x => draws (challenged c x) >>= fun k => Φ k.1) else 0) + 1 / 2 ^ 431) := by
  have one (K) : atSeat Φ c K ≤ 1 := mean_le_one _ fun _ => PMF.coe_le_one _ _
  have at' (n : ℕ) (h : ∀ j ≠ c, j.val < n ↔ j.val < c.val) : upTo Φ n =
      mean (keyP (c ∈ G.C ∧ c.val < n)) fun x => atSeat Φ c x.1 :=
    mean_comKeys n c c h fun K => fixed (fun _ => ()) (Φ K) true
  rw [at' c fun _ _ => .rfl, at' (c + 1) fun j hj => by have := Fin.val_ne_iff.2 hj; omega,
    eq_false fun h : c ∈ G.C ∧ c.val < c.val => lt_irrefl _ h.2]
  by_cases hc : c ∈ G.C
  swap
  · rw [eq_false fun h : c ∈ G.C ∧ c.val < c.val + 1 => hc h.1, if_neg hc]
    exact le_add_of_nonneg_right (by positivity)
  rw [eq_true (⟨hc, Nat.lt_succ_self _⟩ : c ∈ G.C ∧ c.val < c.val + 1), if_pos hc]
  have ex := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le_one _ fun _ => one _), ENNReal.div_ne_top (by simp) (by simp)⟩) (exact_le _ one)
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => one _))
    (ENNReal.div_ne_top (by simp) (by simp)), ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_one,
    ENNReal.toReal_ofNat] at ex
  have mat : distM 0 (each 142 fun _ => each 6 fun _ => elt 64 (below p)) = matP := by rw [lawM_eq, lawOf_mat]
  have row (n) : distM 0 (each n fun _ => elt 64 (Coin.call (Ask.gauss 3.2 0))) = rowP n (gauss 3.2 0) := by
    rw [lawM_eq, lawOf_row, lawOf_call]; rfl
  have flat : distM 0 (each 142 fun _ => elt 64 (below p)) = rowP 142 (belowP p) := by rw [lawM_eq, lawOf_row]; rfl
  simp only [learning, odds_draws, lawM_bind, lawM_pure, mean_bind, mean_pure, mat, row, flat, challenged_eq]
  simp only [keyP, if_false, mean_bind, mean_pure] at ex ⊢
  unfold planted at ex ⊢
  generalize (1 / 2 ^ 431 : ℝ) = δ at ex ⊢
  linarith [neg_abs_le ((mean matP fun A => mean (rowP 6 (gauss 3.2 0)) fun s => mean (rowP 142 (gauss 3.2 0)) fun e =>
    atSeat Φ c (A, fun i => pos p (∑ j, A i j * s j + e i))).toReal -
    (mean matP fun A => mean (rowP 142 (belowP p)) fun b => atSeat Φ c (A, b)).toReal)]
theorem plants : Plants := by
  intro G Φ
  let h (n : ℕ) := (upTo Φ n).toReal
  have e (n : ℕ) : odds (draws (comKeys n) >>= fun k => Φ k.1) = h n := odds_draws _ _
  rw [e, e]
  have sum : h 0 - h G.n ≤ ∑ c : Party G, ((if c ∈ G.C then
      learning 64 p 6 142 (fun x => draws (challenged c x) >>= fun k => Φ k.1) else 0) + 1 / 2 ^ 431) := by
    rw [← sum_range_sub' h, ← Fin.sum_univ_eq_sum_range fun n => h n - h (n + 1)]
    exact sum_le_sum fun c _ => sub_le_iff_le_add'.2 (step Φ c)
  rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at sum
  exact sub_le_iff_le_add.1 sum
theorem lemma4 : Lemma4 := ⟨hiding_holds, binding, swaps, planted_holds, plants, sigma_inj⟩
end MoulinUnaided.Whole.LatticeCommit
