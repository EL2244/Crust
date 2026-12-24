import MoulinHelped.Proof.Findings.DrawsCoin
import MoulinHelped.Proof.Findings.FamilyShift
open Moulin MoulinMajority.Check MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

theorem card_imp {α : Type} [Fintype α] (P Q : α → Prop) {_ : DecidablePred P} {_ : DecidablePred Q} (h : ∀ y, P y → Q y) :
    #(univ.filter P) ≤ #(univ.filter Q) :=
  Finset.card_le_card fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ y, h y (Finset.mem_filter.1 hy).2⟩
theorem card_mem (a : Fin 8 → Fp) (Y : Finset (Fin 8 → Fp)) (P : (Fin 8 → Fp) → Prop) {_ : DecidablePred P}
    (h : ∀ y, P y → a + y ∈ Y) : #(univ.filter P) ≤ #Y := count_of_imp P a Y h
theorem card_one (a : Fp) (P : Fp → Prop) {_ : DecidablePred P} (h : ∀ x, P x → a + x = 0) : #(univ.filter P) ≤ 1 :=
  (count_of_imp P a {0} fun x hx => Finset.mem_singleton.2 (h x hx)).trans (by simp)
theorem rare_sum {s k : ℕ} (hs : s ≤ 2125260) (hk : k ≤ 3881) :
    (s : ℝ≥0∞) * (((1 : ℕ) : ℝ≥0∞) / Fintype.card Fp) + (k : ℝ≥0∞) / Fintype.card (Fin 8 → Fp) ≤
      .ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8) := by
  have hP : (0 : ℝ) < Moulin.P := by norm_num
  rw [ENNReal.ofReal_add (by positivity) (by positivity), card_vals4, ZMod.card, ENNReal.ofReal_div_of_pos hP,
    ENNReal.ofReal_div_of_pos (by positivity), show (3881 : ℝ) = ((3881 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast,
    show (2125260 : ℝ) = ((2125260 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    show ((Moulin.P : ℝ) ^ 8) = ((Moulin.P ^ 8 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast, Nat.cast_one, mul_one_div]
  exact add_le_add (ENNReal.div_le_div_right (by exact_mod_cast hs) _) (ENNReal.div_le_div_right (by exact_mod_cast hk) _)

variable (sb : ShiftBound) {g : Oracles} (B : Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (m : CoordRuns G) (b : B.σ)
  {z : St (later G g)} (hG : G.Ok) (hz : Reaches g (.empty, GameState.init.2, false) z) (ht : (batchTask S key K).Ok)
include sb hG hz ht

theorem rare_plain (planned : Planned) (shifts : Shifts) (hk : (batchTask S key K).slots = 0) :
    fixedMean g B S i key K m b z (BadOf (batchTask S key K)) ≤ .ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8) := by
  set t := batchTask S key K with htd
  obtain ⟨shift, spec⟩ := plain_shift shifts hG (planned G hG) ht rfl hk
  have hk2 : t.plan.k2 ≤ 3183 := by have := (planned G hG _ ht hk).sized.2.2.2; omega
  have hc : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    show _ ≤ (t.plan.signs + t.plan.masks + 32 + 16 * t.plan.k1 + 16 * t.plan.k2, 16).1
    omega
  refine (fixedMean_or _ (fun d => ∃ n ∈ range t.plan.signs, d false n = 0) (fun d => ∃ e ∈ Icc 1 t.plan.k2,
    ofCoords (fun c : Fin 8 => d false (t.plan.signs + t.plan.masks + 16 + c)) = (e : Kp)) fun d hd => ?_).trans
    ((add_le_add ((fixedMean_any (range t.plan.signs) _ (fun n d => d false n = 0) fun _ h => h).trans
      (Finset.sum_le_card_nsmul _ _ (((1 : ℕ) : ℝ≥0∞) / Fintype.card Fp) fun n hn => ?_))
      (?_ : _ ≤ (t.plan.k2 : ℝ≥0∞) / Fintype.card (Fin 8 → Fp))).trans ?_)
  · simp only [BadOf, hk, if_true] at hd
    exact hd.imp (fun ⟨n, hn, e⟩ => ⟨n, mem_range.2 hn, e⟩) id
  · exact sb G g B S i key K m b z Fp (fun x => shift (placeShift n x)) _ 1 hG hz ht (fun x => (spec _).1) fun C hC T =>
      card_one (totalsOf t (C.holds T) false n) _ fun x hx => by
        have lt : n < (t.plan.count t false).1 := by have := mem_range.1 hn; omega
        rw [(spec _).2 C hC T n] at hx
        simpa [MoulinMajority.cut, lt, placeShift] using hx
  · exact sb G g B S i key K m b z (Fin 8 → Fp) (fun y => shift (coinSpikeV t.plan y)) _ t.plan.k2 hG hz ht (fun x => (spec _).1)
      fun C hC T => by
        refine le_trans (card_imp _ _ fun y hy => ?_) (coin_bad_count _ _ hc fun n => totalsOf t (C.holds T) false n)
        simp only [← (spec (coinSpikeV t.plan y)).2 C hC T]
        exact hy
  · rw [card_range, nsmul_eq_mul]
    exact rare_sum ((signs_le ht).trans (by norm_num)) (by omega)

theorem rare_packed (shifts : Packed.Shifts) (few : Few (batchTask S key K)) (hk : (batchTask S key K).slots ≠ 0) :
    fixedMean g B S i key K m b z (BadOf (batchTask S key K)) ≤ .ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8) := by
  set t := batchTask S key K with htd
  have ok : Ok t := ⟨hG, ht, hk⟩
  have sz := sized ok
  obtain ⟨shift, spec⟩ := packed_shift shifts ok
  have top : rest t true ≤ Packed.top t true := by simp only [Packed.top, if_true]; omega
  have coin (n : ℕ) (hn : n ≤ 24) (Y : Finset (Fin 8 → Fp)) :
      fixedMean g B S i key K m b z (fun d => MoulinMajority.Check.coords (ch t d true n) ∈ Y) ≤ (#Y : ℝ≥0∞) / Fintype.card (Fin 8 → Fp) :=
    sb G g B S i key K m b z (Fin 8 → Fp) (fun y => shift (spot4 (Packed.top t true + n) y)) _ #Y hG hz ht
      (fun y => (spec _ (spot4_untied (by omega) y)).1) fun C hC T =>
      card_mem (MoulinMajority.Check.coords (ch t (totalsOf t (C.holds T)) true n)) Y _ fun y hy => by
        rwa [ch_spot4 fun c => (spec _ (spot4_untied (by omega) y)).2 C hC T true _ (by
          have := c.2; show Packed.top t true + n + c.val < _; rw [count_true]; omega)] at hy
  let Y : Finset (Fin 8 → Fp) := (Icc 1 (plan t).k2).image fun e : ℕ => MoulinMajority.Check.coords (e : Kp)
  have hY : #Y ≤ 3880 := card_image_le.trans (by rw [Nat.card_Icc]; have := sz.check.2.2.2; omega)
  refine (fixedMean_or _ (fun d => ∃ x ∈ range (roots t) ×ˢ range t.slots, d false (t.slots * (rest t false + x.1) + x.2) = 0)
    (fun d => MoulinMajority.Check.coords (ch t d true 8) ∈ ({0} : Finset (Fin 8 → Fp)) ∨ MoulinMajority.Check.coords (ch t d true 24) ∈ Y) fun d hd => ?_).trans
    ((add_le_add ((fixedMean_any (range (roots t) ×ˢ range t.slots) _
      (fun x d => d false (t.slots * (rest t false + x.1) + x.2) = 0) fun _ h => h).trans
      (Finset.sum_le_card_nsmul _ _ (((1 : ℕ) : ℝ≥0∞) / Fintype.card Fp) fun x hx => ?_))
      ((fixedMean_or _ _ _ fun _ h => h).trans (add_le_add (coin 8 (by omega) _) (coin 24 le_rfl _)))).trans ?_)
  · simp only [BadOf, hk, if_false] at hd
    rcases hd with ⟨x, hx, s, hs, e⟩ | e | ⟨e, he, h⟩
    · exact .inl ⟨(x, s), mem_product.2 ⟨mem_range.2 hx, mem_range.2 hs⟩, e⟩
    · exact .inr (.inl (by rw [e, map_zero]; exact mem_singleton_self _))
    · exact .inr (.inr (mem_image.2 ⟨e, he, by rw [h]⟩))
  · obtain ⟨h1, h2⟩ := mem_product.1 hx
    have un (y : Fp) : Untied t (spot false (t.slots * (rest t false + x.1) + x.2) y) :=
      spot_untied (by rw [Nat.mul_add]; omega) y
    exact sb G g B S i key K m b z Fp (fun y => shift (spot false (t.slots * (rest t false + x.1) + x.2) y)) _ 1 hG hz ht
      (fun y => (spec _ (un y)).1) fun C hC T => card_one (totalsOf t (C.holds T) false _) _ fun y hy => by
        rw [(spec _ (un y)).2 C hC T false _ (by
          have := start_le t; have := mem_range.1 h1
          simp only [Bool.false_eq_true, if_false, count]
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (mem_range.1 h2)]; omega)] at hy
        simpa [spot] using hy
  · rw [card_product, card_range, card_range, nsmul_eq_mul, ← ENNReal.add_div, ← Nat.cast_add, card_singleton]
    exact rare_sum (by rw [Nat.mul_comm]; exact few ht sz.sizes.2.2.1) (by omega)

omit sb hG hz ht in
theorem fixedRare_of (sb : ShiftBound) (planned : Planned) (shifts : Shifts) (shiftsK : Packed.Shifts) : FixedRare := by
  intro G g B S i key K m b z hG few hz ht
  by_cases hk : (batchTask S key K).slots = 0
  · exact rare_plain sb B S i key K m b hG hz ht planned shifts hk
  · exact rare_packed sb B S i key K m b hG hz ht shiftsK few hk
end MoulinHelped.Find
