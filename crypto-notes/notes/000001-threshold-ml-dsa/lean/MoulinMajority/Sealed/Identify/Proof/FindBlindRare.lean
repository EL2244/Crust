import MoulinMajority.Proof.Findings.All
import MoulinMajority.Proof.Programs.All
/-! # Bad totals are rare under each mean that blind shifts keep -/
open Moulin MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.Sealed.Blind
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Find
open scoped ENNReal
variable {G : Setup}

structure Mean (t : Task G) (ν : (Dealt → Prop) → ℝ≥0∞) : Prop where
  any : ∀ {ι : Type} (s : Finset ι) (bad : Dealt → Prop) (part : ι → Dealt → Prop), (∀ d, bad d → ∃ n ∈ s, part n d) → ν bad ≤ ∑ n ∈ s, ν (part n)
  shift : ∀ (F : Type) [Fintype F] [Nonempty F] (D : F → Table G) (bad : Dealt → Prop) (R : ℕ), (∀ x, Find.Blind t (D x)) →
    (∀ C : SessionView G, C.Keyed t.parties t.parties → ∀ T, #(univ.filter fun x : F => bad (totalsOf t (C.holds (T + D x)))) ≤ R) →
    ν bad ≤ (R : ℝ≥0∞) / Fintype.card F
theorem Mean.or {t : Task G} {ν} (h : Mean t ν) (bad x y : Dealt → Prop) (e : ∀ d, bad d → x d ∨ y d) : ν bad ≤ ν x + ν y := by
  have := h.any Finset.univ bad (fun b : Bool => if b then x else y) fun d hd => (e d hd).elim (fun u => ⟨true, by simp, u⟩) fun u => ⟨false, by simp, u⟩
  simpa using this

variable {S : List (Party G)} {key : KeyInfo} {K : Size} {ν : (Dealt → Prop) → ℝ≥0∞} (h : Mean (batchTask S key K) ν) (hG : G.Ok) (ht : (batchTask S key K).Ok)
include h hG ht
theorem plain_le (planned : Planned) (shifts : Shifts) (hk : (batchTask S key K).slots = 0) :
    ν (BadOf (batchTask S key K)) ≤ .ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8) := by
  set t := batchTask S key K with htd
  obtain ⟨shift, spec⟩ := plain_shift shifts hG (planned G hG) ht rfl hk
  have hk2 : t.plan.k2 ≤ 3183 := by have := (planned G hG _ ht hk).sized.2.2.2; omega
  have hc : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    show _ ≤ (t.plan.signs + t.plan.masks + 32 + 16 * t.plan.k1 + 16 * t.plan.k2, 16).1
    omega
  refine (h.or _ (fun d => ∃ n ∈ range t.plan.signs, d false n = 0) (fun d => ∃ e ∈ Icc 1 t.plan.k2,
    ofCoords (fun c : Fin 8 => d false (t.plan.signs + t.plan.masks + 16 + c)) = (e : Kp)) fun d hd => ?_).trans
    ((add_le_add ((h.any (range t.plan.signs) _ (fun n d => d false n = 0) fun _ h => h).trans
      (Finset.sum_le_card_nsmul _ _ (((1 : ℕ) : ℝ≥0∞) / Fintype.card Fp) fun n hn => ?_))
      (?_ : _ ≤ (t.plan.k2 : ℝ≥0∞) / Fintype.card (Fin 8 → Fp))).trans ?_)
  · simp only [BadOf, hk, if_true] at hd
    exact hd.imp (fun ⟨n, hn, e⟩ => ⟨n, mem_range.2 hn, e⟩) id
  · exact h.shift Fp (fun x => shift (placeShift n x)) _ 1 (fun x => (spec _).1) fun C hC T =>
      card_one (totalsOf t (C.holds T) false n) _ fun x hx => by
        have lt : n < (t.plan.count t false).1 := by have := mem_range.1 hn; omega
        rw [(spec _).2 C hC T n] at hx
        simpa [cut, lt, placeShift] using hx
  · exact h.shift (Fin 8 → Fp) (fun y => shift (coinSpikeV t.plan y)) _ t.plan.k2 (fun x => (spec _).1)
      fun C hC T => by
        refine le_trans (card_imp _ _ fun y hy => ?_) (coin_bad_count _ _ hc fun n => totalsOf t (C.holds T) false n)
        simp only [← (spec (coinSpikeV t.plan y)).2 C hC T]
        exact hy
  · rw [card_range, nsmul_eq_mul]
    exact rare_sum ((signs_le ht).trans (by norm_num)) (by omega)

theorem packed_le (shifts : Packed.Shifts) (few : Few (batchTask S key K)) (hk : (batchTask S key K).slots ≠ 0) :
    ν (BadOf (batchTask S key K)) ≤ .ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8) := by
  set t := batchTask S key K with htd
  have ok : Ok t := ⟨hG, ht, hk⟩
  have sz := sized ok
  obtain ⟨shift, spec⟩ := packed_shift shifts ok
  have top : rest t true ≤ Packed.top t true := by simp only [Packed.top, if_true]; omega
  have coin (n : ℕ) (hn : n ≤ 24) (Y : Finset (Fin 8 → Fp)) :
      ν (fun d => Check.coords (ch t d true n) ∈ Y) ≤ (#Y : ℝ≥0∞) / Fintype.card (Fin 8 → Fp) :=
    h.shift (Fin 8 → Fp) (fun y => shift (spot4 (Packed.top t true + n) y)) _ #Y
      (fun y => (spec _ (spot4_untied (by omega) y)).1) fun C hC T =>
      card_mem (Check.coords (ch t (totalsOf t (C.holds T)) true n)) Y _ fun y hy => by
        rwa [ch_spot4 fun c => (spec _ (spot4_untied (by omega) y)).2 C hC T true _ (by
          have := c.2; show Packed.top t true + n + c.val < _; rw [count_true]; omega)] at hy
  let Y : Finset (Fin 8 → Fp) := (Icc 1 (plan t).k2).image fun e : ℕ => Check.coords (e : Kp)
  have hY : #Y ≤ 3880 := card_image_le.trans (by rw [Nat.card_Icc]; have := sz.check.2.2.2; omega)
  refine (h.or _ (fun d => ∃ x ∈ range (roots t) ×ˢ range t.slots, d false (t.slots * (rest t false + x.1) + x.2) = 0)
    (fun d => Check.coords (ch t d true 8) ∈ ({0} : Finset (Fin 8 → Fp)) ∨ Check.coords (ch t d true 24) ∈ Y) fun d hd => ?_).trans
    ((add_le_add ((h.any (range (roots t) ×ˢ range t.slots) _
      (fun x d => d false (t.slots * (rest t false + x.1) + x.2) = 0) fun _ h => h).trans
      (Finset.sum_le_card_nsmul _ _ (((1 : ℕ) : ℝ≥0∞) / Fintype.card Fp) fun x hx => ?_))
      ((h.or _ _ _ fun _ h => h).trans (add_le_add (coin 8 (by omega) _) (coin 24 le_rfl _)))).trans ?_)
  · simp only [BadOf, hk, if_false] at hd
    rcases hd with ⟨x, hx, s, hs, e⟩ | e | ⟨e, he, h⟩
    · exact .inl ⟨(x, s), mem_product.2 ⟨mem_range.2 hx, mem_range.2 hs⟩, e⟩
    · exact .inr (.inl (by rw [e, map_zero]; exact mem_singleton_self _))
    · exact .inr (.inr (mem_image.2 ⟨e, he, by rw [h]⟩))
  · obtain ⟨h1, h2⟩ := mem_product.1 hx
    have un (y : Fp) : Untied t (spot false (t.slots * (rest t false + x.1) + x.2) y) :=
      spot_untied (by rw [Nat.mul_add]; omega) y
    exact h.shift Fp (fun y => shift (spot false (t.slots * (rest t false + x.1) + x.2) y)) _ 1
      (fun y => (spec _ (un y)).1) fun C hC T => card_one (totalsOf t (C.holds T) false _) _ fun y hy => by
        rw [(spec _ (un y)).2 C hC T false _ (by
          have := start_le t; have := mem_range.1 h1
          simp only [Bool.false_eq_true, if_false, count]
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (mem_range.1 h2)]; omega)] at hy
        simpa [spot] using hy
  · rw [card_product, card_range, card_range, nsmul_eq_mul, ← ENNReal.add_div, ← Nat.cast_add, card_singleton]
    exact rare_sum (by rw [Nat.mul_comm]; exact few ht sz.sizes.2.2.1) (by omega)

omit h ht in
theorem rare {t : Task G} (hb : t.Batch) (few : Few t) (h : Mean t ν) : ν (BadOf t) ≤ .ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8) := by
  obtain ⟨ok, S, key, K, rfl⟩ := hb
  have e : (Task.batch S key K : Task G) = batchTask S.toList key K := by rw [batchTask, Finset.toList_toFinset]
  rw [e] at ok few h ⊢
  by_cases hk : (batchTask S.toList key K).slots = 0
  · exact plain_le h hG ok planned shifts hk
  · exact packed_le h hG ok (Packed.shifts sizes) few hk
end MoulinMajority.Sealed.Blind
