import Glaze.Samples.Statement.Lost
import Glaze.Samples.Proof.Figures
import Glaze.Lasting.Proof.ColumnsCells

/-! # Lost marks

Count the vectors of a product `H` inside `G` from which the game aborts. A message with a claim that passes at few vectors is
counted as a failure that shows nothing, beside the few vectors at which it passes. At each other failure the product is
cut along the first column that missed and its digit. So the count is at most a factor times `|H|^(1 - a)`. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Samples

open Finset Polynomial
open Glaze.Lasting (chance vol vol_nonneg)
open scoped Classical

theorem allOrFewClaim : AllOrFewClaim := by
  refine ⟨fun V a θ G γ ρ y h => ?_, fun V n D a f χ θ a' θ' G U hf hw hμ => ?_⟩
  · dsimp only
    choose w h using h
    by_cases e : ∑ v, γ v * w v = ρ
    · obtain ⟨k, hk⟩ := Place.Line.exists_const fun v => (h v).2
      have const : ∀ Δ ∈ Fintype.piFinset G, ∑ v, γ v * joinQ (fun c => (a v).key (θ v c) (Δ c)) -
          joinQ (fun c => dig (Δ c)) * ρ = ∑ v, γ v * joinQ (k v) := fun Δ hΔ => by
        simp only [hk Δ hΔ, joinQ_line, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, e]
        ring
      by_cases e' : ∑ v, γ v * joinQ (k v) = y
      · exact .inl (filter_true_of_mem fun Δ hΔ => (const Δ hΔ).trans e')
      · refine .inr ((card_eq_zero.2 (filter_false_of_mem fun Δ hΔ e'' => e' ((const Δ hΔ).symm.trans e''))).trans_le
          (Nat.zero_le _))
    · exact .inr (linearClaim V a θ G w γ ρ y h e)
  · dsimp only
    have := isField.isDomain
    choose w hw using hw
    choose μ hμ using hμ
    obtain ⟨k, hk⟩ := Place.Line.exists_const fun v => (hw v).2
    obtain ⟨k', hk'⟩ := Place.Line.exists_const (ι := Fin (D - 1) × Fin 5) (a := fun x => a' x.1 x.2)
      (θ := fun x => θ' x.1 x.2) (w := fun x => μ x.1 x.2) fun x => (hμ x.1 x.2).2
    obtain ⟨g, top, hg⟩ := gap hf χ (fun v => joinK (k v)) w (fun s i => joinK (k' (s, i)))
      (fun s i => algebraMap (ZMod P) K (μ s i)) U
    have iff : ∀ Δ ∈ Fintype.piFinset G, side D f χ (joinK fun c => dig (Δ c))
        (fun v => joinK fun c => (a v).key (θ v c) (Δ c)) (fun s i => joinK fun c => (a' s i).key (θ' s i c) (Δ c)) =
        ∑ e, U e * (joinK fun c => dig (Δ c)) ^ e.val ↔ g.eval (joinK fun c => dig (Δ c)) = 0 := fun Δ m => by
      have e' : ∀ s i c, (a' s i).key (θ' s i c) (Δ c) = μ s i * dig (Δ c) + k' (s, i) c := fun s i => hk' Δ m (s, i)
      simp only [hk Δ m, e', joinK_line, hg, sub_eq_zero]
    by_cases g0 : g = 0
    · exact .inl (filter_true_of_mem fun Δ m => (iff Δ m).2 (by rw [g0, eval_zero]))
    · refine .inr ((count_roots _ (fun Δ : Column → Digit => joinK fun c => dig (Δ c)) 32 (fun S z h => fibre_le S z h) g0
        fun Δ hΔ => ?_).trans (Nat.mul_le_mul_left _ top.1))
      rw [mem_filter] at hΔ
      exact (iff Δ hΔ.1).1 hΔ.2

theorem concave {a h h' N : ℝ} (a0 : 0 < a) (a1 : a < 1) (h0 : 0 ≤ h') (h1 : h' ≤ h) (h2 : h ≤ N) :
    h' ^ (1 - a) + (h - h') * ((1 - a) * N ^ (-a)) ≤ h ^ (1 - a) := by
  rcases (h0.trans h1).eq_or_lt with e | pos
  · obtain rfl : h' = h := le_antisymm h1 (e ▸ h0)
    simp
  have e1 : h' ^ (1 - a) ≤ h ^ (1 - a) * (1 + (1 - a) * (h' / h - 1)) := by
    have : h' = h * (1 + (h' / h - 1)) := by field_simp; ring
    have nn : 0 ≤ h' / h := div_nonneg h0 pos.le
    conv_lhs => rw [this, Real.mul_rpow pos.le (by linarith)]
    exact mul_le_mul_of_nonneg_left (rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith))
      (Real.rpow_nonneg pos.le _)
  have e2 : h ^ (1 - a) = h * h ^ (-a) := by rw [sub_eq_add_neg, Real.rpow_add pos, Real.rpow_one]
  have e3 : N ^ (-a) ≤ h ^ (-a) := Real.rpow_le_rpow_of_nonpos pos h2 (by linarith)
  have e4 : h ^ (1 - a) * (1 + (1 - a) * (h' / h - 1)) = h ^ (1 - a) - (h - h') * ((1 - a) * h ^ (-a)) := by
    rw [e2]; field_simp; ring
  have e5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 (by linarith : 0 ≤ 1 - a)) (by linarith : 0 ≤ h - h')
  linarith

theorem le_mixed {a x y B : ℝ} (a0 : 0 < a) (a1 : a < 1) (y0 : 0 ≤ y) (hx : y ≤ x) (hB : y ≤ B) : y ≤ B ^ a * x ^ (1 - a) := by
  calc y = y ^ a * y ^ (1 - a) := by rw [← Real.rpow_add' y0 (by linarith), add_sub_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow y0 hB a0.le) (Real.rpow_le_rpow y0 hx (by linarith)) (Real.rpow_nonneg y0 _)
      (Real.rpow_nonneg (y0.trans hB) _)

section
variable {Col Dig : Type} [Fintype Col] [DecidableEq Col] [Fintype Dig] [DecidableEq Dig]

/-- The number of vectors of a product that meet an event. -/
def cnt (E : (Col → Dig) → Prop) (H : Col → Finset Dig) : ℝ := ((Fintype.piFinset H).filter E).card

theorem cnt_mono {E E' : (Col → Dig) → Prop} {H : Col → Finset Dig} (h : ∀ x, (∀ c, x c ∈ H c) → E x → E' x) :
    cnt E H ≤ cnt E' H := Nat.cast_le.2 (card_le_card fun x hx => by
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, h x (Fintype.mem_piFinset.1 hx.1) hx.2⟩)

theorem cnt_or (E E' : (Col → Dig) → Prop) (H : Col → Finset Dig) : cnt (fun x => E x ∨ E' x) H ≤ cnt E H + cnt E' H := by
  unfold cnt
  rw [← Nat.cast_add, Nat.cast_le]
  refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_union] at hx ⊢
  tauto

theorem cnt_never {E : (Col → Dig) → Prop} {H : Col → Finset Dig} (h : ∀ x, ¬ E x) : cnt E H = 0 := by simp [cnt, h]

theorem card_pi (H : Col → Finset Dig) : ((Fintype.piFinset H).card : ℝ) = vol H := by
  rw [Fintype.card_piFinset, vol, Nat.cast_prod]

theorem cnt_le_vol (E : (Col → Dig) → Prop) (H : Col → Finset Dig) : cnt E H ≤ vol H :=
  (Nat.cast_le.2 (card_filter_le _ _)).trans_eq (card_pi H)

theorem cnt_le_card {E : (Col → Dig) → Prop} {H : Col → Finset Dig} {T : Finset (Col → Dig)}
    (h : ∀ x, (∀ c, x c ∈ H c) → E x → x ∈ T) : cnt E H ≤ T.card := Nat.cast_le.2 (card_le_card fun x hx => by
  rw [mem_filter] at hx
  exact h x (Fintype.mem_piFinset.1 hx.1) hx.2)

theorem vol_update (H : Col → Finset Dig) (c : Col) (X : Finset Dig) :
    vol (Function.update H c X) = X.card * ∏ i ∈ univ.erase c, ((H i).card : ℝ) := by
  rw [vol, ← mul_prod_erase _ _ (mem_univ c), Function.update_self]
  exact congrArg _ (prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])

/-- A product is cut along the first column that misses its set, and the digit there. -/
theorem split (E : (Col → Dig) → Prop) (H A : Col → Finset Dig) {a β β' : ℝ} (a0 : 0 < a) (a1 : a < 1) (β0 : 0 ≤ β)
    (hβ : β' ≤ (1 - a) * (Fintype.card Dig : ℝ) ^ (-a) * β)
    (fit : cnt E (fun c => H c ∩ A c) ≤ β * vol (fun c => H c ∩ A c) ^ (1 - a))
    (miss : ∀ L : Col → Finset Dig, (∀ c, L c ⊆ H c) → (∃ c, ∀ d ∈ L c, d ∉ A c) → cnt E L ≤ β' * vol L ^ (1 - a)) :
    cnt E H ≤ β * vol H ^ (1 - a) := by
  have all : ∀ S : Finset Col, cnt E (fun c => if c ∈ S then H c else H c ∩ A c) ≤
      β * vol (fun c => if c ∈ S then H c else H c ∩ A c) ^ (1 - a) := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using fit
    | insert c S hc ih =>
      set L : Col → Finset Dig := fun i => if i ∈ insert c S then H i else H i ∩ A i
      have sub : ∀ i, L i ⊆ H i := fun i => by simp only [L]; split_ifs; exacts [Subset.refl _, inter_subset_left]
      have e0 : (fun i => if i ∈ S then H i else H i ∩ A i) = Function.update L c (H c ∩ A c) := funext fun i => by
        by_cases e : i = c
        · subst e; simp [hc]
        · simp [L, e]
      have e1 : L = Function.update L c (H c) := by
        rw [eq_comm, Function.update_eq_self_iff]; simp [L]
      rw [e0, vol_update] at ih
      set R := ∏ i ∈ univ.erase c, ((L i).card : ℝ)
      have R0 : 0 ≤ R := prod_nonneg fun _ _ => Nat.cast_nonneg _
      have cut : cnt E L ≤ cnt E (Function.update L c (H c ∩ A c)) + ∑ d ∈ H c \ A c, cnt E (Function.update L c {d}) := by
        unfold cnt
        rw [← Nat.cast_sum, ← Nat.cast_add, Nat.cast_le]
        refine (card_le_card fun x hx => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
        simp only [mem_filter, mem_union, mem_biUnion, Fintype.mem_piFinset, mem_sdiff] at hx ⊢
        have up : ∀ X : Finset Dig, x c ∈ X → ∀ i, x i ∈ Function.update L c X i := fun X hX i => by
          by_cases e : i = c
          · subst e; rwa [Function.update_self]
          · rw [Function.update_of_ne e]; exact hx.1 i
        by_cases hA : x c ∈ A c
        · exact .inl ⟨up _ (mem_inter.2 ⟨sub c (hx.1 c), hA⟩), hx.2⟩
        · exact .inr ⟨x c, ⟨sub c (hx.1 c), hA⟩, up _ (mem_singleton_self _), hx.2⟩
      have each : ∑ d ∈ H c \ A c, cnt E (Function.update L c {d}) ≤ (H c \ A c).card • (β' * R ^ (1 - a)) :=
        sum_le_card_nsmul _ _ _ fun d hd => by
          have := miss (Function.update L c {d}) (fun i => by
            by_cases e : i = c
            · subst e; rw [Function.update_self, singleton_subset_iff]; exact (mem_sdiff.1 hd).1
            · rw [Function.update_of_ne e]; exact sub i) ⟨c, fun d' hd' => by
            rw [Function.update_self, mem_singleton] at hd'
            rw [hd']; exact (mem_sdiff.1 hd).2⟩
          rwa [vol_update, card_singleton, Nat.cast_one, one_mul] at this
      have count : ((H c \ A c).card : ℝ) = (H c).card - (H c ∩ A c).card := by
        rw [eq_sub_iff_add_eq, ← Nat.cast_add, card_sdiff_add_card_inter]
      have le : ((H c ∩ A c).card : ℝ) ≤ (H c).card := Nat.cast_le.2 (card_le_card inter_subset_left)
      have con := mul_le_mul_of_nonneg_right (concave a0 a1 (Nat.cast_nonneg _) le (Nat.cast_le.2 (card_le_univ (H c))))
        (mul_nonneg β0 (Real.rpow_nonneg R0 (1 - a)))
      have step := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβ (Real.rpow_nonneg R0 (1 - a))) (sub_nonneg.2 le)
      have e2 : vol L = (H c).card * R := by conv_lhs => rw [e1, vol_update]
      rw [nsmul_eq_mul, count] at each
      rw [Real.mul_rpow (Nat.cast_nonneg _) R0] at ih
      rw [e2, Real.mul_rpow (Nat.cast_nonneg _) R0]
      nlinarith
  simpa using all univ

end

/-- The factor while `r` more failures end the tests. -/
def factorAt (κ W : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => (r + 2) / κ ^ r * W

theorem factorAt_spec {κ W : ℝ} (κ0 : 0 < κ) (κ1 : κ ≤ 1) (W0 : 0 ≤ W) (r : ℕ) :
    0 ≤ factorAt κ W r ∧ W + factorAt κ W r ≤ factorAt κ W (r + 1) ∧ factorAt κ W r ≤ κ * factorAt κ W (r + 1) := by
  cases r with
  | zero => simp only [factorAt]; norm_num; exact ⟨by linarith, by positivity⟩
  | succ j =>
    have p0 : 0 < κ ^ j := pow_pos κ0 j
    have p1 : κ ^ j ≤ 1 := pow_le_one₀ κ0.le κ1
    have e : κ * (((j + 1 : ℕ) + 2 : ℝ) / κ ^ (j + 1) * W) = (j + 3) / κ ^ j * W := by push_cast; field_simp; ring
    have l1 : W ≤ 1 / κ ^ j * W := le_mul_of_one_le_left W0 ((one_le_div p0).2 p1)
    have l2 : W + (j + 2) / κ ^ j * W ≤ (j + 3) / κ ^ j * W := by
      rw [show ((j : ℝ) + 3) / κ ^ j * W = 1 / κ ^ j * W + (j + 2) / κ ^ j * W by ring]; linarith
    have l3 : κ * (((j + 1 : ℕ) + 2 : ℝ) / κ ^ (j + 1) * W) ≤ ((j + 1 : ℕ) + 2 : ℝ) / κ ^ (j + 1) * W :=
      mul_le_of_le_one_left (by positivity) κ1
    simp only [factorAt]
    exact ⟨by positivity, by linarith, by linarith⟩

variable (F : ℕ) (plan : List Bool → Message Unit)

theorem Lossy.frozen (Δ : Column → Digit) {s : Lossy} (h : s.stop ∨ F < s.verdicts.count false) (n : ℕ) :
    (Lossy.step F plan Δ)^[n] s = s := Function.iterate_fixed (show Lossy.step F plan Δ s = s from if_pos h) n

theorem Lossy.cases (Δ : Column → Digit) {s : Lossy} (h : ¬ (s.stop ∨ F < s.verdicts.count false)) :
    let m := plan s.verdicts
    let G := fun c => s.G c ∩ m.column c
    ((∀ c, Δ c ∈ m.column c) ∧ Lossy.step F plan Δ s = ⟨s.verdicts, s.G, s.abort, True⟩) ∨
    (((∀ c, Δ c ∈ m.column c) ∧ ∀ C ∈ m.claims, Δ ∈ C) ∧ Lossy.step F plan Δ s = ⟨true :: s.verdicts, G,
      s.abort ∨ ∏ c, (G c).card ≤ 2 ^ 120 ∨ ∃ C ∈ m.claims, (Fintype.piFinset G ∩ C).card ≤ 2 ^ 120, False⟩) ∨
    (((∀ c, Δ c ∈ m.column c) → ∃ C ∈ m.claims, Δ ∉ C ∧ ((Fintype.piFinset G ∩ C).card ≤ 2 ^ 120 ∨ Fintype.piFinset G ⊆ C)) ∧
      Lossy.step F plan Δ s = ⟨false :: s.verdicts, s.G, s.abort, False⟩) := by
  intro m G
  unfold Lossy.step
  dsimp only
  rw [if_neg h]
  split_ifs with h1 h2
  · exact .inl ⟨h1.1, rfl⟩
  · exact .inr (.inl ⟨h2, rfl⟩)
  · refine .inr (.inr ⟨fun fit => ?_, rfl⟩)
    obtain ⟨C, hC⟩ := not_forall.1 fun h => h2 ⟨fit, h⟩
    obtain ⟨hC, no⟩ := Classical.not_imp.1 hC
    exact ⟨C, hC, no, by_contra fun hn => h1 ⟨fit, C, hC, not_le.1 (not_or.1 hn).1, (not_or.1 hn).2⟩⟩

theorem Lossy.stays (Δ : Column → Digit) {s : Lossy} (h : s.abort) : (Lossy.step F plan Δ s).abort := by
  by_cases fr : s.stop ∨ F < s.verdicts.count false
  · rwa [show Lossy.step F plan Δ s = s from if_pos fr]
  · rcases Lossy.cases F plan Δ fr with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    exacts [h, .inl h, h]

theorem Lossy.count {a : ℝ} (a0 : 0 < a) (a1 : a < 1) (n : ℕ) : ∀ (s : Lossy) (H : Column → Finset Digit) (r : ℕ),
    F < s.verdicts.count false + r → (∀ c, H c ⊆ s.G c) → ¬ s.abort →
    cnt (fun Δ => ((Lossy.step F plan Δ)^[n] s).abort) H ≤
      factorAt ((1 - a) * (Fintype.card Digit : ℝ) ^ (-a)) (((2 ^ 120 : ℕ) : ℝ) ^ a) r * vol H ^ (1 - a) := by
  have N1 : (1 : ℝ) ≤ Fintype.card Digit := by exact_mod_cast Fintype.card_pos
  have spec := factorAt_spec (κ := (1 - a) * (Fintype.card Digit : ℝ) ^ (-a)) (W := ((2 ^ 120 : ℕ) : ℝ) ^ a)
    (mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _))
    (mul_le_one₀ (by linarith) (Real.rpow_nonneg (by linarith) _) (Real.rpow_le_one_of_one_le_of_nonpos N1 (by linarith)))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set β := factorAt ((1 - a) * (Fintype.card Digit : ℝ) ^ (-a)) (((2 ^ 120 : ℕ) : ℝ) ^ a)
  have pow0 : ∀ H : Column → Finset Digit, 0 ≤ vol H ^ (1 - a) := fun H => Real.rpow_nonneg (vol_nonneg H) _
  induction n with
  | zero => exact fun s H r _ _ na => (cnt_never fun _ => na).trans_le (mul_nonneg (spec r).1 (pow0 H))
  | succ n ih =>
    intro s H r hr hH na
    by_cases fr : s.stop ∨ F < s.verdicts.count false
    · exact (cnt_never fun Δ => by rwa [Lossy.frozen F plan Δ fr]).trans_le (mul_nonneg (spec r).1 (pow0 H))
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by have := (not_or.1 fr).2; omega⟩
    have stopped : ∀ Δ, ¬ ((Lossy.step F plan Δ)^[n] ⟨s.verdicts, s.G, s.abort, True⟩).abort := fun Δ => by
      rwa [Lossy.frozen F plan Δ (.inl trivial)]
    have failed := fun L hL => ih ⟨false :: s.verdicts, s.G, s.abort, False⟩ L j (by simp; omega) hL na
    have small : ∀ (E : (Column → Digit) → Prop) (L : Column → Finset Digit), cnt E L ≤ (2 ^ 120 : ℕ) →
        cnt E L ≤ ((2 ^ 120 : ℕ) : ℝ) ^ a * vol L ^ (1 - a) := fun E L h =>
      le_mixed a0 a1 (Nat.cast_nonneg _) (cnt_le_vol E L) h
    simp only [Function.iterate_succ_apply]
    by_cases few : ∃ C ∈ (plan s.verdicts).claims,
        ((Fintype.piFinset fun c => s.G c ∩ (plan s.verdicts).column c) ∩ C).card ≤ 2 ^ 120
    · obtain ⟨C, hC, few⟩ := few
      refine (cnt_mono (E' := fun Δ => Δ ∈ (Fintype.piFinset fun c => s.G c ∩ (plan s.verdicts).column c) ∩ C ∨
        ((Lossy.step F plan Δ)^[n] ⟨false :: s.verdicts, s.G, s.abort, False⟩).abort) fun Δ hΔ h => ?_).trans
        ((cnt_or _ _ _).trans ?_)
      · rcases Lossy.cases F plan Δ fr with ⟨-, e⟩ | ⟨p, -⟩ | ⟨-, e⟩
        · rw [e] at h; exact absurd h (stopped Δ)
        · exact .inl (mem_inter.2 ⟨Fintype.mem_piFinset.2 fun c => mem_inter.2 ⟨hH c (hΔ c), p.1 c⟩, p.2 C hC⟩)
        · rw [e] at h; exact .inr h
      · have h1 := small _ H ((cnt_le_card (H := H) fun _ _ h => h).trans (Nat.cast_le.2 few))
        have h2 := failed H hH
        have h3 := mul_le_mul_of_nonneg_right (spec j).2.1 (pow0 H)
        linarith
    refine split _ H (plan s.verdicts).column a0 a1 (spec _).1 (spec j).2.2 ?_ fun L hL ⟨c, hc⟩ => ?_
    · have inG : ∀ c, H c ∩ (plan s.verdicts).column c ⊆ s.G c ∩ (plan s.verdicts).column c := fun c =>
        inter_subset_inter_right (hH c)
      by_cases thin : ∏ c, (s.G c ∩ (plan s.verdicts).column c).card ≤ 2 ^ 120
      · refine (small _ _ ((cnt_le_card (T := Fintype.piFinset fun c => s.G c ∩ (plan s.verdicts).column c) fun x hx _ =>
          Fintype.mem_piFinset.2 fun c => inG c (hx c)).trans (by rw [Fintype.card_piFinset]; exact Nat.cast_le.2 thin))).trans
          (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (spec j).1).trans (spec j).2.1) (pow0 _))
      refine le_trans (cnt_mono fun Δ hΔ h => ?_) (ih ⟨true :: s.verdicts, fun c => s.G c ∩ (plan s.verdicts).column c,
        s.abort ∨ ∏ c, (s.G c ∩ (plan s.verdicts).column c).card ≤ 2 ^ 120 ∨ ∃ C ∈ (plan s.verdicts).claims,
          ((Fintype.piFinset fun c => s.G c ∩ (plan s.verdicts).column c) ∩ C).card ≤ 2 ^ 120, False⟩ _ (j + 1)
        (by simpa using hr) inG fun h => h.elim na fun h => h.elim thin few)
      rcases Lossy.cases F plan Δ fr with ⟨-, e⟩ | ⟨-, e⟩ | ⟨p, -⟩
      · rw [e] at h; exact absurd h (stopped Δ)
      · rwa [e] at h
      · obtain ⟨C, hC, no, h | h⟩ := p fun c => (mem_inter.1 (hΔ c)).2
        · exact absurd ⟨C, hC, h⟩ few
        · exact absurd (h (Fintype.mem_piFinset.2 fun c => inG c (hΔ c))) no
    · refine le_trans (cnt_mono fun Δ hΔ h => ?_) (failed L fun i => (hL i).trans (hH i))
      rcases Lossy.cases F plan Δ fr with ⟨p, -⟩ | ⟨p, -⟩ | ⟨-, e⟩
      · exact absurd (p c) (hc _ (hΔ c))
      · exact absurd (p.1 c) (hc _ (hΔ c))
      · rwa [e] at h

theorem chance_eq_cnt {Col Dig : Type} [Fintype Col] [DecidableEq Col] [Fintype Dig] (E : (Col → Dig) → Prop) :
    chance E = cnt E (fun _ => univ) / (Fintype.card Dig : ℝ) ^ Fintype.card Col := by
  rw [chance, cnt, Fintype.piFinset_univ, Fintype.card_fun, Nat.cast_pow]

theorem void_from_eight (F : ℕ) (hF : 8 ≤ F) (a : ℝ) (a0 : 0 < a) (a1 : a < 1) : 1 < lostBound F a := by
  have hF' : (8 : ℝ) ≤ F := by exact_mod_cast hF
  have p : 0 < 1 - a := by linarith
  have l2 := Real.log_two_lt_d9
  have l2' := Real.log_two_gt_d9
  have h1 : (1 - a) ^ F ≤ Real.exp (-(a * F)) := by
    calc (1 - a) ^ F ≤ (Real.exp (-a)) ^ F := pow_le_pow_left₀ p.le (by linarith [Real.add_one_le_exp (-a)]) F
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : (2 : ℝ) ^ (-a * (100 - 11 * F)) = Real.exp (Real.log 2 * (-a * (100 - 11 * F))) := Real.rpow_def_of_pos two_pos _
  have h3 : Real.exp (-1) ≤ Real.exp (a * F + Real.log 2 * (-a * (100 - 11 * F))) := Real.exp_le_exp.2 (by
    have : -1 ≤ (F : ℝ) + Real.log 2 * (-(100 - 11 * F)) := by nlinarith
    nlinarith)
  have h4 : (1 : ℝ) / 10 < Real.exp (-1) := by
    have := Real.exp_neg_one_gt_d9; linarith
  have h5 : 0 < (1 - a) ^ F := pow_pos p F
  rw [lostBound, h2, div_mul_eq_mul_div, lt_div_iff₀ h5, one_mul]
  have h6 : Real.exp (-(a * F)) * Real.exp (a * F + Real.log 2 * (-a * (100 - 11 * F))) =
      Real.exp (Real.log 2 * (-a * (100 - 11 * F))) := by rw [← Real.exp_add]; congr 1; ring
  have h7 := Real.exp_pos (-(a * F))
  rw [← h6]
  set X := Real.exp (a * F + Real.log 2 * (-a * (100 - 11 * F)))
  set Y := Real.exp (-(a * F))
  have h8 : 1 < ((F : ℝ) + 2) * X := by nlinarith
  calc (1 - a) ^ F ≤ Y := h1
    _ < Y * (((F : ℝ) + 2) * X) := lt_mul_of_one_lt_right h7 h8
    _ = _ := by ring

set_option exponentiation.threshold 600 in
theorem lostClaim : LostClaim := by
  refine ⟨fun F a plan a0 a1 => ?_, ⟨61 / 62, by norm_num, by norm_num, ?_⟩, ⟨26 / 27, by norm_num, by norm_num, ?_⟩,
    fun F a hF => void_from_eight F hF a⟩
  · have : ∀ Δ : Column → Digit, ∃ n, (∃ t, ((Lossy.step F plan Δ)^[t] Lossy.start).abort) →
        ((Lossy.step F plan Δ)^[n] Lossy.start).abort := fun Δ => by
      by_cases e : ∃ t, ((Lossy.step F plan Δ)^[t] Lossy.start).abort
      · exact ⟨e.choose, fun _ => e.choose_spec⟩
      · exact ⟨0, fun e' => absurd e' e⟩
    choose n hn using this
    obtain ⟨N, hN⟩ := Finite.exists_le n
    have later : ∀ Δ t k, ((Lossy.step F plan Δ)^[t] Lossy.start).abort → ((Lossy.step F plan Δ)^[k + t] Lossy.start).abort :=
      fun Δ t k h => by
        induction k with
        | zero => rwa [Nat.zero_add]
        | succ k ih => rw [Nat.succ_add, Function.iterate_succ_apply']; exact Lossy.stays F plan Δ ih
    have bound := Lossy.count F plan a0 a1 N Lossy.start (fun _ => univ) (F + 1) (by simp [Lossy.start])
      (fun _ => Subset.refl _) id
    rw [chance_eq_cnt, div_le_iff₀ (by positivity)]
    refine (cnt_mono fun Δ _ h => ?_).trans (bound.trans_eq ?_)
    · have := later Δ _ (N - n Δ) (hn Δ h)
      rwa [Nat.sub_add_cancel (hN Δ)] at this
    · have e1 : (Fintype.card Digit : ℝ) = 2 ^ (11 : ℝ) := by rw [Fintype.card_fin]; norm_num
      have e2 : vol (fun _ : Column => (univ : Finset Digit)) = 2 ^ (220 : ℝ) := by
        rw [vol, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]; norm_num
      have e3 : ((2 ^ 120 : ℕ) : ℝ) = 2 ^ (120 : ℝ) := by norm_num
      have e4 : ((2 : ℝ) ^ (11 : ℝ)) ^ Fintype.card Column = 2 ^ (220 : ℝ) := by rw [Fintype.card_fin]; norm_num
      rw [factorAt, lostBound, e1, e2, e3, e4, mul_pow, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le, ← div_div, div_eq_mul_inv _ ((2 : ℝ) ^ _),
        ← Real.rpow_neg two_pos.le, mul_assoc, mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        mul_assoc _ ((2 : ℝ) ^ _) ((2 : ℝ) ^ _), ← Real.rpow_add two_pos]
      congr 2
      ring
  · have : (186 : ℝ) ≤ 2 ^ (469 / 62 : ℝ) := le_rpow 62 469 (by norm_num) (by norm_num) (by norm_num)
    rw [lostBound, show (-80 : ℝ) = 469 / 62 + -(61 / 62) * (100 - 11 * (1 : ℕ)) by norm_num, Real.rpow_add two_pos]
    exact mul_le_mul_of_nonneg_right (by norm_num; linarith) (by positivity)
  · have : (2916 : ℝ) ≤ 2 ^ (518 / 45 : ℝ) := le_rpow 45 518 (by norm_num) (by norm_num) (by norm_num)
    rw [lostBound, show (-63.6 : ℝ) = 518 / 45 + -(26 / 27) * (100 - 11 * (2 : ℕ)) by norm_num, Real.rpow_add two_pos]
    exact mul_le_mul_of_nonneg_right (by norm_num; linarith) (by positivity)

end Glaze.Samples

end
