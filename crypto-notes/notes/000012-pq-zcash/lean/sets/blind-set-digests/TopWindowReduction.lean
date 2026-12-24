import Mathlib
/-! Reducedness at openings from top windows. Words are numbers; S = 2^(bits - s); top window = y / S. -/
open Finset
namespace BlindSetDigests.TopWindowReduced
variable {U K T I : Type*}

theorem top_reduced (q S y : ℕ) (h : y / S < q / S) : y < q := by
  by_contra hn
  exact absurd (Nat.div_le_div_right (c := S) (not_lt.mp hn)) (not_le.mpr h)

/-- table of weighted strings over Z: cell (a, c) -/
def lam {J : Type*} (win : T → (K → ℕ) → ℕ) (s : Finset J) (m : J → ℤ) (str : J → K → ℕ)
    (a : T) (c : ℕ) : ℤ := ∑ j ∈ s, if win a (str j) = c then m j else 0

/-- used = the words that meet a window. Hypothesis htop: the top window of each used word
is one of the windows of win. Slots: any strings y, congruent word by word to tau(x_i) mod q. -/
theorem reduced_at_openings (q S : ℕ) (win : T → (K → ℕ) → ℕ) (used : K → Prop)
    (hdep : ∀ a y y', (∀ k, used k → y k = y' k) → win a y = win a y')
    (htop : ∀ k, used k → ∃ a, ∀ y, win a y = y k / S)
    (tau : U → K → ℕ) (hred : ∀ x k, tau x k < q)
    (sU : Finset U) (m : U → ℤ) (hadm : ∀ x ∈ sU, m x ≠ 0 → ∀ k, used k → tau x k / S < q / S)
    (sI : Finset I) (mi : I → ℤ) (hmi : ∀ i ∈ sI, 0 ≤ mi i) (xs : I → U) (y : I → K → ℕ)
    (hy : ∀ i ∈ sI, ∀ k, y i k ≡ tau (xs i) k [MOD q])
    (heq : lam win sI mi y = lam win sU m tau) :
    (∀ i ∈ sI, mi i ≠ 0 → ∀ k, used k → y i k = tau (xs i) k ∧ tau (xs i) k / S < q / S) ∧
      lam win sI mi (fun i => tau (xs i)) = lam win sU m tau := by
  have h1 : ∀ i ∈ sI, mi i ≠ 0 → ∀ k, used k → y i k = tau (xs i) k ∧ tau (xs i) k / S < q / S := by
    intro i hi hne k hk
    obtain ⟨a, ha⟩ := htop k hk
    have hlt : y i k / S < q / S := by
      by_contra hn
      have e := congrFun (congrFun heq a) (y i k / S)
      have z : lam win sU m tau a (y i k / S) = 0 := by
        refine sum_eq_zero (fun x hx => ?_)
        split_ifs with hc
        · by_contra hm
          have := hadm x hx hm k hk
          rw [ha] at hc; omega
        · rfl
      rw [z] at e
      have := (sum_eq_zero_iff_of_nonneg (fun j hj => by
        split_ifs
        · exact hmi j hj
        · exact le_rfl)).mp e i hi
      simp only [ha, ite_true] at this
      exact hne this
    have e := (hy i hi k).eq_of_lt_of_lt (top_reduced q S _ hlt) (hred _ k)
    exact ⟨e, e ▸ hlt⟩
  refine ⟨h1, ?_⟩
  rw [← heq]
  funext a c
  refine sum_congr rfl (fun i hi => ?_)
  by_cases h0 : mi i = 0
  · simp [h0]
  · rw [hdep a (y i) (tau (xs i)) (fun k hk => (h1 i hi h0 k hk).1)]

/-- the slot table of reduced strings is the table of the listed multiset (x_i compared in U) -/
theorem push [DecidableEq U] (win : T → (K → ℕ) → ℕ) (tau : U → K → ℕ) (sI : Finset I) (mi : I → ℤ)
    (xs : I → U) (sU : Finset U) (h : ∀ i ∈ sI, xs i ∈ sU) :
    lam win sI mi (fun i => tau (xs i)) =
      lam win sU (fun x => ∑ i ∈ sI with xs i = x, mi i) tau := by
  funext a c
  unfold lam
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs with hc
  · exact sum_congr rfl (fun i hi => by simp [(mem_filter.mp hi).2, hc])
  · exact sum_eq_zero (fun i hi => by simp [(mem_filter.mp hi).2, hc])

/-- masses only: each table column has the list's mass, for ANY strings -/
theorem mass {J : Type*} (win : T → (K → ℕ) → ℕ) (Cn : ℕ) (s : Finset J) (m : J → ℤ) (str : J → K → ℕ)
    (a : T) (h : ∀ j ∈ s, win a (str j) < Cn) : ∑ c ∈ range Cn, lam win s m str a c = ∑ j ∈ s, m j := by
  unfold lam
  rw [sum_comm]
  exact sum_congr rfl (fun j hj => by simp [h j hj])

/-- q = 2^32 - 2^20 + 1, s = 16: only the word q - 1 is barred -/
theorem inst (y : ℕ) (h : y < 2 ^ 32 - 2 ^ 20 + 1) :
    ¬ y / 2 ^ 16 < (2 ^ 32 - 2 ^ 20 + 1) / 2 ^ 16 ↔ y = 2 ^ 32 - 2 ^ 20 := by omega

/-- htop cannot be dropped: q = 3, 2-bit word, s = 1, win has the LOW window only. Elements 0, 1
are admitted and win separates them; the slot string 3 = 0 mod q has the table of {1}. -/
theorem top_needed :
    let win : Unit → (Unit → ℕ) → ℕ := fun _ y => y () % 2
    let tau : Fin 2 → Unit → ℕ := fun x _ => x
    (∀ x k, tau x k < 3 ∧ tau x k / 2 < 3 / 2) ∧ (3 ≡ tau 0 () [MOD 3]) ∧
    lam win {()} (fun _ => 1) (fun _ _ => 3) = lam win {1} (fun _ => 1) tau ∧
    lam win {()} (fun _ => 1) (fun _ => tau 0) ≠ lam win {1} (fun _ => 1) tau := by
  refine ⟨fun x _ => by fin_cases x <;> simp, by decide, ?_, fun h => ?_⟩
  · funext a c; simp only [lam, sum_singleton]; rfl
  · have := congrFun (congrFun h ()) 0; simp only [lam, sum_singleton] at this; exact absurd this (by decide)

/-- lam is additive in the weights -/
theorem lam_split {J : Type*} (win : T → (K → ℕ) → ℕ) (s : Finset J) (m f g : J → ℤ)
    (str : J → K → ℕ) (a : T) (c : ℕ) (h : ∀ j ∈ s, m j = f j - g j) :
    lam win s m str a c = lam win s f str a c - lam win s g str a c := by
  unfold lam
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun j hj => ?_)
  split_ifs
  · exact h j hj
  · simp

/-- nonnegative weights give nonnegative tables -/
theorem lam_nonneg {J : Type*} (win : T → (K → ℕ) → ℕ) (s : Finset J) (m : J → ℤ)
    (str : J → K → ℕ) (a : T) (c : ℕ) (h : ∀ j ∈ s, 0 ≤ m j) : 0 ≤ lam win s m str a c := by
  unfold lam
  refine sum_nonneg (fun j hj => ?_)
  split_ifs
  · exact h j hj
  · exact le_rfl

/-- cells at or beyond Cn are empty -/
theorem lam_out {J : Type*} (win : T → (K → ℕ) → ℕ) (Cn : ℕ) (s : Finset J) (m : J → ℤ)
    (str : J → K → ℕ) (hwin : ∀ a, ∀ j ∈ s, win a (str j) < Cn) (a : T) (c : ℕ) (hc : ¬ c < Cn) :
    lam win s m str a c = 0 := by
  unfold lam
  exact sum_eq_zero (fun j hj => if_neg (by have := hwin a j hj; omega))

/-- two nonnegative columns of equal mass P differ by at most P, with squared norm at most 2P² -/
theorem pair_bound {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (P : ℤ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hfs : ∑ i ∈ s, f i = P) (hgs : ∑ i ∈ s, g i = P) :
    (∀ i ∈ s, |f i - g i| ≤ P) ∧ ∑ i ∈ s, (f i - g i) ^ 2 ≤ 2 * P ^ 2 := by
  have hfP : ∀ i ∈ s, f i ≤ P := fun i hi => by rw [← hfs]; exact single_le_sum hf hi
  have hgP : ∀ i ∈ s, g i ≤ P := fun i hi => by rw [← hgs]; exact single_le_sum hg hi
  refine ⟨fun i hi => abs_le.mpr ⟨by linarith [hf i hi, hgP i hi], by linarith [hfP i hi, hg i hi]⟩, ?_⟩
  calc ∑ i ∈ s, (f i - g i) ^ 2 ≤ ∑ i ∈ s, (f i + g i) * P :=
        sum_le_sum (fun i hi => by
          nlinarith [mul_nonneg (hf i hi) (sub_nonneg.2 (hfP i hi)),
            mul_nonneg (hg i hi) (sub_nonneg.2 (hgP i hi)), mul_nonneg (hf i hi) (hg i hi)])
    _ = 2 * P ^ 2 := by rw [← sum_mul, sum_add_distrib, hfs, hgs]; ring

/-- the difference vector v (a, c): slot tables minus the tables of m -/
def vdiff (win : T → (K → ℕ) → ℕ) (Cn : ℕ) (sI : Finset I) (mi : I → ℤ) (y : I → K → ℕ)
    (sU : Finset U) (m : U → ℤ) (tau : U → K → ℕ) (p : T × Fin Cn) : ℤ :=
  lam win sI mi y p.1 p.2 - lam win sU m tau p.1 p.2

/-- for any slot strings, |v p| ≤ n and ∑ v² ≤ 2 |T| n² -/
theorem vdiff_bounds [Fintype T] (win : T → (K → ℕ) → ℕ) (Cn n : ℕ)
    (sU : Finset U) (m : U → ℤ) (tau : U → K → ℕ) (hpos : ∑ x ∈ sU, max (m x) 0 ≤ n)
    (sI : Finset I) (mi : I → ℤ) (hmi : ∀ i ∈ sI, 0 ≤ mi i)
    (hsum : ∑ i ∈ sI, mi i = ∑ x ∈ sU, m x) (y : I → K → ℕ)
    (hwinI : ∀ a, ∀ i ∈ sI, win a (y i) < Cn) (hwinU : ∀ a, ∀ x ∈ sU, win a (tau x) < Cn) :
    (∀ p, |vdiff win Cn sI mi y sU m tau p| ≤ n) ∧
      ∑ p, vdiff win Cn sI mi y sU m tau p ^ 2 ≤ 2 * (Fintype.card T : ℤ) * (n : ℤ) ^ 2 := by
  have hsplit : ∀ x, m x = max (m x) 0 - max (-m x) 0 := by
    intro x
    rcases le_total 0 (m x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  have hmass : ∑ x ∈ sU, m x = ∑ x ∈ sU, max (m x) 0 - ∑ x ∈ sU, max (-m x) 0 := by
    rw [← sum_sub_distrib]; exact sum_congr rfl (fun x _ => hsplit x)
  have hv : ∀ a (c : ℕ), lam win sI mi y a c - lam win sU m tau a c =
      lam win sI mi y a c + lam win sU (fun x => max (-m x) 0) tau a c
        - lam win sU (fun x => max (m x) 0) tau a c := by
    intro a c
    rw [lam_split win sU m (fun x => max (m x) 0) (fun x => max (-m x) 0) tau a c
      (fun x _ => hsplit x)]
    ring
  have h0 : 0 ≤ ∑ x ∈ sU, max (m x) 0 := sum_nonneg (fun x _ => le_max_right _ _)
  have col : ∀ a, (∀ c ∈ range Cn, |lam win sI mi y a c + lam win sU (fun x => max (-m x) 0) tau a c
        - lam win sU (fun x => max (m x) 0) tau a c| ≤ ∑ x ∈ sU, max (m x) 0) ∧
      ∑ c ∈ range Cn, (lam win sI mi y a c + lam win sU (fun x => max (-m x) 0) tau a c
        - lam win sU (fun x => max (m x) 0) tau a c) ^ 2 ≤ 2 * (∑ x ∈ sU, max (m x) 0) ^ 2 := by
    intro a
    have h1 : ∑ c ∈ range Cn, (lam win sI mi y a c + lam win sU (fun x => max (-m x) 0) tau a c)
        = ∑ x ∈ sU, max (m x) 0 := by
      rw [sum_add_distrib, mass win Cn sI mi y a (hwinI a),
        mass win Cn sU (fun x => max (-m x) 0) tau a (hwinU a), hsum, hmass]
      ring
    have h2 : ∑ c ∈ range Cn, lam win sU (fun x => max (m x) 0) tau a c = ∑ x ∈ sU, max (m x) 0 :=
      mass win Cn sU _ tau a (hwinU a)
    exact pair_bound (range Cn)
      (fun c => lam win sI mi y a c + lam win sU (fun x => max (-m x) 0) tau a c)
      (fun c => lam win sU (fun x => max (m x) 0) tau a c) _
      (fun c _ => add_nonneg (lam_nonneg win sI mi y a c hmi)
        (lam_nonneg win sU _ tau a c (fun x _ => le_max_right _ _)))
      (fun c _ => lam_nonneg win sU _ tau a c (fun x _ => le_max_right _ _)) h1 h2
  refine ⟨fun p => ?_, ?_⟩
  · unfold vdiff
    rw [hv p.1 p.2]
    exact ((col p.1).1 p.2 (mem_range.mpr p.2.2)).trans hpos
  · rw [Fintype.sum_prod_type]
    have hcol : ∀ a, ∑ c : Fin Cn, vdiff win Cn sI mi y sU m tau (a, c) ^ 2 ≤ 2 * (n : ℤ) ^ 2 := by
      intro a
      calc ∑ c : Fin Cn, vdiff win Cn sI mi y sU m tau (a, c) ^ 2
          = ∑ c ∈ range Cn, (lam win sI mi y a c - lam win sU m tau a c) ^ 2 :=
            Fin.sum_univ_eq_sum_range (fun c => (lam win sI mi y a c - lam win sU m tau a c) ^ 2) Cn
        _ = ∑ c ∈ range Cn, (lam win sI mi y a c + lam win sU (fun x => max (-m x) 0) tau a c
              - lam win sU (fun x => max (m x) 0) tau a c) ^ 2 :=
            sum_congr rfl (fun c _ => by rw [hv a c])
        _ ≤ 2 * (∑ x ∈ sU, max (m x) 0) ^ 2 := (col a).2
        _ ≤ 2 * (n : ℤ) ^ 2 := by nlinarith
    calc ∑ a, ∑ c : Fin Cn, vdiff win Cn sI mi y sU m tau (a, c) ^ 2
        ≤ ∑ _a : T, 2 * (n : ℤ) ^ 2 := sum_le_sum (fun a _ => hcol a)
      _ = 2 * (Fintype.card T : ℤ) * (n : ℤ) ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- if B maps slot tables and tables of m alike, the tables are equal or v is a short nonzero
kernel vector of B mod q -/
theorem slots_or_sis [Fintype T] {R : Type*} (q : ℕ) (win : T → (K → ℕ) → ℕ) (Cn n : ℕ)
    (hq : n < q)
    (sU : Finset U) (m : U → ℤ) (tau : U → K → ℕ) (hpos : ∑ x ∈ sU, max (m x) 0 ≤ n)
    (sI : Finset I) (mi : I → ℤ) (hmi : ∀ i ∈ sI, 0 ≤ mi i)
    (hsum : ∑ i ∈ sI, mi i = ∑ x ∈ sU, m x) (y : I → K → ℕ)
    (hwinI : ∀ a, ∀ i ∈ sI, win a (y i) < Cn) (hwinU : ∀ a, ∀ x ∈ sU, win a (tau x) < Cn)
    (B : Matrix R (T × Fin Cn) (ZMod q))
    (hB : B.mulVec (fun p => (lam win sI mi y p.1 p.2 : ZMod q)) =
      B.mulVec (fun p => (lam win sU m tau p.1 p.2 : ZMod q))) :
    lam win sI mi y = lam win sU m tau ∨
      ((∃ p, (vdiff win Cn sI mi y sU m tau p : ZMod q) ≠ 0) ∧
        B.mulVec (fun p => (vdiff win Cn sI mi y sU m tau p : ZMod q)) = 0 ∧
        ∑ p, vdiff win Cn sI mi y sU m tau p ^ 2 ≤ 2 * (Fintype.card T : ℤ) * (n : ℤ) ^ 2) := by
  obtain ⟨hb, hs⟩ := vdiff_bounds win Cn n sU m tau hpos sI mi hmi hsum y hwinI hwinU
  by_cases h0 : ∀ p, vdiff win Cn sI mi y sU m tau p = 0
  · left
    funext a c
    by_cases hc : c < Cn
    · have e := h0 (a, ⟨c, hc⟩)
      unfold vdiff at e
      exact sub_eq_zero.mp e
    · rw [lam_out win Cn sI mi y hwinI a c hc, lam_out win Cn sU m tau hwinU a c hc]
  · right
    push_neg at h0
    obtain ⟨p, hp⟩ := h0
    refine ⟨⟨p, fun hz => hp ?_⟩, ?_, hs⟩
    · exact Int.eq_zero_of_abs_lt_dvd ((CharP.intCast_eq_zero_iff (ZMod q) q _).mp hz)
        (lt_of_le_of_lt (hb p) (by exact_mod_cast hq))
    · have hfun : (fun p => (vdiff win Cn sI mi y sU m tau p : ZMod q)) =
          (fun p : T × Fin Cn => (lam win sI mi y p.1 p.2 : ZMod q)) -
            (fun p : T × Fin Cn => (lam win sU m tau p.1 p.2 : ZMod q)) := by
        funext p
        simp only [vdiff, Pi.sub_apply, Int.cast_sub]
      rw [hfun, Matrix.mulVec_sub, hB, sub_self]

/-- Lemma 5: the conclusion of reduced_at_openings, or a short nonzero kernel vector of B mod q -/
theorem reduced_or_sis [Fintype T] {R : Type*} (q S : ℕ) (win : T → (K → ℕ) → ℕ) (used : K → Prop)
    (hdep : ∀ a y y', (∀ k, used k → y k = y' k) → win a y = win a y')
    (htop : ∀ k, used k → ∃ a, ∀ y, win a y = y k / S)
    (tau : U → K → ℕ) (hred : ∀ x k, tau x k < q)
    (sU : Finset U) (m : U → ℤ) (hadm : ∀ x ∈ sU, m x ≠ 0 → ∀ k, used k → tau x k / S < q / S)
    (sI : Finset I) (mi : I → ℤ) (hmi : ∀ i ∈ sI, 0 ≤ mi i) (xs : I → U) (y : I → K → ℕ)
    (hy : ∀ i ∈ sI, ∀ k, y i k ≡ tau (xs i) k [MOD q])
    (Cn n : ℕ) (hwinI : ∀ a, ∀ i ∈ sI, win a (y i) < Cn)
    (hwinU : ∀ a, ∀ x ∈ sU, win a (tau x) < Cn) (hq : n < q) (hpos : ∑ x ∈ sU, max (m x) 0 ≤ n)
    (hsum : ∑ i ∈ sI, mi i = ∑ x ∈ sU, m x) (B : Matrix R (T × Fin Cn) (ZMod q))
    (hB : B.mulVec (fun p => (lam win sI mi y p.1 p.2 : ZMod q)) =
      B.mulVec (fun p => (lam win sU m tau p.1 p.2 : ZMod q))) :
    ((∀ i ∈ sI, mi i ≠ 0 → ∀ k, used k → y i k = tau (xs i) k ∧ tau (xs i) k / S < q / S) ∧
      lam win sI mi (fun i => tau (xs i)) = lam win sU m tau) ∨
      ((∃ p, (vdiff win Cn sI mi y sU m tau p : ZMod q) ≠ 0) ∧
        B.mulVec (fun p => (vdiff win Cn sI mi y sU m tau p : ZMod q)) = 0 ∧
        ∑ p, vdiff win Cn sI mi y sU m tau p ^ 2 ≤ 2 * (Fintype.card T : ℤ) * (n : ℤ) ^ 2) := by
  rcases slots_or_sis q win Cn n hq sU m tau hpos sI mi hmi hsum y hwinI hwinU B hB with h | h
  · exact Or.inl (reduced_at_openings q S win used hdep htop tau hred sU m hadm sI mi hmi xs y hy h)
  · exact Or.inr h

/-- 64 words of 32 bits, each split into a top and a low 16-bit window -/
def win64 (a : Fin 64 × Bool) (y : Fin 64 → ℕ) : ℕ := if a.2 then y a.1 / 2 ^ 16 else y a.1 % 2 ^ 16

/-- At q = 2^32 - 2^20 + 1, S = Cn = 2^16, n = 2^13 with every word used, honest slots of an
admitted multiset m ≥ 0 of mass at most n satisfy all hypotheses of reduced_or_sis. -/
theorem reduced_instance {R : Type*} (tau : U → Fin 64 → ℕ) (htau : ∀ x k, tau x k < 2 ^ 32 - 2 ^ 20)
    (sU : Finset U) (m : U → ℤ) (hm : ∀ x ∈ sU, 0 ≤ m x) (hn : ∑ x ∈ sU, m x ≤ 2 ^ 13)
    (B : Matrix R ((Fin 64 × Bool) × Fin (2 ^ 16)) (ZMod (2 ^ 32 - 2 ^ 20 + 1))) :
    (∀ a (y y' : Fin 64 → ℕ), (∀ k, True → y k = y' k) → win64 a y = win64 a y') ∧
    (∀ k : Fin 64, True → ∃ a, ∀ y, win64 a y = y k / 2 ^ 16) ∧
    (∀ x k, tau x k < 2 ^ 32 - 2 ^ 20 + 1) ∧
    (∀ x ∈ sU, m x ≠ 0 → ∀ k, True → tau x k / 2 ^ 16 < (2 ^ 32 - 2 ^ 20 + 1) / 2 ^ 16) ∧
    (∀ i ∈ sU, 0 ≤ m i) ∧
    (∀ i ∈ sU, ∀ k, tau i k ≡ tau (id i) k [MOD 2 ^ 32 - 2 ^ 20 + 1]) ∧
    (∀ a, ∀ i ∈ sU, win64 a (tau i) < 2 ^ 16) ∧
    (∀ a, ∀ x ∈ sU, win64 a (tau x) < 2 ^ 16) ∧
    ((2 ^ 13 : ℕ) < 2 ^ 32 - 2 ^ 20 + 1) ∧
    (∑ x ∈ sU, max (m x) 0 ≤ ((2 ^ 13 : ℕ) : ℤ)) ∧
    (∑ i ∈ sU, m i = ∑ x ∈ sU, m x) ∧
    (B.mulVec (fun p => (lam win64 sU m tau p.1 p.2 : ZMod (2 ^ 32 - 2 ^ 20 + 1))) =
      B.mulVec (fun p => (lam win64 sU m tau p.1 p.2 : ZMod (2 ^ 32 - 2 ^ 20 + 1)))) := by
  have hw : ∀ a, ∀ x ∈ sU, win64 a (tau x) < 2 ^ 16 := by
    intro a x _
    have := htau x a.1
    unfold win64
    split_ifs <;> omega
  refine ⟨fun a y y' h => ?_, fun k _ => ⟨(k, true), fun y => by simp [win64]⟩,
    fun x k => by have := htau x k; omega,
    fun x _ _ k _ => by have := htau x k; omega, hm, fun i _ k => Nat.ModEq.refl _, hw, hw,
    by norm_num, ?_, rfl, rfl⟩
  · unfold win64
    rw [h a.1 trivial]
  · calc ∑ x ∈ sU, max (m x) 0 = ∑ x ∈ sU, m x :=
          sum_congr rfl (fun x hx => max_eq_left (hm x hx))
      _ ≤ ((2 ^ 13 : ℕ) : ℤ) := by push_cast; exact hn

#print axioms reduced_at_openings
#print axioms push
#print axioms mass
#print axioms inst
#print axioms top_needed
#print axioms lam_split
#print axioms lam_nonneg
#print axioms lam_out
#print axioms pair_bound
#print axioms vdiff_bounds
#print axioms slots_or_sis
#print axioms reduced_or_sis
#print axioms reduced_instance
end BlindSetDigests.TopWindowReduced
