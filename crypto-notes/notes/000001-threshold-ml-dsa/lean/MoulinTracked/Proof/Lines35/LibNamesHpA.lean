import MoulinTracked.Proof.Lines35.LibNamesAsA
import MoulinTracked.Proof.Lines35.LibNamesAsB
import MoulinTracked.Proof.Lines35.LibNamesChk1
import MoulinTracked.Proof.Lines35.LibNamesChk2
import MoulinTracked.Proof.Lines35.LibNamesChk3
import MoulinTracked.Proof.Lines35.LibNamesChk4
import MoulinTracked.Proof.Lines35.LibNamesChk5
import MoulinTracked.Proof.Lines35.LibNamesGeo
import MoulinTracked.Proof.Lines35.LibR1BL
open MoulinTracked.Proof.Signs35.Names.Tab

open Finset
open scoped BigOperators Classical Nat

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names.Tab

lemma kind3 (a : Fin PRO.H) : PRO.kindN a < 3 := Nat.lt_succ_of_le (PRO_kind a)
lemma w_eq (a : Fin PRO.H) (x : Fin 93) : PRO.lines.w a x = weightOf (PRO.kindN a) x := rfl

lemma sum_w (a : Fin PRO.H) (r : ℕ) : ∑ j : Fin 89, ((PRO.lines.w a (Fin.natAdd 4 j) : ℝ)) ^ r =
    ((∑ j ∈ range 89, weightOf (PRO.kindN a) (4 + j) ^ r : ℤ) : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => weightOf (PRO.kindN a) (4 + j) ^ r) 89]
  push_cast; rfl

theorem norm4 : Norm4 PRO.lines where
  low := rfl
  sc := by
    rw [R1.PRO_sig, show PRO.lines.h = 2 from rfl, ← Real.sqrt_mul (by norm_num),
      show (1604 * 6422 : ℝ) = 2 ^ 2 * 2575222 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  sq a := by rw [sum_w, c_sq _ (kind3 a)]; norm_num

lemma he_eq : ∀ k ≤ 53, He k 1 = he k ∧ He (k + 1) 1 = he (k + 1) := by
  intro k
  induction k with
  | zero => intro _; simp [herm_rec.1, herm_rec.2.1, c_he.1, c_he.2.1]
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨h2, ?_⟩
    rw [herm_rec.2.2, h1, h2, c_he.2.2 k (by omega)]; push_cast; ring

lemma pow_u (w : ℝ) (r : ℕ) : (w / √6422) ^ (2 * r) = w ^ (2 * r) / 6422 ^ r := by
  rw [div_pow, pow_mul √6422, Real.sq_sqrt (by norm_num)]

lemma hP (a : Fin PRO.H) (r : ℕ) (he : Even r) (hr : r ≤ 52) : ∑ x, uO PRO.lines a x ^ r ≤ (Pq r : ℝ) := by
  obtain ⟨s, rfl⟩ := he
  rw [← two_mul, Fintype.sum_option]
  simp only [uO, pow_u, ← sum_div, sum_w]
  have h := (Rat.cast_le (K := ℝ)).2 (c_P _ (kind3 a) s (by omega))
  rw [← add_div, div_le_iff₀ (by positivity)]
  push_cast at h ⊢
  exact h

lemma eok (j : ℕ) (hj : j < 27) : EOK j (fun r => (Pq r : ℝ)) (11 / √6422) (fun n => (Tab.Eq j n : ℝ)) (52 - 2 * j) := by
  refine ⟨by show (1 : ℝ) ≤ (Tab.Eq j 0 : ℝ); exact_mod_cast (c_E j hj).1, fun n hn => ?_⟩
  have h := (Rat.cast_le (K := ℝ)).2 ((c_E j hj).2 n hn)
  push_cast at h
  refine le_trans (le_of_eq (sum_congr rfl fun r hr => ?_)) h
  have hr' := mem_range.1 hr
  by_cases e : Even (r + 1)
  · obtain ⟨s, hs⟩ := e
    rw [if_pos ⟨s, hs⟩, if_pos (by omega), (he_eq (r + 1) (by omega)).1, (he_eq (r + 1) (by omega)).2,
      show (11 / √6422 : ℝ) ^ (r + 1) = (121 / 6422) ^ ((r + 1) / 2) by
        rw [hs, ← two_mul, pow_u, Nat.mul_div_cancel_left _ (by norm_num), pow_mul, div_pow]; norm_num]
    push_cast; ring
  · rw [if_neg e, if_neg fun h => e (Nat.even_iff.2 h)]; simp

lemma SQ_eq (i j k : ℕ) : SQ (Tab.Eq j) i j k = SQ' i j k := by
  refine sum_congr rfl fun n _ => ?_
  by_cases h : (n - j) % 2 = 0
  · simp only [h, and_true]
  · rw [if_neg (show ¬ (j ≤ n ∧ (k - n) % 2 = 0 ∧ (n - j) % 2 = 0) from fun h' => h h'.2.2)]
    simp [Tab.Eq, h]

lemma c_mu (i j k : ℕ) (hi : i ≤ 4) (h1 : (i + j) % 2 = 0) (h2 : 2 * j + i ≤ 52) (hk : k < 53 - i - j) :
    (24 / 25) ^ k * k ! * SQ' i j k ^ 2 / 1604 ^ k ≤ mu i j k := by
  interval_cases i
  exacts [c_mu0 j (by omega) h1 h2 k hk, c_mu1 j (by omega) h1 h2 k hk, c_mu2 j (by omega) h1 h2 k hk,
    c_mu3 j (by omega) h1 h2 k hk, c_mu4 j (by omega) h1 h2 k hk]

lemma w_le (a : Fin PRO.H) (x : Fin 93) : (PRO.lines.w a x : ℝ) ^ 2 ≤ wm x := by
  exact_mod_cast c_wm.1 _ (kind3 a) x x.2

theorem lc_mu {ρ : ℝ} (hρ : ρ ^ 2 = 24 / 25) (a : Fin PRO.H) (T : Finset (Fin 93)) {k : ℕ}
    (h1 : (cL T + cH T) % 2 = 0) (h2 : 2 * cH T + cL T ≤ 52) (hk : k < 53 - cL T - cH T) :
    lc PRO.lines ρ a T k ^ 2 ≤ (∏ x ∈ T, oL PRO.lines a x) * (mu (cL T) (cH T) k : ℝ) := by
  have h := lc_sq_le norm4 ρ a T (v := 11 / √6422) (P := fun r => (Pq r : ℝ)) (E := Tab.Eq (cH T)) (N := 52 - 2 * cH T) (k := k)
    (fun x hx => by
      obtain ⟨j, -, rfl⟩ := mem_map.1 hx
      have h144 : (wm (Fin.natAdd 4 j : Fin 93) : ℝ) ≤ 121 := by exact_mod_cast c_wm.2.1 _ (Fin.natAdd 4 j : Fin 93).2
      simp only [Function.Embedding.some_apply, uO, div_pow]
      exact div_le_div_of_nonneg_right ((w_le a _).trans (by linarith)) (sq_nonneg _))
    (fun r he hr => hP a r he (by omega)) (by rw [TH_card]; exact eok _ (by omega)) (by rw [TH_card]; omega)
  rw [TH_prod, TH_card, nL_eq, SQ_eq, hρ] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun x _ => oL_nonneg _ a x))
  have := (Rat.cast_le (K := ℝ)).2 (c_mu _ _ k (cL_le T) h1 h2 hk)
  push_cast at this
  exact this

lemma lc_empty (ρ : ℝ) (a : Fin PRO.H) (k : ℕ) : lc PRO.lines ρ a ∅ k = R1.lineC PRO.lines ρ a k := by
  have : (Fintype.card (LCoin 93) : ℝ) = 2 ^ 95 := by simp [LCoin]; norm_num
  simp only [lc, R1.lineC, chiT, prod_empty, one_mul, this]

noncomputable def dm (k : ℕ) : ℝ := √(dq k)

theorem lineLe {ρ : ℝ} (hρ : ρ ^ 2 = 24 / 25) {K : ℕ} (hK : K ≤ 52) : LineLe PRO.lines ρ K dm where
  zero := by simp [dm, c_d.1]
  le a k h1 hk := by
    refine Real.abs_le_sqrt ?_
    by_cases h : k % 2 = 0 ∧ k ≤ 12
    · obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i := ⟨k / 2, by omega⟩
      rw [lc_empty, R1.lineC_eq _ ρ a rfl rfl R1.PRO_sig (PRO_kind a) (w_eq a) _ h.2, mul_pow, div_pow,
        Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (2 * i) 2, pow_mul, hρ]
      have := (Rat.cast_le (K := ℝ)).2 (c_d.2.2.2.2.2 _ (kind3 a) i (by omega) (by omega))
      push_cast at this
      exact this
    · have := lc_mu hρ a ∅ (k := k) (by simp [cL, cH]) (by simp [cL, cH]) (by simp [cL, cH]; omega)
      simpa [cL, cH, dq, h] using this

lemma dy0 (p : ℕ × ℕ) : 0 ≤ dy p := by unfold dy; positivity
lemma pi0 (K : ℕ) (s t : Bool) : 0 ≤ piq K s t := dy0 _
lemma Hq0 (K i j : ℕ) : 0 ≤ Hq K i j := by
  unfold Hq
  split_ifs
  · norm_num
  · refine sum_nonneg fun t _ => ?_
    have := pi0 K true false; have := pi0 K true true; have := pi0 K false false
    split_ifs <;> positivity
  · exact le_rfl

lemma hfOK (h : ℕ) (hh : h < 27) : HfOK (fun s t => (piq (2 * h) s t : ℝ)) (fun i j => (Hq (2 * h) i j : ℝ)) where
  π0 s t := by exact_mod_cast pi0 _ s t
  H0 i j := by exact_mod_cast Hq0 _ i j
  one := by simp [Hq]
  low i j hi := by
    by_cases e : 2 * j + (i + 1) < 2 * h
    · exact_mod_cast c_low h hh i (by omega) j (by omega) e
    · rw [show Hq (2 * h) (i + 1) j = 0 by rw [Hq, if_neg (by omega), if_neg e]]
      have := pi0 (2 * h) true true; have := pi0 (2 * h) true false; have := Hq0 (2 * h) (i - 1) j; have := Hq0 (2 * h) i (j - 1)
      rw [Rat.cast_zero]; positivity
  high i j hi := by
    by_cases e : 2 * (j + 1) + i < 2 * h
    · exact_mod_cast c_high h hh i (by omega) j (by omega) e
    · rw [show Hq (2 * h) i (j + 1) = 0 by rw [Hq, if_neg (by omega), if_neg e]]
      have := pi0 (2 * h) false true; have := pi0 (2 * h) false false; have := Hq0 (2 * h) (i - 1) j; have := Hq0 (2 * h) i (j - 1)
      rw [Rat.cast_zero]; positivity

lemma dom {ρ : ℝ} (hρ : ρ ^ 2 = 24 / 25) (h : ℕ) (hh : h < 27) (a : Fin PRO.H) (T : Finset (Fin 93)) (hT : T.Nonempty) :
    ∑ k ∈ range (2 * h - T.card), lc PRO.lines ρ a T k ^ 2 * (zq (2 * h) : ℝ) ^ k ≤
      (Hq (2 * h) (cL T) (cH T) : ℝ) * ∏ x ∈ T, oL PRO.lines a x := by
  have hc := cL_cH T
  have p0 : 0 ≤ ∏ x ∈ T, oL PRO.lines a x := prod_nonneg fun x _ => oL_nonneg _ a x
  have r0 : 0 ≤ (Hq (2 * h) (cL T) (cH T) : ℝ) * ∏ x ∈ T, oL PRO.lines a x := mul_nonneg (by exact_mod_cast Hq0 _ _ _) p0
  by_cases e1 : T.card % 2 = 0
  · by_cases e2 : 2 * cH T + cL T < 2 * h
    · have z0 : (0 : ℝ) ≤ zq (2 * h) := by exact_mod_cast (c_dom h hh).1.le
      have hl := cL_le T
      have := (Rat.cast_le (K := ℝ)).2 ((c_dom h hh).2 (cL T) (by omega) (cH T) (by omega) (by omega)
        (by have := card_pos.2 hT; omega) e2)
      push_cast at this
      rw [hc] at this
      refine le_trans ?_ (mul_le_mul_of_nonneg_right this p0)
      rw [sum_mul]
      refine sum_le_sum fun k hk => ?_
      have := mem_range.1 hk
      exact (mul_le_mul_of_nonneg_right (lc_mu hρ a T (by omega) (by omega) (by omega)) (pow_nonneg z0 k)).trans
        (le_of_eq (by ring))
    · rwa [sum_eq_zero fun k hk => by
        rw [lc_low norm4 ρ a (by have := mem_range.1 hk; rw [TH_card]; omega)]; simp]
  · rwa [sum_eq_zero fun k _ => by rw [lc_odd _ ρ a (Nat.odd_iff.2 (by omega))]; simp]

noncomputable def oB (x : Fin 93) : ℝ := if x.val < 4 then 1 else (wm x : ℝ) / 6422

lemma oL_le (a : Fin PRO.H) (x : Fin 93) : oL PRO.lines a x ≤ oB x := by
  unfold oL oB; split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (w_le a x) (by norm_num)

lemma oB_le (x : Fin 93) : oB x ≤ (omq (cs x) : ℝ) := by
  unfold oB cs omq
  by_cases h : x.val < 4
  · simp [h]
  · have : (wm x : ℝ) ≤ 121 := by exact_mod_cast c_wm.2.1 _ x.2
    simp only [h, if_false, decide_false, Bool.false_eq_true]; push_cast
    exact div_le_div_of_nonneg_right this (by norm_num)

lemma hq (s : Bool) : ∑ x, (if cs x = s then oB x ^ 2 else 0) ≤ (qq s : ℝ) := by
  cases s
  · have h : ((∑ x ∈ range 93, (if x < 4 then 0 else wm x ^ 2) : ℤ) : ℝ) ≤ 483536 := by exact_mod_cast c_wm.2.2
    rw [← Fin.sum_univ_eq_sum_range (fun x => if x < 4 then 0 else wm x ^ 2) 93] at h
    have e : ∀ x : Fin 93, (if cs x = false then oB x ^ 2 else 0) = ((if x.val < 4 then 0 else wm x ^ 2 : ℤ) : ℝ) / 6422 ^ 2 :=
      fun x => by by_cases hx : x.val < 4 <;> simp [cs, oB, hx, div_pow]
    simp only [e, ← sum_div, qq]
    push_cast at h ⊢
    exact div_le_div_of_nonneg_right h (by norm_num)
  · have e : ∀ x : Fin 93, (if cs x = true then oB x ^ 2 else 0) = if x.val < 4 then 1 else 0 :=
      fun x => by by_cases hx : x.val < 4 <;> simp [cs, oB, hx]
    simp only [e, sum_boole, qq, if_true]
    exact_mod_cast cL_le univ

theorem Zd_tab {ρ : ℝ} (hρ : ρ ^ 2 = 24 / 25) (h : ℕ) (hh : h < 27) {L : ℕ} (hL : L ≤ 2 * h) :
    Zd PRO.lines ρ (2 * L) (2 * h) ≤ (Zq (2 * h) L : ℝ) / (zq (2 * h) : ℝ) ^ (2 * h) := by
  have z0 : (0 : ℝ) < zq (2 * h) := by exact_mod_cast (c_dom h hh).1
  have hP := peel_haf PRO.lines (c := fun s t => (cq (2 * h) s t : ℝ)) (hfOK h hh) oL_le (om := fun s => (omq s : ℝ)) oB_le
    fun u s t => by cases u <;> exact_mod_cast (by first | exact le_max_left _ _ | exact le_max_right _ _)
  have c0 : ∀ s t, 0 ≤ cq (2 * h) s t := fun s t =>
    le_max_of_le_left (mul_nonneg (mul_nonneg (pi0 _ _ _) (pi0 _ _ _)) (sq_nonneg _))
  have q0 : ∀ s, 0 ≤ qq s := fun s => by unfold qq; split_ifs <;> norm_num
  rw [le_div_iff₀ (pow_pos z0 _)]
  refine (zd_le (geo8 PRO_good) ρ z0.le _ hP.W0 (dom hρ h hh) L).trans
    (ZW_le (D := PRO.dirs) (by decide) (geo8 PRO_good) hP (R := fun l => (Rq (2 * h) l : ℝ)) (Z := fun L => (Zq (2 * h) L : ℝ))
      (N := 2 * h) (fun l h4 hl => ?_) (fun l => ?_) (by exact_mod_cast (c_Z h hh).1)
      (fun L h1 hL => by exact_mod_cast (c_Z h hh).2 L (by omega) h1) L hL)
  · have := Rl_le (Fintype.card (Fin PRO.H)) PRO.dirs (by decide) cs oB
      (fun x => (oL_nonneg _ ⟨0, by decide⟩ x).trans (oL_le _ x)) (fun s t => (piq (2 * h) s t : ℝ))
      (fun s t => (cq (2 * h) s t : ℝ)) (hfOK h hh).π0 (fun s t => by exact_mod_cast c0 s t) (fun s => (qq s : ℝ)) hq
      (fun j s t => (Nq (2 * h) j s t : ℝ)) (2 * h - 2) (fun s t => by exact_mod_cast (c_N h hh).1 s t)
      (fun j h1 hj s t => by exact_mod_cast (c_N h hh).2 j hj h1 s t) (l - 2) (by omega) (by omega)
    rw [show l - 2 + 2 = l by omega] at this
    refine this.trans (le_of_eq ?_)
    simp only [Rq, Fintype.card_fin, show PRO.H = 675840 from rfl, show PRO.dirs = 35 from rfl]
    push_cast; norm_num
  · have : 0 ≤ Rq (2 * h) l := mul_nonneg (by positivity) (sum_nonneg fun s _ => sum_nonneg fun t _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (dy0 _) (c0 s t)) (q0 s)) (q0 t))
    exact_mod_cast this

end MoulinTracked.Proof.Signs35.Names
