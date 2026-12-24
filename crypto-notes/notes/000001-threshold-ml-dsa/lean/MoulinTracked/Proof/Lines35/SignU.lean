import MoulinTracked.Proof.Lines35.SignComp
import MoulinTracked.Proof.Lines35.SignTel
open MoulinTracked.Proof.Signs35.Names

open Finset Polynomial
open scoped Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Sign

open MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

lemma forceE_eq {α : Type} : ∀ (l : List (ℕ × List ℕ)) (k : List (ℕ × List ℕ) → α), forceE l k = k l
  | [], _ => rfl
  | e :: l, k => by rw [forceE, force_eq, forceL_eq, forceE_eq l]

def UL (L N pm : ℕ) (e : ℕ × List ℕ) (es : List (ℕ × List ℕ)) (R0 : List ℕ) : ℕ → List ℕ
  | 0 => R0
  | r + 1 => ustep L N pm e es r (UL L N pm e es R0 r)

lemma heads_get {L N pm : ℕ} {e es R0} : ∀ j n r, j < n →
    (heads L N pm e es n r (UL L N pm e es R0 r)).getD j 0 = (UL L N pm e es R0 (r + j)).getD (N - 1) 0
  | _, 0, _, hj => absurd hj (by simp)
  | 0, _ + 1, _, _ => rfl
  | j + 1, n + 1, r, hj => by
    rw [heads, forceL_eq, List.getD_cons_succ, show r + (j + 1) = r + 1 + j by ring]
    exact heads_get j n (r + 1) (by omega)

lemma adv_eq {α : Type} {E : List (ℕ × List ℕ)} (i : ℕ) (k : ℕ × List ℕ → List (ℕ × List ℕ) → α) : ∀ ds e, e ∈ E → ds ⊆ E →
    2 * i ≤ e.1 → ∃ e' ∈ E, ∃ ds' ⊆ E, 2 * i ≤ e'.1 ∧ adv i ds e k = k e' ds'
  | [], e, he, hd, h => ⟨e, he, [], hd, h, rfl⟩
  | d :: ds, e, he, hd, h => by
    rw [adv]
    split_ifs with h'
    · exact adv_eq i k ds d (hd List.mem_cons_self) (fun _ hx => hd (List.mem_cons_of_mem _ hx)) h'
    · exact ⟨e, he, _, hd, h, rfl⟩

lemma go_get {E : List (ℕ × List ℕ)} : ∀ n e ds R, e ∈ E → ds ⊆ E → 2 * n ≤ e.1 + 2 → ∀ i, i < n →
    ∃ e' ∈ E, 2 * i ≤ e'.1 ∧ (go n e ds R).getD (n - 1 - i) 0 = dotN (2 * i + 1) e'.2 (R.drop (n - 1 - i))
  | 0, _, _, _, _, _, _, _, hi => absurd hi (by simp)
  | n + 1, e, ds, R, he, hd, h, i, hi => by
    obtain ⟨e', he', ds', hd', h', q⟩ := adv_eq n (fun e' ds' => dotN (2 * n + 1) e'.2 R :: go n e' ds' R.tail) ds e he hd (by omega)
    rw [go, q]
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi'
    · exact ⟨e', he', h', by simp⟩
    · obtain ⟨a, ha, h1, h2⟩ := go_get n e' ds' R.tail he' hd' (by omega) i hi'
      refine ⟨a, ha, h1, ?_⟩
      rw [show n + 1 - 1 - i = n - 1 - i + 1 by omega, List.getD_cons_succ, h2, List.drop_tail]

lemma ustep_get {L N pm : ℕ} {e es r R i} (he : e ∈ es) (h1 : L * min (r + 1) (pm - 1 - r) + L < N)
    (h2 : 2 * (L * min (r + 1) (pm - 1 - r)) ≤ e.1) (hi : i ≤ L * min (r + 1) (pm - 1 - r)) : ∃ a ∈ es, 2 * i ≤ a.1 ∧
    (ustep L N pm e es r R).getD (N - 1 - i) 0 = dotN (2 * i + 1) a.2 (R.drop (N - (i + L + 1))) := by
  rw [ustep, force_eq]
  generalize L * min (r + 1) (pm - 1 - r) = top at *
  obtain ⟨a, ha, c1, c2⟩ := go_get (top + 1) e es (R.drop (N - (top + L + 1))) he (fun _ h => h) (by omega) i (by omega)
  refine ⟨a, ha, c1, ?_⟩
  rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate,
    show N - 1 - i - (N - (top + 1)) = top + 1 - 1 - i by omega, c2, List.drop_drop,
    show N - (top + L + 1) + (top + 1 - 1 - i) = N - (i + L + 1) by omega]

lemma pr_dot : ∀ (z : List ℕ) (n : ℕ) (xs : List ℕ),
    pr (hor X z) (fun t => if t < n then (xs.getD t 0 : ℕ) else 0) = (dotN n z xs : ℕ)
  | [], _, _ => by simp [hor, pr_zero, dotN]
  | a :: z, n, xs => by
    rw [hor, pr_add, ← C_eq_natCast, pr_C, pr_X_mul]
    rcases n with _ | n
    · simp [dotN, pr, sum_def]
    rcases xs with _ | ⟨x, xs⟩
    · simp [dotN, pr, sum_def]
    simp only [Nat.add_lt_add_iff_right, List.getD_cons_succ, pr_dot z n xs, dotN]
    simp

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

def Good (G : PLines ι Pt XS) (W : ι × Fin XS → ℝ) (L : ℕ) (e : ℕ × List ℕ) : Prop :=
  ∀ O : Finset (ι × Fin XS), O.card ≤ e.1 → ∀ h : ℕ → ℝ, (∀ t, 0 ≤ h t) → ZH G (mk O) (Fw O W) L h ≤ pr (hor X e.2) h

lemma ZH_mono {G : PLines ι Pt XS} {W : ι × Fin XS → ℝ} (hW : ∀ e, 0 ≤ W e) (O : Finset (ι × Fin XS)) (L : ℕ)
    {h h' : ℕ → ℝ} (e : ∀ t, t ≤ 2 * L → t ≤ O.card → h t ≤ h' t) : ZH G (mk O) (Fw O W) L h ≤ ZH G (mk O) (Fw O W) L h' :=
  sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (e _
    (by rw [cnt_mk, ← (mem_filter.1 hS).2.2]; exact card_le_card fun e he => (mem_filter.1 he).2)
    (by rw [cnt_mk]; exact card_filter_le _ _)) (pw_nn (Fw_nn hW) S)

theorem chkU_ok {G : PLines ι Pt XS} {w : ι × Fin XS → ℝ} (hw : ∀ e, 0 ≤ w e) {L h : ℕ} {tab out}
    (hc : chkU L h tab out = true) (hg : ∀ e ∈ pick L tab, Good G (fun e => w e ^ 2) L e) : ∀ o ∈ out,
      av (fun A => (∑ S ∈ Gen.evenG G L, chiS A S * ((∏ e ∈ inc S, w e) * ∏ l, (((S l).card - 1)‼ : ℕ))) ^ o.1) ≤
        ((o.2.1 : ℝ) / 2 ^ o.2.2 * 6422 ^ L) ^ o.1 := by
  simp only [chkU, forceE_eq, forceL_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨ht', h0⟩, h2⟩ := hc
  set top := (pick L tab).reverse.headD (0, []) with htop
  have ht : top ∈ (pick L tab).reverse := by
    rcases hq : (pick L tab).reverse with _ | ⟨x, xs⟩
    · rw [htop, hq, mul_left_comm] at ht'; simp only [List.headD_nil] at ht'; omega
    · rw [htop, hq]; exact List.mem_cons_self
  rintro ⟨p, a, k⟩ ho
  obtain ⟨hp, h3⟩ := h2 _ ho
  set N := L * h + L + 1 with hN
  set R := UL L N (2 * h) top (pick L tab).reverse (List.replicate (L * h + L) 0 ++ [1]) with hR
  rw [show List.replicate (L * h + L) 0 ++ [1] = R 0 from rfl, hR, heads_get p _ 0 (by omega), zero_add, ← hR] at h3
  let U : ℕ → ℕ → ℝ := fun r i => if i ≤ L * r then ((R r).getD (N - 1 - i) 0 : ℕ) else 0
  have U0 : ∀ r i, 0 ≤ U r i := fun r i => by simp only [U]; split_ifs; exacts [Nat.cast_nonneg _, le_rfl]
  have t := tel (G := G) hw (L := L) (p := p) U0 (by simp [U, hR, UL, hN]) (fun r i O hr hO hi => ?_) p le_rfl
    (fun _ => ∅) 0 (by simp [inc]) (Nat.zero_le _)
  · simp only [chiS_empty, one_mul, U, Nat.zero_le, if_true, show inc (fun _ => ∅ : Names.Sub ι XS) = ∅ by simp [inc],
      prod_empty, Nat.sub_zero] at t
    refine t.trans ?_
    rw [mul_pow, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← pow_mul, ← pow_mul]
    exact_mod_cast h3
  have e1 : L * (r + 1) = L * r + L := Nat.mul_succ _ _
  by_cases hr' : i ≤ L * (r + 1)
  · have e2 : L * (p - 1 - r) + L * (r + 1) ≤ 2 * (L * h) := by
      rw [← mul_add, mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
    have e3 : i ≤ L * min (r + 1) (2 * h - 1 - r) := by
      rw [mul_min]; exact le_min hr' (hi.trans (Nat.mul_le_mul_left _ (by omega)))
    have e4 : L * min (r + 1) (2 * h - 1 - r) ≤ L * h := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨e, he, c1, c2⟩ := ustep_get (N := N) (R := R r) ht (by omega) (by rw [mul_left_comm] at ht'; omega) e3
    refine (ZH_mono (fun _ => sq_nonneg _) O L (h' := fun t => if t < 2 * i + 1 then
      (((R r).drop (N - (i + L + 1))).getD t 0 : ℕ) else 0) fun t t1 t2 => ?_).trans
      ((hg e (List.mem_reverse.1 he) O (by omega) _ fun t => by split_ifs; exacts [Nat.cast_nonneg _, le_rfl]).trans ?_)
    · rw [if_pos (by omega), List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
        show N - (i + L + 1) + t = N - 1 - (i + L - t) by omega]
      simp only [U]; split_ifs; exacts [le_rfl, Nat.cast_nonneg _]
    · rw [pr_dot]
      simp only [U, if_pos hr']
      exact_mod_cast c2.ge
  · refine (ZH_mono (fun _ => sq_nonneg _) O L (h' := fun _ => 0) fun t t1 _ => ?_).trans ?_
    · simp only [U]; rw [if_neg (by omega)]
    · simpa [ZH] using U0 _ _

lemma av_scale {L p : ℕ} {E : Finset (Names.Sub ι XS)} (hE : ∀ S ∈ E, (inc S).card = 2 * L) (w : ι × Fin XS → ℝ) (n : Names.Sub ι XS → ℝ)
    {s : ℝ} (hs : 0 < s) (Y : ℝ) : av (fun A => (∑ S ∈ E, chiS A S * (Y * (∏ e ∈ inc S, w e) * n S)) ^ p) =
      (Y / s ^ L) ^ p * av fun A => (∑ S ∈ E, chiS A S * ((∏ e ∈ inc S, √s * w e) * n S)) ^ p := by
  rw [av, av, Finset.mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_left_comm, ← mul_pow, Finset.mul_sum]
  refine congrArg (_ * · ^ p) (sum_congr rfl fun S hS => ?_)
  rw [prod_mul_distrib, prod_const, hE S hS, pow_mul, Real.sq_sqrt hs.le]
  field_simp

theorem good_of {G : PLines ι Pt XS} {D : ℕ} (hG : Geo8 G D) {W : ι × Fin XS → ℝ} {ν K Lm : ℕ} {μt μf z0 : List ℕ}
    (hP : Par G W ν K (muOf μt μf)) (hK : 2 * Lm ≤ K + 1) (hz : ∀ n, n ≤ Lm → Z0 G W n ≤ (z0.getD n 0 : ℕ))
    {tab : List (ℕ × List ℕ)} (ht : ∀ e ∈ tab, e.2.length ≤ Lm + 1 ∧ ∃ B, chkZ B ν e.1 μt μf z0 e.2 = true) (L : ℕ) :
    ∀ e ∈ pick L tab, Good G W L e := by
  intro e he O hO h hh
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
  obtain ⟨ha, hl⟩ := List.mem_filter.1 ha
  obtain ⟨h1, B, h2⟩ := ht a ha
  have hl' : L < a.2.length := by simpa using hl
  exact ZH_le hG hP hO (tau_eq ν a.1 K μt μf) (Lm := a.2.length - 1) (by omega) (fun n hn => hz n (by omega))
    (chkZ_ok h2 (List.ne_nil_of_length_pos (by omega))) L (by omega) hh

end MoulinTracked.Proof.Lines35.Sign
