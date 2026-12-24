import Graupel.Adaptive.Proof.Hidden
/-! # The hidden part of the noise, for any number of machines and at most M honest parties in each sum -/
noncomputable section
namespace Graupel.Reshare.Moves.Many
open Classical Real Finset Function Common Common.Gauss Graupel.Adaptive
open scoped ENNReal
variable {N M : ℕ} {α : Type} {κ : ℝ}

/-- The weights of the hidden part stay near those of one narrow draw for what is left. -/
def Near (M : ℕ) (κ : ℝ) (a : Entry N) : Prop := a.1.Fits ∧ a.1.Smooth κ ∧ #a.1.H ≤ M ∧ ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧ ∀ V,
  a.2.2 V ≤ .ofReal (drift a.1.σ a.1.υ M #a.1.H) * (K * (a.1.ν V * a.1.narrow V a.2.1)) ∧
  K * (a.1.ν V * a.1.narrow V a.2.1) ≤ .ofReal (drift a.1.σ a.1.υ M #a.1.H) * a.2.2 V

theorem Near.step {a : Entry N} (h : Near M κ a) {i : Fin N} (g : a.1.Falls i) : ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧ ∀ y V,
    (a.next i y).2.2 V ≤ .ofReal (drift a.1.σ a.1.υ M (#a.1.H - 1)) *
      (K * a.1.law i y * (a.1.ν V * (a.1.less i).narrow V (a.2.1 - y))) ∧
    K * a.1.law i y * (a.1.ν V * (a.1.less i).narrow V (a.2.1 - y)) ≤
      .ofReal (drift a.1.σ a.1.υ M (#a.1.H - 1)) * (a.next i y).2.2 V := by
  obtain ⟨x, R, wt⟩ := a
  obtain ⟨-, ⟨h0, h1, hw, -⟩, hM, K, K0, Kt, hK⟩ := h
  simp only at *
  obtain ⟨m, hm⟩ : ∃ m, #x.H = m + 1 := ⟨#x.H - 1, by have := g.2; omega⟩
  have m1 : 1 ≤ m := by have := g.2; omega
  have mN : m < M := by omega
  obtain ⟨L, L0, hL⟩ := link_band (a := x.σ) (by linarith) (one_le_left h0 h1 hw m1) (one_le_left h0 h1 hw (by omega : 1 ≤ m + 1))
    (one_le_link h0 h1 hw m1) (by rw [left_sq h0 h1 m1, left_sq h0 h1 (by omega : 1 ≤ m + 1)]; push_cast; ring) (x.c i)
  refine ⟨K * .ofReal L, mul_ne_zero K0 (ENNReal.ofReal_pos.2 L0).ne', ENNReal.mul_ne_top Kt ENNReal.ofReal_ne_top, fun y V => ?_⟩
  have t := hL (∑ j ∈ x.H.erase i, x.c j + (x.e + V)) R y
  have k := hK V
  rw [← add_assoc (x.c i), add_sum_erase _ _ g.1] at t
  simp only [Entry.next, Value.hlink, link, Value.narrow, Value.less, Value.law, card_erase_of_mem g.1, hm,
    Nat.add_sub_cancel] at t k ⊢
  rw [drift, prod_eq_prod_Ico_succ_bot mN, ← drift, mul_comm _ (drift _ _ _ _),
    ENNReal.ofReal_mul (zero_le_one.trans (one_le_drift h0 h1 hw M (by omega)))]
  generalize ENNReal.ofReal (drift x.σ x.υ M (m + 1)) = η at *
  generalize ENNReal.ofReal (gap _ * gap _ * gap _) = f at *
  generalize gauss (x.σ * left x.σ x.υ m / left x.σ x.υ (m + 1)) _ y = l at *
  generalize gauss (left x.σ x.υ (m + 1)) _ R = A at *
  generalize gauss (left x.σ x.υ m) _ (R - y) = B at *
  generalize gauss x.σ (x.c i) y = C at *
  constructor
  · calc wt V * l ≤ η * (K * (x.ν V * A)) * l := mul_le_mul_left k.1 _
      _ = η * K * x.ν V * (A * l) := by ring
      _ ≤ η * K * x.ν V * (f * (.ofReal L * (C * B))) := mul_le_mul_right t.1 _
      _ = _ := by ring
  · calc _ = K * x.ν V * (.ofReal L * (C * B)) := by ring
      _ ≤ K * x.ν V * (f * (A * l)) := mul_le_mul_right t.2 _
      _ = f * l * (K * (x.ν V * A)) := by ring
      _ ≤ f * l * (η * wt V) := mul_le_mul_right k.2 _
      _ = _ := by ring

theorem Near.next {a : Entry N} (h : Near M κ a) {i : Fin N} (g : a.1.Falls i) (y : ℤ) : Near M κ (a.next i y) := by
  obtain ⟨K, K0, Kt, hK⟩ := h.step g
  refine ⟨by simpa [after, g, Entry.next] using h.1.after i, h.2.1, (card_erase_le ..).trans h.2.2.1, K * a.1.law i y,
    mul_ne_zero K0 (gauss_pos (sigma_pos h.1.1).ne' _ _).ne', ENNReal.mul_ne_top Kt (PMF.apply_ne_top _ _), fun V => ?_⟩
  have e : #(a.next i y).1.H = #a.1.H - 1 := card_erase_of_mem g.1
  rw [e]
  exact hK y V

theorem Near.ratio {a : Entry N} (h : Near M κ a) {i : Fin N} (g : a.1.Falls i) :
    let r := ENNReal.ofReal ((drift a.1.σ a.1.υ M (#a.1.H - 1) * κ) ^ 2)
    RatioLe r (mixed a i) (link a.1.σ 0 a.1.c a.1.e a.1.H a.2.1 i) ∧ RatioLe r (link a.1.σ 0 a.1.c a.1.e a.1.H a.2.1 i) (mixed a i) := by
  obtain ⟨K, K0, Kt, hK⟩ := h.step g
  obtain ⟨f, sm, -, K', -, Kt', hK'⟩ := h
  have fin : tsum a.2.2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun V => (hK' V).1)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← PMF.bind_apply]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top Kt' (PMF.apply_ne_top _ _))
  obtain ⟨x, R, wt⟩ := a
  simp only at *
  have h0 := sigma_pos f.1
  obtain ⟨m, hm⟩ : ∃ m, #x.H = m + 1 := ⟨#x.H - 1, by have := g.2; omega⟩
  have m1 : 1 ≤ m := by have := g.2; omega
  have pa := left_pos le_rfl h0 m1
  have pb := left_pos le_rfl h0 (by omega : 1 ≤ m + 1)
  obtain ⟨L, L0, e⟩ := gauss_mul_ex h0 pa pb
    (by rw [left_sq le_rfl h0 m1, left_sq le_rfl h0 (by omega : 1 ≤ m + 1)]; push_cast; ring)
    (x.c i) (∑ j ∈ x.H.erase i, x.c j + x.e) R
  rw [← add_assoc (x.c i), add_sum_erase _ _ g.1] at e
  have t := sm.2.2.2 m (∑ j ∈ x.H.erase i, x.c j + x.e) m1
  have d1 := one_le_drift sm.1 sm.2.1 sm.2.2.1 M m1
  have k1 := sm.one_le
  simp only [Value.narrow, Value.less, Value.law, card_erase_of_mem g.1, hm, Nat.add_sub_cancel, ← add_assoc] at hK
  simp only [link, hm, Nat.add_sub_cancel]
  rw [sq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by linarith)]
  refine ratio_of_weights (K := K * .ofReal L) fin (mul_ne_zero K0 (ENNReal.ofReal_pos.2 L0).ne')
    (ENNReal.mul_ne_top Kt ENNReal.ofReal_ne_top) (mul_mixed (x, R, wt) fin i) (fun y => ?_) (fun y => ?_)
  all_goals
    have up := ENNReal.tsum_le_tsum fun V => (hK y V).1
    have dn := ENNReal.tsum_le_tsum fun V => (hK y V).2
    simp only [ENNReal.tsum_mul_left, ← PMF.bind_apply] at up dn
    have a1 := t.1 (R - y)
    have a2 := t.2 (R - y)
  · refine up.trans (le_of_le_of_eq (mul_le_mul_right (mul_le_mul_right a1 _) _) ?_)
    rw [mul_assoc K, mul_assoc K, ← e y]
    ring
  · rw [mul_assoc K, ← e y]
    calc _ ≤ K * (gauss x.σ (x.c i) y * (.ofReal κ * _)) := mul_le_mul_right (mul_le_mul_right a2 _) _
      _ = .ofReal κ * (K * gauss x.σ (x.c i) y * _) := by ring
      _ ≤ .ofReal κ * _ := mul_le_mul_right dn _
      _ = _ := by ring

variable {D : ∀ {β : Type}, PMF β → PMF β → ℝ≥0∞} {F : ℝ → ℝ}
/-- What the corruptions can still cost. -/
def owed (M : ℕ) (F : ℝ → ℝ) (κ : ℝ) (x : Value N) : ℝ≥0∞ := ∏ m ∈ Ico 1 #x.H, .ofReal (F ((drift x.σ x.υ M m * κ) ^ 2))

theorem square {x : Value N} (h : x.Smooth κ) {m : ℕ} (hm : 1 ≤ m) : 1 ≤ (drift x.σ x.υ M m * κ) ^ 2 :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_drift h.1 h.2.1 h.2.2.1 M hm) h.one_le)

theorem fallW_mem (step : Entry N → Fin N → PMF ℤ) (i : Fin N) : ∀ s : List (Entry N), (∀ a ∈ s, Near M κ a) →
    ∀ r ∈ (fallW step i s).support, (∀ a ∈ r.2, Near M κ a) ∧ r.2.map Prod.fst = (s.map Prod.fst).map (after i)
  | [], _, r, h => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; simp
  | a :: s, hs, r, h => by
    have ih := fallW_mem step i s fun b hb => hs b (List.mem_cons_of_mem _ hb)
    have ha := hs a List.mem_cons_self
    by_cases g : a.1.Falls i
    · simp only [fallW, if_pos g, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
      obtain ⟨y, -, q, hq, rfl⟩ := h
      exact ⟨List.forall_mem_cons.2 ⟨ha.next g y, (ih q hq).1⟩, by simp [after, g, (ih q hq).2, Entry.next]⟩
    · simp only [fallW, if_neg g, PMF.mem_support_map_iff] at h
      obtain ⟨q, hq, rfl⟩ := h
      exact ⟨List.forall_mem_cons.2 ⟨ha, (ih q hq).1⟩, by simp [after, g, (ih q hq).2]⟩

variable (ha : Apart D)
  (hF : ∀ (p p' : PMF ℤ) κ, 1 ≤ κ → RatioLe (.ofReal κ) p p' → RatioLe (.ofReal κ) p' p → D p p' ≤ .ofReal (F κ))
include ha hF
theorem apart_fallW (i : Fin N) : ∀ s : List (Entry N), (∀ a ∈ s, Near M κ a) →
    D (fallW plain i s) (fallW mixed i s) * (((s.map Prod.fst).map (after i)).map (owed M F κ)).prod ≤
      ((s.map Prod.fst).map (owed M F κ)).prod := by
  intro s
  induction s with
  | nil => simp [fallW, ha.self]
  | cons a s ih =>
    intro h
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have na := h a List.mem_cons_self
    simp only [fallW, List.map_cons, List.prod_cons, after]
    split_ifs with g
    · refine (mul_le_mul_left (ha.bind _ _ fun y _ => ha.map _ _ _) _).trans ?_
      rw [mul_mul_mul_comm]
      refine mul_le_mul' ?_ ih
      obtain ⟨m, hm⟩ : ∃ m, #a.1.H = m + 1 := ⟨#a.1.H - 1, by have := g.2; omega⟩
      have m1 : 1 ≤ m := by have := g.2; omega
      have t := na.ratio g
      rw [hm, Nat.add_sub_cancel] at t
      refine (mul_le_mul_left (hF _ _ _ (square na.2.1 m1) t.2 t.1) _).trans (le_of_eq ?_)
      simp only [owed, Value.less, card_erase_of_mem g.1, hm, Nat.add_sub_cancel, prod_Ico_succ_top m1, mul_comm]
    · refine (mul_le_mul_left (ha.map _ _ _) _).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_right ih _

theorem apart_hidden (h1 : ∀ κ, 1 ≤ κ → 1 ≤ F κ) {ok : Value N → Prop} {p : Prog (Ask N) Ask.Reply α} {B : ℝ≥0∞}
    (hok : ∀ x, ok x → x.Fits ∧ x.Smooth κ ∧ #x.H ≤ M)
    (c : Spends ok (fun x => F κ * ∏ m ∈ Ico 1 M, F ((drift x.σ x.υ M m * κ) ^ 2)) p B) :
    D (result (chainBox ok true) p) (result (hiddenBox ok) p) ≤ B := by
  have one (x : Value N) (h : x.Smooth κ) (m : ℕ) (hm : 1 ≤ m) :
      1 ≤ ENNReal.ofReal (F ((drift x.σ x.υ M m * κ) ^ 2)) := ENNReal.one_le_ofReal.2 (h1 _ (square h hm))
  rw [result_hidden, chainBox, result_forget, result, result]
  refine (ha.map ..).trans ?_
  suffices h : ∀ (B : ℝ≥0∞) (s : List (Entry N)), (∀ a ∈ s, Near M κ a) →
      Spends ok (fun x => F κ * ∏ m ∈ Ico 1 M, F ((drift x.σ x.υ M m * κ) ^ 2)) p B →
      D (lawWith (boxW ok (fun x => gauss (left x.σ 0 #x.H) (∑ j ∈ x.H, x.c j + x.e)) plain) p s)
        (lawWith (boxW ok (fun x => x.ν.bind x.narrow) mixed) p s) ≤ ((s.map Prod.fst).map (owed M F κ)).prod * B by
    simpa using h B [] (by simp) c
  clear c
  induction p with
  | ret b =>
    intro B s hs c
    rw [lawWith_ret, lawWith_ret, ha.self]
    refine one_le_mul (List.one_le_prod_of_one_le fun y hy => ?_) c
    simp only [List.mem_map] at hy
    obtain ⟨x, ⟨a, h, rfl⟩, rfl⟩ := hy
    exact one_le_prod' fun m hm => one _ (hs a h).2.1 m (mem_Ico.1 hm).1
  | draw d k ih => exact fun B s hs c => ha.right d fun b _ => ih b B s hs (c b)
  | ask z k ih =>
    intro B s hs c
    rw [lawWith_ask, lawWith_ask]
    cases z with
    | corrupt i =>
      refine (ha.bind _ _ (r := (((s.map Prod.fst).map (after i)).map (owed M F κ)).prod * B) fun r hr => ?_).trans ?_
      · have e := fallW_mem plain i s hs r hr
        rw [← e.2]
        exact ih r.1 B r.2 e.1 (c r.1)
      · rw [← mul_assoc]
        exact mul_le_mul_left (apart_fallW ha hF i s hs) _
    | close x =>
      obtain ⟨B', hB, c⟩ := c
      by_cases f : ok x
      swap
      · simp only [boxW, if_neg f, PMF.pure_bind]
        rw [if_neg f, one_mul] at hB
        exact (ih 0 B' s hs (c 0)).trans (mul_le_mul_right hB _)
      rw [if_pos f] at hB
      obtain ⟨fit, sm, hM⟩ := hok x f
      have m1 : 1 ≤ #x.H := card_pos.2 fit.2
      have d1 := ENNReal.one_le_ofReal.2 (one_le_drift sm.1 sm.2.1 sm.2.2.1 M m1)
      simp only [boxW, if_pos f, PMF.bind_map]
      refine (ha.bind _ _ (r := owed M F κ x * ((s.map Prod.fst).map (owed M F κ)).prod * B') fun R _ =>
        ih R B' ((x, R, fun V => x.ν V * x.narrow V R) :: s) (List.forall_mem_cons.2 ⟨⟨fit, sm, hM, 1, one_ne_zero,
          ENNReal.one_ne_top, fun V => by rw [one_mul]; exact ⟨le_mul_of_one_le_left' d1, le_mul_of_one_le_left' d1⟩⟩, hs⟩)
          (c R)).trans ?_
      have t := sm.2.2.2 #x.H (∑ j ∈ x.H, x.c j + x.e) m1
      simp only [add_assoc] at t
      have r1 : D _ (x.ν.bind x.narrow) ≤ _ := hF _ _ _ sm.one_le t.2 t.1
      have r2 : owed M F κ x ≤ .ofReal (∏ m ∈ Ico 1 M, F ((drift x.σ x.υ M m * κ) ^ 2)) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun m hm => zero_le_one.trans (h1 _ (square sm (mem_Ico.1 hm).1))]
        exact prod_le_prod_of_subset_of_one_le' (Ico_subset_Ico_right hM) fun m hm _ => one x sm m (mem_Ico.1 hm).1
      rw [ENNReal.ofReal_mul (zero_le_one.trans (h1 _ sm.one_le))] at hB
      calc _ = ((s.map Prod.fst).map (owed M F κ)).prod * (_ * owed M F κ x * B') := by ring
        _ ≤ _ := mul_le_mul_right ((mul_le_mul_left (mul_le_mul' r1 r2) _).trans hB) _
end Graupel.Reshare.Moves.Many
