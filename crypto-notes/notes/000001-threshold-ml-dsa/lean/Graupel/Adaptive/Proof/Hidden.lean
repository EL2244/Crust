import Graupel.Adaptive.Proof.HiddenBayes
noncomputable section
namespace Graupel.Adaptive
open Classical Real Finset Function Common Common.Gauss
open scoped ENNReal
variable {N : ℕ} {α : Type} {κ σ υ : ℝ}

theorem one_le_gap {s : ℝ} (h : 1 ≤ s) : 1 ≤ gap s := one_le_factor h
theorem one_le_link (h0 : 0 ≤ υ) (h : υ < σ) (hw : 1 ≤ σ * left σ υ 1 / left σ υ 2) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ σ * left σ υ m / left σ υ (m + 1) := hw.trans (width_mono h0 h hm)
theorem one_le_left (h0 : 0 ≤ υ) (h : υ < σ) (hw : 1 ≤ σ * left σ υ 1 / left σ υ 2) {m : ℕ} (hm : 1 ≤ m) : 1 ≤ left σ υ m := by
  refine hw.trans (le_trans ?_ (left_mono σ υ hm))
  rw [div_le_iff₀ (left_pos h0 h (by norm_num)), mul_comm]
  exact mul_le_mul_of_nonneg_left (le_left_two h0 h) (left_pos h0 h le_rfl).le
theorem one_le_drift (h0 : 0 ≤ υ) (h : υ < σ) (hw : 1 ≤ σ * left σ υ 1 / left σ υ 2) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ drift σ υ N m :=
  prod_induction _ (1 ≤ ·) (fun _ _ a b => one_le_mul_of_one_le_of_one_le a b) le_rfl fun j hj => by
    have := hm.trans (mem_Ico.1 hj).1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_gap (one_le_left h0 h hw this))
      (one_le_gap (one_le_left h0 h hw (by omega)))) (one_le_gap (one_le_link h0 h hw this))

/-- A sum and then a part, against a part and the rest, with a constant that reads neither the centre nor the part. -/
theorem link_band {a b s : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hs : 1 ≤ s) (hw : 1 ≤ a * b / s) (h2 : s ^ 2 = a ^ 2 + b ^ 2) (u : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (v : ℝ) (R y : ℤ), let f := ENNReal.ofReal (gap b * gap s * gap (a * b / s))
      let G := gauss s (u + v) R * gauss (a * b / s) (u + (R - (u + v)) * a ^ 2 / s ^ 2) y
      let P := ENNReal.ofReal K * (gauss a u y * gauss b v (R - y))
      G ≤ f * P ∧ P ≤ f * G := by
  have b0 : 0 < b := by linarith
  have s0 : 0 < s := by linarith
  have w0 : 0 < a * b / s := by linarith
  have ta := theta_pos ha u
  have t1 := theta_pos b0 0
  have t2 := theta_pos s0 0
  have t3 := theta_pos w0 0
  refine ⟨theta a u * theta b 0 / (theta s 0 * theta (a * b / s) 0), by positivity, fun v R y => ?_⟩
  intro f G P
  simp only [f, G, P]
  rw [gauss_mul ha b0 s0 h2, gauss_apply s0.ne' _ R]
  generalize u + (R - (u + v)) * a ^ 2 / s ^ 2 = μ
  have g1 := one_le_gap hb
  have g2 := one_le_gap hs
  have g3 := one_le_gap hw
  have r := rho_pos s (R - (u + v))
  have u1 := theta_pos b0 v
  have u2 := theta_pos s0 (u + v)
  have u3 := theta_pos w0 μ
  simp only [← mul_assoc]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have tri {x y z : ℝ} (hx : x ≤ gap b) (hy : y ≤ gap s) (hz : z ≤ gap (a * b / s)) (y0 : 0 ≤ y) (z0 : 0 ≤ z) :
      x * y * z ≤ gap b * gap s * gap (a * b / s) := by gcongr
  have up := tri (theta_div_le hb le_rfl v 0) (theta_div_le hs le_rfl 0 (u + v)) (theta_div_le hw le_rfl 0 μ)
    (by positivity) (by positivity)
  have dn := tri (theta_div_le hb le_rfl 0 v) (theta_div_le hs le_rfl (u + v) 0) (theta_div_le hw le_rfl μ 0)
    (by positivity) (by positivity)
  generalize gap b * gap s * gap (a * b / s) = F at up dn ⊢
  generalize theta (a * b / s) μ = w1 at *
  generalize theta (a * b / s) 0 = w2 at *
  generalize rho s (R - (u + v)) = ρ at *
  refine ⟨mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _, mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _⟩
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up (by positivity)) (by positivity))
    field_simp
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right dn (by positivity))
    field_simp

/-- The weights of the hidden part stay near those of one narrow draw for what is left. -/
def Near (κ : ℝ) (a : Entry N) : Prop := a.1.Fits ∧ a.1.Smooth κ ∧ ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧ ∀ V,
  a.2.2 V ≤ .ofReal (drift a.1.σ a.1.υ N #a.1.H) * (K * (a.1.ν V * a.1.narrow V a.2.1)) ∧
  K * (a.1.ν V * a.1.narrow V a.2.1) ≤ .ofReal (drift a.1.σ a.1.υ N #a.1.H) * a.2.2 V

theorem Near.step {a : Entry N} (h : Near κ a) {i : Fin N} (g : a.1.Falls i) : ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧ ∀ y V,
    (a.next i y).2.2 V ≤ .ofReal (drift a.1.σ a.1.υ N (#a.1.H - 1)) *
      (K * a.1.law i y * (a.1.ν V * (a.1.less i).narrow V (a.2.1 - y))) ∧
    K * a.1.law i y * (a.1.ν V * (a.1.less i).narrow V (a.2.1 - y)) ≤
      .ofReal (drift a.1.σ a.1.υ N (#a.1.H - 1)) * (a.next i y).2.2 V := by
  obtain ⟨x, R, wt⟩ := a
  obtain ⟨-, ⟨h0, h1, hw, -⟩, K, K0, Kt, hK⟩ := h
  simp only at *
  obtain ⟨m, hm⟩ : ∃ m, #x.H = m + 1 := ⟨#x.H - 1, by have := g.2; omega⟩
  have m1 : 1 ≤ m := by have := g.2; omega
  have mN : m < N := by have := card_le x.H; omega
  obtain ⟨L, L0, hL⟩ := link_band (a := x.σ) (by linarith) (one_le_left h0 h1 hw m1) (one_le_left h0 h1 hw (by omega : 1 ≤ m + 1))
    (one_le_link h0 h1 hw m1) (by rw [left_sq h0 h1 m1, left_sq h0 h1 (by omega : 1 ≤ m + 1)]; push_cast; ring) (x.c i)
  refine ⟨K * .ofReal L, mul_ne_zero K0 (ENNReal.ofReal_pos.2 L0).ne', ENNReal.mul_ne_top Kt ENNReal.ofReal_ne_top, fun y V => ?_⟩
  have t := hL (∑ j ∈ x.H.erase i, x.c j + (x.e + V)) R y
  have k := hK V
  rw [← add_assoc (x.c i), add_sum_erase _ _ g.1] at t
  simp only [Entry.next, Value.hlink, link, Value.narrow, Value.less, Value.law, card_erase_of_mem g.1, hm,
    Nat.add_sub_cancel] at t k ⊢
  rw [drift, prod_eq_prod_Ico_succ_bot mN, ← drift, mul_comm _ (drift _ _ _ _),
    ENNReal.ofReal_mul (zero_le_one.trans (one_le_drift h0 h1 hw N (by omega)))]
  generalize ENNReal.ofReal (drift x.σ x.υ N (m + 1)) = η at *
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

theorem Near.next {a : Entry N} (h : Near κ a) {i : Fin N} (g : a.1.Falls i) (y : ℤ) : Near κ (a.next i y) := by
  obtain ⟨K, K0, Kt, hK⟩ := h.step g
  refine ⟨by simpa [after, g, Entry.next] using h.1.after i, h.2.1, K * a.1.law i y,
    mul_ne_zero K0 (gauss_pos (sigma_pos h.1.1).ne' _ _).ne', ENNReal.mul_ne_top Kt (PMF.apply_ne_top _ _), fun V => ?_⟩
  have e : #(a.next i y).1.H = #a.1.H - 1 := card_erase_of_mem g.1
  rw [e]
  exact hK y V

theorem gauss_mul_ex {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (h2 : s ^ 2 = a ^ 2 + b ^ 2) (u v : ℝ) (R : ℤ) :
    ∃ L : ℝ, 0 < L ∧ ∀ y : ℤ, gauss a u y * gauss b v (R - y) =
      .ofReal L * gauss (a * b / s) (u + (R - (u + v)) * a ^ 2 / s ^ 2) y :=
  ⟨_, div_pos (mul_pos (rho_pos _ _) (theta_pos (by positivity) _)) (mul_pos (theta_pos ha _) (theta_pos hb _)),
    gauss_mul ha hb hs h2 u v R⟩

theorem Value.Smooth.one_le {x : Value N} (h : x.Smooth κ) : 1 ≤ κ := ENNReal.one_le_ofReal.1 (h.2.2.2 1 0 le_rfl).1.one_le

theorem Near.ratio {a : Entry N} (h : Near κ a) {i : Fin N} (g : a.1.Falls i) :
    let r := ENNReal.ofReal ((drift a.1.σ a.1.υ N (#a.1.H - 1) * κ) ^ 2)
    RatioLe r (mixed a i) (link a.1.σ 0 a.1.c a.1.e a.1.H a.2.1 i) ∧ RatioLe r (link a.1.σ 0 a.1.c a.1.e a.1.H a.2.1 i) (mixed a i) := by
  obtain ⟨K, K0, Kt, hK⟩ := h.step g
  obtain ⟨f, sm, K', -, Kt', hK'⟩ := h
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
  have d1 := one_le_drift sm.1 sm.2.1 sm.2.2.1 N m1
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
def owed (F : ℝ → ℝ) (κ : ℝ) (x : Value N) : ℝ≥0∞ := ∏ m ∈ Ico 1 #x.H, .ofReal (F ((drift x.σ x.υ N m * κ) ^ 2))
abbrev plain : Entry N → Fin N → PMF ℤ := fun a => link a.1.σ 0 a.1.c a.1.e a.1.H a.2.1

theorem Value.Smooth.square {x : Value N} (h : x.Smooth κ) {m : ℕ} (hm : 1 ≤ m) : 1 ≤ (drift x.σ x.υ N m * κ) ^ 2 :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_drift h.1 h.2.1 h.2.2.1 N hm) h.one_le)

theorem fallW_mem (step : Entry N → Fin N → PMF ℤ) (i : Fin N) : ∀ s : List (Entry N), (∀ a ∈ s, Near κ a) →
    ∀ r ∈ (fallW step i s).support, (∀ a ∈ r.2, Near κ a) ∧ r.2.map Prod.fst = (s.map Prod.fst).map (after i)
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
theorem apart_fallW (i : Fin N) : ∀ s : List (Entry N), (∀ a ∈ s, Near κ a) →
    D (fallW plain i s) (fallW mixed i s) * (((s.map Prod.fst).map (after i)).map (owed F κ)).prod ≤
      ((s.map Prod.fst).map (owed F κ)).prod := by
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
      refine (mul_le_mul_left (hF _ _ _ (na.2.1.square m1) t.2 t.1) _).trans (le_of_eq ?_)
      simp only [owed, Value.less, card_erase_of_mem g.1, hm, Nat.add_sub_cancel, prod_Ico_succ_top m1, mul_comm]
    · refine (mul_le_mul_left (ha.map _ _ _) _).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_right ih _

theorem apart_hidden (h1 : ∀ κ, 1 ≤ κ → 1 ≤ F κ) {ok : Value N → Prop} {p : Prog (Ask N) Ask.Reply α} {B : ℝ≥0∞}
    (hok : ∀ x, ok x → x.Fits ∧ x.Smooth κ)
    (c : Spends ok (fun x => F κ * ∏ m ∈ Ico 1 N, F ((drift x.σ x.υ N m * κ) ^ 2)) p B) :
    D (result (chainBox ok true) p) (result (hiddenBox ok) p) ≤ B := by
  have one (x : Value N) (h : x.Smooth κ) (m : ℕ) (hm : 1 ≤ m) :
      1 ≤ ENNReal.ofReal (F ((drift x.σ x.υ N m * κ) ^ 2)) := ENNReal.one_le_ofReal.2 (h1 _ (h.square hm))
  rw [result_hidden, chainBox, result_forget, result, result]
  refine (ha.map ..).trans ?_
  suffices h : ∀ (B : ℝ≥0∞) (s : List (Entry N)), (∀ a ∈ s, Near κ a) →
      Spends ok (fun x => F κ * ∏ m ∈ Ico 1 N, F ((drift x.σ x.υ N m * κ) ^ 2)) p B →
      D (lawWith (boxW ok (fun x => gauss (left x.σ 0 #x.H) (∑ j ∈ x.H, x.c j + x.e)) plain) p s)
        (lawWith (boxW ok (fun x => x.ν.bind x.narrow) mixed) p s) ≤ ((s.map Prod.fst).map (owed F κ)).prod * B by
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
      refine (ha.bind _ _ (r := (((s.map Prod.fst).map (after i)).map (owed F κ)).prod * B) fun r hr => ?_).trans ?_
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
      obtain ⟨fit, sm⟩ := hok x f
      have m1 : 1 ≤ #x.H := card_pos.2 fit.2
      have d1 := ENNReal.one_le_ofReal.2 (one_le_drift sm.1 sm.2.1 sm.2.2.1 N m1)
      simp only [boxW, if_pos f, PMF.bind_map]
      refine (ha.bind _ _ (r := owed F κ x * ((s.map Prod.fst).map (owed F κ)).prod * B') fun R _ =>
        ih R B' ((x, R, fun V => x.ν V * x.narrow V R) :: s) (List.forall_mem_cons.2 ⟨⟨fit, sm, 1, one_ne_zero,
          ENNReal.one_ne_top, fun V => by rw [one_mul]; exact ⟨le_mul_of_one_le_left' d1, le_mul_of_one_le_left' d1⟩⟩, hs⟩)
          (c R)).trans ?_
      have t := sm.2.2.2 #x.H (∑ j ∈ x.H, x.c j + x.e) m1
      simp only [add_assoc] at t
      have r1 : D _ (x.ν.bind x.narrow) ≤ _ := hF _ _ _ sm.one_le t.2 t.1
      have r2 : owed F κ x ≤ .ofReal (∏ m ∈ Ico 1 N, F ((drift x.σ x.υ N m * κ) ^ 2)) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun m hm => zero_le_one.trans (h1 _ (sm.square (mem_Ico.1 hm).1))]
        exact prod_le_prod_of_subset_of_one_le' (Ico_subset_Ico_right (card_le x.H)) fun m hm _ => one x sm m (mem_Ico.1 hm).1
      rw [ENNReal.ofReal_mul (zero_le_one.trans (h1 _ sm.one_le))] at hB
      calc _ = ((s.map Prod.fst).map (owed F κ)).prod * (_ * owed F κ x * B') := by ring
        _ ≤ _ := mul_le_mul_right ((mul_le_mul_left (mul_le_mul' r1 r2) _).trans hB) _
omit ha hF

theorem boxHidden_holds : BoxHidden := fun _ _ _ _ n _ _ hok hn c =>
  apart_hidden (apart_renyi (by exact_mod_cast (by omega : 1 < n))) (fun _ _ _ h a b => renyi_le_second h a b hn)
    (fun _ h => one_le_second h hn) hok c
theorem boxRatio_holds : BoxRatio := fun _ _ _ _ _ _ hB =>
  ⟨fun hok c => of_both (apart_draws apart_both (F := id) (fun _ => id) (fun _ _ _ _ => both_le) hok c) hB,
    fun hok c => of_both (apart_hidden apart_both (F := id) (fun _ _ _ _ => both_le) (fun _ => id) hok c) hB⟩

end Graupel.Adaptive
