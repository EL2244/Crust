import Cost.Proof.Short.Bounds
import Cost.Proof.Short.Shift
import Common.Ladder.Proof.Each
/-! # The reduction's rest is near the share given the hints (KeyNear) -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace Cost.Short
open Classical Common Common.Negacyclic Common.Gauss ShortLived Finset
open Common.Ladder (rest gaussAt restAt)
open scoped ENNReal
variable {n m : ℕ}

/-! ## One part -/
def tabX (m : ℕ) : PMF (Vec m ℤ) := each (m * 256) fun _ => tab (gauss 64) 1152
def cmOf (s y a : ℝ) (cs : Fin n → Fin 256 → ℤ) (hb : Fin n → Vec m ℤ) (X : Vec m ℤ) (i : Fin (m * 256)) : ℤ :=
  centres (fix s y a) (gram cs) (back cs hb) X i
def preOf (s y a : ℝ) (cs : Fin n → Fin 256 → ℤ) (hb : Fin n → Vec m ℤ) : PMF (Vec m ℤ) :=
  (tabX m).bind fun X => each (m * 256) fun i => chain 63 (cmOf s y a cs hb X i)
def part4 (s y a : ℝ) (cs : Fin n → Fin 256 → ℤ) (hb : Fin n → Vec m ℤ) : PMF (Vec m ℤ) :=
  (preOf s y a cs hb).bind fun x => each (m * 256) fun i => gauss (inner a) ((x i : ℝ) / 16)
/-- The hints of one part as a function of pairs. -/
def zOf (hb : Fin n → Vec m ℤ) : Fin n × Fin (m * 256) → ℤ := fun p => hb p.1 p.2

theorem prec_eq (s y : ℝ) (cs : Fin n → Fin 256 → ℤ) (i : Fin (m * 256)) : prec s y cs i = precAt s y cs i.modNat := rfl
theorem backR_elt (cs : Fin n → Fin 256 → ℤ) (hb : Fin n → Vec m ℤ) (p : Fin m) :
    elt (backR cs (zOf hb)) p = fun k => ((elt (back cs hb) p k : ℤ) : ℝ) := funext fun k => by
  simp only [elt, backR, back, zOf, Finset.sum_apply]; push_cast
  exact sum_congr rfl fun i _ => (cast_scale _ _ _).symm
theorem splitCentre_eq (s y a : ℝ) (cs : Fin n → Fin 256 → ℤ) (hb : Fin n → Vec m ℤ) (X : Vec m ℤ) (i : Fin (m * 256)) :
    splitCentre s y a cs (zOf hb) X i = unhat (fun j => hat (fun k => ((elt (back cs hb) i.divNat k : ℤ) : ℝ)) j /
      (y ^ 2 * precAt s y cs j) + √(1 / precAt s y cs j - a ^ 2) / 64 * X (finProdFinEquiv (i.divNat, j))) i.modNat := by
  simp only [splitCentre, unhatV]
  congr 1; funext j
  simp only [elt, centreHat, noiseC, lam, hatV, divNat_pair, modNat_pair, prec_eq]
  rw [backR_elt cs hb i.divNat]; rfl
theorem cmOf_eq (s y a : ℝ) (cs : Fin n → Fin 256 → ℤ) (hb : Fin n → Vec m ℤ) (X : Vec m ℤ) (i : Fin (m * 256)) :
    cmOf s y a cs hb X i = centrePoly (fix s y a) (den (fix s y a) (gram cs)) (elt (back cs hb) i.divNat)
      (fun j => X (finProdFinEquiv (i.divNat, j))) i.modNat := rfl
theorem a_le_prec {s y a B : ℝ} (hs : 0 < s) (hy : 2 < y) (hB : 0 ≤ B) (ha : 0 < a) (hp : a ≤ Widths.post B s y)
    {cs : Fin n → Fin 256 → ℤ} (hU : Under B cs) (j : Fin 256) : a ^ 2 ≤ 1 / precAt s y cs j := by
  have := lam_nonneg (m := 1) hs hy hB ha hp hU (finProdFinEquiv ((0 : Fin 1), j))
  simp only [lam, prec_eq, modNat_pair] at this
  linarith

/-- The error of one part with `N` places. -/
def partErr (a : ℝ) (N : ℕ) : ℝ := (splitRatio a N - 1) + N * (1 / 2 ^ 231 + 1 / 2 ^ 213 + (63 * (1 / 2 ^ 231 + mixErr) + mixErr))
theorem one_le_splitRatio {a : ℝ} (ha : 1 ≤ a) (N : ℕ) : 1 ≤ splitRatio a N := by
  have d := delta_lt_one ha; have d0 := delta_nonneg a
  have d3 := delta_lt_one (show (1 : ℝ) ≤ 3 by norm_num); have d30 := delta_nonneg 3
  refine one_le_pow₀ ?_
  rw [le_div_iff₀ (by nlinarith)]; nlinarith
theorem statDist_sum_each {α : Type} {N : ℕ} {p q : Fin N → PMF α} {e : ℝ} (h : ∀ i, statDist (p i) (q i) ≤ e) :
    statDist (each N p) (each N q) ≤ N * e := by
  refine (statDist_each N p q).trans ((sum_le_sum fun i _ => h i).trans (le_of_eq ?_))
  simp
theorem each_bind' {α β : Type} {N : ℕ} (p : Fin N → PMF α) (f : Fin N → α → PMF β) :
    each N (fun i => (p i).bind (f i)) = (each N p).bind fun v => each N fun i => f i (v i) := by
  induction N with
  | zero => simp only [each, Common.Ladder.pmf_pure, PMF.pure_bind]
  | succ N ih =>
    simp only [Common.Ladder.each_succ', ih, PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    exact congrArg _ (funext fun a => PMF.bind_comm _ _ _)
/-- **One part.** -/
theorem part_near {s y a B : ℝ} (hs : 0 < s) (hs' : s ≤ 128) (hy : 800 ≤ y) (hy' : y ≤ 2 ^ 14) (ha : 7.5 ≤ a) (ha' : a ≤ 10)
    (hB : 0 ≤ B) (hp : a ≤ Widths.post B s y) (cs : Fin n → Fin 256 → ℤ) (hc : ∀ i, Light (cs i)) (hn : n ≤ 2 ^ 13)
    (hU : Under B cs) (hb : Fin n → Vec m ℤ) (hhb : ∀ k i, |hb k i| ≤ 2 ^ 19) :
    statDist (postPart s y cs (zOf hb)) (part4 s y a cs hb) ≤ partErr a (m * 256) := by
  have a0 : 0 < a := by linarith
  have hl : ∀ i : Fin (m * 256), 0 ≤ lam s y a cs i := lam_nonneg hs (by linarith) hB a0 hp hU
  have hw := wOf_ge hs hs' (by linarith : y ≠ 0) ha hl
  have hUa := a_le_prec hs (by linarith) hB a0 hp hU
  -- the split
  have h1 : statDist (postPart s y cs (zOf hb)) (splitLaw s y a cs (zOf hb)) ≤ splitRatio a (m * 256) - 1 :=
    statDist_of_ratio (one_le_splitRatio (by linarith) _) (split_ratio hs.ne' (by linarith) (by linarith) hl hw)
  -- the table of the noise
  set F : Vec m ℤ → PMF (Vec m ℤ) := fun X => each (m * 256) fun i => gauss a (splitCentre s y a cs (zOf hb) X i)
  have h2 : statDist (splitLaw s y a cs (zOf hb)) ((tabX m).bind F) ≤ (m * 256 : ℕ) * (1 / 2 ^ 231) := by
    refine (statDist_bind_left _ _ F).trans (statDist_sum_each fun i => ?_)
    exact tab_gauss (a := 64) (u := 0) (T := 1152) (by norm_num) (by simp) (by norm_num) (by norm_num)
  -- the centre on whole numbers
  set G : Vec m ℤ → PMF (Vec m ℤ) := fun X => each (m * 256) fun i => gauss a ((cmOf s y a cs hb X i : ℝ) / 2 ^ 256)
  have h3 : statDist ((tabX m).bind F) ((tabX m).bind G) ≤ (m * 256 : ℕ) * (1 / 2 ^ 213) := by
    refine statDist_bind_right _ fun X hX => statDist_sum_each fun i => ?_
    have hXb : ∀ j, |(X (finProdFinEquiv (i.divNat, j)) : ℝ)| ≤ 1152 := fun j => by
      have := tab_support (each_support hX (finProdFinEquiv (i.divNat, j))); exact_mod_cast this
    have c := centrePoly_near (a := a) hs hs' hy hy' cs (gram_bound cs hc hn) ha hUa (elt (back cs hb) i.divNat)
      (fun j => X (finProdFinEquiv (i.divNat, j))) (back_bound cs hc hn hb hhb i.divNat) hXb i.modNat
    rw [← splitCentre_eq, ← cmOf_eq, abs_sub_comm] at c
    exact shift_near' (by linarith) (by linarith) c
  -- the chain of roundings
  have h4 : statDist ((tabX m).bind G) (part4 s y a cs hb) ≤ (m * 256 : ℕ) * (63 * (1 / 2 ^ 231 + mixErr) + mixErr) := by
    have e : part4 s y a cs hb = (tabX m).bind fun X => each (m * 256) fun i =>
        (chain 63 (cmOf s y a cs hb X i)).bind fun x => gauss (inner a) ((x : ℝ) / 16) := by
      simp only [part4, preOf, PMF.bind_bind]
      congr 1; funext X
      rw [each_bind']
    rw [e]
    refine statDist_bind_right _ fun X _ => statDist_sum_each fun i => ?_
    have := last_draw ha (cmOf s y a cs hb X i)
    exact this
  have t := statDist_triangle (postPart s y cs (zOf hb)) (splitLaw s y a cs (zOf hb)) ((tabX m).bind F)
  have t2 := statDist_triangle (postPart s y cs (zOf hb)) ((tabX m).bind F) ((tabX m).bind G)
  have t3 := statDist_triangle (postPart s y cs (zOf hb)) ((tabX m).bind G) (part4 s y a cs hb)
  unfold partErr
  nlinarith

/-! ## Means -/
theorem mean_ratio {α : Type} {p q : PMF α} {k : ℝ≥0∞} (h : RatioLe k p q) (f : α → ℝ≥0∞) : mean p f ≤ k * mean q f := by
  unfold mean; rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => by rw [← mul_assoc]; exact mul_le_mul' (h x) le_rfl
theorem mean_statDist {α : Type} (p q : PMF α) {f : α → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) :
    mean p f ≤ mean q f + .ofReal (statDist p q) := by
  rw [ofReal_statDist]; exact mean_le_add_excess p q hf
theorem mean_le_one {α : Type} (p : PMF α) {f : α → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) : mean p f ≤ 1 :=
  (mean_mono p fun x _ => hf x).trans_eq (mean_const p 1)
theorem mean_const_mul {α : Type} (p : PMF α) (g : α → ℝ≥0∞) (c : ℝ≥0∞) : mean p (fun a => c * g a) = c * mean p g := by
  simp only [mul_comm c]; exact mean_mul_const p g c

/-! ## The numbers -/
theorem splitRatio_le {a : ℝ} (ha : 3 ≤ a) {N : ℕ} (hN : N ≤ 1536) : splitRatio a N - 1 ≤ 1 / 2 ^ 238 := by
  have d3 := delta_lt_one (show (1 : ℝ) ≤ 3 by norm_num); have d30 := delta_nonneg 3
  have da := delta_antitone (show (0 : ℝ) < 3 by norm_num) ha; have da0 := delta_nonneg a
  have ds := delta_small
  have q3 : 0 < 1 - delta 3 := by linarith
  have qa : 0 < 1 - delta a := by linarith
  have r1 : (1 + delta 3) / (1 - delta 3) ≤ 1 + 1 / 2 ^ 253 := by linarith
  have r2 : (1 + delta a) / (1 - delta a) ≤ (1 + delta 3) / (1 - delta 3) := by
    rw [div_le_div_iff₀ qa q3]; nlinarith
  have r : (1 + delta 3) * (1 + delta a) / ((1 - delta 3) * (1 - delta a)) ≤ 1 + 1 / 2 ^ 251 := by
    rw [← div_mul_div_comm]
    calc _ ≤ (1 + 1 / 2 ^ 253) * (1 + 1 / 2 ^ 253 : ℝ) :=
          mul_le_mul r1 (r2.trans r1) (by positivity) (by positivity)
      _ ≤ _ := by norm_num
  have r0 : 0 ≤ (1 + delta 3) * (1 + delta a) / ((1 - delta 3) * (1 - delta a)) := by positivity
  have p := pow_le_pow_left₀ r0 r N
  have e : (1 + 1 / 2 ^ 251 : ℝ) ^ N ≤ Real.exp (N * (1 / 2 ^ 251)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / 2 ^ 251 : ℝ)]) N
  have hN' : (N : ℝ) * (1 / 2 ^ 251) ≤ 1 / 2 ^ 240 := by
    have : (N : ℝ) ≤ 1536 := by exact_mod_cast hN
    calc (N : ℝ) * (1 / 2 ^ 251) ≤ 1536 * (1 / 2 ^ 251) := by gcongr
      _ ≤ _ := by norm_num
  have x0 : 0 ≤ (N : ℝ) * (1 / 2 ^ 251) := by positivity
  have ex := Real.exp_bound_div_one_sub_of_interval x0 (by linarith [show (1 : ℝ) / 2 ^ 240 < 1 by norm_num])
  have : 1 / (1 - (N : ℝ) * (1 / 2 ^ 251)) ≤ 1 + 1 / 2 ^ 238 := by
    rw [div_le_iff₀ (by linarith [show (1 : ℝ) / 2 ^ 240 < 1 by norm_num])]
    nlinarith
  unfold splitRatio
  linarith
theorem partErr_le {a : ℝ} (ha : 3 ≤ a) {N : ℕ} (hN : N ≤ 1536) :
    partErr a N ≤ 1 / 2 ^ 238 + N * (1 / 2 ^ 231 + 1 / 2 ^ 213 + (63 * (1 / 2 ^ 231 + 1 / 2 ^ 251) + 1 / 2 ^ 251)) := by
  have m := mixErr_le
  have s := splitRatio_le ha hN
  unfold partErr
  gcongr
theorem errors_le : partErr 10 1280 + partErr 7.5 1536 + 2816 / 2 ^ 225 + 1 / 2 ^ 203 ≤ 1 / 2 ^ 200 := by
  have p1 := partErr_le (a := 10) (by norm_num) (N := 1280) (by norm_num)
  have p2 := partErr_le (a := 7.5) (by norm_num) (N := 1536) (by norm_num)
  have : (1 / 2 ^ 238 + (1280 : ℕ) * (1 / 2 ^ 231 + 1 / 2 ^ 213 + (63 * (1 / 2 ^ 231 + 1 / 2 ^ 251) + 1 / 2 ^ 251)) : ℝ) +
      (1 / 2 ^ 238 + (1536 : ℕ) * (1 / 2 ^ 231 + 1 / 2 ^ 213 + (63 * (1 / 2 ^ 231 + 1 / 2 ^ 251) + 1 / 2 ^ 251))) +
      2816 / 2 ^ 225 + 1 / 2 ^ 203 ≤ 1 / 2 ^ 200 := by norm_num
  linarith

/-! ## Both parts -/
section Pair
variable (W : Widths) (cs : Fin n → Fin 256 → ℤ)
def hb1 (h : Fin n → Pair) : Fin n → Vec 5 ℤ := fun k => (h k).1
def hb2 (h : Fin n → Pair) : Fin n → Vec 6 ℤ := fun k => (h k).2
def stepsOf (a : ℝ) {m : ℕ} (x : Vec m ℤ) : PMF (Vec m ℤ) := each (m * 256) fun i => step (rest (inner a)) 190 (x i)
theorem partLaw_eq (s y a : ℝ) (hb : Fin n → Vec m ℤ) : partLaw s y a cs hb = (preOf s y a cs hb).bind (stepsOf a) := by
  simp only [partLaw, preOf, PMF.bind_bind]
  congr 1; funext X
  exact each_bind' (fun i => chain 63 (cmOf s y a cs hb X i)) fun _ x => step (rest (inner a)) 190 x
/-- The two parts given the hints, before the last draws. -/
def pair4 (h : Fin n → Pair) : PMF Pair :=
  (part4 W.s1 W.y1 10 cs (hb1 h)).bind fun u => (part4 W.s2 W.y2 7.5 cs (hb2 h)).map (u, ·)
theorem postPair_eq (h : Fin n → Pair) : postPair W cs h =
    (postPart W.s1 W.y1 cs (zOf (hb1 h))).bind fun u => (postPart W.s2 W.y2 cs (zOf (hb2 h))).map (u, ·) := rfl
theorem pair4_mean (h : Fin n → Pair) (g : Pair → ℝ≥0∞) : mean (pair4 W cs h) g =
    mean (preOf W.s1 W.y1 10 cs (hb1 h)) fun x₁ => mean (preOf W.s2 W.y2 7.5 cs (hb2 h)) fun x₂ =>
      mean (gaussAt (inner 10) (inner 7.5) (fun i => (x₁ i : ℝ) / 16, fun i => (x₂ i : ℝ) / 16)) g := by
  simp only [pair4, part4, mean_bind, mean_map]
  refine congrArg _ (funext fun x₁ => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun x₂ => ?_)
  simp only [gaussAt, indep₂, mean_bind', mean_pure']
theorem target_mean (φ : Pair × (Fin n → Pair) → ℝ≥0∞) :
    mean (Stock.key.bind fun u => (keyLaw W cs).map fun y => (u + y.1, y.2)) φ =
      mean (hintLaw W cs) fun h => mean (preOf W.s1 W.y1 10 cs (hb1 h)) fun x₁ => mean (preOf W.s2 W.y2 7.5 cs (hb2 h)) fun x₂ =>
        mean (conv Stock.key (indep₂ (fun i => step (rest (inner 10)) 190 (x₁ i)) fun i => step (rest (inner 7.5)) 190 (x₂ i)))
          fun s => φ (s, h) := by
  simp only [mean_bind, mean_map, keyLaw, mean_bind', mean_pure']
  rw [mean_comm]
  refine congrArg _ (funext fun h => ?_)
  simp only [partLaw_eq, mean_bind, conv, indep₂, mean_bind', mean_pure', stepsOf]
  rw [mean_comm]
  refine congrArg _ (funext fun x₁ => ?_)
  refine (congrArg (mean Stock.key) (funext fun a => mean_comm (each (5 * 256) fun i => step (rest (inner 10)) 190 (x₁ i))
    (preOf W.s2 W.y2 7.5 cs (hb2 h)) fun a₁ x₂ => mean (each (6 * 256) fun i => step (rest (inner 7.5)) 190 (x₂ i))
      fun a₂ => φ (a + (a₁, a₂), h))).trans ?_
  exact mean_comm Stock.key (preOf W.s2 W.y2 7.5 cs (hb2 h)) fun a x₂ =>
    mean (each (5 * 256) fun i => step (rest (inner 10)) 190 (x₁ i)) fun a₁ =>
      mean (each (6 * 256) fun i => step (rest (inner 7.5)) 190 (x₂ i)) fun a₂ => φ (a + (a₁, a₂), h)
end Pair

/-! ## The last draws -/
theorem last_pair (x₁ : Vec 5 ℤ) (x₂ : Vec 6 ℤ) {g : Pair → ℝ≥0∞} (hg : ∀ s, g s ≤ 1) :
    mean (gaussAt (inner 10) (inner 7.5) (fun i => (x₁ i : ℝ) / 16, fun i => (x₂ i : ℝ) / 16)) g ≤
      .ofReal 1.0036 * (mean (conv Stock.key (indep₂ (fun i => step (rest (inner 10)) 190 (x₁ i))
        fun i => step (rest (inner 7.5)) 190 (x₂ i))) g + .ofReal (2816 / 2 ^ 225)) := by
  have i1 := inner_ge (show (7.5 : ℝ) ≤ 10 by norm_num); have i2 := inner_ge (show (7.5 : ℝ) ≤ 7.5 by norm_num)
  have j1 := inner_le (show (7.5 : ℝ) ≤ 10 by norm_num); have j2 := inner_le (show (7.5 : ℝ) ≤ 7.5 by norm_num)
  have r := Common.Ladder.ratioLe_gaussAt (a1 := inner 10) (a2 := inner 7.5) (by linarith) (by linarith)
    (fun i => (x₁ i : ℝ) / 16, fun i => (x₂ i : ℝ) / 16)
  have r' : RatioLe (.ofReal 1.0036) (gaussAt (inner 10) (inner 7.5) (fun i => (x₁ i : ℝ) / 16, fun i => (x₂ i : ℝ) / 16))
      (conv Stock.key (restAt (inner 10) (inner 7.5) (fun i => (x₁ i : ℝ) / 16, fun i => (x₂ i : ℝ) / 16))) := fun x =>
    (r x).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal slack_inner) le_rfl)
  refine (mean_ratio r' g).trans (mul_le_mul' le_rfl ?_)
  refine (mean_statDist _ _ hg).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  refine (statDist_conv _ _ _ _).trans ?_
  rw [statDist_self, zero_add]
  refine (statDist_indep₂ _ _ _ _).trans ?_
  have a1 := fun i : Fin (5 * 256) => step_rest (a := inner 10) (by linarith) (by linarith) (x₁ i)
  have a2 := fun i : Fin (6 * 256) => step_rest (a := inner 7.5) (by linarith) (by linarith) (x₂ i)
  calc _ ≤ ∑ _i : Fin (5 * 256), (1 : ℝ) / 2 ^ 225 + ∑ _i : Fin (6 * 256), (1 : ℝ) / 2 ^ 225 :=
        add_le_add (sum_le_sum fun i _ => a1 i) (sum_le_sum fun i _ => a2 i)
    _ = _ := by
        rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        push_cast; ring

/-- **KeyNear.** -/
theorem keyNear : KeyNear := fun W B n cs R hc hU φ hφ => by
  have R0 := R
  obtain ⟨⟨s1p, s1', s2p, s2'⟩, ⟨y1, y1', y2, y2'⟩, ⟨p1, p2⟩, ⟨B0, -, hn⟩⟩ := R
  have em := real_mean W s1p.ne' s2p.ne' (show (0 : ℝ) < W.y1 by linarith).ne' (show (0 : ℝ) < W.y2 by linarith).ne' cs φ
  rw [em]
  set F : ℝ≥0∞ := .ofReal 1.0036
  have hF : 1 ≤ F := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  set e₁ : ℝ := partErr 10 1280 + partErr 7.5 1536
  set e₂ : ℝ := 2816 / 2 ^ 225
  have e₁0 : 0 ≤ e₁ := by
    have := one_le_splitRatio (a := 10) (by norm_num) 1280; have := one_le_splitRatio (a := 7.5) (by norm_num) 1536
    have m := mixErr_le
    have m0 : 0 ≤ mixErr := by
      have d := delta_lt_one (show (1 : ℝ) ≤ 3 by norm_num); have d0 := delta_nonneg 3
      have : 1 ≤ (1 + delta 3) / (1 - delta 3) := by rw [le_div_iff₀ (by linarith)]; linarith
      unfold mixErr; nlinarith
    have q : ∀ (a : ℝ) (N : ℕ), 1 ≤ a → 0 ≤ partErr a N := fun a N ha => by
      unfold partErr
      have := one_le_splitRatio ha N
      have : (0 : ℝ) ≤ 1 / 2 ^ 231 + 1 / 2 ^ 213 + (63 * (1 / 2 ^ 231 + mixErr) + mixErr) := by
        have : (0 : ℝ) ≤ 1 / 2 ^ 231 := by norm_num
        have : (0 : ℝ) ≤ 1 / 2 ^ 213 := by norm_num
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    exact add_nonneg (q 10 1280 (by norm_num)) (q 7.5 1536 (by norm_num))
  set G := fun h => mean (postPair W cs h) fun s => φ (s, h)
  have G1 : ∀ h, G h ≤ 1 := fun h => mean_le_one _ fun s => hφ _
  set M6 := fun h : Fin n → Pair => mean (preOf W.s1 W.y1 10 cs (hb1 h)) fun x₁ => mean (preOf W.s2 W.y2 7.5 cs (hb2 h)) fun x₂ =>
    mean (conv Stock.key (indep₂ (fun i => step (rest (inner 10)) 190 (x₁ i)) fun i => step (rest (inner 7.5)) 190 (x₂ i)))
      fun s => φ (s, h)
  have inner_bd : ∀ h ∈ (hintLaw W cs).support, G h ≤ F * (M6 h + .ofReal e₂) + .ofReal e₁ := fun h hh => by
    have bnd := hint_bound W cs hc hh
    have t1 := part_near (m := 5) s1p s1' y1 y1' (by norm_num) (by norm_num) (by positivity) p1 cs hc hn hU (hb1 h) fun k i => (bnd k).1 i
    have t2 := part_near (m := 6) s2p s2' y2 y2' (by norm_num) (by norm_num) (by positivity) p2 cs hc hn hU (hb2 h) fun k i => (bnd k).2 i
    have sp : statDist (postPair W cs h) (pair4 W cs h) ≤ e₁ := by
      rw [postPair_eq]; exact (Common.statDist_pair _ _ _ _).trans (add_le_add t1 t2)
    refine (mean_statDist _ _ fun s => hφ _).trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal sp))
    rw [pair4_mean]
    calc _ ≤ mean (preOf W.s1 W.y1 10 cs (hb1 h)) fun x₁ => mean (preOf W.s2 W.y2 7.5 cs (hb2 h)) fun x₂ =>
          F * (mean (conv Stock.key (indep₂ (fun i => step (rest (inner 10)) 190 (x₁ i)) fun i => step (rest (inner 7.5)) 190 (x₂ i)))
            (fun s => φ (s, h)) + .ofReal e₂) :=
          mean_mono _ fun x₁ _ => mean_mono _ fun x₂ _ => last_pair x₁ x₂ fun s => hφ _
      _ = F * (M6 h + .ofReal e₂) := by
          simp only [M6, mean_const_mul, mean_add, mean_const]
  have outer : mean (hintLaw W cs) G ≤ F * (mean (hintLaw W cs) M6 + .ofReal e₂) + .ofReal e₁ := by
    calc _ ≤ mean (hintLaw W cs) fun h => F * (M6 h + .ofReal e₂) + .ofReal e₁ := mean_mono _ inner_bd
      _ = _ := by rw [mean_add, mean_const, mean_const_mul, mean_add, mean_const]
  have hs := hintsNear W B n cs R0
  have tot := errors_le
  rw [← target_mean] at outer
  set T := mean (Stock.key.bind fun u => (keyLaw W cs).map fun y => (u + y.1, y.2)) φ
  calc mean ((ShortLived.Hints.realHints W cs).map Prod.snd) G
      ≤ mean (hintLaw W cs) G + excess ((ShortLived.Hints.realHints W cs).map Prod.snd) (hintLaw W cs) := mean_le_add_excess _ _ G1
    _ ≤ F * (T + .ofReal e₂) + .ofReal e₁ + .ofReal (1 / 2 ^ 203) := add_le_add outer hs
    _ ≤ F * (T + .ofReal e₂) + F * (.ofReal e₁ + .ofReal (1 / 2 ^ 203)) := by
        rw [add_assoc]; exact add_le_add le_rfl (le_mul_of_one_le_left' hF)
    _ = F * (T + (.ofReal e₂ + .ofReal e₁ + .ofReal (1 / 2 ^ 203))) := by ring
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
        rw [← ENNReal.ofReal_add (by positivity) e₁0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by simp only [e₁, e₂]; linarith)
end Cost.Short
