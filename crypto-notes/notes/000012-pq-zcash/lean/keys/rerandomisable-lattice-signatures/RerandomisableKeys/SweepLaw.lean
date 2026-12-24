import Mathlib
/-! The law of the sweep on any additive group; view_bound against an adaptive viewer. Masses in ENNReal. -/
namespace EitherOrderSigning.ManyMessageSet
open scoped ENNReal
open Classical
/-- What does not depend on the witness: places, target D, tables pi, the challenge c(y) = H(mu, Hi F y), constants a = 1 + eta, b = 2(1 - eta)/(1 + eps), e = (1 + eps)/2. J p = values allowed at any place under parity p. -/
structure Pub (Y I : Type) [AddCommGroup Y] where
  l : List I
  nd : l.Nodup
  co : I → Y →+ ℤ
  J : Bool → Set ℤ
  (D π : Y → ℝ≥0∞)
  π1 : ∑' y, π y = 1
  (a b e ν W0 ηs : ℝ≥0∞)
  dom : ∀ y, π y ≠ 0 → D y ≤ ν * π y
  b0 : b ≠ 0 ∧ b ≠ ⊤
  W1 : ν * (a / b) ^ l.length ≤ W0 ∧ (a * e) ^ l.length ≤ W0 ∧ W0 ≠ 0 ∧ W0 ≠ ⊤
variable {Y I : Type} [AddCommGroup Y] (P : Pub Y I)
/-- What the witness x gives: directions v_i = X^i xt, the step tables on a line named by its origin, the test. -/
structure Wit where
  v : I → Y
  cv : ∀ i k, P.co i (v k) = if i = k then 1 else 0
  (K h : I → Y → ℤ → ℝ≥0∞)
  N : I → Y → ℝ≥0∞          -- top E / rho(Y)
  K1 : ∀ i o, ∑' j, K i o j = 1
  Kle : ∀ i o j, K i o j * N i o ≤ P.a * P.D (o + j • v i)
  hge : ∀ i o p j, j ∈ P.J p → h i o j ≠ 0 ∧ P.b * P.D (o + j • v i) ≤ h i o j * N i o
  h1 : ∀ i o p, ∑' j, (if j ∈ P.J p then h i o j else 0) ≤ 1
  par : ∀ i o p, ∑' j, (if j ∈ P.J p then P.D (o + j • v i) else 0) ≤ P.e * N i o
  acc : Y → Y → ℝ≥0∞ → ℝ≥0∞  -- the probability that the implemented exact test passes, when w / W0 is x
  acc1 : ∀ y z x, acc y z x ≤ x ∧ (x ≤ 1 → x ≤ acc y z x + P.ηs)
variable {P} (x : Wit P)
def Wit.org (i : I) (y : Y) : Y := y - P.co i y • x.v i
/-- the steps of the sweep under challenge c; w = prod K / h; k = what follows -/
noncomputable def Wit.sweep (c : I → Bool) (k : Y → ℝ≥0∞ → ℝ≥0∞) : List I → Y → ℝ≥0∞ → ℝ≥0∞
  | [], y, w => k y w
  | i :: l, y, w => ∑' j, if j ∈ P.J (c i) then x.h i (x.org i y) j *
      sweep c k l (x.org i y + j • x.v i) (w * x.K i (x.org i y) (P.co i y) / x.h i (x.org i y) j) else 0
/-- sum of φ(z), weighted by the probability that a trial survives the sweep and passes the exact test with z -/
noncomputable def Wit.pass (c : Y → I → Bool) (φ : Y → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' y, P.π y * x.sweep (c y) (fun z w => x.acc y z (P.D z * w / (P.π y * P.W0)) * φ z) P.l y 1
def Fits (P : Pub Y I) (c : Y → I → Bool) (l : List I) (z : Y) : Prop := ∀ i ∈ l, P.co i z ∈ P.J (c z i)
/-- the target T, free of the witness -/
noncomputable def tgt (P : Pub Y I) (c : Y → I → Bool) (φ : Y → ℝ≥0∞) : ℝ≥0∞ := ∑' z, (if Fits P c P.l z then P.D z / P.W0 else 0) * φ z
noncomputable def Pub.d (P : Pub Y I) : ℝ≥0∞ := (∑' y, if P.π y = 0 then P.D y else 0) + P.ηs
/-- F, so c, is constant along lines -/
def Wit.Inv {α} (c : Y → α) (l : List I) : Prop := ∀ i ∈ l, ∀ y (j : ℤ), c (y + j • x.v i) = c y

noncomputable def Wit.back (c : I → Bool) (g : Y → ℝ≥0∞) : List I → Y → ℝ≥0∞
  | [], y => g y
  | i :: l, y => ∑' j, if j ∈ P.J (c i) then x.K i (x.org i y) (P.co i y) * back c g l (x.org i y + j • x.v i) else 0
theorem org_add (i y) : x.org i y + P.co i y • x.v i = y := sub_add_cancel ..
theorem co_mv (i y) (j : ℤ) : P.co i (x.org i y + j • x.v i) = j := by simp [Wit.org, x.cv]
theorem org_mv (i y) (j : ℤ) : x.org i (x.org i y + j • x.v i) = x.org i y := by rw [Wit.org, co_mv, add_sub_cancel_right]
theorem mv_eq (i y) (j : ℤ) : x.org i y + j • x.v i = y + (j - P.co i y) • x.v i := by rw [Wit.org, sub_smul]; abel
theorem h_fin {i o p j} (m : j ∈ P.J p) : x.h i o j ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
  (le_trans (by simpa [m] using ENNReal.le_tsum (f := fun j => if j ∈ P.J p then x.h i o j else 0) j) (x.h1 i o p))
theorem sweep_lin (c g l) : ∀ y w, x.sweep c (fun z w => w * g z) l y w = w * x.back c g l y := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro y w; simp only [Wit.sweep, Wit.back, ih, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    split_ifs with m
    · rw [← mul_assoc, ENNReal.mul_div_cancel (x.hge _ _ _ _ m).1 (h_fin x m), mul_assoc]
    · simp
/-- along every path Wt <= W0: what follows is read only where w D(z) <= B -/
theorem sweep_le {c k k' B ε} (h : ∀ z w, w * P.D z ≤ B → k z w ≤ k' z w + ε) (l) :
    ∀ y w, w * P.D y * (P.a / P.b) ^ l.length ≤ B → x.sweep c k l y w ≤ x.sweep c k' l y w + ε := by
  induction l with
  | nil => exact fun y w b => h y w (by simpa using b)
  | cons i l ih =>
    intro y w b
    refine le_trans ?_ (add_le_add_right (mul_le_of_le_one_left zero_le (x.h1 i (x.org i y) (c i))) _)
    simp only [Wit.sweep, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    split_ifs with m; swap; · simp
    rw [← mul_add]
    refine mul_le_mul_right (ih _ _ (le_trans ?_ b)) _
    obtain ⟨h0, h1⟩ := x.hge i (x.org i y) _ j m
    have h2 := x.Kle i (x.org i y) (P.co i y); rw [org_add] at h2
    rw [List.length_cons, pow_succ', ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [mul_div_assoc, mul_assoc, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (.inl P.b0.1) (.inl P.b0.2), mul_assoc, mul_comm _ P.b]
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← mul_assoc, ENNReal.div_mul_cancel h0 (h_fin x m), mul_comm (P.D y)]; exact h2
/-- each K is a law on its line -/
theorem back_sum (c : Y → I → Bool) (g) (l : List I) (nd : l.Nodup) (hc : x.Inv c l) : ∀ ψ : Y → ℝ≥0∞, x.Inv ψ l →
    ∑' y, ψ y * x.back (c y) g l y = ∑' z, ψ z * if Fits P c l z then g z else 0 := by
  induction l with
  | nil => intro ψ _; simp [Wit.back, Fits]
  | cons i l ih =>
    intro ψ hψ
    rw [List.nodup_cons] at nd
    have inv : Function.Involutive fun p : Y × ℤ => (x.org i p.1 + p.2 • x.v i, P.co i p.1) := fun p => by
      simp only [org_mv, co_mv, org_add]
    simp only [Wit.back, ← ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_prod, ← inv.toPerm.tsum_eq, ENNReal.tsum_prod']
    simp only [Function.Involutive.coe_toPerm, org_mv, co_mv, org_add]
    simp only [mv_eq, hc i (.head _), hψ i (.head _)]
    have := ih nd.2 (fun k m => hc k (.tail _ m)) (fun y => ψ y * if P.co i y ∈ P.J (c y i) then 1 else 0) fun k m y j => by
      simp [hc k (.tail _ m), hψ k (.tail _ m), x.cv, show i ≠ k from fun e => nd.1 (e ▸ m)]
    refine (tsum_congr fun y => ?_).trans (this.trans (tsum_congr fun z => ?_))
    · split_ifs
      · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, x.K1, one_mul, mul_one]
      · simp
    · have : Fits P c (i :: l) z ↔ P.co i z ∈ P.J (c z i) ∧ Fits P c l z := List.forall_mem_cons
      by_cases m : P.co i z ∈ P.J (c z i) <;> by_cases f : Fits P c l z <;> simp [m, f, this]
theorem back_le (c g κ) (h : ∀ z, g z ≤ κ * P.D z) (l) : ∀ y, x.back c g l y ≤ κ * (P.a * P.e) ^ l.length * P.D y := by
  induction l with
  | nil => simpa [Wit.back] using h
  | cons i l ih =>
    intro y
    have h2 := x.Kle i (x.org i y) (P.co i y); rw [org_add] at h2
    calc _ ≤ ∑' j, κ * (P.a * P.e) ^ l.length * x.K i (x.org i y) (P.co i y) * if j ∈ P.J (c i) then P.D (x.org i y + j • x.v i) else 0 :=
          ENNReal.tsum_le_tsum fun j => by
            split_ifs
            · exact (mul_le_mul_right (ih _) _).trans_eq (by ring)
            · simp
      _ ≤ κ * (P.a * P.e) ^ l.length * P.e * (x.K i (x.org i y) (P.co i y) * x.N i (x.org i y)) := by
          rw [ENNReal.tsum_mul_left]; exact (mul_le_mul_right (x.par ..) _).trans_eq (by ring)
      _ ≤ _ := (mul_le_mul_right h2 _).trans_eq (by rw [List.length_cons]; ring)
theorem π_fin (y) : P.π y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (P.π1 ▸ ENNReal.le_tsum y)
theorem exact (c) (φ : Y → ℝ≥0∞) {y} (h : P.π y ≠ 0) : P.π y * x.sweep c (fun z w => P.D z * w / (P.π y * P.W0) * φ z) P.l y 1 =
    x.back c (fun z => P.D z / P.W0 * φ z) P.l y := by
  have : ∀ (κ g l) (y : Y), x.back c (fun z => κ * g z) l y = κ * x.back c g l y := fun κ g l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons i l ih => intro y; simp only [Wit.back, ih, ← ENNReal.tsum_mul_left]; exact tsum_congr fun j => by split_ifs; ring; simp
  rw [show (fun z w => P.D z * w / (P.π y * P.W0) * φ z) = fun z w => w * ((P.π y)⁻¹ * (P.D z / P.W0 * φ z)) by
    funext z w; rw [div_eq_mul_inv, ENNReal.mul_inv (.inl h) (.inl (π_fin y)), div_eq_mul_inv]; ring,
    sweep_lin, this, one_mul, ← mul_assoc, ENNReal.mul_inv_cancel h (π_fin y), one_mul]
theorem tgt_eq {c} (hc : x.Inv c P.l) (φ) : tgt P c φ = ∑' y, x.back (c y) (fun z => P.D z / P.W0 * φ z) P.l y := by
  simpa [tgt] using (back_sum x c (fun z => P.D z / P.W0 * φ z) P.l P.nd hc (fun _ => 1) fun _ _ _ _ => rfl).symm
theorem wt_le {y z w} (h : P.π y ≠ 0) (b : w * P.D z ≤ P.π y * P.W0) : P.D z * w / (P.π y * P.W0) ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rwa [one_mul, mul_comm])
theorem start {y} (h : P.π y ≠ 0) : 1 * P.D y * (P.a / P.b) ^ P.l.length ≤ P.π y * P.W0 := by
  rw [one_mul]; exact (mul_le_mul_left (P.dom y h) _).trans (by rw [mul_comm P.ν, mul_assoc]; exact mul_le_mul_right P.W1.1 _)
/-- the passing mass lies under T, misses at most d of it, and is a sub-probability; c is ANY function constant on lines -/
theorem sweep_law {c} (hc : x.Inv c P.l) : (∀ φ, x.pass c φ ≤ tgt P c φ) ∧ (∀ φ, (∀ z, φ z ≤ 1) → tgt P c φ ≤ x.pass c φ + P.d) ∧
    x.pass c (fun _ => 1) ≤ 1 := by
  refine ⟨fun φ => ?_, fun φ hφ => ?_, ?_⟩
  · rw [tgt_eq x hc]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases h : P.π y = 0; · simp [h]
    rw [← exact x _ _ h]
    exact mul_le_mul_right (by simpa using sweep_le x (ε := 0) (B := ⊤) (fun z w _ => by
      rw [add_zero]; exact mul_le_mul_left (x.acc1 ..).1 _) P.l y 1 le_top) _
  · rw [tgt_eq x hc, Pub.d, ← one_mul P.ηs, ← P.π1, ← ENNReal.tsum_mul_right, Wit.pass, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases h : P.π y = 0
    · simp only [h, zero_mul, zero_add, add_zero, if_true]
      refine (back_le x _ _ P.W0⁻¹ (fun z => ?_) _ _).trans (mul_le_of_le_one_left zero_le ?_)
      · exact (mul_le_of_le_one_right zero_le (hφ z)).trans_eq (by rw [div_eq_mul_inv, mul_comm])
      · exact (mul_le_mul_right P.W1.2.1 _).trans_eq (ENNReal.inv_mul_cancel P.W1.2.2.1 P.W1.2.2.2)
    · rw [← exact x _ _ h, if_neg h, zero_add, ← mul_add]
      refine mul_le_mul_right (sweep_le x (fun z w b => ?_) _ _ _ (start h)) _
      exact (mul_le_mul_left ((x.acc1 y z _).2 (wt_le h b)) _).trans
        (by rw [add_mul]; exact add_le_add_right (mul_le_of_le_one_right zero_le (hφ z)) _)
  · refine le_trans (ENNReal.tsum_le_tsum fun y => ?_) P.π1.le
    by_cases h : P.π y = 0; · simp [h]
    refine mul_le_of_le_one_right zero_le ((sweep_le x (k' := fun z w => w * 0) (ε := 1) (fun z w b => ?_) _ _ _ (start h)).trans ?_)
    · simpa using (x.acc1 y z _).1.trans (wt_le h b)
    · have := back_le x (c y) (fun _ => 0) 0 (by simp) P.l y
      rw [sweep_lin]; simp_all
/-- pass is the sum against its point masses -/
theorem pass_sum (c φ) : x.pass c φ = ∑' z, x.pass c (fun u => if u = z then 1 else 0) * φ z := by
  have : ∀ c (k : Y → Y → ℝ≥0∞ → ℝ≥0∞) l y w, x.sweep c (fun u w => ∑' z, k z u w * φ z) l y w = ∑' z, x.sweep c (k z) l y w * φ z := fun c k l => by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons i l ih =>
      intro y w; simp only [Wit.sweep, ih, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]; rw [ENNReal.tsum_comm]
      exact tsum_congr fun j => by split_ifs <;> simp [mul_assoc]
  simp only [Wit.pass, ← ENNReal.tsum_mul_right, mul_assoc]; rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left, ← this]; congr 2; funext u w
  rw [tsum_eq_single u fun z e => by simp [Ne.symm e]]; simp

/-! view_bound -/
/-- mean of φ over an outcome: z with mass M z, else fail -/
noncomputable def ex {Z : Type} (M : Z → ℝ≥0∞) (φ : Option Z → ℝ≥0∞) : ℝ≥0∞ := ∑' z, M z * φ (some z) + (1 - ∑' z, M z) * φ none
theorem ex_le {Z : Type} {M : Z → ℝ≥0∞} (m : ∑' z, M z ≤ 1) {φ ψ ε} (h : ∀ o, φ o ≤ ψ o + ε) : ex M φ ≤ ex M ψ + ε := by
  calc _ ≤ ∑' z, (M z * ψ (some z) + M z * ε) + (1 - ∑' z, M z) * (ψ none + ε) :=
        add_le_add (ENNReal.tsum_le_tsum fun z => by rw [← mul_add]; exact mul_le_mul_right (h _) _) (mul_le_mul_right (h _) _)
    _ = ex M ψ + (∑' z, M z + (1 - ∑' z, M z)) * ε := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ex]; ring
    _ = _ := by rw [add_tsub_cancel_of_le m, one_mul]
/-- two masses under one T, each missing at most d of it, give outcomes within d -/
theorem near {Z : Type} {M M' T : Z → ℝ≥0∞} {d} (m : ∑' z, M z ≤ 1) (m' : ∑' z, M' z ≤ 1) (a : ∀ z, M z ≤ T z) (a' : ∀ z, M' z ≤ T z)
    (b : ∑' z, T z ≤ ∑' z, M z + d) (b' : ∑' z, T z ≤ ∑' z, M' z + d) {φ} (h : ∀ o, φ o ≤ 1) : ex M φ ≤ ex M' φ + d := by
  have f := ne_top_of_le_ne_top ENNReal.one_ne_top m; have f' := ne_top_of_le_ne_top ENNReal.one_ne_top m'
  have s : ∑' z, M' z + ∑' z, (M z - M' z) ≤ ∑' z, T z := by
    rw [← ENNReal.tsum_add]; exact ENNReal.tsum_le_tsum fun z => by rw [add_tsub_eq_max]; exact max_le (a' z) (a z)
  have t : ∑' z, M z * φ (some z) ≤ ∑' z, M' z * φ (some z) + ∑' z, (M z - M' z) := by
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun z => (mul_le_mul_left le_add_tsub _).trans
      (by rw [add_mul]; exact add_le_add_right (mul_le_of_le_one_right zero_le (h _)) _)
  have u : (1 - ∑' z, M z) * φ none ≤ (1 - ∑' z, M' z) * φ none + (∑' z, M' z - ∑' z, M z) :=
    (mul_le_mul_left tsub_le_tsub_add_tsub _).trans (by rw [add_mul]; exact add_le_add_right (mul_le_of_le_one_right zero_le (h _)) _)
  have w : ∑' z, (M z - M' z) + (∑' z, M' z - ∑' z, M z) ≤ d := by
    rcases le_total (∑' z, M' z) (∑' z, M z) with l | l
    · rw [tsub_eq_zero_of_le l, add_zero]; exact ENNReal.le_of_add_le_add_left f' (s.trans b')
    · refine ENNReal.le_of_add_le_add_left f (le_trans (le_of_eq ?_) (s.trans b))
      rw [add_comm (∑' z, (M z - M' z)), ← add_assoc, add_tsub_cancel_of_le l]
  exact (add_le_add t u).trans (by rw [ex, add_add_add_comm]; exact add_le_add_right w _)
/-- a viewer: names two keys and sees a view (t1, tries); names an earlier challenge and a request and sees a trial -/
inductive Vw (Ky Vi Rq Z : Type)
  | chal (i0 i1 : Ky) (k : Vi → Vw Ky Vi Rq Z) | sign (n : ℕ) (m : Rq) (k : Option Z → Vw Ky Vi Rq Z) | ret (b : Bool)
variable {Ky Vi Rq Z X : Type}
def Vw.Le : Vw Ky Vi Rq Z → ℕ → ℕ → Prop
  | chal _ _ k, q, n => 0 < q ∧ ∀ u, (k u).Le (q - 1) n | sign _ _ k, q, n => 0 < n ∧ ∀ o, (k o).Le q (n - 1) | ret _, _, _ => True
/-- R i0 i1: law of the witness drawn at a challenge; M x m: masses of a trial under witness x -/
noncomputable def Vw.val (R : Ky → Ky → X → ℝ≥0∞) (vw : X → Vi) (M : X → Rq → Z → ℝ≥0∞) (x0 : X) : Vw Ky Vi Rq Z → List X → ℝ≥0∞
  | chal i0 i1 k, ws => ∑' x, R i0 i1 x * (k (vw x)).val R vw M x0 (x :: ws)
  | sign n m k, ws => ex (M (ws.getD n x0) m) fun o => (k o).val R vw M x0 ws
  | ret b, _ => if b then 1 else 0
variable {vw : X → Vi} {M : X → Rq → Z → ℝ≥0∞} {x0 : X} (m1 : ∀ x m, ∑' z, M x m z ≤ 1)
include m1
theorem val_le {R : Ky → Ky → X → ℝ≥0∞} (r1 : ∀ i j, ∑' x, R i j x ≤ 1) (A : Vw Ky Vi Rq Z) : ∀ ws, A.val R vw M x0 ws ≤ 1 := by
  induction A with
  | chal i j k ih => exact fun ws => (ENNReal.tsum_le_tsum fun x => mul_le_of_le_one_right zero_le (ih _ _)).trans (r1 i j)
  | sign n m k ih => exact fun ws => (ex_le (ψ := fun _ => 0) (m1 _ _) fun o => by simpa using ih o ws).trans (by simp [ex])
  | ret b => intro _; unfold Vw.val; split <;> simp
/-- hybrid over challenges (e each) and trials (d each) -/
theorem hybrid {X'} {vw' : X' → Vi} {M' x0'} (m1' : ∀ x m, ∑' z, M' x m z ≤ 1) {R : Ky → Ky → X → ℝ≥0∞} {R' : Ky → Ky → X' → ℝ≥0∞}
    (r1' : ∀ i j, ∑' x, R' i j x ≤ 1) {e d} (v0 : vw x0 = vw' x0')
    (ch : ∀ i j (F : X → ℝ≥0∞) (F' : X' → ℝ≥0∞) ε, (∀ x, F' x ≤ 1) → (∀ x x', vw x = vw' x' → F x ≤ F' x' + ε) →
      ∑' x, R i j x * F x ≤ ∑' x, R' i j x * F' x + e + ε)
    (tr : ∀ x x' m φ, vw x = vw' x' → (∀ o, φ o ≤ 1) → ex (M x m) φ ≤ ex (M' x' m) φ + d) (A : Vw Ky Vi Rq Z) :
    ∀ q n ws ws', A.Le q n → ws.map vw = ws'.map vw' → A.val R vw M x0 ws ≤ A.val R' vw' M' x0' ws' + (q * e + n * d) := by
  induction A with
  | chal i j k ih =>
    rintro (_ | q) n ws ws' b h; cases b.1
    exact (ch i j _ (fun x' => (k (vw' x')).val R' vw' M' x0' (x' :: ws')) (q * e + n * d) (fun _ => val_le m1' r1' _ _) fun x x' v => by rw [← v]; exact ih _ q n _ _ (b.2 _) (by simp [h, v])).trans_eq
      (by simp only [Vw.val]; push_cast; ring)
  | sign p m k ih =>
    rintro q (_ | n) ws ws' b h; cases b.1
    refine (ex_le (m1 _ _) fun o => ih o q n ws ws' (b.2 o) h).trans ((add_le_add_left (tr _ (ws'.getD p x0') m _ ?_
      fun _ => val_le m1' r1' _ _) _).trans_eq (by simp only [Vw.val]; push_cast; ring))
    rw [← List.getD_map (f := vw), ← List.getD_map (f := vw'), h, v0]
  | ret b => exact fun _ _ _ _ _ _ => le_self_add
/-- true coins: views within e of one key-free law L, trials within d under equal views; no oracle term -/
theorem view_bound (R : Ky → X → ℝ≥0∞) (r1 : ∀ i, ∑' x, R i x ≤ 1) {e d} (L : (Vi → ℝ≥0∞) → ℝ≥0∞)
    (vi : ∀ i G, (∀ u, G u ≤ 1) → ∑' x, R i x * G (vw x) ≤ L G + e ∧ L G ≤ ∑' x, R i x * G (vw x) + e)
    (tr : ∀ x x' m φ, vw x = vw x' → (∀ o, φ o ≤ 1) → ex (M x m) φ ≤ ex (M x' m) φ + d) (A : Vw Ky Vi Rq Z) {q n} (b : A.Le q n) :
    A.val (fun i _ => R i) vw M x0 [] ≤ A.val (fun _ j => R j) vw M x0 [] + (q * (2 * e) + n * d) := by
  refine hybrid m1 m1 (fun _ => r1) rfl (fun i j F F' ε f h => ?_) tr A q n [] [] b rfl
  let G : Vi → ℝ≥0∞ := fun u => min 1 (⨅ x : {x // vw x = u}, F' x)
  have g : ∀ x, F x ≤ G (vw x) + ε := fun x => by
    haveI : Nonempty {y // vw y = vw x} := ⟨⟨x, rfl⟩⟩
    simp only [G, ← min_add_add_right, ENNReal.iInf_add]
    exact le_min ((h x x rfl).trans (add_le_add_left (f x) _)) (le_iInf fun y => h x y y.2.symm)
  calc _ ≤ ∑' x, (R i x * G (vw x) + R i x * ε) := ENNReal.tsum_le_tsum fun x => by rw [← mul_add]; exact mul_le_mul_right (g x) _
    _ ≤ ∑' x, R j x * G (vw x) + e + e + ε := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
        exact add_le_add ((vi i G fun _ => min_le_left ..).1.trans (add_le_add_left (vi j G fun _ => min_le_left ..).2 _))
          (mul_le_of_le_one_left zero_le (r1 i))
    _ ≤ _ := by
        rw [add_assoc _ e e, ← two_mul]
        exact add_le_add_left (add_le_add_left (ENNReal.tsum_le_tsum fun x => mul_le_mul_right
          ((min_le_right ..).trans (iInf_le (fun y : {y // vw y = vw x} => F' y) ⟨x, rfl⟩)) _) _) _
omit m1 in
/-- sweep_law gives the hypothesis on trials: two witnesses of one rk (one c, one T) -/
theorem trial_near (x x' : Wit P) {c} (h : x.Inv c P.l) (h' : x'.Inv c P.l) {φ} (f : ∀ o, φ o ≤ 1) :
    ∑' z, x.pass c (fun u => if u = z then 1 else 0) ≤ 1 ∧
    ex (fun z => x.pass c fun u => if u = z then 1 else 0) φ ≤ ex (fun z => x'.pass c fun u => if u = z then 1 else 0) φ + P.d := by
  have s : ∀ x : Wit P, ∑' z, x.pass c (fun u => if u = z then 1 else 0) = x.pass c fun _ => 1 := fun x => by simp [pass_sum x c fun _ => 1]
  have a : ∀ x : Wit P, x.Inv c P.l → ∀ z, x.pass c (fun u => if u = z then 1 else 0) ≤ if Fits P c P.l z then P.D z / P.W0 else 0 :=
    fun x h z => ((sweep_law x h).1 _).trans_eq (by rw [tgt, tsum_eq_single z fun u e => by simp [e]]; simp)
  have b := fun (x : Wit P) h => (sweep_law x (c := c) h).2.1 (fun _ => 1) fun _ => le_rfl
  simp only [tgt, mul_one, ← s] at b
  exact ⟨s x ▸ (sweep_law x h).2.2, near (s x ▸ (sweep_law x h).2.2) (s x' ▸ (sweep_law x' h').2.2) (a x h) (a x' h') (b x h) (b x' h') f⟩
end EitherOrderSigning.ManyMessageSet
#print axioms EitherOrderSigning.ManyMessageSet.sweep_law
#print axioms EitherOrderSigning.ManyMessageSet.trial_near
#print axioms EitherOrderSigning.ManyMessageSet.view_bound
