import Faest.QProof.IcmAvgA
/-! The first-order term, the distance and the classical hits. -/
namespace Faest.QI.Avg
open Prog hiding pure bind
open H3
variable {κ n d : Nat} {σ Ω : Type} {A B : Orc σ κ n} {St : Stop σ κ n} {f : Option Bool → Rat}

def Ne (A B : Orc σ κ n) : Stop σ κ n := fun s c => B s c ≠ A s c

/-- Weight on the calls that `A` and `B` answer differently. -/
noncomputable def onD (A B : Orc σ κ n) (s : σ) (u : SuperQ κ n d) (ψ : QState d) : Rat :=
  lsum (List.finRange d) fun w => ind (Ne A B s (u.c w)) * (ψ w * ψ w)

theorem onD_nonneg (s : σ) (u : SuperQ κ n d) (ψ) : 0 ≤ onD A B s u ψ :=
  lsum_nonneg fun _ _ => Rat.mul_nonneg (ind_nonneg _) (sq_pos _)

theorem onD_sup (s : σ) (u : SuperQ κ n d) (g ψ) : onD A B s u (sup u g ψ) = onD A B s u ψ := by
  have := H3.lsum_invol (fun w => u.put (g (u.c w)) w) (fun w => by simp only [(u.keeps _ w).1, (u.keeps _ w).2])
    fun w => ind (Ne A B s (u.c w)) * (ψ w * ψ w)
  simpa only [(u.keeps _ _).1, onD, sup] using this

def dlt (A B : Orc σ κ n) (s : σ) (u : SuperQ κ n d) (φ : QState d) : QState d :=
  comb 1 (sup u (B s) φ) (-1) (sup u (A s) φ)

theorem ip_dlt (s : σ) (u : SuperQ κ n d) (ρ φ) {x y : Rat} (hx : 0 ≤ x) (hxy : 2 * x * y = 1) :
    ip ρ (dlt A B s u φ) ≤ x * onD A B s u ρ + 2 * y * onD A B s u φ := by
  have e : x * onD A B s u ρ + 2 * y * onD A B s u φ =
      x * onD A B s u ρ + (y * onD A B s u (sup u (A s) φ) + y * onD A B s u (sup u (B s) φ)) := by
    rw [onD_sup, onD_sup]; grind
  rw [e]
  simp only [onD, ip, ← lsum_mul_left, ← lsum_add]
  refine lsum_mono fun w _ => ?_
  simp only [dlt, comb]
  by_cases h : Ne A B s (u.c w)
  · rw [ind_true h]
    generalize sup u (A s) φ w = a, sup u (B s) φ w = b, ρ w = r
    have h1 := Rat.mul_nonneg hx (sq_pos (r - 2 * y * b))
    have h2 := Rat.mul_nonneg hx (sq_pos (r + 2 * y * a))
    have e1 : x * ((r - 2 * y * b) * (r - 2 * y * b)) = x * (r * r) - 2 * (2 * x * y) * (r * b) + 2 * (2 * x * y) * (y * (b * b)) := by grind
    have e2 : x * ((r + 2 * y * a) * (r + 2 * y * a)) = x * (r * r) + 2 * (2 * x * y) * (r * a) + 2 * (2 * x * y) * (y * (a * a)) := by grind
    rw [e1, hxy] at h1; rw [e2, hxy] at h2
    grind
  · rw [ind_false h]
    have : B s (u.c w) = A s (u.c w) := Classical.not_not.1 h
    simp only [sup, this]; grind

theorem qn_dlt (s : σ) (u : SuperQ κ n d) (φ) : qnorm (dlt A B s u φ) ≤ 4 * onD A B s u φ := by
  have e : 4 * onD A B s u φ = 2 * onD A B s u (sup u (A s) φ) + 2 * onD A B s u (sup u (B s) φ) := by
    rw [onD_sup, onD_sup]; grind
  rw [e]
  simp only [onD, qn_eq, ← lsum_mul_left, ← lsum_add]
  refine lsum_mono fun w _ => ?_
  simp only [dlt, comb]
  by_cases h : Ne A B s (u.c w)
  · rw [ind_true h]
    have := sq_pos (sup u (A s) φ w + sup u (B s) φ w); grind
  · rw [ind_false h]
    have : B s (u.c w) = A s (u.c w) := Classical.not_not.1 h
    simp only [sup, this]; grind

theorem sup_eq (s : σ) (u : SuperQ κ n d) (φ) : sup u (B s) φ = comb 1 (sup u (A s) φ) 1 (dlt A B s u φ) := by
  funext w; simp only [dlt, comb]; grind

/-- The weights `onD` of the vectors `v` along the run under `A`. -/
noncomputable def acc (A B : Orc σ κ n) (v : Tr σ κ n d → QState d → QState d) : Tr σ κ n d → QState d → Rat
  | .leaf _, _ => 0
  | .unif _ k, ψ => avg fun i => acc A B v (k i) ψ
  | .split g g' _ k k', ψ => acc A B v k (g ψ) + acc A B v k' (g' ψ)
  | .sup s u k, ψ => onD A B s u (v k (sup u (A s) ψ)) + acc A B v k (sup u (A s) ψ)
  | .mark _ _ k, ψ => acc A B v k ψ

theorem acc_nonneg (v) (t : Tr σ κ n d) (ψ) : 0 ≤ acc A B v t ψ := by
  induction t generalizing ψ with
  | leaf a => exact Rat.le_refl
  | unif j k ih => exact avg_nonneg fun i => ih i ..
  | split g g' _ k k' ih ih' => exact Rat.add_nonneg (ih ..) (ih' ..)
  | sup s u k ih => exact Rat.add_nonneg (onD_nonneg ..) (ih ..)
  | mark s c k ih => exact ih ..

theorem mul_short {g g' : QState d → QState d} (h : Sp g g') {c : Rat} (hc : 0 ≤ c) (ψ) :
    c * qnorm (g ψ) + c * qnorm (g' ψ) ≤ c * qnorm ψ := by
  have := Rat.mul_le_mul_of_nonneg_left (h.short ψ) hc; grind

/-- The effect of the changed answers, for a second state that may depend on them. -/
theorem form_diff {t : Tr σ κ n d} {q} (h : QB t q) (χ φ) :
    form f A B t χ φ ≤ form f A A t χ φ + q / 2 * qnorm φ + 2 * acc A B (rho f A) t χ := by
  have hq (q : Nat) : (0 : Rat) ≤ q / 2 := by have : (0 : Rat) ≤ q := Rat.natCast_nonneg; grind
  induction t generalizing χ φ q with
  | leaf a => have := Rat.mul_nonneg (hq q) (qn_nonneg φ); simp only [form, run2, acc]; grind
  | unif j k ih =>
    refine Rat.le_trans (avg_mono fun i => ih i (h i) χ φ) ?_
    simp only [avg_add, avg_mul_left, avg_const]; exact Rat.le_refl
  | split g g' sp k k' ih ih' =>
    have h1 := ih h.1 (g χ) (g φ)
    have h2 := ih' h.2 (g' χ) (g' φ)
    have h3 := mul_short sp (hq q) φ
    simp only [form, run2, acc] at *; grind
  | sup s u k ih =>
    obtain ⟨q, rfl, h⟩ := h
    have h1 := ih h (sup u (A s) χ) (sup u (B s) φ)
    have h2 := ip_dlt (A := A) (B := B) s u (rho f A k (sup u (A s) χ)) φ (x := 2) (y := 1 / 4) (by grind) (by grind)
    have h3 : onD A B s u φ ≤ qnorm φ := by
      rw [qn_eq]; refine lsum_mono fun w _ => ?_
      have := Rat.mul_le_mul_of_nonneg_right (ind_le_one (Ne A B s (u.c w))) (sq_pos (φ w)); grind
    rw [← form_rho] at h2
    rw [qn_sup] at h1
    conv at h1 => rhs; rw [sup_eq (A := A) (B := B) s u φ, form_comb]
    show form f A B k (sup u (A s) χ) (sup u (B s) φ) ≤ form f A A k (sup u (A s) χ) (sup u (A s) φ) + _ + _
    simp only [acc, Rat.natCast_add]
    grind
  | mark s c k ih => have := ih h χ φ; simpa only [form, run2, never, ite_false, acc] using this

/-- The distance of the two runs. -/
theorem dist_le {t : Tr σ κ n d} {q} (h : QB t q) {i : Rat} (hi : 0 < i) (ψ φ) :
    run2 A B St (fun _ ψ φ => qnorm (comb 1 φ (-1) ψ)) t ψ φ ≤
      (i + q) * i⁻¹ * qnorm (comb 1 φ (-1) ψ) + 4 * (i + q) * acc A B (fun _ χ => χ) t ψ := by
  have base {i : Rat} (hi : 0 < i) (q : Nat) {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x ≤ (i + q) * i⁻¹ * x + 4 * (i + q) * y := by
    have hq : (0 : Rat) ≤ q := Rat.natCast_nonneg
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg hq (Rat.le_of_lt (Rat.inv_pos.2 hi))) hx
    have h2 := Rat.mul_nonneg (show 0 ≤ i + q by grind) hy
    have h3 := Rat.mul_inv_cancel i (by grind)
    have : (i + q) * i⁻¹ * x = (i * i⁻¹) * x + q * i⁻¹ * x := by grind
    rw [this, h3]; grind
  induction t generalizing ψ φ q i with
  | leaf a => exact base hi q (qn_nonneg _) Rat.le_refl
  | unif j k ih =>
    refine Rat.le_trans (avg_mono fun j => ih j (h j) hi ψ φ) ?_
    simp only [avg_add, avg_mul_left, avg_const]; exact Rat.le_refl
  | split g g' sp k k' ih ih' =>
    have h1 := ih h.1 hi (g ψ) (g φ)
    have h2 := ih' h.2 hi (g' ψ) (g' φ)
    have hq : (0 : Rat) ≤ q := Rat.natCast_nonneg
    have h3 := mul_short sp (Rat.mul_nonneg (show 0 ≤ i + q by grind) (Rat.le_of_lt (Rat.inv_pos.2 hi))) (comb 1 φ (-1) ψ)
    rw [sp.l, sp.r] at h3
    simp only [run2, acc] at *; grind
  | sup s u k ih =>
    obtain ⟨q, rfl, h⟩ := h
    have h1 := ih h (i := i + 1) (by grind) (sup u (A s) ψ) (sup u (B s) φ)
    have e : comb 1 (sup u (B s) φ) (-1) (sup u (A s) ψ) = comb 1 (sup u (B s) (comb 1 φ (-1) ψ)) 1 (dlt A B s u ψ) := by
      funext w; simp only [comb, dlt, sup]; grind
    have h2 := qn_nonneg (comb i⁻¹ (sup u (B s) (comb 1 φ (-1) ψ)) (-1) (dlt A B s u ψ))
    have h3 := qn_dlt (A := A) (B := B) s u ψ
    rw [e, qn_comb, qn_sup] at h1
    rw [qn_comb, qn_sup] at h2
    simp only [run2, acc, onD_sup, Rat.natCast_add]
    refine Rat.le_trans h1 ?_
    generalize qnorm (comb 1 φ (-1) ψ) = x, ip (sup u (B s) (comb 1 φ (-1) ψ)) (dlt A B s u ψ) = z,
      qnorm (dlt A B s u ψ) = y, onD A B s u ψ = o, acc A B _ k _ = M at *
    have hq : (0 : Rat) ≤ q := Rat.natCast_nonneg
    have c1 := Rat.mul_inv_cancel i (by grind)
    have c2 := Rat.mul_inv_cancel (i + 1) (by grind)
    have p2 : 0 ≤ (i + 1)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 (by grind))
    have k1 : x + 2 * z + y ≤ (i + 1) * (i⁻¹ * x + y) := by
      have := Rat.mul_nonneg (Rat.le_of_lt hi) h2
      have e1 : i * (i⁻¹ * i⁻¹ * x + 2 * i⁻¹ * -1 * z + -1 * -1 * y) = (i * i⁻¹) * (i⁻¹ * x) - 2 * (i * i⁻¹) * z + i * y := by grind
      have e2 : (i + 1) * (i⁻¹ * x + y) = (i * i⁻¹) * x + i⁻¹ * x + i * y + y := by grind
      rw [e1, c1] at this; rw [e2, c1]; grind
    have k2 := Rat.mul_le_mul_of_nonneg_left k1 p2
    have e3 : (i + 1)⁻¹ * ((i + 1) * (i⁻¹ * x + y)) = ((i + 1) * (i + 1)⁻¹) * (i⁻¹ * x + y) := by grind
    rw [e3, c2] at k2
    have k3 := Rat.mul_le_mul_of_nonneg_left (show (i + 1)⁻¹ * (x + 2 * z + y) ≤ i⁻¹ * x + 4 * o by grind)
      (show 0 ≤ i + 1 + q by grind)
    grind
  | mark s c k ih =>
    simp only [run2, acc]; split
    · exact base hi q (qn_nonneg _) (acc_nonneg ..)
    · exact ih h hi ψ φ

variable {μ : Prog Sig.empty Ω} {G : Ω → Orc σ κ n} {ε : Rat}

theorem Rare.nonneg (hG : Rare μ G A ε) (s : σ) : 0 ≤ ε :=
  Rat.le_trans (expect_nonneg _ fun _ => ind_nonneg _) (hG s ⟨true, 0, 0⟩)

theorem onD_avg (hG : Rare μ G A ε) (s : σ) (u : SuperQ κ n d) (ψ) :
    μ.expect (fun ω => onD A (G ω) s u ψ) ≤ ε * qnorm ψ := by
  simp only [onD]
  rw [expect_lsum, qn_eq, ← lsum_mul_left]
  refine lsum_mono fun w _ => ?_
  simp only [Rat.mul_comm _ (ψ w * ψ w), expect_mul_left]
  exact Rat.mul_le_mul_of_nonneg_left (hG s _) (sq_pos _)

theorem acc_avg (hG : Rare μ G A ε) (h0 : 0 ≤ ε) {v} (hv : ∀ t χ, qnorm (v t χ) ≤ qnorm χ) {t : Tr σ κ n d} {q} (h : QB t q)
    (ψ) : μ.expect (fun ω => acc A (G ω) v t ψ) ≤ q * ε * qnorm ψ := by
  have hq (q : Nat) : (0 : Rat) ≤ q * ε := Rat.mul_nonneg Rat.natCast_nonneg h0
  induction t generalizing ψ q with
  | leaf a => simp only [acc, expect_const]; exact Rat.mul_nonneg (hq q) (qn_nonneg _)
  | unif j k ih => simp only [acc]; rw [expect_avg_comm]; exact avg_le fun i => ih i (h i) ψ
  | split g g' sp k k' ih ih' =>
    simp only [acc, expect_add]
    exact Rat.le_trans (add2 (ih h.1 _) (ih' h.2 _)) (mul_short sp (hq q) ψ)
  | sup s u k ih =>
    obtain ⟨q, rfl, h⟩ := h
    have h1 := ih h (sup u (A s) ψ)
    have h2 := onD_avg hG s u (v k (sup u (A s) ψ))
    have h3 := Rat.mul_le_mul_of_nonneg_left (hv k (sup u (A s) ψ)) h0
    rw [qn_sup] at h1 h3
    simp only [acc, expect_add, Rat.natCast_add]; grind
  | mark s c k ih => exact ih h ψ

/-- The first-order term. -/
theorem form_avg (hG : Rare μ G A ε) (h0 : 0 ≤ ε) (hf : Sgn f) {t : Tr σ κ n d} {q} (h : QB t q) (χ φ) :
    μ.expect (fun ω => form f A (G ω) t χ φ) ≤ form f A A t χ φ + q * q * ε * (qnorm χ + qnorm φ) := by
  have hq (q : Nat) : (0 : Rat) ≤ q * q * ε := Rat.mul_nonneg (sq_pos _) h0
  induction t generalizing χ φ q with
  | leaf a =>
    have := Rat.mul_nonneg (hq q) (Rat.add_nonneg (qn_nonneg χ) (qn_nonneg φ))
    simp only [form, run2, expect_const]; grind
  | unif j k ih =>
    simp only [form, run2]; rw [expect_avg_comm]
    refine Rat.le_trans (avg_mono fun i => ih i (h i) χ φ) ?_
    simp only [avg_add, avg_const]; exact Rat.le_refl
  | split g g' sp k k' ih ih' =>
    have h1 := ih h.1 (g χ) (g φ)
    have h2 := ih' h.2 (g' χ) (g' φ)
    have h3 := mul_short sp (hq q) φ
    have h4 := mul_short sp (hq q) χ
    simp only [form, run2, expect_add] at *; grind
  | sup s u k ih =>
    obtain ⟨q, rfl, h⟩ := h
    have h1 := ih h (sup u (A s) χ) (sup u (A s) φ)
    have h2 := onD_avg hG s u (rho f A k (sup u (A s) χ))
    have h3 := Rat.mul_le_mul_of_nonneg_left (rho_short (A := A) hf k (sup u (A s) χ)) h0
    have h4 := onD_avg hG s u φ
    have h5 := acc_avg hG h0 (rho_short (A := A) hf) h (sup u (A s) χ)
    have hq : (0 : Rat) ≤ q := Rat.natCast_nonneg
    have h6 := Rat.mul_le_mul_of_nonneg_left h4 hq
    have st ω : form f A (G ω) k (sup u (A s) χ) (sup u (G ω s) φ) ≤ form f A (G ω) k (sup u (A s) χ) (sup u (A s) φ) +
        (onD A (G ω) s u (rho f A k (sup u (A s) χ)) + ((1 + 2 * q) * onD A (G ω) s u φ +
          2 * acc A (G ω) (rho f A) k (sup u (A s) χ))) := by
      have a1 := form_diff (f := f) (A := A) (B := G ω) h (sup u (A s) χ) (dlt A (G ω) s u φ)
      have a2 := ip_dlt (A := A) (B := G ω) s u (rho f A k (sup u (A s) χ)) φ (x := 1) (y := 1 / 2) (by grind) (by grind)
      have a3 := Rat.mul_le_mul_of_nonneg_left (qn_dlt (A := A) (B := G ω) s u φ) hq
      rw [← form_rho] at a2
      rw [sup_eq (A := A) (B := G ω) s u φ, form_comb]; grind
    refine Rat.le_trans (expect_mono μ st) ?_
    rw [qn_sup] at h1 h1 h3 h5
    show _ ≤ form f A A k (sup u (A s) χ) (sup u (A s) φ) + _
    simp only [expect_add, expect_mul_left, Rat.natCast_add]
    grind
  | mark s c k ih => have := ih h χ φ; simpa only [form, run2, never, ite_false] using this

/-- Weight at the first classical call in the stopping set. -/
def hitT : Option Bool → QState d → Rat := fun a ψ => if a = none then qnorm ψ else 0
theorem hitT_nonneg (a) (ψ : QState d) : 0 ≤ hitT a ψ := by unfold hitT; split; exact qn_nonneg _; exact Rat.le_refl

theorem hit_avg (hG : Rare μ G A ε) (h0 : 0 ≤ ε) {t : Tr σ κ n d} {c} (h : CB t c) (ψ) :
    μ.expect (fun ω => run1 A (Ne A (G ω)) hitT t ψ) ≤ c * ε * qnorm ψ := by
  have hq (q : Nat) : (0 : Rat) ≤ q * ε := Rat.mul_nonneg Rat.natCast_nonneg h0
  unfold run1
  induction t generalizing ψ c with
  | leaf a => simp only [run2, expect_const, hitT, reduceCtorEq, ite_false]; exact Rat.mul_nonneg (hq c) (qn_nonneg _)
  | unif j k ih => simp only [run2]; rw [expect_avg_comm]; exact avg_le fun i => ih i (h i) ψ
  | split g g' sp k k' ih ih' =>
    simp only [run2, expect_add]
    exact Rat.le_trans (add2 (ih h.1 _) (ih' h.2 _)) (mul_short sp (hq c) ψ)
  | sup s u k ih => have := ih h (sup u (A s) ψ); rwa [qn_sup] at this
  | mark s z k ih =>
    obtain ⟨c, rfl, h⟩ := h
    have h1 := ih h ψ
    have h2 := Rat.mul_le_mul_of_nonneg_left (hG s z) (qn_nonneg ψ)
    refine Rat.le_trans (expect_mono μ (g := fun ω => qnorm ψ * ind (G ω s z ≠ A s z) +
      run2 A A (Ne A (G ω)) (fun a ψ _ => hitT a ψ) k ψ ψ) fun ω => ?_) ?_
    · have := run2_nonneg (A := A) (B := A) (St := Ne A (G ω)) (T := fun a ψ _ => hitT a ψ) (fun _ _ _ => hitT_nonneg ..) k ψ ψ
      simp only [run2]; split
      · next e => rw [ind_true (p := G ω s z ≠ A s z) e, show hitT none ψ = qnorm ψ from rfl]; grind
      · next e => rw [ind_false (p := G ω s z ≠ A s z) e]; grind
    · simp only [expect_add, expect_mul_left, Rat.natCast_add]; grind

theorem hit_zero {t : Tr σ κ n d} (h : CB t 0) (ψ) : run1 A St hitT t ψ = 0 := by
  unfold run1
  induction t generalizing ψ with
  | leaf a => rfl
  | unif j k ih => exact (avg_congr fun i => ih i (h i) ψ).trans avg_zero
  | split g g' sp k k' ih ih' => simp only [run2, ih h.1, ih' h.2, Rat.add_zero]
  | sup s u k ih => exact ih h _
  | mark s z k ih => obtain ⟨c, e, _⟩ := h; omega

end Faest.QI.Avg
