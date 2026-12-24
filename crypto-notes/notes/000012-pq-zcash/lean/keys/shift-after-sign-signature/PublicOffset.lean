import AdaptiveMessages
import LinearMapMoments
import ShiftAfterSign

/-! Public offset b with smoothing, facts on delta,
and the signer-hiding bound end to end with the two-prime bound, so that only collision probabilities remain. -/
set_option linter.unusedSectionVars false
open Finset Function Matrix
namespace ListRejectionSig.ListSignerMasking

section PublicOffsetSmoothing
variable {K X S Y : Type*} [Fintype K] [Fintype X] [Fintype S] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- b + T -/
def shiftT (b : Y) (T : Finset Y) : Finset Y := T.map (Equiv.addLeft b).toEmbedding

theorem avg_offset {T : Finset Y} (hT : T.Nonempty) (F : Y → ℝ) :
    ∑ b, unif Y b * ∑ u, unifOn (shiftT b T) u * F u = ∑ u, unif Y u * F u := by
  have e : ∀ b u, unifOn (shiftT b T) u = unifOn T (u - b) := fun b u => by
    simp [unifOn, shiftT, mem_map_equiv, neg_add_eq_sub]
  simp only [e, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have : ∑ b, unifOn T (u - b) = 1 := by
    rw [← (unifOn_isLaw hT).sum]; exact Equiv.sum_comp (Equiv.subLeft u) (unifOn T)
  simp only [unif, ← mul_sum, ← sum_mul, this, one_mul]

/-- Smoothing: cutting mass from p costs twice the cut -/
theorem l1_smooth (g : X → Y) (p p' : X → ℝ) (h : ∀ x, p' x ≤ p x) :
    ∑ u, unif Y u * |Fintype.card Y * hit g p u - ∑ x, p x|
      ≤ ∑ u, unif Y u * |Fintype.card Y * hit g p' u - ∑ x, p' x| + 2 * ∑ x, (p x - p' x) := by
  have hY : IsLaw (unif Y) := unif_isLaw
  have hN : (0 : ℝ) < Fintype.card Y := by positivity
  have d0 : 0 ≤ ∑ x, (p x - p' x) := sum_nonneg fun x _ => sub_nonneg.mpr (h x)
  have m : ∑ u, unif Y u * (Fintype.card Y * hit g (fun x => p x - p' x) u) = ∑ x, (p x - p' x) := by
    simp only [unif, ← mul_assoc, one_div_mul_cancel hN.ne', one_mul, hit]
    rw [sum_comm]; simp only [← mul_sum]; simp [ind]
  calc _ ≤ ∑ u, unif Y u * (|Fintype.card Y * hit g p' u - ∑ x, p' x|
        + Fintype.card Y * hit g (fun x => p x - p' x) u + ∑ x, (p x - p' x)) := by
        refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hY.nonneg u)
        have h0 : 0 ≤ Fintype.card Y * hit g (fun x => p x - p' x) u := mul_nonneg hN.le
          (sum_nonneg fun x _ => mul_nonneg (sub_nonneg.mpr (h x)) (ind_nonneg _ _))
        have h1 : hit g (fun x => p x - p' x) u = hit g p u - hit g p' u := by
          simp only [hit, sub_mul, sum_sub_distrib]
        rw [h1, mul_sub] at h0 ⊢
        rw [sum_sub_distrib] at d0 ⊢
        have := le_abs_self (Fintype.card Y * hit g p' u - ∑ x, p' x)
        have := neg_abs_le (Fintype.card Y * hit g p' u - ∑ x, p' x)
        rw [abs_le]; constructor <;> linarith
    _ = _ := by
        simp only [mul_add, sum_add_distrib, m, ← sum_mul, hY.sum]; ring

/-- **Offset form of the unlinkability lemma, with smoothing.** b uniform and public, rk conditioned into b + T, g any
family not depending on b, P' ≤ P any smoothed weight. Only the uniform-u second moment appears. -/
theorem unlink_bound' {μ : K → ℝ} (hμ : IsLaw μ) (g : K → S → X → Y) {T : Finset Y} (hT : T.Nonempty)
    (P P' : X × S → ℝ) (hP : ∀ z, 0 ≤ P z) (hP' : ∀ z, P' z ≤ P z) (hm : 0 < ∑ z, P z) :
    ∑ k, μ k * ∑ b, unif Y b *
      tv (push (fun z : X × S => (g k z.2 z.1, z.2)) (condT (g k) (shiftT b T) P))
       (fun v => unifOn (shiftT b T) v.1 * (marg P v.2 / ∑ z, P z))
      ≤ (∑ s, Real.sqrt (mom2 μ (unif Y) (fun k => g k s) (fun x => P' (x, s))) + 2 * ∑ z, (P z - P' z))
        / ∑ z, P z := by
  have hY : IsLaw (unif Y) := unif_isLaw
  have step : ∀ k, ∑ b, unif Y b *
      tv (push (fun z : X × S => (g k z.2 z.1, z.2)) (condT (g k) (shiftT b T) P))
       (fun v => unifOn (shiftT b T) v.1 * (marg P v.2 / ∑ z, P z))
      ≤ (∑ s, ∑ u, unif Y u * |Fintype.card Y * hit (g k s) (fun x => P' (x, s)) u - ∑ x, P' (x, s)|
          + 2 * ∑ z, (P z - P' z)) / ∑ z, P z := fun k => by
    refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (cond_fixed (g k) (T := shiftT b T) hT.map P hP hm) (hY.nonneg b)).trans ?_
    simp only [← mul_div_assoc, ← sum_div]
    refine div_le_div_of_nonneg_right ?_ hm.le
    simp only [mul_sum (s := (univ : Finset S))]
    rw [sum_comm, Fintype.sum_prod_type_right, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    rw [avg_offset hT]
    exact l1_smooth (g k s) _ _ fun x => hP' _
  refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (step k) (hμ.nonneg k)).trans ?_
  simp only [← mul_div_assoc, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ hm.le
  simp only [mul_add, sum_add_distrib, ← sum_mul, hμ.sum, one_mul]
  refine add_le_add ?_ le_rfl
  simp only [mul_sum (s := (univ : Finset S))]
  rw [sum_comm]
  exact sum_le_sum fun s _ => l1_le_mom2 hμ hY (fun k => g k s) _
end PublicOffsetSmoothing

section Two
variable {F F' a c X : Type*} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F'] [DecidableEq F']
  [Fintype a] [DecidableEq a] [Fintype c] [DecidableEq c] [Fintype X]

theorem coll_field (z z' : (a → F) × (c → F)) :
    (Fintype.card (c → F) : ℝ) * ∑ A : Matrix c a F, unif (Matrix c a F) A * ind (A *ᵥ z.1 + z.2) (A *ᵥ z'.1 + z'.2)
      ≤ 1 + Fintype.card (c → F) * ind z z' := by
  have hN : (0 : ℝ) < Fintype.card (c → F) := by positivity
  by_cases h : z = z'
  · subst h; simp [ind, (unif_isLaw (Y := Matrix c a F)).sum]
  · have := universal_field (F := F) (a := a) (c := c) id injective_id z z' h
    rw [le_div_iff₀' hN] at this
    simpa [ind, h] using this

/-- uniform pair of matrices = uniform A over R_q = F × F' -/
noncomputable def μ2 (F F' a c : Type*) [Fintype (Matrix c a F)] [Fintype (Matrix c a F')]
    (k : Matrix c a F × Matrix c a F') : ℝ := unif _ k.1 * unif _ k.2

theorem μ2_isLaw : IsLaw (μ2 F F' a c) := unif_isLaw.prod unif_isLaw

/-- **Two-prime bound**: the second moment mom2, which bounds eps^2, is ≤ q^n Col(r mod q) + p^n Col(r mod p) + p'^n Col(r mod p'), for any t. -/
theorem mom2_two (π : X → (a → F) × (c → F)) (π' : X → (a → F') × (c → F'))
    (t : Matrix c a F × Matrix c a F' → (c → F) × (c → F')) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    mom2 (μ2 F F' a c) (unif _)
      (fun k x => t k + (k.1 *ᵥ (π x).1 + (π x).2, k.2 *ᵥ (π' x).1 + (π' x).2)) p
      ≤ Fintype.card (c → F) * Fintype.card (c → F') * colp (fun x => (π x, π' x)) p
        + Fintype.card (c → F) * colp π p + Fintype.card (c → F') * colp π' p := by
  have ip : ∀ {A B : Type _} [DecidableEq A] [DecidableEq B] (y u : A) (y' u' : B),
      ind (y, y') (u, u') = ind y u * ind y' u' := fun y u y' u' => by
    simp only [ind, Prod.mk.injEq, ite_and]; split_ifs <;> simp
  have ip' : ∀ (y u : (a → F) × (c → F)) (y' u' : (a → F') × (c → F')),
      ind (y, y') (u, u') = ind y u * ind y' u' := fun y u y' u' => by
    simp only [ind, Prod.mk.injEq (fst := y), ite_and]; split_ifs <;> simp
  rw [mom2_eq]
  simp only [colp, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun x' _ => ?_
  have c1 := coll_field (π x) (π x')
  have c2 := coll_field (π' x) (π' x')
  have k : kern (μ2 F F' a c) (unif _)
      (fun k x => t k + (k.1 *ᵥ (π x).1 + (π x).2, k.2 *ᵥ (π' x).1 + (π' x).2)) x x'
      ≤ (1 + Fintype.card (c → F) * ind (π x) (π x')) * (1 + Fintype.card (c → F') * ind (π' x) (π' x')) - 1 := by
    rw [kern_unif μ2_isLaw]
    refine sub_le_sub_right (le_trans (le_of_eq ?_) (mul_le_mul c1 c2
      (mul_nonneg (by positivity) (sum_nonneg fun A _ => mul_nonneg (unif_isLaw.nonneg _) (ind_nonneg _ _)))
      (add_nonneg zero_le_one (mul_nonneg (by positivity) (ind_nonneg _ _))))) 1
    rw [Fintype.card_prod, Nat.cast_mul, mul_mul_mul_comm, sum_mul_sum, Fintype.sum_prod_type]
    congr 1
    refine sum_congr rfl fun A _ => sum_congr rfl fun A' _ => ?_
    have : ∀ (w y y' : (c → F) × (c → F')), ind (w + y) (w + y') = ind y y' := fun w y y' => by
      simp only [ind, add_right_inj]
    rw [this, ip, μ2]; ring
  refine (mul_le_mul_of_nonneg_left k (mul_nonneg (hp _) (hp _))).trans (le_of_eq ?_)
  rw [ip']; ring

variable {R M W J C : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype M]
  [Module R ((c → F) × (c → F'))] [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Nonempty C]

local notation "Y" => (c → F) × (c → F')
local notation "K" => Matrix c a F × Matrix c a F'

/-- same set-up with T replaced by b + T and rejection constant M' -/
def Setup.at (S : Setup R M Y W J C) (b : Y) (M' : ℝ) : Setup R M Y W J C :=
  {S with T := shiftT b S.T, Mr := M'}

/-- eps_U' : key-free -/
noncomputable def Setup.epsU' (S : Setup R M Y W J C) (π : M → (a → F) × (c → F))
    (π' : M → (a → F') × (c → F')) (P' : M × (C × M) → ℝ) : ℝ :=
  (∑ v : C × M, Real.sqrt
      (Fintype.card (c → F) * Fintype.card (c → F') * colp (fun x => (π x, π' x)) (fun r => P' (r, v))
        + Fintype.card (c → F) * colp π (fun r => P' (r, v))
        + Fintype.card (c → F') * colp π' (fun r => P' (r, v)))
    + 2 * ∑ z, (S.joint z - P' z)) / ∑ r, S.ρ r

/-- **Signer hiding, end to end.** R_q = F × F', A uniform, public offset b uniform, (rho, tag, m) any
function of (A, b, H, rk). Signer with key s and constant M1 versus signer with key s' and constant M2
(signer of an output: s' = 0, M2 = 1, delta' = 0). The test sees (A, b, s, s', rk, c, Z, H). -/
theorem unlink_public_offset (S : Setup R M Y W J C) (s s' : M) (M1 M2 : ℝ)
    (h : (S.at 0 M1).OK s) (h' : (S.at 0 M2).OK s')
    (π : M → (a → F) × (c → F)) (π' : M → (a → F') × (c → F')) (f : K → M →ₗ[R] Y)
    (hf : ∀ k x, f k x = (k.1 *ᵥ (π x).1 + (π x).2, k.2 *ᵥ (π' x).1 + (π' x).2))
    (P' : M × (C × M) → ℝ) (hP0 : ∀ z, 0 ≤ P' z) (hP1 : ∀ z, P' z ≤ S.joint z)
    (j : K → Y → (W × J → C) → Y → J)
    (φ : K → Y → Y → C → M → (W × J → C) → ℝ) (hφ : ∀ k b x y z w, |φ k b x y z w| ≤ 1 / 2) :
    ∑ k, μ2 F F' a c k * ∑ b, unif Y b *
      |(S.at b M1).realA (f k) s (j k b) (φ k b) - (S.at b M2).realA (f k) s' (j k b) (φ k b)|
      ≤ (S.at 0 M1).δ s + (S.at 0 M2).δ s' + 2 * S.epsU' π π' P'
      + (1 / 2) * (1 + Fintype.card C) * (M1 / (1 - (S.at 0 M1).δ s) + M2 / (1 - (S.at 0 M2).δ s'))
        * Real.sqrt (Fintype.card J * ∑ k, μ2 F F' a c k * colp (fun y => S.hi (f k y)) S.D) := by
  have hμ : IsLaw (μ2 F F' a c) := μ2_isLaw
  have hY : IsLaw (unif Y) := unif_isLaw
  have hd : 0 < 1 - (S.at 0 M1).δ s := by linarith [h.δ]
  have hd' : 0 < 1 - (S.at 0 M2).δ s' := by linarith [h'.δ]
  have hM : 0 < M1 := h.M
  have hM' : 0 < M2 := h'.M
  have hT : S.T.Nonempty := map_nonempty.mp h.T
  have hD : IsLaw S.D := h.D
  have sj : ∑ z, S.joint z = ∑ r, S.ρ r := h.sum_joint'
  generalize hc : (1 / 2) * (1 + (Fintype.card C : ℝ))
        * (M1 / (1 - (S.at 0 M1).δ s) + M2 / (1 - (S.at 0 M2).δ s')) = c0
  have fx : ∀ k b, |(S.at b M1).realA (f k) s (j k b) (φ k b) - (S.at b M2).realA (f k) s' (j k b) (φ k b)|
      ≤ (S.at 0 M1).δ s + (S.at 0 M2).δ s' + (S.at b M1).tvU (f k) s + (S.at b M1).tvU (f k) s'
        + c0 * Real.sqrt (Fintype.card J * colp (fun y => S.hi (f k y)) S.D) := fun k b => by
    rw [← hc]
    exact Setup.adapt_fixed (S := S.at b M1) M2 ⟨h.D, h.ρ0, h.ρ1, h.M, hT.map, h.δ⟩
      ⟨h'.D, h'.ρ0, h'.ρ1, h'.M, hT.map, h'.δ⟩ (f k) (j k b) (φ k b) (hφ k b)
  have u : ∀ x, ∑ k, μ2 F F' a c k * ∑ b, unif Y b * (S.at b M1).tvU (f k) x ≤ S.epsU' π π' P' := fun x => by
    refine (unlink_bound' hμ (fun k (_ : C × M) r => f k x + f k r) hT S.joint P' h.joint0 hP1
      (sj ▸ h.ρ1)).trans ?_
    rw [Setup.epsU', sj]
    refine div_le_div_of_nonneg_right (add_le_add (sum_le_sum fun v _ => Real.sqrt_le_sqrt ?_) le_rfl) h.ρ1.le
    have := mom2_two π π' (fun k => f k x) (fun r => P' (r, v)) fun _ => hP0 _
    simpa only [← hf] using this
  have v := jensen_sqrt _ (fun k => Fintype.card J * colp (fun y => S.hi (f k y)) S.D) hμ fun k =>
    mul_nonneg (by positivity) (sum_nonneg fun y _ => sum_nonneg fun y' _ =>
      mul_nonneg (mul_nonneg (hD.nonneg _) (hD.nonneg _)) (ind_nonneg _ _))
  simp only [mul_left_comm (μ2 F F' a c _) (Fintype.card J : ℝ), ← mul_sum] at v
  have v' := mul_le_mul_of_nonneg_left v (show 0 ≤ c0 by rw [← hc]; positivity)
  refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (fx k b) (hY.nonneg b)) (hμ.nonneg k)).trans ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, hμ.sum, hY.sum, one_mul,
    mul_left_comm (μ2 F F' a c _) c0, ← mul_sum]
  linarith [u s, u s']
end Two

/-- realA is a probability law when both samplers terminate, so a [0,1]-test ψ is the
[-1/2,1/2]-test ψ - 1/2 and unlink_public_offset bounds the distinguishing advantage. -/
theorem realA_shift {R M Y W J C : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype M]
    [AddCommGroup Y] [Module R Y] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Nonempty C]
    (S : Setup R M Y W J C) (f : M →ₗ[R] Y) (s : M) (j : (W × J → C) → Y → J)
    (φ : Y → C → M → (W × J → C) → ℝ) (e : ℝ)
    (h1 : 0 < ∑ r, if f s + f r ∈ S.T then S.ρ r else 0)
    (h2 : ∀ i H, 0 < pH (fun y => (S.hi (f y), (i : J))) S.D (S.acc s) H) :
    S.realA f s j (fun a b c d => φ a b c d - e) = S.realA f s j φ - e := by
  have hH : IsLaw (unif (W × J → C)) := unif_isLaw
  have r1 : ∑ r, S.rand f (f s) r = 1 := by unfold Setup.rand; rw [← sum_div]; exact div_self h1.ne'
  have y1 : ∀ (i : J) H, ∑ y, S.D y * S.acc s y (H (S.hi (f y), i))
      / pH (fun y => (S.hi (f y), i)) S.D (S.acc s) H = 1 := fun i H => by
    rw [← sum_div]; exact div_self (h2 i H).ne'
  simp only [Setup.realA, mul_sub, sum_sub_distrib, ← sum_mul, y1, hH.sum, r1, one_mul]

section Link
open ListRejectionSig.Shift
variable {R M1 M2 Y W C Rho Msg : Type*} [CommRing R] [AddCommGroup M1] [AddCommGroup M2] [Module R M1]
  [Module R M2] [Fintype M1] [Fintype M2] [AddCommGroup Y] [Module R Y] [Fintype Y] [DecidableEq Y]
  [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype Rho] [DecidableEq Rho] [Fintype Msg] [DecidableEq Msg]

def withH (P : Params R M1 M2 Y W Rho Msg) (ι : C → R) (H : W × (Rho × Msg) → C) :
    Params R M1 M2 Y W Rho Msg := {P with H := fun w ρ m => ι (H (w, (ρ, m)))}

/-- A test ψ of rk, the host's shift of the device's reply and H, with the message chosen from H and rk,
is the test ψ ∘ view of (rk, c, Z, H). So the bounds on realA cover the published signature. -/
theorem published_eq (P : Params R M1 M2 Y W Rho Msg) (S : Setup R (M1 × M2) Y W (Rho × Msg) C)
    (m : (W × (Rho × Msg) → C) → Y → Msg) (hhi : S.hi = P.hi) (f : M1 × M2 →ₗ[R] Y) (hf : ∀ x, f x = P.f x)
    (s : M1 × M2) (ψ : Y → R × M1 × W → (W × (Rho × Msg) → C) → ℝ) :
    ∑ r, S.rand f (f s) r * ∑ H, unif (W × (Rho × Msg) → C) H * ∑ y,
      S.D y * S.acc s y (H (S.hi (f y), (P.Hrk (f s + f r), m H (f s + f r))))
        / pH (fun y => (S.hi (f y), (P.Hrk (f s + f r), m H (f s + f r)))) S.D (S.acc s) H *
      ψ (f s + f r) ((withH P S.ι H).shift (f s) r
        ((withH P S.ι H).devReply s y (P.Hrk (f s + f r)) (m H (f s + f r)))) H
    = S.realA f s (fun H rk => (P.Hrk rk, m H rk)) (fun rk c Z H => ψ rk (P.view rk (S.ι c) Z) H) := by
  unfold Setup.realA
  refine sum_congr rfl fun r _ => congrArg _ (sum_congr rfl fun H _ => congrArg _
    (sum_congr rfl fun y _ => congrArg _ ?_))
  have := (withH P S.ι H).shift_eq_view s y r (P.Hrk (P.f s + P.f r)) (m H (P.f s + P.f r))
  simp only [hf, hhi]
  exact congrArg (fun x => ψ _ x H) this
end Link

section Delta
variable {X V : Type*} [Fintype X] [Fintype V]

/-- One trial: accepted mass ≤ ideal pointwise; rejected mass = ideal (1 + delta/(M-1));
the law of the source given rejection is ≤ p/(1 - 1/M). -/
theorem trial_facts {p q : X → ℝ} {M : ℝ} (hp : ∀ x, 0 ≤ p x) (hq : IsLaw q) (hM : 1 < M) :
    (∀ x, p x * min 1 (q x / (M * p x)) ≤ q x / M) ∧
    1 - pacc p q M = (1 - 1 / M) * (1 + delta p q M / (M - 1)) ∧
    ∀ x, p x * (1 - min 1 (q x / (M * p x))) / (1 - pacc p q M) ≤ p x / (1 - 1 / M) := by
  have h0 : 0 < M := by linarith
  have h1 : 0 < M - 1 := by linarith
  have h2 : 0 < 1 - 1 / M := by rw [sub_pos, div_lt_one h0]; exact hM
  refine ⟨fun x => ?_, ?_, fun x => ?_⟩
  · rw [mul_acc _ _ _ (hp x) (hq.nonneg x) h0]; exact min_le_right _ _
  · rw [pacc_eq hp hq h0]; field_simp; ring
  · have a : 0 ≤ min 1 (q x / (M * p x)) :=
      le_min zero_le_one (div_nonneg (hq.nonneg x) (mul_nonneg h0.le (hp x)))
    refine div_le_div₀ (hp x) (mul_le_of_le_one_right (hp x) (by linarith)) h2 ?_
    rw [pacc_eq hp hq h0]
    have : (1 - delta p q M) / M ≤ 1 / M := by gcongr; linarith [delta_nonneg (p := p) (q := q) (M := M)]
    linarith
end Delta
end ListRejectionSig.ListSignerMasking

#print axioms ListRejectionSig.ListSignerMasking.avg_offset
#print axioms ListRejectionSig.ListSignerMasking.unlink_bound'
#print axioms ListRejectionSig.ListSignerMasking.mom2_two
#print axioms ListRejectionSig.ListSignerMasking.unlink_public_offset
#print axioms ListRejectionSig.ListSignerMasking.realA_shift
#print axioms ListRejectionSig.ListSignerMasking.published_eq
#print axioms ListRejectionSig.ListSignerMasking.trial_facts
