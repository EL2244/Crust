import QuantumRewinding.CollapsingGames
import QuantumEngine.ChebyshevWindow
/-! Cut (a filter that is a function of an effect) and Amp (amplification from a start state). -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section cut
variable {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F}
theorem gram_fn (hι : ι† ∘ₗ ι = 1) (hY : Proj Y) {K : E →ₗ[ℂ] F} {x : ℝ → ℂ × ℂ}
    (h : ∀ (σ : ℝ) v, (ι† ∘ₗ Y ∘ₗ ι) v = (σ : ℂ) • v → K v = (x σ).1 • (1 - Y) (ι v) + (x σ).2 • Y (ι v)) :
    IsFn (ι† ∘ₗ Y ∘ₗ ι) (fun σ => (pln σ (x σ) : ℝ)) (K† ∘ₗ K) := by
  intro σ v hv
  have hX := (X_pos (ι := ι) hY).sym
  refine InnerProductSpace.ext_inner_left_basis (eb hX).toBasis fun i => ?_
  rw [OrthonormalBasis.coe_toBasis]
  have e1 : ⟪ι (eb hX i), ι v⟫_ℂ = ⟪eb hX i, v⟫_ℂ := by
    rw [← adjoint_inner_right, show ι† (ι v) = v from LinearMap.congr_fun hι v]
  have e2 : ⟪ι (eb hX i), Y (ι v)⟫_ℂ = σ * ⟪eb hX i, v⟫_ℂ := by
    rw [← adjoint_inner_right, show ι† (Y (ι v)) = (σ : ℂ) • v from hv, inner_smul_right]
  have c := (isFn_self (X := ι† ∘ₗ Y ∘ₗ ι)).coord hX v i
  rw [hv, inner_smul_right] at c
  rw [comp_apply, adjoint_inner_right, h _ _ hv, h _ _ (eb_eig hX i)]
  simp only [LinearMap.sub_apply, Module.End.one_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_sub_right, hY.sym (ι (eb hX i)), hY.ap, e1, e2]
  rcases mul_eq_mul_right_iff.1 c with c | c
  · rw [← Complex.ofReal_injective c, pln]
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj']; ring
  · simp [c]
/-- Phase estimation with the window w: the Kraus operator of the Fourier outcome g. -/
def peK (w : ℕ → ℝ) (R : F →ₗ[ℂ] F) (n g : ℕ) : F →ₗ[ℂ] F :=
  (((√n)⁻¹ : ℝ) : ℂ) • ∑ j ∈ range n, ((w j : ℂ) * (root n ^ g) ^ j) • R ^ j
/-- ι, then phase estimation, with the outcome kept in a register. -/
def pe (ι : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F) (w : ℕ → ℝ) (n : ℕ) : E →ₗ[ℂ] Reg (Fin n) F :=
  col fun g => peK w (Rot ι Y) n g ∘ₗ ι
/-- The flag: πg/n is within θc of a multiple of π. -/
def Fl (θc : ℝ) (n g : ℕ) : Prop := Real.sin (Real.pi * g / n) ^ 2 ≤ Real.sin θc ^ 2
open Classical in
def flag (θc : ℝ) (n : ℕ) : Reg (Fin n) F →ₗ[ℂ] Reg (Fin n) F := blk fun g => if Fl θc n g then 1 else 0
theorem flag_proj (θc : ℝ) (n : ℕ) : Proj (flag (F := F) θc n) := by
  classical exact blk_proj fun _ => Proj.one.ite _
/-- The accepted branch of Cut: estimate, keep the flag, undo, find the ancillas clean. -/
def cut (ι : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F) (θ1 θ2 : ℝ) (N n : ℕ) : E →ₗ[ℂ] E :=
  (pe ι Y (chW ((θ2 - θ1) / 2) N) n)† ∘ₗ flag ((θ1 + θ2) / 2) n ∘ₗ pe ι Y (chW ((θ2 - θ1) / 2) N) n
def peC (w : ℕ → ℝ) (n g : ℕ) (σ : ℝ) : ℂ × ℂ :=
  ((((√n)⁻¹ : ℝ) : ℂ) * ∑ j ∈ range n, (w j : ℂ) * (root n ^ g) ^ j * (rotc σ (1, 1) j).1,
   (((√n)⁻¹ : ℝ) : ℂ) * ∑ j ∈ range n, (w j : ℂ) * (root n ^ g) ^ j * (rotc σ (1, 1) j).2)
theorem pln_pe (w : ℕ → ℝ) (n g : ℕ) (θ : ℝ) : pln (Real.sin θ ^ 2) (peC w n g (Real.sin θ ^ 2))
    = (‖ampw w n θ g‖ ^ 2 + ‖ampw w n (-θ) g‖ ^ 2) / (2 * n) := by
  set a := ∑ j ∈ range n, (w j : ℂ) * (root n ^ g) ^ j * (rotc (Real.sin θ ^ 2) (1, 1) j).1 with ha
  set b := ∑ j ∈ range n, (w j : ℂ) * (root n ^ g) ^ j * (rotc (Real.sin θ ^ 2) (1, 1) j).2 with hb
  have e1 : ampw w n θ g = a * Real.cos θ + Complex.I * (b * Real.sin θ) := by
    rw [ampw, ha, hb, sum_mul, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [cis_eq, ← (rotc_trig1 θ j).1, ← (rotc_trig1 θ j).2, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  have e2 : ampw w n (-θ) g = a * Real.cos θ - Complex.I * (b * Real.sin θ) := by
    rw [ampw, ha, hb, sum_mul, sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [cis_eq, mul_neg, Real.cos_neg, Real.sin_neg, ← (rotc_trig1 θ j).1, ← (rotc_trig1 θ j).2,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  rw [e1, e2, nadd, nsub, pln, ← Real.cos_sq']
  simp only [peC, ← ha, ← hb, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_I,
    inv_sqrt_sq]
  ring
theorem pe_fn (hι : ι† ∘ₗ ι = 1) (hY : Proj Y) (w : ℕ → ℝ) (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    IsFn (ι† ∘ₗ Y ∘ₗ ι) (fun σ => ((∑ g ∈ range n, if p g then pln σ (peC w n g σ) else 0 : ℝ) : ℂ))
      ((pe ι Y w n)† ∘ₗ (blk fun g : Fin n => if p g then 1 else 0) ∘ₗ pe ι Y w n) := by
  intro σ v hv
  rw [pe, adj_col, blk_col, row_col, LinearMap.sum_apply]
  simp only []
  rw [← Fin.sum_univ_eq_sum_range (fun g => if p g then pln σ (peC w n g σ) else 0), Complex.ofReal_sum, Finset.sum_smul]
  refine sum_congr rfl fun g _ => ?_
  split_ifs
  · exact gram_fn hι hY (K := peK w (Rot ι Y) n g ∘ₗ ι) (x := peC w n g) (fun σ v hv => by
      have t : ∀ j, (Rot ι Y ^ j) (ι v) = ((rotc σ (1, 1) j).1 : ℂ) • (1 - Y) (ι v)
          + ((rotc σ (1, 1) j).2 : ℂ) • Y (ι v) := fun j => by rw [← rot_pow (piso_of hι rfl) hY hv (1, 1) j]; simp
      simp only [comp_apply, peK, peC, LinearMap.smul_apply, LinearMap.sum_apply, t, smul_add, smul_smul,
        Finset.sum_add_distrib, ← Finset.sum_smul]) σ v hv
  · simp
theorem pln_tot {w : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n) (hw : ∑ j ∈ range n, w j ^ 2 = 1) (θ : ℝ) :
    ∑ g ∈ range n, pln (Real.sin θ ^ 2) (peC w n g (Real.sin θ ^ 2)) = 1 := by
  have n0 : (0 : ℝ) < n := by positivity
  simp only [pln_pe, ← sum_div, sum_add_distrib, ampw_sum hn hw]; field_simp; ring
theorem pe_iso (hι : ι† ∘ₗ ι = 1) (hY : Proj Y) {w : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n) (hw : ∑ j ∈ range n, w j ^ 2 = 1) :
    (pe ι Y w n)† ∘ₗ pe ι Y w n = 1 := by
  have hX := (X_pos (ι := ι) hY).sym
  refine (eb hX).toBasis.ext fun i => ?_
  have := pe_fn hι hY w n (fun _ => True) _ _ (eb_eig hX i)
  obtain ⟨θ, -, -, e⟩ := exists_angle (el_mem (piso_of hι rfl) hY i).1 (el_mem (piso_of hι rfl) hY i).2
  simp only [if_true, e, pln_tot hn hw, Complex.ofReal_one, one_smul] at this
  simpa [blk_one] using this
/-- The filter lemma. -/
theorem cut_spec (hι : ι† ∘ₗ ι = 1) (hY : Proj Y) {θ1 θ2 : ℝ} (h0 : 0 ≤ θ1) (h12 : θ1 ≤ θ2) (h2 : θ2 ≤ Real.pi / 2)
    {N n : ℕ} (hN : N < n) (hn : 2 ≤ n) :
    ∃ f : ℝ → ℝ, IsFn (ι† ∘ₗ Y ∘ₗ ι) (fun σ => (f σ : ℂ)) (cut ι Y θ1 θ2 N n) ∧ ∀ σ, 0 ≤ σ → σ ≤ 1 →
      0 ≤ f σ ∧ f σ ≤ 1 ∧ (σ ≤ Real.sin θ1 ^ 2 → 1 - 4 * (N + 1) * Real.exp (-(N * (θ2 - θ1))) ≤ f σ) ∧
      (Real.sin θ2 ^ 2 ≤ σ → f σ ≤ 4 * (N + 1) * Real.exp (-(N * (θ2 - θ1)))) := by
  classical
  have p := Real.pi_pos
  have n0 : (0 : ℝ) < n := by positivity
  have d0 : 0 ≤ (θ2 - θ1) / 2 := by linarith
  have d1 : (θ2 - θ1) / 2 < Real.pi / 2 := by linarith
  refine ⟨_, pe_fn hι hY _ n (Fl ((θ1 + θ2) / 2) n), fun σ s0 s1 => ?_⟩
  obtain ⟨θ, t0, t1, rfl⟩ := exists_angle s0 s1
  set a : ℕ → ℝ := fun g => pln (Real.sin θ ^ 2) (peC (chW ((θ2 - θ1) / 2) N) n g (Real.sin θ ^ 2)) with ha
  have a0 : ∀ g, 0 ≤ a g := fun g => by rw [ha]; simp only [pln_pe]; positivity
  have tot : ∑ g ∈ range n, (if Fl ((θ1 + θ2) / 2) n g then a g else 0)
      + ∑ g ∈ range n, (if Fl ((θ1 + θ2) / 2) n g then 0 else a g) = 1 := by
    rw [← pln_tot hn (chW_sq d0 d1 hN) θ, ← sum_add_distrib]
    exact sum_congr rfl fun g _ => by split_ifs <;> simp [ha]
  have far : ∀ g : ℕ, (θ + (θ2 - θ1) / 2 ≤ (θ1 + θ2) / 2 ∧ Real.sin ((θ1 + θ2) / 2) ^ 2 ≤ Real.sin (Real.pi * g / n) ^ 2) ∨
      ((θ1 + θ2) / 2 + (θ2 - θ1) / 2 ≤ θ ∧ Real.sin (Real.pi * g / n) ^ 2 ≤ Real.sin ((θ1 + θ2) / 2) ^ 2) →
      a g ≤ 4 * (N + 1) * Real.exp (-(N * (θ2 - θ1))) / n := fun g h => by
    have b1 := ampw_far d0 d1 hN θ g (cos_far t0 t1 (by linarith) (by linarith) d0 h)
    have b2 := ampw_far d0 d1 hN (-θ) g (by
      rw [← Real.cos_neg, show -(-θ - Real.pi * g / n) = θ - -(Real.pi * g / n) by ring]
      exact cos_far (θc := (θ1 + θ2) / 2) t0 t1 (by linarith) (by linarith) d0 (by rwa [Real.sin_neg, neg_sq]))
    rw [show 2 * (N : ℝ) * ((θ2 - θ1) / 2) = N * (θ2 - θ1) by ring] at b1 b2
    rw [ha]; simp only [pln_pe]
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith) n0.le
  have sm : ∀ b : ℕ → ℝ, (∀ g, b g ≤ 4 * (N + 1) * Real.exp (-(N * (θ2 - θ1))) / n) →
      ∑ g ∈ range n, b g ≤ 4 * (N + 1) * Real.exp (-(N * (θ2 - θ1))) := fun b hb =>
    (sum_le_card_nsmul _ _ _ fun g _ => hb g).trans_eq (by rw [card_range, nsmul_eq_mul]; field_simp)
  have u0 : 0 ≤ ∑ g ∈ range n, (if Fl ((θ1 + θ2) / 2) n g then 0 else a g) :=
    sum_nonneg fun g _ => by split_ifs; exacts [le_rfl, a0 g]
  refine ⟨sum_nonneg fun g _ => by split_ifs; exacts [a0 g, le_rfl], by linarith, fun h => ?_, fun h => sm _ fun g => ?_⟩
  · have t := angle_le t0 t1 h0 (by linarith) h
    have := sm (fun g => if Fl ((θ1 + θ2) / 2) n g then 0 else a g) fun g => by
      split_ifs with k
      exacts [by positivity, far g (Or.inl ⟨by linarith, (not_le.1 k).le⟩)]
    linarith
  · have t := angle_le (by linarith) h2 t0 t1 h
    split_ifs with k
    exacts [far g (Or.inr ⟨by linarith, k⟩), by positivity]
end cut

section amp
/-- c ↦ c s. -/
def ket (s : F) : ℂ →ₗ[ℂ] F := LinearMap.toSpanSingleton ℂ F s
theorem ket_ap (s : F) (c : ℂ) : ket s c = c • s := rfl
theorem bra_ap (s y : F) : (ket s)† y = ⟪s, y⟫_ℂ := by
  have := adjoint_inner_right (ket s) 1 y
  simpa [ket_ap] using this
/-- Amp: at most C tries.  A try prepares s, applies Rot^j for a uniform j < m, where Rot reflects about s and about the
image of κ, and measures that image.  On success it removes the ancillas (κ†); else it measures all and starts anew. -/
def ampP (s : F) (κ : E →ₗ[ℂ] F) (m : ℕ) : ℕ → Prog ℂ E Unit
  | 0 => Prog.stop
  | C + 1 => (Prog.meas (fun _ : Fin m => ()) fun j =>
        (((√m)⁻¹ : ℝ) : ℂ) • (κ† ∘ₗ (Rot (ket s) (κ ∘ₗ κ†) ^ (j : ℕ)) ∘ₗ ket s)).add
      ((Prog.meas (fun _ : Fin m × Ix F => ()) fun x => (((√m)⁻¹ : ℝ) : ℂ) • ((ket (stdOrthonormalBasis ℂ F x.2))† ∘ₗ
        (1 - κ ∘ₗ κ†) ∘ₗ (Rot (ket s) (κ ∘ₗ κ†) ^ (x.1 : ℕ)) ∘ₗ ket s)).bind fun _ => ampP s κ m C)
/-- The factor by which Amp multiplies the weight σ of the good part. -/
def gain (m : ℕ) (σ : ℝ) : ℕ → ℝ
  | 0 => 0
  | C + 1 => g1 m σ + (1 - g1 m σ * σ) * gain m σ C
theorem gain_eq (m : ℕ) (σ : ℝ) (C : ℕ) : gain m σ C * σ = 1 - (1 - g1 m σ * σ) ^ C := by
  induction C with
  | zero => simp [gain]
  | succ C ih => rw [gain, add_mul, mul_assoc, ih]; ring
theorem gain_nonneg {m : ℕ} (hm : 0 < m) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (C : ℕ) : 0 ≤ gain m σ C := by
  induction C with
  | zero => exact le_rfl
  | succ C ih => exact add_nonneg (g1_nonneg _ _) (mul_nonneg (sub_nonneg.2 (g1_one hm h0 h1)) ih)
theorem gain_one {m : ℕ} (hm : 0 < m) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (C : ℕ) : gain m σ C * σ ≤ 1 := by
  rw [gain_eq]; exact sub_le_self _ (pow_nonneg (sub_nonneg.2 (g1_one hm h0 h1)) _)
theorem gain_le {m : ℕ} (hm : 0 < m) {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1) (C : ℕ) : gain m σ C ≤ 4 * C * m ^ 2 := by
  have a := one_add_mul_le_pow (a := -(g1 m σ * σ)) (by linarith [g1_one hm h0.le h1]) C
  have b := mul_le_mul_of_nonneg_left (g1_le m h0.le h1) (Nat.cast_nonneg C)
  refine le_of_mul_le_mul_right ?_ h0
  rw [gain_eq, sub_eq_add_neg 1 (g1 m σ * σ)]; linarith
theorem gain_low {m : ℕ} {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (h : 1 ≤ 2 * σ * m ^ 2) (C : ℕ) :
    1 - (3 / 4) ^ C ≤ gain m σ C * σ := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at h)
  rw [gain_eq]
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.2 (g1_one hm h0 h1)) (by linarith [g1_low h1 h]) _) _

variable {s : F} {κ : E →ₗ[ℂ] F} (hs : ‖s‖ = 1) (hκ : PIso κ)
include hs in
theorem ket_piso : PIso (ket s) := by
  ext; simp [ket_ap, bra_ap, hs]
include hs hκ
theorem try_good (j : ℕ) (c : ℂ) : κ† ((Rot (ket s) (κ ∘ₗ κ†) ^ j) (ket s c))
    = (((rotc (‖κ† s‖ ^ 2) (1, 1) j).2 : ℂ) * c) • κ† s := by
  have hv : ((ket s)† ∘ₗ (κ ∘ₗ κ†) ∘ₗ ket s) c = ((‖κ† s‖ ^ 2 : ℝ) : ℂ) • c := by
    simp only [comp_apply, bra_ap, ket_ap, map_smul, inner_smul_right, ← adjoint_inner_left, inner_self_eq_norm_sq_to_K,
      smul_eq_mul, mul_comm c]
    norm_cast
  have t := rot_pow (ket_piso hs) hκ.tgt hv (1, 1) j
  simp only [Complex.ofReal_one, one_smul, LinearMap.sub_apply, Module.End.one_apply, sub_add_cancel] at t
  rw [t]
  simp only [map_add, map_smul, map_sub, comp_apply, hκ.adj_ap, sub_self, smul_zero, zero_add, ket_ap, smul_smul]
theorem good_le : ‖κ† s‖ ^ 2 ≤ 1 := by
  rw [← ev_gram, hκ.tgt.ev_eq]; simpa [hs] using hκ.tgt.le s
/-- Every output of Amp is a multiple of the good part κ† s. -/
theorem ampP_out (m C : ℕ) : ∀ h c, ∃ a : ℂ, (ampP s κ m C).K h c = a • κ† s := by
  induction C with
  | zero => exact fun h => h.elim
  | succ C ih =>
    rintro (j | ⟨x, h⟩) c
    · exact ⟨_, (congrArg _ (try_good hs hκ _ c)).trans (smul_smul _ _ _)⟩
    · exact ih h _
theorem ampP_ex {m : ℕ} (hm : 0 < m) (f : E → ℝ) (hf : ∀ (a : ℂ) x, f (a • x) = ‖a‖ ^ 2 * f x) (C : ℕ) : ∀ c,
    (ampP s κ m C).ex (fun _ x => f x) c = ‖c‖ ^ 2 * (gain m (‖κ† s‖ ^ 2) C * f (κ† s)) := by
  induction C with
  | zero => intro c; simp [ampP, gain]
  | succ C ih =>
    intro c
    have m0 : (m : ℝ) ≠ 0 := by positivity
    have bad : ∀ j : ℕ, ‖(1 - κ ∘ₗ κ†) ((Rot (ket s) (κ ∘ₗ κ†) ^ j) (ket s c))‖ ^ 2
        = ‖c‖ ^ 2 * (1 - (rotc (‖κ† s‖ ^ 2) (1, 1) j).2 ^ 2 * ‖κ† s‖ ^ 2) := fun j => by
      have p := hκ.tgt.pyth ((Rot (ket s) (κ ∘ₗ κ†) ^ j) (ket s c))
      rw [← hκ.tgt.ev_eq, ev_gram, try_good hs hκ, ((rot_uni (ket_piso hs) hκ.tgt).pow j).norm] at p
      rw [eq_sub_of_add_eq' p]
      simp only [ket_ap, norm_smul, norm_mul, mul_pow, hs, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    simp only [ampP, Prog.ex_add, Prog.ex_bind, Prog.ex_meas, ih, LinearMap.smul_apply, comp_apply, try_good hs hκ, hf,
      nsmul, bra_ap, Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum,
      (stdOrthonormalBasis ℂ F).sum_sq_norm_inner_right, bad, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_sqrt_sq, Finset.sum_sub_distrib, gain, g1,
      Fin.sum_univ_eq_sum_range (fun j => (rotc (‖κ† s‖ ^ 2) (1, 1) j).2 ^ 2)]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
end amp

end QueryEngine
