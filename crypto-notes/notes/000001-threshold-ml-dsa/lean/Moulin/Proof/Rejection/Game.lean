import Moulin.Proof.Rejection.Gate
import Moulin.Proof.Rejection.InterD
open Shared
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Moulin.Rejection.Bridge
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Outcomes Moulin.Proof.Outcomes.Blocks Moulin.Proof.Nonce Common
variable {A Ω : Type} {k n : ℕ} [MeasurableSpace Ω] [Countable A]

def hist : ∀ t, HsD Ω (Fin k) (Fin 11264) t → History Ω k t
  | 0 => fun ω : Ω => (ω, Fin.elim0)
  | t + 1 => fun h : HsD Ω (Fin k) (Fin 11264) t × ObsD (Fin k) (Fin 11264) =>
      ((hist t h.1).1, Fin.snoc (hist t h.1).2 (conv h.2))
theorem measurable_next (t : ℕ) :
    Measurable fun p : History Ω k t × Shown k => ((p.1.1, Fin.snoc p.1.2 p.2) : History Ω k (t + 1)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
theorem measurable_hist : ∀ t, Measurable (hist (Ω := Ω) (k := k) t)
  | 0 => measurable_id.prodMk measurable_const
  | t + 1 => (measurable_next t).comp (f := fun h : HsD Ω (Fin k) (Fin 11264) t × ObsD (Fin k) (Fin 11264) =>
      (hist t h.1, conv h.2)) (((measurable_hist t).comp measurable_fst).prodMk (measurable_conv.comp measurable_snd))
theorem past_hist (t : ℕ) (h : HsD Ω (Fin k) (Fin 11264) (t + 1)) : (hist (t + 1) h).past = hist t h.1 :=
  Prod.ext rfl (Fin.init_snoc (α := fun _ => Shown k) (conv h.2) (hist t h.1).2)
variable (Z : Environment Ω A k n)
def moves (t : ℕ) (h : History Ω k t) : Ad.Move (Fin n) (Fin 4) A := Z.σ t h
theorem measurable_moves (t : ℕ) : Measurable (moves Z t) := measurable_to_countable' fun m => Z.measurable t m
def ch (t : ℕ) (h : HsD Ω (Fin k) (Fin 11264) t) : Ad.Move (Fin n) (Fin 4) A := moves Z t (hist t h)
theorem measurable_ch (t : ℕ) : Measurable (ch Z t) := (measurable_moves Z t).comp (measurable_hist t)
theorem used_eq : ∀ t h, usedD (ch Z) t h = used Z.σ t (hist t h)
  | 0, _ => rfl
  | t + 1, h => by
    rw [usedD, used, past_hist, used_eq t]
    unfold ch moves
    cases Z.σ t (hist t h.1) <;> rfl
theorem legal : LegalD (ch Z) := fun t h B j a e => by rw [used_eq]; exact Z.once t _ B j a e

variable (T : Fin n → Test A k) (O : Fin n → ActsD tries A (Fin k))
structure Match : Prop where
  v : ∀ i j a, (O i).v j a = place j (κ • (T i).ν a)
  p : ∀ i j a d (b : Block), (O i).p j a d (src.x b) = (T i).p a d (b.nonce j)
  nonneg : ∀ i j a d x, 0 ≤ (O i).p j a d x
  le_one : ∀ i j a x, ∑ d, (O i).p j a d x ≤ 1
def reply (β : Fin n → Block) (m : Ad.Move (Fin n) (Fin 4) A) : Measure (Shown k) :=
  Option.elim m (Measure.dirac (0, 0)) fun m => (T m.1).attempt m.2.2 ((β m.1).nonce m.2.1)
variable {T O}
theorem reply_eq (H : Match T O) (β : Fin n → Block) (m : Ad.Move (Fin n) (Fin 4) A) :
    (respondB rho O (fun i => src.x (β i)) m).map conv = reply T β m := by
  rcases hm : (m : Option (Fin n × Fin 4 × A)) with _ | ⟨i, j, a⟩
  · refine (Measure.map_dirac' measurable_conv _).trans ?_
    simp only [conv, fold_zero, Option.elim, reply]
  · exact step_eq (T i) (O i) j a (β i) (H.v i j a) fun d => H.p i j a d (β i)
theorem history_eq (H : Match T O) (β : Fin n → Block) : ∀ t, history T Z β t =
    (Mldsa.Renyi.law Z.coins (fun t => stepK (respondB rho O fun i => src.x (β i)) (ch Z t) (measurable_ch Z t)) t).map (hist t)
  | 0 => rfl
  | t + 1 => by
    have := Z.prob
    have hu (m) : respondB rho O (fun i => src.x (β i)) m Set.univ = 1 := respondB_univ H.nonneg H.le_one _ m
    have hK (t) : IsFiniteKernel (stepK (respondB rho O fun i => src.x (β i)) (ch Z t) (measurable_ch Z t)) :=
      stepK_finite _ (fun m => (hu m).le) _ _
    have hR : IsFiniteKernel (stepK (reply T β) (moves Z t) (measurable_moves Z t)) := stepK_finite _ (fun m => by
      rw [← reply_eq H, Measure.map_apply measurable_conv .univ, Set.preimage_univ, hu]) _ _
    have := Mldsa.Renyi.finite_law Z.coins
      (fun t => stepK (respondB rho O fun i => src.x (β i)) (ch Z t) (measurable_ch Z t)) t
    let F (h : History Ω k t) : Measure (History Ω k (t + 1)) :=
      (reply T β (moves Z t h)).map fun o => (h.1, Fin.snoc h.2 o)
    have mh (h : History Ω k t) : Measurable fun o : Shown k => ((h.1, Fin.snoc h.2 o) : History Ω k (t + 1)) :=
      (measurable_next t).comp measurable_prodMk_left
    have mF (S) (hS : MeasurableSet S) : Measurable fun h => F h S := by
      simp only [F, Measure.map_apply (mh _) hS]
      exact Kernel.measurable_kernel_prodMk_left (κ := stepK (reply T β) (moves Z t) (measurable_moves Z t))
        (measurable_next t hS)
    change (history T Z β t).bind F = _
    ext S hS
    rewrite [Measure.bind_apply hS (Measure.measurable_of_measurable_coe F mF).aemeasurable, history_eq H β t,
      lintegral_map (mF S hS) (measurable_hist t), Measure.map_apply (measurable_hist (t + 1)) hS]
    refine Eq.trans ?_ (Measure.compProd_apply (measurable_hist (t + 1) hS)).symm
    refine lintegral_congr fun h => ?_
    simp only [F]
    rewrite [Measure.map_apply (mh _) hS, ← reply_eq H, Measure.map_apply measurable_conv (mh _ hS)]
    rfl
theorem weight_eq {ι Ξ : Type} [Fintype Ξ] (S : Src Ξ ι) (hw : ∀ ξ ξ', S.w ξ = S.w ξ') (ξ : Fin n → Ξ) :
    ENNReal.ofReal (∏ i, S.w (ξ i)) = (Fintype.card (Fin n → Ξ) : ℝ≥0∞)⁻¹ := by
  have h1 : ∑ ξ : Fin n → Ξ, ∏ i, S.w (ξ i) = 1 := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    simp [S.sum_w]
  rw [sum_congr rfl fun ξ' _ => prod_congr rfl fun i _ => hw (ξ' i) (ξ i), sum_const, card_univ, nsmul_eq_mul] at h1
  have : Nonempty (Fin n → Ξ) := ⟨ξ⟩
  rw [eq_inv_of_mul_eq_one_right h1, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
theorem chance_eq (H : Match T O) (t : ℕ) {S : Set (History Ω k t)} (hS : MeasurableSet S) :
    chance T Z t S = procB src rho O Z.coins (ch Z) (measurable_ch Z) t (hist t ⁻¹' S) := by
  unfold chance procB
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    weight_eq src (fun _ _ => rfl), history_eq Z H, Measure.map_apply (measurable_hist t) hS]
  rewrite [← mul_sum, ENNReal.div_eq_inv_mul]
  rfl
theorem exact (k : ℕ) (hk : 1 ≤ k) : Bounded k (fun n Q ε => ENNReal.ofReal ((s0q : ℝ) ^ min n Q * (sigq : ℝ) ^ Q) ^
    (1 / ((512 : ℕ) : ℝ)) * ε ^ (511 / 512 : ℝ) + (min n Q : ℕ) * ENNReal.ofReal epsq) fun _ => True := by
  intro A Ω _ _ n T B hB Z t Q _ hQ S hS
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have := Z.prob
  have G (i) := gate (hB i).2.2
  have H1 : Match T fun i => acts (T i) (B i) := ⟨fun _ _ _ => rfl, fun i j a d b => by
    rw [← (whole_src b).2]; exact if_pos (whole_src b).1, fun i => (G i).nonneg, fun i => (G i).le_one⟩
  have H2 : Match (fun i => (T i).ideal) fun i => (acts (T i) (B i)).sim := ⟨fun _ j _ => by
      funext g; simp [ActsD.sim, Test.ideal, place], fun _ _ _ _ _ => rfl, fun i j a d _ => (G i).g_nonneg j a d,
    fun i j a _ => ((G i).g_le j a).trans (by norm_num)⟩
  have h := blocks (β := Fin n) (Fintype.card_fin _) flat_mixer (Fintype.card_fin 4).le
    (fun i => by have := (hB i).1; positivity) (fun i => by have := (hB i).1; have := (hB i).2.1; nlinarith)
    (fun i => by have := (hB i).1; linarith) (fun i => by have := (hB i).1; linarith) (fun _ => by positivity)
    (fun _ => le_rfl) G Ω Z.coins (ch Z) (measurable_ch Z) (legal Z) t Q (fun h => by rw [used_eq]; exact hQ _) _
    (measurable_hist t hS)
  rw [← chance_eq Z H1 t hS, ← chance_eq Z H2 t hS, Fintype.card_fin] at h
  refine h.trans_eq ?_
  norm_num
theorem Bounded.mono {k : ℕ} {f g : ℕ → ℕ → ℝ≥0∞ → ℝ≥0∞} {c c' : ℕ → Prop} (h : Bounded k f c) (hc : ∀ Q, c' Q → c Q)
    (hf : ∀ n Q ε, c' Q → f n Q ε ≤ g n Q ε) : Bounded k g c' :=
  fun A Ω _ _ n T B hB Z t Q q hQ S hS => (h A Ω n T B hB Z t Q (hc Q q) hQ S hS).trans (hf _ _ _ q)
theorem claim : Claim := fun k hk => by
  obtain ⟨-, -, -, s60, s64⟩ := numbers
  have sized {Q : ℕ} {u e : ℝ} {u' e' : ℝ≥0∞} (s : Sized Q u e) (hu : ENNReal.ofReal u = u') (he : ENNReal.ofReal e = e') :
      Bounded k (fun _ _ ε => u' * ε ^ (511 / 512 : ℝ) + e') (· ≤ Q) :=
    Bounded.mono (exact k hk) (fun _ _ => trivial) fun n M ε q => by
      rw [← hu, ← he]; exact add_le_add (mul_le_mul_left (s n M q).1 _) (s n M q).2
  have two (m : ℕ) : ENNReal.ofReal (1 / 2 ^ m) = 1 / 2 ^ m := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp
  refine ⟨Bounded.mono (exact k hk) (fun _ _ => trivial) fun n M ε _ => ?_,
    sized s60 (by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp) (two _),
    sized s64 (by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp) (two _)⟩
  have frac (a m : ℕ) : ENNReal.ofReal (a / 2 ^ m) = a / 2 ^ m := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp
  have one (a m : ℕ) : ENNReal.ofReal (1 + a / 2 ^ m) = 1 + a / 2 ^ m := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), frac, ENNReal.ofReal_one]
  have e0 : (s0q : ℝ) = 1 + (57693 : ℕ) / 2 ^ 79 := by norm_num [s0q]
  have e1 : (sigq : ℝ) = 1 + (120635 : ℕ) / 2 ^ 77 := by norm_num [sigq]
  have e2 : (epsq : ℝ) = (44477 : ℕ) / 2 ^ 215 := by norm_num [epsq]
  rw [e0, e1, e2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), one, one, frac]
  simp only [Nat.cast_ofNat, le_refl]
end Moulin.Rejection.Bridge
