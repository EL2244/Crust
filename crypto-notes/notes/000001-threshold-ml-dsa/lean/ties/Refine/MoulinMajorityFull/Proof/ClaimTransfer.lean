import Refine.MoulinMajorityFull.Proof.ClaimFollow
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common MeasureTheory
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem map_bind' {β γ δ : Type} (p : PMF β) (f : β → γ) (h : γ → PMF δ) : (p.map f).bind h = p.bind (h ∘ f) := by
  rw [← PMF.bind_pure_comp, PMF.bind_bind]
  simp [PMF.pure_bind, Function.comp_def]

theorem le_tsum_add {β : Type} (p a b c : β → ENNReal) (h : ∀ x, a x ≤ b x + c x) :
    ∑' x, p x * a x ≤ ∑' x, p x * b x + ∑' x, p x * c x := by
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun x => by rw [← mul_add]; gcongr; exact h x

def codeHost (k : Kit G) (N : ℕ) (P : Program G) (g : Tables) (x : Move G) (w : World P g) : PMF (x.Reply × World P g) :=
  (PMF.uniformOfFintype (Fin 3 → Sixty)).map fun u => World.move k N P g u x w

theorem outer_le_one {β : Type} (p : PMF β) (s : Set β) : p.toOuterMeasure s ≤ 1 :=
  (MeasureTheory.measure_mono (Set.subset_univ s)).trans ((PMF.toOuterMeasure_apply_eq_one_iff p Set.univ).2 (Set.subset_univ _)).le
theorem le_tsum_pmf {β : Type} (μ : PMF β) (c : ENNReal) (F : β → ENNReal) (h : ∀ r ∈ μ.support, c ≤ F r) :
    c ≤ ∑' r, μ r * F r := by
  calc c = ∑' r, μ r * c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' r, μ r * F r := ENNReal.tsum_le_tsum fun r => by
      by_cases hr : r ∈ μ.support
      · gcongr; exact h r hr
      · rw [(PMF.apply_eq_zero_iff μ r).2 hr, zero_mul, zero_mul]

theorem fed_flag (B : Fed G α) (g : Tables) : ∀ (p : Prog (Move G) Move.Reply α) (t : B.σ) (hist : List Point),
    (distOn (B.host g) p (t, true, hist)).toOuterMeasure {e | e.2.2.1 = true} = 1 := by
  intro p
  induction p with
  | ret a => intro t hist; simp [distOn, PMF.toOuterMeasure_pure_apply]
  | draw p f ih => intro t hist; simp only [distOn, PMF.toOuterMeasure_bind_apply, ih, mul_one, PMF.tsum_coe]
  | ask x f ih =>
    intro t hist
    simp only [distOn, Fed.host, PMF.bind_bind, map_bind', PMF.toOuterMeasure_bind_apply, Function.comp_def, Bool.true_or,
      ih, mul_one, PMF.tsum_coe]

variable {k : Kit G} {N : ℕ} {P : Program G} {B : Fed G α} {g : Tables} {win : (g : Tables) → α → World P g → Prop}

theorem sim {M : ℕ} (Rel : ℕ → World P g → B.σ → List Point → Prop)
    (hstep : ∀ x n w t hist u, Rel n w t hist → (x.isOra = false → n < M) → ∀ res ∈ (B.step g x u t).support,
      ¬ Stop g x u hist res.2.2 → (World.move k N P g u x w).1 = res.1 ∧
        Rel (n + (!x.isOra).toNat) (World.move k N P g u x w).2 res.2.1 (x.keep hist res.2.2))
    (hbroke : ∀ n w t hist, Rel n w t hist → w.broke = false)
    (hwin : ∀ a n w t hist, Rel n w t hist → win g a w → B.won g a t) :
    ∀ (p : Prog (Move G) Move.Reply α) m n w t hist, Law.Calls (fun x => !x.isOra) p m → n + m ≤ M → Rel n w t hist →
      (distOn (codeHost k N P g) p w).toOuterMeasure {e | e.2.broke ∨ win g e.1 e.2} ≤
        (distOn (B.host g) p (t, false, hist)).toOuterMeasure {e | B.won g e.1 e.2.1} +
        (distOn (B.host g) p (t, false, hist)).toOuterMeasure {e | e.2.2.1 = true} := by
  intro p
  induction p with
  | ret a =>
    intro m n w t hist _ _ h
    simp only [distOn, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hbroke n w t hist h, Bool.false_eq_true, false_or,
      if_false, add_zero]
    by_cases hw : win g a w
    · simp [hw, hwin a n w t hist h hw]
    · simp [hw]
  | draw p f ih =>
    intro m n w t hist hm hn h
    simp only [distOn, PMF.toOuterMeasure_bind_apply]
    rw [← ENNReal.tsum_add]
    simp_rw [← mul_add]
    refine ENNReal.tsum_le_tsum fun b => ?_
    by_cases hb : b ∈ p.support
    · gcongr; exact ih b m n w t hist (hm b hb) hn h
    · simp [(PMF.apply_eq_zero_iff p b).2 hb]
  | ask x f ih =>
    intro m n w t hist hm hn h
    obtain ⟨h0, hk⟩ := hm
    have h0' : (!x.isOra).toNat ≤ m := h0
    simp only [distOn, codeHost, Fed.host, PMF.bind_bind, map_bind', PMF.toOuterMeasure_bind_apply, Function.comp_def]
    refine le_tsum_add _ _ _ _ fun u => ?_
    rw [← ENNReal.tsum_add]
    simp_rw [← mul_add]
    refine le_tsum_pmf _ _ _ fun r hr => ?_
    by_cases hs : Stop g x u hist r.2.2
    · have hd : (false || decide (Stop g x u hist r.2.2)) = true := by simp [hs]
      rw [hd, fed_flag B g]
      exact le_add_left (outer_le_one _ _)
    · have hd : (false || decide (Stop g x u hist r.2.2)) = false := by simp [hs]
      have hlt : x.isOra = false → n < M := fun hx => by simp [hx] at h0'; omega
      obtain ⟨he, hr'⟩ := hstep x n w t hist u h hlt r hr hs
      rw [hd, he]
      exact ih r.1 (m - (!x.isOra).toNat) (n + (!x.isOra).toNat) _ _ _ (hk r.1)
        (by omega) hr'

theorem transfer_at {r : Rest} {M : ℕ} (hK : Keeps k N P r M B win) (d : Drawn) (A : Attacker G α)
    (hM : Sends Move.isOra A M) :
    (play k N P (Tables.of k r d) A).toOuterMeasure {e | e.2.broke ∨ win (Tables.of k r d) e.1 e.2} ≤
      (B.play k (Tables.of k r d) A).toOuterMeasure {e | B.won (Tables.of k r d) e.1 e.2.1} +
        (B.play k (Tables.of k r d) A).toOuterMeasure {e | e.2.2 = true} := by
  obtain ⟨Rel, h0, hstep, hbroke, hwin⟩ := hK d
  simp only [play, Fed.play, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  refine le_tsum_add _ _ _ _ fun s => ?_
  rw [← ENNReal.tsum_add]
  simp_rw [← mul_add]
  by_cases hc : Clash k s
  · simp only [decide_eq_true hc]
    refine (outer_le_one _ _).trans (le_tsum_pmf _ _ _ fun t _ => ?_)
    have e : (fun e : α × B.σ × Bool × List Point => (e.1, e.2.1, e.2.2.1)) ⁻¹' {e | e.2.2 = true} =
      {e | e.2.2.1 = true} := rfl
    rw [e, fed_flag B]
    exact le_add_self
  · simp only [decide_eq_false hc]
    exact le_tsum_pmf _ _ _ fun t ht => sim (k := k) (N := N) (win := win) (M := M) Rel hstep hbroke hwin _ M 0 _ _ _ (hM _)
      (by omega) (h0 s hc t ht)

def upperE (f : Drawn → ℝ≥0∞) : ℝ≥0∞ := ⨅ (u) (_ : Measurable u) (_ : f ≤ u), ∫⁻ d, u d ∂Drawn.dist
theorem upper_eq (f : Drawn → ℝ≥0∞) : upper f = (upperE f).toReal := rfl
theorem upperE_mono {f f' : Drawn → ℝ≥0∞} (h : f ≤ f') : upperE f ≤ upperE f' :=
  le_iInf fun u => le_iInf fun hu => le_iInf fun hf => iInf_le_of_le u (iInf_le_of_le hu (iInf_le_of_le (h.trans hf) le_rfl))
theorem upperE_add {W h : Drawn → ℝ≥0∞} (hW : Measurable W) : upperE (W + h) ≤ ∫⁻ d, W d ∂Drawn.dist + upperE h := by
  simp only [upperE, ENNReal.add_iInf]
  refine le_iInf fun u => le_iInf fun hu => le_iInf fun hh => ?_
  rw [← lintegral_add_left hW]
  exact iInf_le_of_le (W + u) (iInf_le_of_le (hW.add hu) (iInf_le_of_le (add_le_add le_rfl hh) le_rfl))

theorem transfer_of {r : Rest} {M : ℕ} (hK : Keeps k N P r M B win) (A : Attacker G α) (hM : Sends Move.isOra A M)
    (W : Drawn → ℝ≥0∞) (hWm : Measurable W)
    (hW : ∀ d, (B.play k (Tables.of k r d) A).toOuterMeasure {e | B.won (Tables.of k r d) e.1 e.2.1} ≤ W d)
    (c s : ℝ) (hc0 : 0 ≤ c) (hc : ∫⁻ d, W d ∂Drawn.dist = ENNReal.ofReal c) (hs0 : 0 ≤ s)
    (hs : upperE (fun d => (B.play k (Tables.of k r d) A).toOuterMeasure {e | e.2.2 = true}) ≤ ENNReal.ofReal s) :
    chance k N P r win A ≤ c + s := by
  rw [chance, upper_eq]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg hc0 hs0) ?_
  calc upperE (fun d => (play k N P (Tables.of k r d) A).toOuterMeasure {e | e.2.broke ∨ win (Tables.of k r d) e.1 e.2})
      ≤ upperE (W + fun d => (B.play k (Tables.of k r d) A).toOuterMeasure {e | e.2.2 = true}) :=
        upperE_mono fun d => (transfer_at hK d A hM).trans (add_le_add (hW d) le_rfl)
    _ ≤ ∫⁻ d, W d ∂Drawn.dist + upperE (fun d => (B.play k (Tables.of k r d) A).toOuterMeasure {e | e.2.2 = true}) :=
        upperE_add hWm
    _ ≤ ENNReal.ofReal c + ENNReal.ofReal s := by rw [hc]; exact add_le_add le_rfl hs
    _ = ENNReal.ofReal (c + s) := (ENNReal.ofReal_add hc0 hs0).symm

theorem spentChance_nonneg (m : ℕ) : 0 ≤ spentChance m := ENNReal.toReal_nonneg
theorem ballChance_nonneg : 0 ≤ ballChance := ENNReal.toReal_nonneg
theorem auditChance_nonneg : 0 ≤ auditChance := ENNReal.toReal_nonneg
theorem blankB_nonneg (v : Gains) (M : ℕ) : 0 ≤ blankB v M := sq_nonneg _
theorem stops_nonneg (v : Gains) (M : ℕ) : 0 ≤ stops v M := by
  unfold stops
  have := blankB_nonneg v M
  positivity
theorem keyClash_nonneg (k : Kit G) : 0 ≤ keyClash k := ENNReal.toReal_nonneg
theorem clashes_nonneg (k : Kit G) : 0 ≤ clashes k := mul_nonneg (Nat.cast_nonneg _) (keyClash_nonneg k)

end Refine.MoulinMajorityFull
