import Quantum.Weak.Proof.LuckTop
import Quantum.Lift.Proof.Ladder
/-! # A set that is drawn apart from the game -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M pr ind pr_nonneg wsum_sum part_eq)
open scoped ENNReal
variable {Q G α β γ σ ε κ : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β)

/-- The sampled runs meet the set no more than the weight of the run with no stop. -/
theorem sample_le_weight (hit stop : σ → Q → Prop) (T : Tree S Q R α) : ∀ (d : ℕ) (ψ s e),
    ∑ i ∈ Finset.range d, fm E val (sample h hit stop T s i) (met hit) ψ e ≤ Puncture.weight E val h hit none' true T ψ s e := by
  induction T with
  | ret a => intro d ψ s e; simp [sample, fm_ret, met_none, Puncture.weight]
  | draw p k ih =>
    intro d ψ s e
    simp only [sample, fm_draw, Puncture.weight, ← wsum_sum]
    exact wsum_le fun y _ => ih y d ψ s e
  | ask x k ih =>
    intro d ψ s e
    by_cases r : hit s x ∨ stop s x
    · simp [sample, r, fm_ret, met_none]
    · simp only [sample, r, if_false, fm_after, Puncture.weight, not_true, false_and, if_false, zero_add, ← wsum_sum]
      exact wsum_le fun y _ => ih _ d ψ _ _
  | act m op k ih =>
    intro d ψ s e
    simp only [sample, fm_act, Puncture.weight]; rw [Finset.sum_comm]; exact Finset.sum_le_sum fun o _ => ih o d _ s e
  | layer l f k ih =>
    intro d ψ s e
    cases d with
    | zero => simp
    | succ d =>
      rw [Finset.sum_range_succ', Puncture.weight, if_pos rfl, add_comm (M _)]
      refine add_le_add ?_ ?_
      · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => fm_sample_layer E val h hit stop l f k s i ψ e hit)) ?_
        rw [cut_true _ fun z => not_meets_none l f s z]
        exact ih d _ s e
      · simp only [sample, if_true, fm_act, fm_ret]
        rw [← measure_met hit l f s ψ]
        refine le_of_eq (Finset.sum_congr rfl fun o _ => ?_)
        by_cases a : ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (hit s) l f z
        · obtain ⟨z, ez, hz⟩ := a
          have : Textbook.measure S o *ᵥ ψ = Textbook.measure S o *ᵥ cut (Meets (hit s) l f) ψ := funext fun z' => by
            rw [Textbook.measure, mulVec_diagonal, mulVec_diagonal, cut]
            by_cases e' : (Fintype.equivFin S.Basis z').castSucc = o
            · have : z' = z := (Fintype.equivFin S.Basis).injective (Fin.castSucc_injective _ (e'.trans ez.symm))
              subst this; simp [hz]
            · simp [e']
          rw [this]
        · have : met hit (some ({x | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (· = x) l f z}, s)) = 0 := by
            rw [met, Textbook.ind, if_neg]
            rintro ⟨y, hy, x, hxy, hx⟩
            rw [Option.mem_some_iff] at hy
            subst hy
            obtain ⟨z, ez, u, hu, x', k', e', rfl⟩ := hxy
            exact a ⟨z, ez, u, hu, x', k', e', hx⟩
          rw [this, zero_mul, zero_mul]

/-- Classical finds with no test are no more than the weight of classical calls in the set, with no stop. -/
theorem calls_le_weight (hit stop : σ → Q → Prop) (T : Tree S Q R α) : ∀ (ψ s e),
    fm E val (weak h fin hit stop 1 T s) (isFound false) ψ e ≤ Puncture.weight E val h hit none' false T ψ s e := by
  induction T with
  | ret a => intro ψ s e; simp [weak, fm_after, fm_ret]
  | draw p k ih => intro ψ s e; simp only [weak, fm_draw, Puncture.weight]; exact wsum_le fun y _ => ih y ψ s e
  | ask x k ih =>
    intro ψ s e
    by_cases a : hit s x
    · simp only [weak, a, if_true, fm_ret, isFound_found, if_true, one_mul, Puncture.weight]
      exact le_self_add
    · by_cases b : stop s x
      · simp [weak, a, b, fm_ret]
      · simp only [weak, a, b, if_false, fm_after, Puncture.weight, and_false, zero_add, none']
        exact wsum_le fun y _ => ih _ ψ _ _
  | act m op k ih => intro ψ s e; simp only [weak, fm_act, Puncture.weight]; exact Finset.sum_le_sum fun o _ => ih o _ s e
  | layer l f k ih =>
    intro ψ s e
    rw [fm_weak_layer E val h fin (by norm_num), Puncture.weight, scale_one, cut_true _ fun z => not_meets_none l f s z]
    simp only [isFound_found, Bool.true_eq_false, if_false, zero_mul, add_zero, Bool.false_eq_true, zero_add]
    exact ih _ s e

variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
theorem toReal_tsum_le {ω : PMF κ} {x : κ → ℝ} (hx : ∀ w, 0 ≤ x w) {c : ℝ} (hc : 0 ≤ c)
    (h : ∑' w, ω w * ENNReal.ofReal (x w) ≤ .ofReal c) : ∑' w, (ω w).toReal * x w ≤ c := by
  have fin : ∀ w, ω w * ENNReal.ofReal (x w) ≠ ⊤ := fun w => ENNReal.mul_ne_top (PMF.apply_ne_top ω w) ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hc, ENNReal.tsum_toReal_eq fin] at this
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hx _)] using this

theorem aside_fmap {Z G β γ : Type} {V : Z → Type} {RG : G → Type} (ν : (z : Z) → PMF (V z)) (p : Prog (G ⊕ Z) (Two RG V) β)
    (f : β → γ) : aside ν (f <$> p) = f <$> aside ν p := by
  have := Quantum.Lifting.aside_map ν p f
  simp only [bind_pure_comp] at this
  exact this.symm
theorem aside_draw {Z G β γ : Type} {V : Z → Type} {RG : G → Type} (ν : (z : Z) → PMF (V z)) (p : PMF γ)
    (k : γ → Prog (G ⊕ Z) (Two RG V) β) : aside ν (.draw p k) = .draw p fun b => aside ν (k b) := rfl

theorem thin : Thin := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F κ ω hit stop μ h0 hμ hc
  have hμ' (s x) : ∑' w, ω w * Textbook.ind (hit · s x) w ≤ .ofReal μ :=
    (ENNReal.ofReal_toReal (Textbook.avg_ne_top ω _)).symm.trans_le (ENNReal.ofReal_le_ofReal ((Textbook.pr_eq _ _).symm.trans_le (hμ s x)))
  constructor
  · let P : Prog (Q' ⊕ L.Z) (Two R' L.V) (κ × Option (Set Q × L.σ)) := .draw ω fun w => .draw (unif (Fin (d - 1 + 1))) fun j =>
      (fun r => (w, r)) <$> (sampled L A (hit w) stop j).shadow i
    let t₀ : Term R' L.V := ⟨P, fun p => (d : ℝ≥0∞) * met (hit p.1) p.2⟩
    have lifted := F.lift (∅ : Finset Unit) t₀ (fun _ => ⟨.ret (), fun _ => 0⟩) 0 0 (.ofReal (q * μ)) fun E' F' g e => by
      rw [Finset.sum_empty, zero_add, add_zero]
      show mean (tab E' g) P e (fun r => (d : ℝ≥0∞) * met (hit r.1.1) r.1.2) ≤ _
      simp only [P, mean_draw, mean_map]
      have cm (b : κ) (j : ℕ) : (mean (tab E' g) ((sampled L A (hit b) stop j).shadow i) e fun r => (d : ℝ≥0∞) * met (hit b) r.1) =
          d * ∑' r, first L E' i g e r * fm (tab E' g) (sure E' g) (sample L.host (hit b) stop (A.tree r.1.1) r.1.2 j) (met (hit b))
            A.start r.2 := by
        have := at_sterm (i := i) (h := L.host) F' F'.pointwise (hit b) stop j g e
        rw [← this]; unfold Term.at mean; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => mul_left_comm _ _ _
      simp only [cm]
      calc _ = ∑' b, ω b * ∑' r, first L E' i g e r * ∑ j ∈ Finset.range d,
              fm (tab E' g) (sure E' g) (sample L.host (hit b) stop (A.tree r.1.1) r.1.2 j) (met (hit b)) A.start r.2 := by
            refine tsum_congr fun b => congrArg _ ?_
            rw [wsum_sum, ← draw_sum d, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun j => by ring
        _ ≤ ∑' b, ω b * ∑' r, first L E' i g e r * Puncture.weight (tab E' g) (sure E' g) L.host (hit b) none' true (A.tree r.1.1)
              A.start r.1.2 r.2 :=
            wsum_le fun b _ => wsum_le fun r _ => sample_le_weight _ _ _ _ _ _ _ _ _ _
        _ = ∑' r, first L E' i g e r * ∑' b, ω b * Puncture.weight (tab E' g) (sure E' g) L.host (hit b) none' true (A.tree r.1.1)
              A.start r.1.2 r.2 := wswap _ _ _
        _ ≤ ∑' r, first L E' i g e r * ((q : ℝ≥0∞) * .ofReal μ * M A.start) :=
            wsum_le fun r _ => apart (tab E' g) (sure E' g) L.host hμ' hc true (F'.counts.2 r.1.1) A.start r.1.2 r.2
        _ = _ := by rw [psum_const, M_start F', mul_one, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [Finset.sum_empty, zero_add, add_zero] at lifted
    have hval : t₀.val E L.ν = ∑' w, ω w * ENNReal.ofReal (weight L E i A (hit w) stop d) := by
      show avg (E.law (aside L.ν P)) _ = _
      simp only [P, aside_draw, law_draw, Common.avg_bind, aside_fmap, law_map, Textbook.avg_map]
      unfold avg
      refine tsum_congr fun w => congrArg _ ?_
      have one (j : ℕ) : ∑' r, E.law (aside L.ν ((sampled L A (hit w) stop j).shadow i)) r * ((d : ℝ≥0∞) * met (hit w) r) =
          d * ENNReal.ofReal (chance L E i (sampled L A (hit w) stop j) fun r => ∃ y ∈ r, ∃ x ∈ y.1, hit w y.2 x) := by
        rw [← val_sterm (E := E) (i := i) (hit w) stop j]
        show _ = (d : ℝ≥0∞) * ∑' r, _ * _
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun _ => mul_left_comm _ _ _
      simp only [t₀, one]
      rw [weight, ENNReal.ofReal_sum_of_nonneg (f := fun j => chance L E i (sampled L A (hit w) stop j)
        fun r => ∃ y ∈ r, ∃ x ∈ y.1, hit w y.2 x) fun j _ => pr_nonneg _ _, ← draw_sum d, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun j => by ring
    rw [hval] at lifted
    exact toReal_tsum_le (fun w => Finset.sum_nonneg fun j _ => by exact pr_nonneg _ _) (by positivity) lifted
  · let P : Prog (Q' ⊕ L.Z) (Two R' L.V) (κ × Verdict α') := .draw ω fun w =>
      (fun v => (w, v)) <$> (tested L A (hit w) stop 1).shadow i
    let t₀ : Term R' L.V := ⟨P, fun p => isFound false p.2⟩
    have lifted := F.lift (∅ : Finset Unit) t₀ (fun _ => ⟨.ret (), fun _ => 0⟩) 0 0 (.ofReal (n * μ)) fun E' F' g e => by
      rw [Finset.sum_empty, zero_add, add_zero]
      show mean (tab E' g) P e (fun r => isFound false r.1.2) ≤ _
      simp only [P, mean_draw, mean_map]
      have cm (b : κ) : (mean (tab E' g) ((tested L A (hit b) stop 1).shadow i) e fun r => isFound false r.1) =
          ∑' r, first L E' i g e r * fm (tab E' g) (sure E' g) (weak L.host L.last (hit b) stop 1 (A.tree r.1.1) r.1.2)
            (isFound false) A.start r.2 :=
        at_tterm (i := i) (h := L.host) F' F'.pointwise (hit b) stop zero_le_one le_rfl false g e
      simp only [cm]
      calc _ ≤ ∑' b, ω b * ∑' r, first L E' i g e r * Puncture.weight (tab E' g) (sure E' g) L.host (hit b) none' false
              (A.tree r.1.1) A.start r.1.2 r.2 :=
            wsum_le fun b _ => wsum_le fun r _ => calls_le_weight _ _ _ _ _ _ _ _ _ _
        _ = ∑' r, first L E' i g e r * ∑' b, ω b * Puncture.weight (tab E' g) (sure E' g) L.host (hit b) none' false
              (A.tree r.1.1) A.start r.1.2 r.2 := wswap _ _ _
        _ ≤ ∑' r, first L E' i g e r * ((n : ℝ≥0∞) * .ofReal μ * M A.start) :=
            wsum_le fun r _ => apart (tab E' g) (sure E' g) L.host hμ' hc false (F'.counts.2 r.1.1) A.start r.1.2 r.2
        _ = _ := by rw [psum_const, M_start F', mul_one, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [Finset.sum_empty, zero_add, add_zero] at lifted
    have hval : t₀.val E L.ν = ∑' w, ω w * ENNReal.ofReal (calls L E i A (hit w) stop 1) := by
      show avg (E.law (aside L.ν P)) _ = _
      simp only [P, aside_draw, law_draw, Common.avg_bind, aside_fmap, law_map, Textbook.avg_map]
      refine tsum_congr fun w => congrArg _ ?_
      exact val_tterm (E := E) (i := i) (hit w) stop 1 false
    rw [hval] at lifted
    exact toReal_tsum_le (fun w => by exact pr_nonneg _ _) (by positivity) lifted
end Quantum.Weak
