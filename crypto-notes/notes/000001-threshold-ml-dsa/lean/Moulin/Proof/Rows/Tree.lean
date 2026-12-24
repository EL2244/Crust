import Moulin.Proof.Chain.BridgeProg
import Moulin.Proof.Rejection.FamilyGame
open Common Common.Hop
noncomputable section
namespace Moulin.Proof.Trees.Mix
open Classical MeasureTheory ProbabilityTheory Shared.Mldsa Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Window.Gen Common Shared.Gauss.Core
open scoped ENNReal
variable {β J V ι : Type}

variable [DecidableEq β] [DecidableEq J]

variable (T : ℕ) (x₀ : Place β J V ι)
variable [Fintype β] [Fintype J] [Fintype ι] [DecidableEq ι] [Countable V] {Y : Layout ι J} {Ξ : Type} [Fintype Ξ]
omit [DecidableEq β] [DecidableEq J] [Fintype β] [Fintype J] [Countable V] in
theorem respond_prob (ρ : ℝ) {A : β → Acts Y V} (h : ∀ B, Chances (A B)) (x : β → ι → ℝ) (m : Move β J V) :
    IsProbabilityMeasure (Family.respond ρ A x m) := by
  rcases m with _ | ⟨B, j, a⟩
  · exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))
  · refine ⟨?_⟩
    simp only [Family.respond, stepM]
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.map_apply (measurable_const.prodMk (shown_meas ..)) .univ, Set.preimage_univ, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (h _ _ _ _).1 (sub_nonneg.2 (h _ _ _ _).2)]
    simp
theorem proc_eq (S : Src Ξ ι) (ρ : ℝ) {A : β → Acts Y V} (h : ∀ B, Chances (A B)) :
    Family.proc S ρ A (coins T) (moves T x₀) (moves_meas T x₀) T (now T x₀ T ⁻¹' {x | x.tree = .leaf true}) =
      drawn S β fun x => x₀.tree.valT (Family.respond ρ A x) T := by
  rw [Family.proc, Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  congr 1
  set ϱ := Family.respond ρ A fun B => S.x (ξ B)
  have := respond_prob ρ h fun B => S.x (ξ B)
  let k : Kernel (Place β J V ι) (Obs ι) := ⟨fun x => ϱ x.move, .of_discrete⟩
  have : IsMarkovKernel k := ⟨fun x => this x.move⟩
  have e : (fun t => stepK ϱ (moves T x₀ t) (moves_meas T x₀ t)) = fun t => k.comap (now T x₀ t) (now_meas T x₀ t) := by
    funext t; ext1 a; rfl
  have g := genLaw (Place β J V ι) I (Obs ι) Unit (.dirac ()) volume k (fun _ => x₀) Place.step T 0 (.pure x₀)
    (Place.law ϱ) measurable_const (by simp [PMF.toMeasure_pure]) step_meas step_range (step_law ϱ) (now_meas T x₀)
    (now_range T x₀) T le_rfl
  show _ = x₀.tree.valT ϱ T
  rw [e, ← Measure.map_apply (now_meas T x₀ T) .of_discrete, g, ← avg_run, PMF.toMeasure_apply _ .of_discrete]
  refine tsum_congr fun ⟨t, U⟩ => ?_
  rcases t with (_ | _) | _ <;> simp [Tree.won, indB]

theorem tree_bound {S : Src Ξ ι} {ρ : ℝ} {A : β → Acts Y V} {a : ℕ} {s0 σ eps : ℝ} (G : Family.Concl S ρ A a s0 σ eps)
    (h : ∀ B, Chances (A B)) (h' : ∀ B, Chances (A B).sim) {M : ℕ} {t : Tree (Move β J V) (Obs ι)} (fit : Fit M ∅ t) :
    drawn S β (fun x => t.val (Family.respond ρ A x)) ≤
      ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) ^ (1 / (a : ℝ)) *
        drawn S β (fun x => t.val (Family.respond ρ (fun B => (A B).sim) x)) ^ (((a : ℝ) - 1) / a) +
      (min (Fintype.card β) M : ℕ) * ENNReal.ofReal eps := by
  have θ : 0 ≤ ((a : ℝ) - 1) / a := by
    rcases a with _ | a
    · simp
    · push_cast; rw [add_sub_cancel_right]; positivity
  have e : drawn S β (fun x => t.val (Family.respond ρ A x)) = ⨆ T, drawn S β fun x => t.valT (Family.respond ρ A x) T := by
    simp only [drawn, Tree.val_eq, ENNReal.mul_iSup, ← tsum_fintype (L := .unconditional _)]
    exact Tree.tsum_iSup fun ξ _ _ l => mul_le_mul_right (Tree.valT_mono t l) _
  rw [e]
  refine iSup_le fun T => ?_
  have := G (Coins T) (coins T) (moves T ⟨t, ∅⟩) (moves_meas T _)
    (fun n c B j b m => (now_used T ⟨t, ∅⟩ rfl n c).symm ▸ fit_move (now_fit T ⟨t, ∅⟩ fit n c) m) T M
    (fun c => (now_used T ⟨t, ∅⟩ rfl T c).symm ▸ fit_card (now_fit T ⟨t, ∅⟩ fit T c)) _ (now_meas T ⟨t, ∅⟩ T (.of_discrete
      (s := {x | x.tree = .leaf true})))
  rw [proc_eq T _ S ρ h, proc_eq T _ S ρ h'] at this
  refine this.trans ?_
  gcongr
  exact Finset.sum_le_sum fun ξ _ => mul_le_mul_right (Tree.valT_le_val t T) _
end Moulin.Proof.Trees.Mix
end
noncomputable section
namespace Moulin.Proof.Trees.Mix
open Classical Function MeasureTheory Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Shared.Games Common Shared.Gauss Shared.Gauss.Core
open scoped ENNReal
variable {J V ι Ξ Q α σ τ W γ' : Type} {R : Q → Type} {n : ℕ}

variable [DecidableEq J] [Fintype J] [Fintype ι] [DecidableEq ι] {Y : Layout ι J} (ρ : ℝ)
omit [Fintype J] in
theorem idle_tree {M : ℕ} {U : Finset (Fin n × J)} (cap : U.card ≤ M) (q : PMF γ') (f : γ' → Tree (Move (Fin n) J V) (Obs ι))
    (fit : ∀ c ∈ q.support, Fit M U (f c)) : ∃ t, Fit M U t ∧
      ∀ (A : Fin n → Acts Y V) x, t.val (Family.respond ρ A x) = Common.avg q fun c => (f c).val (Family.respond ρ A x) := by
  obtain ⟨q', e, he, law⟩ := exists_nat q
  refine ⟨.node (none : Option _) (fun _ => q') (fun _ => measurable_const) fun m => f (e m),
    ⟨cap, fun _ _ _ h => (by cases h), fun m => fit _ (he m)⟩, fun A x => ?_⟩
  rw [← law]
  exact (lintegral_const _).trans (by simp only [Family.respond, measure_univ, mul_one]; rfl)
omit [Fintype J] in
theorem use_tree {M : ℕ} {U : Finset (Fin n × J)} (cap : U.card ≤ M) {B j} (a : V) (free : (B, j) ∉ U) {N : Type}
    [Countable N] [Inhabited N] {κ : (ι → ℝ) → PMF N} (hκ : ∀ c, Measurable fun y => κ y c)
    (f : Option N → Tree (Move (Fin n) J V) (Obs ι)) (fit : ∀ c, Fit M (insert (B, j) U) (f c)) : ∃ t, Fit M U t ∧
      ∀ (A : Fin n → Acts Y V) x, t.val (Family.respond ρ A x) =
        .ofReal ((A B).p j a (x B)) * Common.avg (shown ρ (A B) j a κ (x B)) (fun c => (f (some c)).val (Family.respond ρ A x)) +
        .ofReal (1 - (A B).p j a (x B)) * (f none).val (Family.respond ρ A x) := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Option N)
  let k (o : Obs ι) : PMF ℕ := if o.1 = true then (κ o.2).map fun c => surjInv he (some c) else .pure (surjInv he none)
  have hk (m) : Measurable fun o => k o m := by
    simp only [k, apply_ite fun p : PMF ℕ => p m]
    exact .ite (measurable_fst (measurableSet_singleton true)) ((map_meas hκ _ m).comp measurable_snd) measurable_const
  refine ⟨.node (some (B, j, a) : Option _) k hk fun m => f (e m),
    ⟨cap, fun _ _ _ h => (by cases h; exact free), fun m => fit _⟩, fun A x => ?_⟩
  have s := shown_meas (Y.I j) (x B + (A B).v j a) √(1 - ρ ^ 2)
  have m := Tree.meas_sum hk fun m => (f (e m)).val (Family.respond ρ A x)
  show ∫⁻ o, ∑' m, k o m * (f (e m)).val (Family.respond ρ A x) ∂stepM ρ (A B) j a (x B) = _
  rw [shown, avg_mix _ fun c => (hκ c).comp s, stepM, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map m (measurable_const.prodMk s), lintegral_dirac' _ m, smul_eq_mul, smul_eq_mul]
  congr 2
  · refine lintegral_congr fun z => ?_
    refine (avg_map (κ _) _ fun m => (f (e m)).val (Family.respond ρ A x)).trans ?_
    simp only [surjInv_eq he]
  · refine (avg_pure _ fun m => (f (e m)).val (Family.respond ρ A x)).trans ?_
    rw [surjInv_eq he]

variable [Fintype Ξ] [Nonempty Ξ] (X : Ξ → ι → ℝ) (A : W → Fin n → Acts Y V) (h : W → (x : Q) → σ → PMF (R x × σ))
  (fill : (Fin n → Ξ) → τ → σ) (Inv : τ → Finset (Fin n) → Finset (Fin n × J) → Prop)
inductive Kind (x : Q) (t : τ) (K : Finset (Fin n)) (U : Finset (Fin n × J)) : Prop
  | idle (q : PMF (R x × τ)) (keep : ∀ r ∈ q.support, Inv r.2 K U)
    (law : ∀ w ξ F, Common.avg (h w x (fill ξ t)) F = Common.avg q fun r => F (r.1, fill ξ r.2))
  | make (B : Fin n) (new : B ∉ K) (q : PMF (R x × τ)) (keep : ∀ r ∈ q.support, Inv r.2 (insert B K) U)
    (law : ∀ w ξ F, Common.avg (h w x (fill ξ t)) F =
      Common.avg (unif Ξ) fun b => Common.avg q fun r => F (r.1, fill (update ξ B b) r.2))
  | use (B : Fin n) (j : J) (a : V) (old : B ∈ K) (free : (B, j) ∉ U) (N : Type) [Countable N] [Inhabited N]
    (κ : (ι → ℝ) → PMF N) (hκ : ∀ c, Measurable fun y => κ y c) (r : Option N → R x) (t' : τ)
    (keep : Inv t' K (insert (B, j) U))
    (law : ∀ w ξ F, Common.avg (h w x (fill ξ t)) F =
      .ofReal ((A w B).p j a (X (ξ B))) * Common.avg (shown ρ (A w B) j a κ (X (ξ B))) (fun c => F (r (some c), fill ξ t')) +
      .ofReal (1 - (A w B).p j a (X (ξ B))) * F (r none, fill ξ t'))

variable {ρ X A h fill Inv} {fin : α → σ → ℝ≥0∞} {M : ℕ}
omit [Fintype J] in
theorem exists_tree (cap : ∀ t K U, Inv t K U → U.card ≤ M) (kind : ∀ x t K U, Inv t K U → Kind ρ X A h fill Inv x t K U)
    (last : ∀ a t, ∃ q : PMF Bool, ∀ ξ, fin a (fill ξ t) = q true) (p : Prog Q R α) (t K U) (inv : Inv t K U) :
    ∃ tree, Fit M U tree ∧ ∀ w ξ, val (h w) fin p (fill ξ t) =
      Common.avg (unif (Fin n → Ξ)) fun ξ' => tree.val (Family.respond ρ (A w) fun B => X (K.piecewise ξ ξ' B)) := by
  have : Nonempty (Tree (Move (Fin n) J V) (Obs ι)) := ⟨.leaf false⟩
  induction p generalizing t K U with
  | ret a =>
    obtain ⟨q, hq⟩ := last a t
    obtain ⟨tree, fit, e⟩ := idle_tree (Y := Y) (V := V) ρ (cap _ _ _ inv) q .leaf fun _ _ => cap _ _ _ inv
    exact ⟨tree, fit, fun w ξ => by simp only [val_ret, hq, e, Tree.val, avg_const]; exact (avg_ind q).symm⟩
  | draw q k ih =>
    choose f fit e using fun b => ih b t K U inv
    obtain ⟨tree, fit', e'⟩ := idle_tree (Y := Y) ρ (cap _ _ _ inv) q f fun b _ => fit b
    exact ⟨tree, fit', fun w ξ => by simp only [val_draw, e, e']; exact avg_comm ..⟩
  | ask x k ih =>
    rcases kind x t K U inv with ⟨q, keep, law⟩ | ⟨B, new, q, keep, law⟩ | ⟨B, j, a, old, free, N, κ, hκ, r, t', keep, law⟩
    · choose! f fit e using fun r hr => ih r.1 r.2 K U (keep r hr)
      obtain ⟨tree, fit', e'⟩ := idle_tree (Y := Y) ρ (cap _ _ _ inv) q f fit
      refine ⟨tree, fit', fun w ξ => ?_⟩
      simp only [val_ask, law, e']
      exact (avg_congr_on fun r hr => e r hr w ξ).trans (avg_comm ..)
    · choose! f fit e using fun r hr => ih r.1 r.2 _ U (keep r hr)
      obtain ⟨tree, fit', e'⟩ := idle_tree (Y := Y) ρ (cap _ _ _ inv) q f fit
      refine ⟨tree, fit', fun w ξ => ?_⟩
      have mv (b ξ') : (insert B K).piecewise (update ξ B b) ξ' = K.piecewise ξ (update ξ' B b) := by
        funext C
        by_cases c : C = B
        · subst c; simp [new]
        · by_cases d : C ∈ K <;> simp [c, d]
      simp only [val_ask, law, e']
      rw [avg_comm, avg_comm (unif (Fin n → Ξ))]
      refine avg_congr_on fun r hr => ?_
      simp only [e r hr w, mv]
      exact avg_update B fun ξ' => (f r).val (Family.respond ρ (A w) fun B => X (K.piecewise ξ ξ' B))
    · choose f fit e using fun c => ih (r c) t' K _ keep
      obtain ⟨tree, fit', e'⟩ := use_tree (Y := Y) ρ (cap _ _ _ inv) a free hκ f fit
      refine ⟨tree, fit', fun w ξ => ?_⟩
      simp only [val_ask, law, e, e', K.piecewise_eq_of_mem _ _ old, avg_add, avg_mul]
      rw [avg_comm]

theorem prog_bound [Countable V] {S : Src Ξ ι} (even : ∀ b c, S.w b = S.w c) {w w' : W} (sim : A w' = fun B => (A w B).sim)
    {a : ℕ} {s0 σ' eps : ℝ} (G : Family.Concl S ρ (A w) a s0 σ' eps) (c : ∀ B, Chances (A w B))
    (c' : ∀ B, Chances (A w B).sim)
    (cap : ∀ t K U, Inv t K U → U.card ≤ M) (kind : ∀ x t K U, Inv t K U → Kind ρ S.x A h fill Inv x t K U)
    (last : ∀ a t, ∃ q : PMF Bool, ∀ ξ, fin a (fill ξ t) = q true) (p : Prog Q R α) {t} (inv : Inv t ∅ ∅) (ξ) :
    val (h w) fin p (fill ξ t) ≤ ENNReal.ofReal (s0 ^ min n M * σ' ^ M) ^ (1 / (a : ℝ)) *
      val (h w') fin p (fill ξ t) ^ (((a : ℝ) - 1) / a) + (min n M : ℕ) * ENNReal.ofReal eps := by
  obtain ⟨tree, fit, e⟩ := exists_tree cap kind last p t ∅ ∅ inv
  have := tree_bound G c c' fit
  rw [drawn_eq S even, drawn_eq S even, Fintype.card_fin] at this
  simpa only [e, sim, Finset.piecewise_empty] using this
end Moulin.Proof.Trees.Mix
end
