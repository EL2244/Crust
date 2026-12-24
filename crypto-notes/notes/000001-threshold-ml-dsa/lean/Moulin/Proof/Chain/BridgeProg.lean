import Moulin.Proof.Chain.BridgeEnv
import Moulin.Proof.Gauss.Core.LoopBase
open Common Common.Hop
noncomputable section
namespace Moulin.Proof.Trees
open Classical Function MeasureTheory Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Shared.Games Common Shared.Gauss Shared.Gauss.Core
open scoped ENNReal
variable {J V ι Ξ Q α σ τ W γ' : Type} {R : Q → Type} {n : ℕ}

theorem avg_congr_on {p : PMF γ'} {f f' : γ' → ℝ≥0∞} (h : ∀ b ∈ p.support, f b = f' b) : Common.avg p f = Common.avg p f' :=
  le_antisymm (avg_mono_on fun b hb => (h b hb).le) (avg_mono_on fun b hb => (h b hb).ge)
theorem avg_ind (p : PMF Bool) : Common.avg p indB = p true := by simp [Common.avg, indB]
theorem exists_nat (q : PMF γ') : ∃ (q' : PMF ℕ) (e : ℕ → γ'), (∀ m, e m ∈ q.support) ∧
    ∀ φ, Common.avg q' (fun m => φ (e m)) = Common.avg q φ := by
  obtain ⟨e, he⟩ := q.support_countable.exists_eq_range q.support_nonempty
  refine ⟨q.map (invFun e), e, fun m => he ▸ Set.mem_range_self m, fun φ => ?_⟩
  rw [avg_map]
  exact avg_congr_on fun b hb => congrArg φ (invFun_eq (Set.mem_range.1 (he ▸ hb)))
theorem map_meas {O N N' : Type} [MeasurableSpace O] [Countable N] {κ : O → PMF N} (h : ∀ c, Measurable fun y => κ y c)
    (g : N → N') (c : N') : Measurable fun y => (κ y).map g c := by
  simp only [PMF.map_apply]
  exact Measurable.tsum fun a => by split_ifs; exacts [h a, measurable_const]

variable [DecidableEq J] [Fintype J] [Fintype ι] [DecidableEq ι] {Y : Layout ι J} (ρ : ℝ)
def shown {N : Type} [Inhabited N] (A : Acts Y V) (j : J) (a : V) (κ : (ι → ℝ) → PMF N) (x : ι → ℝ) : PMF N :=
  Chain.mix (γ ι) fun z => κ (mask (Y.I j) (x + A.v j a + √(1 - ρ ^ 2) • z))
omit [Fintype J] in
theorem idle_tree {M : ℕ} {U : Finset (Fin n × J)} (cap : U.card ≤ M) (q : PMF γ') (f : γ' → Tree (Move (Fin n) J V) (Obs ι))
    (fit : ∀ c ∈ q.support, Fit M U (f c)) : ∃ t, Fit M U t ∧
      ∀ (A : Acts Y V) x, t.val (respond ρ A x) = Common.avg q fun c => (f c).val (respond ρ A x) := by
  obtain ⟨q', e, he, law⟩ := exists_nat q
  refine ⟨.node (none : Option _) (fun _ => q') (fun _ => measurable_const) fun m => f (e m),
    ⟨cap, fun _ _ _ h => (by cases h), fun m => fit _ (he m)⟩, fun A x => ?_⟩
  rw [← law]
  exact (lintegral_const _).trans (by simp only [respond, measure_univ, mul_one]; rfl)
omit [Fintype J] in
theorem use_tree {M : ℕ} {U : Finset (Fin n × J)} (cap : U.card ≤ M) {B j} (a : V) (free : (B, j) ∉ U) {N : Type}
    [Countable N] [Inhabited N] {κ : (ι → ℝ) → PMF N} (hκ : ∀ c, Measurable fun y => κ y c)
    (f : Option N → Tree (Move (Fin n) J V) (Obs ι)) (fit : ∀ c, Fit M (insert (B, j) U) (f c)) : ∃ t, Fit M U t ∧
      ∀ (A : Acts Y V) x, t.val (respond ρ A x) =
        .ofReal (A.p j a (x B)) * Common.avg (shown ρ A j a κ (x B)) (fun c => (f (some c)).val (respond ρ A x)) +
        .ofReal (1 - A.p j a (x B)) * (f none).val (respond ρ A x) := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Option N)
  let k (o : Obs ι) : PMF ℕ := if o.1 = true then (κ o.2).map fun c => surjInv he (some c) else .pure (surjInv he none)
  have hk (m) : Measurable fun o => k o m := by
    simp only [k, apply_ite fun p : PMF ℕ => p m]
    exact .ite (measurable_fst (measurableSet_singleton true)) ((map_meas hκ _ m).comp measurable_snd) measurable_const
  refine ⟨.node (some (B, j, a) : Option _) k hk fun m => f (e m),
    ⟨cap, fun _ _ _ h => (by cases h; exact free), fun m => fit _⟩, fun A x => ?_⟩
  have s := shown_meas (Y.I j) (x B + A.v j a) √(1 - ρ ^ 2)
  have m := Tree.meas_sum hk fun m => (f (e m)).val (respond ρ A x)
  show ∫⁻ o, ∑' m, k o m * (f (e m)).val (respond ρ A x) ∂stepM ρ A j a (x B) = _
  rw [shown, avg_mix _ fun c => (hκ c).comp s, stepM, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map m (measurable_const.prodMk s), lintegral_dirac' _ m, smul_eq_mul, smul_eq_mul]
  congr 2
  · refine lintegral_congr fun z => ?_
    refine (avg_map (κ _) _ fun m => (f (e m)).val (respond ρ A x)).trans ?_
    simp only [surjInv_eq he]
  · refine (avg_pure _ fun m => (f (e m)).val (respond ρ A x)).trans ?_
    rw [surjInv_eq he]

variable [Fintype Ξ] [Nonempty Ξ] (X : Ξ → ι → ℝ) (A : W → Acts Y V) (h : W → (x : Q) → σ → PMF (R x × σ))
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
      .ofReal ((A w).p j a (X (ξ B))) * Common.avg (shown ρ (A w) j a κ (X (ξ B))) (fun c => F (r (some c), fill ξ t')) +
      .ofReal (1 - (A w).p j a (X (ξ B))) * F (r none, fill ξ t'))

variable {ρ X A h fill Inv} {fin : α → σ → ℝ≥0∞} {M : ℕ}
omit [Fintype J] in
theorem exists_tree (cap : ∀ t K U, Inv t K U → U.card ≤ M) (kind : ∀ x t K U, Inv t K U → Kind ρ X A h fill Inv x t K U)
    (last : ∀ a t, ∃ q : PMF Bool, ∀ ξ, fin a (fill ξ t) = q true) (p : Prog Q R α) (t K U) (inv : Inv t K U) :
    ∃ tree, Fit M U tree ∧ ∀ w ξ, val (h w) fin p (fill ξ t) =
      Common.avg (unif (Fin n → Ξ)) fun ξ' => tree.val (respond ρ (A w) fun B => X (K.piecewise ξ ξ' B)) := by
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
      exact avg_update B fun ξ' => (f r).val (respond ρ (A w) fun B => X (K.piecewise ξ ξ' B))
    · choose f fit e using fun c => ih (r c) t' K _ keep
      obtain ⟨tree, fit', e'⟩ := use_tree (Y := Y) ρ (cap _ _ _ inv) a free hκ f fit
      refine ⟨tree, fit', fun w ξ => ?_⟩
      simp only [val_ask, law, e, e', K.piecewise_eq_of_mem _ _ old, avg_add, avg_mul]
      rw [avg_comm]

omit [DecidableEq J] [Fintype J] [Fintype ι] [DecidableEq ι] in
theorem drawn_eq (S : Src Ξ ι) (even : ∀ b c, S.w b = S.w c) (f : (Fin n → ι → ℝ) → ℝ≥0∞) :
    drawn S (Fin n) f = Common.avg (unif (Fin n → Ξ)) fun ξ => f fun B => S.x (ξ B) := by
  have w (b) : S.w b = (Fintype.card Ξ : ℝ)⁻¹ := by
    have := S.sum_w
    rw [Finset.sum_congr rfl fun c _ => even c b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_right this
  have : (0 : ℝ) < Fintype.card Ξ := Nat.cast_pos.2 Fintype.card_pos
  simp only [drawn, Common.avg, tsum_fintype, w, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos this _), ENNReal.ofReal_pow this.le,
    ENNReal.ofReal_natCast, Nat.cast_pow]

theorem prog_bound [Countable V] {S : Src Ξ ι} (even : ∀ b c, S.w b = S.w c) {w w' : W} (sim : A w' = (A w).sim)
    {a : ℕ} {s0 σ' eps : ℝ} (G : ConclM S ρ (A w) a s0 σ' eps) (c : Chances (A w)) (c' : Chances (A w).sim)
    (cap : ∀ t K U, Inv t K U → U.card ≤ M) (kind : ∀ x t K U, Inv t K U → Kind ρ S.x A h fill Inv x t K U)
    (last : ∀ a t, ∃ q : PMF Bool, ∀ ξ, fin a (fill ξ t) = q true) (p : Prog Q R α) {t} (inv : Inv t ∅ ∅) (ξ) :
    val (h w) fin p (fill ξ t) ≤ ENNReal.ofReal (s0 ^ min n M * σ' ^ M) ^ (1 / (a : ℝ)) *
      val (h w') fin p (fill ξ t) ^ (((a : ℝ) - 1) / a) + (min n M : ℕ) * ENNReal.ofReal eps := by
  obtain ⟨tree, fit, e⟩ := exists_tree cap kind last p t ∅ ∅ inv
  have := tree_bound G c c' fit
  rw [drawn_eq S even, drawn_eq S even, Fintype.card_fin] at this
  simpa only [e, sim, Finset.piecewise_empty] using this
end Moulin.Proof.Trees
