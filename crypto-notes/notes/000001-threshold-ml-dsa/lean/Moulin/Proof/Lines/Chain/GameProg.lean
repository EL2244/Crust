import Moulin.Proof.Gauss.Core.LoopBase
import Moulin.Proof.Lines.Chain.BridgeProg
import Moulin.Proof.Lines.Chain.GameLaw
open Common.Hop
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable [_root_.Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Game
open Classical Function MeasureTheory Shared.Games Common Shared.Gauss Shared.Gauss.Core
open MoulinTracked.Rejection (Source Move Bounded Fair Flat noise)
open Moulin.Rejection (Shown Test RealPair real)
open Moulin.Proof.Lines.Trees (Tree exists_nat map_meas avg_congr_on avg_ind)
open scoped ENNReal
variable {n m : ℕ} {A Pub Sec : Type} {Q α' σ τ W γ' : Type} {R : Q → Type}
  [MeasurableSpace Pub] [Fintype Pub] [Nonempty Pub] [Fintype Sec] [Nonempty Sec] (N : MoulinTracked.Rejection.Source Pub Sec m)

def shown {L : Type} [Inhabited L] (T : Test A 1) (a : A) (κ : RealPair → PMF L) (x : Common.Pair) : PMF L :=
  Chain.mix (noise N) fun ε => κ (real x + T.ν a + ε)
theorem idle_tree {M : ℕ} {U : Finset (Fin n × Fin m)} (cap : U.card ≤ M) (q : PMF γ') (f : γ' → Tr n m A)
    (fit : ∀ c ∈ q.support, Fit M U (f c)) : ∃ t, Fit M U t ∧
      ∀ (Ts : Fin n → Test A 1) a b, t.val (reply N Ts a b) = avg q fun c => (f c).val (reply N Ts a b) := by
  obtain ⟨q', e, he, law⟩ := exists_nat q
  refine ⟨.node none (fun _ => q') (fun _ => measurable_const) fun i => f (e i),
    ⟨cap, fun _ _ _ h => (by cases h), fun i => fit _ (he i)⟩, fun Ts a b => ?_⟩
  rw [← law]
  exact (lintegral_const _).trans (by simp only [reply, Option.elim, measure_univ, mul_one]; rfl)
theorem use_tree {M : ℕ} {U : Finset (Fin n × Fin m)} (cap : U.card ≤ M) {B : Fin n} {j : Fin m} (a : A)
    (free : (B, j) ∉ U) {L : Type} [Countable L] [Inhabited L] {κ : RealPair → PMF L}
    (hκ : ∀ c, Measurable fun y => κ y c) (f : Option L → Tr n m A) (fit : ∀ c, Fit M (insert (B, j) U) (f c)) :
    ∃ t, Fit M U t ∧ ∀ (Ts : Fin n → Test A 1) α β, t.val (reply N Ts α β) =
      .ofReal ((Ts B).p a 0 (N.nonce (α B) (β B) j)) *
          avg (shown N (Ts B) a κ (N.nonce (α B) (β B) j)) (fun c => (f (some c)).val (reply N Ts α β)) +
        .ofReal (1 - (Ts B).p a 0 (N.nonce (α B) (β B) j)) * (f none).val (reply N Ts α β) := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Option L)
  let k (o : Shown 1) : PMF ℕ := if o.1 = 1 then (κ o.2).map fun c => surjInv he (some c) else .pure (surjInv he none)
  have hk (i) : Measurable fun o => k o i := by
    simp only [k, apply_ite fun p : PMF ℕ => p i]
    exact .ite (measurable_fst (measurableSet_singleton 1)) ((map_meas hκ _ i).comp measurable_snd) measurable_const
  refine ⟨.node (some (B, j, a)) k hk fun i => f (e i),
    ⟨cap, fun _ _ _ h => (by cases h; exact free), fun i => fit _⟩, fun Ts α β => ?_⟩
  have : IsProbabilityMeasure (noise N) := by unfold noise Common.normal; infer_instance
  set x := N.nonce (α B) (β B) j
  have mε : Measurable fun ε : RealPair => real x + (Ts B).ν a + ε := measurable_id.const_add _
  have mo : Measurable fun ε : RealPair => (((0 : Fin 1).succ : Fin 2), real x + (Ts B).ν a + ε) :=
    measurable_const.prodMk mε
  have m := Tree.meas_sum hk fun i => (f (e i)).val (reply N Ts α β)
  show ∫⁻ o, ∑' i, k o i * (f (e i)).val (reply N Ts α β) ∂(MoulinTracked.Rejection.attempt N (Ts B) a x) = _
  rw [shown, Trees.avg_mix _ fun c => (hκ c).comp mε, MoulinTracked.Rejection.attempt,
    Fin.sum_univ_one, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_map m mo,
    lintegral_dirac' _ m, smul_eq_mul, smul_eq_mul]
  simp only [Fin.sum_univ_one]
  congr 2
  · refine lintegral_congr fun z => ?_
    simp only [k]
    refine (avg_map (κ _) _ fun i => (f (e i)).val (reply N Ts α β)).trans ?_
    simp only [surjInv_eq he]
  · have e0 : k (0, 0) = .pure (surjInv he none) := if_neg (by decide)
    rw [e0]
    refine (avg_pure _ fun i => (f (e i)).val (reply N Ts α β)).trans ?_
    rw [surjInv_eq he]

variable (Tw : W → Fin n → Test A 1) (h : W → (x : Q) → σ → PMF (R x × σ))
  (fill : (Fin n → Pub) → (Fin n → Sec) → τ → σ)
  (Inv : τ → Finset (Fin n) → Finset (Fin n) → Finset (Fin n × Fin m) → Prop)
inductive Kind (x : Q) (t : τ) (D K : Finset (Fin n)) (U : Finset (Fin n × Fin m)) : Prop
  | idle (q : PMF (R x × τ)) (keep : ∀ r ∈ q.support, Inv r.2 D K U)
    (law : ∀ w α β F, avg (h w x (fill α β t)) F = avg q fun r => F (r.1, fill α β r.2))
  | draw (B : Fin n) (new : B ∉ D) (r : Pub → R x) (t' : Pub → τ) (keep : ∀ p, Inv (t' p) (insert B D) K U)
    (law : ∀ w α β F, avg (h w x (fill α β t)) F = avg (unif Pub) fun p => F (r p, fill (update α B p) β (t' p)))
  | make (B : Fin n) (drawn : B ∈ D) (new : B ∉ K) (q : PMF (R x × τ)) (keep : ∀ r ∈ q.support, Inv r.2 D (insert B K) U)
    (law : ∀ w α β F, avg (h w x (fill α β t)) F =
      avg (unif Sec) fun b => avg q fun r => F (r.1, fill α (update β B b) r.2))
  | use (B : Fin n) (j : Fin m) (a : A) (drawnB : B ∈ D) (old : B ∈ K) (free : (B, j) ∉ U) (L : Type) [Countable L] [Inhabited L]
    (κ : RealPair → PMF L) (hκ : ∀ c, Measurable fun y => κ y c) (r : Option L → R x) (t' : τ)
    (keep : Inv t' D K (insert (B, j) U))
    (law : ∀ w α β F, avg (h w x (fill α β t)) F =
      .ofReal ((Tw w B).p a 0 (N.nonce (α B) (β B) j)) *
          avg (shown N (Tw w B) a κ (N.nonce (α B) (β B) j)) (fun c => F (r (some c), fill α β t')) +
        .ofReal (1 - (Tw w B).p a 0 (N.nonce (α B) (β B) j)) * F (r none, fill α β t'))

variable {N Tw h fill Inv} {fin : α' → σ → ℝ≥0∞} {M : ℕ}
theorem piecewise_insert {X : Type} {D : Finset (Fin n)} {B : Fin n} (new : B ∉ D) (α α' : Fin n → X) (p : X) :
    (insert B D).piecewise (update α B p) α' = D.piecewise α (update α' B p) := by
  funext C
  by_cases c : C = B
  · subst c; simp [new]
  · by_cases d : C ∈ D <;> simp [c, d]
theorem exists_tree (cap : ∀ t D K U, Inv t D K U → U.card ≤ M)
    (kind : ∀ x t D K U, Inv t D K U → Kind N Tw h fill Inv x t D K U)
    (last : ∀ a t, ∃ q : PMF Bool, ∀ α β, fin a (fill α β t) = q true) (p : Prog Q R α') (t D K U) (inv : Inv t D K U) :
    ∃ trees : (Fin n → Pub) → Tr n m A, (∀ αs, Fit M U (trees αs)) ∧ ∀ w α β, val (h w) fin p (fill α β t) =
      avg (unif (Fin n → Pub)) fun α₁ => avg (unif (Fin n → Sec)) fun β₁ =>
        (trees (D.piecewise α α₁)).val (reply N (Tw w) (D.piecewise α α₁) (K.piecewise β β₁)) := by
  have : Nonempty (Tr n m A) := ⟨.leaf false⟩
  induction p generalizing t D K U with
  | ret a =>
    obtain ⟨q, hq⟩ := last a t
    obtain ⟨tree, fit, e⟩ := idle_tree N (A := A) (cap _ _ _ _ inv) q .leaf fun _ _ => cap _ _ _ _ inv
    refine ⟨fun _ => tree, fun _ => fit, fun w α β => ?_⟩
    simp only [val_ret, hq, e, Tree.val, avg_const]; exact (avg_ind q).symm
  | draw q k ih =>
    choose f fit e using fun b => ih b t D K U inv
    choose tree fit' e' using fun αs => idle_tree N (cap _ _ _ _ inv) q (fun b => f b αs) fun b _ => fit b αs
    refine ⟨tree, fit', fun w α β => ?_⟩
    simp only [val_draw, e, e']
    rw [avg_comm]; refine congrArg _ (funext fun α₁ => ?_); rw [avg_comm]
  | ask x k ih =>
    rcases kind x t D K U inv with ⟨q, keep, law⟩ | ⟨B, new, r, t', keep, law⟩ | ⟨B, drawn, new, q, keep, law⟩ |
      ⟨B, j, a, drawnB, old, free, L, κ, hκ, r, t', keep, law⟩
    · choose! f fit e using fun r hr => ih r.1 r.2 D K U (keep r hr)
      choose tree fit' e' using fun αs => idle_tree N (cap _ _ _ _ inv) q (fun r => f r αs) fun r hr => fit r hr αs
      refine ⟨tree, fit', fun w α β => ?_⟩
      simp only [val_ask, law, e']
      refine (avg_congr_on fun r hr => e r hr w α β).trans ?_
      rw [avg_comm]; refine congrArg _ (funext fun α₁ => ?_); rw [avg_comm]
    · choose f fit e using fun p => ih (r p) (t' p) (insert B D) K U (keep p)
      refine ⟨fun αs => f (αs B) αs, fun αs => fit _ αs, fun w α β => ?_⟩
      have hB (α₁ : Fin n → Pub) (p : Pub) : D.piecewise α (update α₁ B p) B = p := by simp [new]
      simp only [val_ask, law, e, piecewise_insert new]
      refine Eq.trans ?_ (avg_update B fun α₁ => avg (unif (Fin n → Sec)) fun β₁ =>
        (f (D.piecewise α α₁ B) (D.piecewise α α₁)).val (reply N (Tw w) (D.piecewise α α₁) (K.piecewise β β₁)))
      simp only [hB]
    · choose! f fit e using fun r hr => ih r.1 r.2 D (insert B K) U (keep r hr)
      choose tree fit' e' using fun αs => idle_tree N (cap _ _ _ _ inv) q (fun r => f r αs) fun r hr => fit r hr αs
      refine ⟨tree, fit', fun w α β => ?_⟩
      simp only [val_ask, law, e']
      have e2 (b : Sec) := avg_congr_on (f := fun r => val (h w) fin (k r.1) (fill α (update β B b) r.2))
        fun r hr => e r hr w α (update β B b)
      simp only [e2, piecewise_insert new]
      have step (c : R x × τ) : (avg (unif Sec) fun b => avg (unif (Fin n → Pub)) fun α₁ =>
          avg (unif (Fin n → Sec)) fun β₁ => (f c (D.piecewise α α₁)).val
            (reply N (Tw w) (D.piecewise α α₁) (K.piecewise β (update β₁ B b)))) =
          avg (unif (Fin n → Pub)) fun α₁ => avg (unif (Fin n → Sec)) fun β₁ =>
            (f c (D.piecewise α α₁)).val (reply N (Tw w) (D.piecewise α α₁) (K.piecewise β β₁)) := by
        rw [avg_comm]
        exact congrArg _ (funext fun α₁ => avg_update B fun β₁ => (f c (D.piecewise α α₁)).val
          (reply N (Tw w) (D.piecewise α α₁) (K.piecewise β β₁)))
      rw [avg_comm (unif Sec)]
      simp only [step]
      rw [avg_comm]; refine congrArg _ (funext fun α₁ => ?_); rw [avg_comm]
    · choose f fit e using fun c => ih (r c) t' D K (insert (B, j) U) keep
      choose tree fit' e' using fun αs => use_tree N (cap _ _ _ _ inv) a free hκ (fun c => f c αs) fun c => fit c αs
      refine ⟨tree, fit', fun w α β => ?_⟩
      simp only [val_ask, law, e, e', D.piecewise_eq_of_mem _ _ drawnB, K.piecewise_eq_of_mem _ _ old, avg_add, avg_mul]
      congr 1
      congr 1
      rw [avg_comm]; refine congrArg _ (funext fun α₁ => ?_); rw [avg_comm]
theorem avg_unif2 (f : (Fin n → Pub) → (Fin n → Sec) → ℝ≥0∞) :
    (avg (unif (Fin n → Pub)) fun a => avg (unif (Fin n → Sec)) fun b => f a b) =
      (∑ a, ∑ b, f a b) / (Fintype.card (Fin n → Pub) * Fintype.card (Fin n → Sec)) := by
  simp only [avg, PMF.uniformOfFintype_apply, tsum_fintype]
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring
theorem prog_bound [Countable Pub] [DiscreteMeasurableSpace Pub] [Countable A] {B₀ : ℝ} {D₀ : ℝ≥0∞}
    {bound : ℕ → ℕ → ℝ≥0∞ → ℝ≥0∞} (hb : Bounded N B₀ D₀ bound fun _ _ => True) (mono : ∀ n Q, Monotone (bound n Q))
    {w w' : W} (sim : ∀ B, Tw w' B = (Tw w B).ideal) (Bt : Fin n → ℝ)
    (hT : ∀ B, 0 < Bt B ∧ Bt B ≤ B₀ ∧ Fair N (Tw w B) (Bt B) ∧ Flat (Tw w B) D₀)
    (cap : ∀ t D K U, Inv t D K U → U.card ≤ M) (kind : ∀ x t D K U, Inv t D K U → Kind N Tw h fill Inv x t D K U)
    (last : ∀ a t, ∃ q : PMF Bool, ∀ α β, fin a (fill α β t) = q true) (p : Prog Q R α') {t} (inv : Inv t ∅ ∅ ∅)
    (α : Fin n → Pub) (β : Fin n → Sec) :
    val (h w) fin p (fill α β t) ≤ bound n M (val (h w') fin p (fill α β t)) := by
  obtain ⟨trees, fit, e⟩ := exists_tree cap kind last p t ∅ ∅ ∅ inv
  have := tree_bound N hb mono (Tw w) Bt hT (fun αs => ⟨trees αs, ∅⟩) fit (fun _ => rfl)
  have sim' : Tw w' = fun B => (Tw w B).ideal := funext sim
  simp only [e, Finset.piecewise_empty, avg_unif2, sim']
  exact this
end Moulin.Proof.Lines.Game
