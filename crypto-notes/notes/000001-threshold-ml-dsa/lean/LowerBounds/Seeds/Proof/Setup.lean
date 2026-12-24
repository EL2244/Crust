import LowerBounds.Seeds.Statement.Setup
/-! # The price of the set-up, by total correlation

The total correlation of variables `Y i` given `Z` is `∑ H(Y i | Z) - H(Y | Z)`. The shares of a round have total
correlation at least `(N - q) lam`. The correlation of the parties' inputs falls by at least that much in each round,
and at the start it is at most the entropy of the set-up's data. -/
noncomputable section
namespace LowerBounds.Seeds
open Finset LowerBounds.Entropy
open scoped Classical
set_option linter.unusedSectionVars false
variable {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {N : ℕ}

theorem det_only {X : Type} {x : Fin N → Ω → X} {S T : Finset (Fin N)} (h : S ⊆ T) : Det (only S x) (only T x) := by
  intro ω ω' e
  funext i
  have := congrFun e i
  by_cases hi : i ∈ S
  · simpa [only, hi, h hi] using this
  · simp [only, hi]

theorem only_insert {X : Type} (x : Fin N → Ω → X) (a : Fin N) (s : Finset (Fin N)) (ω ω' : Ω) :
    only (insert a s) x ω = only (insert a s) x ω' ↔ x a ω = x a ω' ∧ only s x ω = only s x ω' := by
  refine ⟨fun h => ⟨by simpa [only] using congrFun h a, det_only (subset_insert a s) _ _ h⟩, fun ⟨h1, h2⟩ => ?_⟩
  funext i
  by_cases hi : i ∈ s
  · simpa [only, hi] using congrFun h2 i
  · by_cases ha : i = a <;> simp [only, hi, ha, h1]

/-- Mutual information is symmetric. -/
theorem info_symm (hw : IsProb w) {α β γ : Type} (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    Hc w X Z - Hc w X (fun ω => (Z ω, Y ω)) = Hc w Y Z - Hc w Y (fun ω => (Z ω, X ω)) := by
  have h1 := Hc_pair hw X Y Z
  have h2 := Hc_pair hw Y X Z
  have h3 : Hc w (fun ω => (X ω, Y ω)) Z = Hc w (fun ω => (Y ω, X ω)) Z :=
    Hc_congr_left hw (by intro a b e; simp only [Prod.mk.injEq] at e ⊢; tauto)
      (by intro a b e; simp only [Prod.mk.injEq] at e ⊢; tauto)
  linarith

/-- Each share beyond a quorum adds at least `l` to the total correlation. -/
theorem round_corr (hw : IsProb w) {X V γ : Type} (x : Fin N → Ω → X) (σ : Ω → V) (Z : Ω → γ) (q : ℕ) (hq : 1 ≤ q)
    (l : ℝ) (hO : ∀ S : Finset (Fin N), S.card = q → Det σ fun ω => (Z ω, only S x ω))
    (hH : ∀ S : Finset (Fin N), S.card = q - 1 → l ≤ Hc w σ fun ω => (Z ω, only S x ω)) (s : Finset (Fin N)) :
    ((s.card - q : ℕ) : ℝ) * l ≤ ∑ i ∈ s, Hc w (x i) Z - Hc w (only s x) Z := by
  induction s using Finset.induction_on with
  | empty =>
    have : Hc w (only ∅ x) Z = 0 := Hc_eq_zero_of_det hw fun _ _ _ => by funext i; simp [only]
    simp [this]
  | insert a s ha ih =>
    have e : Hc w (only (insert a s) x) Z = Hc w (only s x) Z + Hc w (x a) fun ω => (Z ω, only s x ω) := by
      rw [← Hc_pair hw]
      exact Hc_congr_left hw (by intro b c e; simp only [Prod.mk.injEq, only_insert] at e ⊢; tauto)
        (by intro b c e; simp only [Prod.mk.injEq, only_insert] at e ⊢; tauto)
    rw [sum_insert ha, card_insert_of_notMem ha, e]
    by_cases hs : q ≤ s.card
    · obtain ⟨S', hS', hc'⟩ := exists_subset_card_eq hs
      obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (show q - 1 ≤ s.card by omega)
      have h1 : Hc w (x a) (fun ω => (Z ω, only S x ω)) ≤ Hc w (x a) Z := cond_mono hw (det_fst _ _)
      have h2 : Hc w (x a) (fun ω => (Z ω, only s x ω)) ≤ Hc w (x a) fun ω => ((Z ω, only S x ω), σ ω) :=
        cond_mono hw fun b c e => by
          simp only [Prod.mk.injEq] at e ⊢
          exact ⟨⟨e.1, det_only hS _ _ e.2⟩, hO S' hc' _ _ (Prod.ext e.1 (det_only hS' _ _ e.2))⟩
      have h3 := info_symm hw (x a) σ fun ω => (Z ω, only S x ω)
      have h4 : Hc w σ (fun ω => ((Z ω, only S x ω), x a ω)) = 0 :=
        Hc_eq_zero_of_det hw fun b c e => by
          simp only [Prod.mk.injEq] at e
          exact hO (insert a S) (by rw [card_insert_of_notMem fun h => ha (hS h)]; omega) _ _
            (Prod.ext e.1.1 ((only_insert x a S b c).2 ⟨e.2, e.1.2⟩))
      have h5 := hH S hc
      rw [show s.card + 1 - q = (s.card - q) + 1 by omega]
      push_cast at ih ⊢
      linarith
    · have h1 : Hc w (x a) (fun ω => (Z ω, only s x ω)) ≤ Hc w (x a) Z := cond_mono hw (det_fst _ _)
      rw [show s.card + 1 - q = s.card - q by omega]
      linarith

/-- The total correlation of the `Y i` given `Z`. -/
def corr (w : Ω → ℝ) {α γ : Type} (Y : Fin N → Ω → α) (Z : Ω → γ) : ℝ :=
  ∑ i, Hc w (Y i) Z - Hc w (fun ω i => Y i ω) Z

/-- Revealing functions `x i` of the `Y i` lowers their correlation by at least that of the `x i`. -/
theorem corr_step (hw : IsProb w) {α X γ δ : Type} (Y : Fin N → Ω → α) (x : Fin N → Ω → X) (Z : Ω → γ) (Z' : Ω → δ)
    (hx : ∀ i, Det (x i) fun ω => (Y i ω, Z ω)) (h1 : Det Z' fun ω => (Z ω, only univ x ω))
    (h2 : Det (fun ω => (Z ω, only univ x ω)) Z') :
    corr w Y Z' + (∑ i, Hc w (x i) Z - Hc w (only univ x) Z) ≤ corr w Y Z := by
  have a : ∀ i, Hc w (x i) Z + Hc w (Y i) Z' ≤ Hc w (Y i) Z := fun i => by
    have e1 := Hc_pair hw (Y i) (x i) Z
    have e2 : Hc w (fun ω => (Y i ω, x i ω)) Z ≤ Hc w (Y i) Z :=
      Hc_le_of_det hw (det_pair (det_fst _ _) (hx i))
    have e3 : Hc w (Y i) Z' ≤ Hc w (Y i) fun ω => (Z ω, x i ω) := cond_mono hw fun b c e => by
      have := h2 b c e
      simp only [Prod.mk.injEq] at this ⊢
      exact ⟨this.1, by simpa [only] using congrFun this.2 i⟩
    linarith
  have b : Hc w (fun ω i => Y i ω) Z ≤ Hc w (only univ x) Z + Hc w (fun ω i => Y i ω) Z' := by
    have e1 := Hc_pair hw (fun ω i => Y i ω) (only univ x) Z
    have e2 : Hc w (fun ω i => Y i ω) Z ≤ Hc w (fun ω => (fun i => Y i ω, only univ x ω)) Z :=
      Hc_le_of_det hw fun b c e => (Prod.mk.inj (Prod.mk.inj e).1).1
    have e3 : Hc w (fun ω i => Y i ω) (fun ω => (Z ω, only univ x ω)) ≤ Hc w (fun ω i => Y i ω) Z' := cond_mono hw h1
    linarith
  have := sum_le_sum fun i (_ : i ∈ univ) => a i
  rw [sum_add_distrib] at this
  unfold corr
  linarith

theorem corr_nonneg (hw : IsProb w) {α γ : Type} (Y : Fin N → Ω → α) (Z : Ω → γ) : 0 ≤ corr w Y Z := by
  have h := round_corr hw Y (fun _ => ()) Z (N + 1) (by omega) 0 (fun _ _ => det_const _ _)
    (fun _ _ => Hc_nonneg hw _ _) univ
  have e : Hc w (fun ω i => Y i ω) Z ≤ Hc w (only univ Y) Z := Hc_le_of_det hw fun b c e => by
    funext i; simpa [only] using congrFun (Prod.mk.inj e).1 i
  unfold corr
  simp only [mul_zero] at h
  linarith

theorem setup_holds : ClaimSetup := by
  intro Ω _ N Own Pub Sent Share Val X m q lam hq _ hI hL hO hH
  have hw := X.hw
  have h2 := Real.log_pos (one_lt_two : (1 : ℝ) < 2)
  set Y : Fin N → Ω → Own × Sent := fun i ω => (X.own i ω, X.sent i ω)
  have key : ∀ v ≤ m, corr X.w Y (X.before v) + v * ((N - q : ℕ) * (lam * Real.log 2)) ≤ corr X.w Y (X.before 0) := by
    intro v hv
    induction v with
    | zero => simp
    | succ v ih =>
      have r := round_corr hw (X.share v) (X.seed v) (X.before v) q hq (lam * Real.log 2) (hO v hv)
        (fun S hS => (le_div_iff₀ h2).1 (hH v hv S hS)) univ
      have s := corr_step hw Y (X.share v) (X.before v) (X.before (v + 1)) (hL v hv)
        (fun b c e => by
          simp only [Dealt.before, Prod.mk.injEq] at e ⊢
          refine ⟨e.1.1, funext fun u => funext fun i => ?_⟩
          refine Fin.lastCases ?_ (fun u => ?_) u
          · simpa [only] using congrFun e.2 i
          · exact congrFun (congrFun e.1.2 u) i)
        (fun b c e => by
          simp only [Dealt.before, Prod.mk.injEq] at e ⊢
          refine ⟨⟨e.1, funext fun u => congrFun e.2 u.castSucc⟩, funext fun i => ?_⟩
          simpa [only] using congrFun (congrFun e.2 (Fin.last v)) i)
      have := ih (by omega)
      rw [card_univ, Fintype.card_fin] at r
      push_cast at this ⊢
      linarith
  have start : corr X.w Y (X.before 0) ≤ H X.w X.pub + ∑ i, H X.w (X.sent i) := by
    have a : ∀ i, Hc X.w (Y i) (X.before 0) ≤ H X.w (X.own i) + H X.w (X.sent i) := fun i => by
      have e1 := Hc_pair hw (X.own i) (X.sent i) (X.before 0)
      have e2 := Hc_le_H hw (X.sent i) (X.before 0)
      have e3 := Hc_le_H hw (X.own i) fun ω => (X.before 0 ω, X.sent i ω)
      exact e1.le.trans (by linarith)
    have b : H X.w (fun ω i => X.own i ω) ≤ H X.w fun ω => (fun i => Y i ω, X.before 0 ω) :=
      H_mono hw fun b c e => funext fun i => (Prod.mk.inj (congrFun (Prod.mk.inj e).1 i)).1
    have c : H X.w (X.before 0) ≤ H X.w X.pub := H_mono hw fun b c e => Prod.ext e (Subsingleton.elim _ _)
    have d := sum_le_sum fun i (_ : i ∈ univ) => a i
    rw [sum_add_distrib, ← H_of_independent hw hI] at d
    unfold corr Hc at *
    linarith
  have := key m le_rfl
  have := corr_nonneg hw Y (X.before m)
  rw [Dealt.cost, le_div_iff₀ h2]
  nlinarith

end LowerBounds.Seeds
