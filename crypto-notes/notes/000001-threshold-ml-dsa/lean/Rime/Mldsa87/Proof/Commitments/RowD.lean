import Rime.Mldsa87.Proof.Commitments.Rates
import Rime.Mldsa87.Proof.Commitments.RowB
import Rime.Mldsa87.Proof.Commitments.RowC
set_option linter.unusedSectionVars false
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function Rime.Mldsa87 Rime.Lemmas.OneRound.Lat
open scoped ENNReal NNReal
open Common (Vec Fq)
open Rime.Lemmas.Binding (Ex ind Ex_le_const Ex_bind Ex_comm)
open Rime.Lemmas.GadgetBinding (piPMF)

theorem facts_of (hc : Challenges) (hn : Narrows) (hr : Rare) : Facts := fun _ gad w _ _ _ _ _ _ _ _ _ p =>
  ⟨hop_smooth gad w p, hop_splits gad w p, hop_hinted gad w p hc hn, lift_blind gad w hc, hop_bad gad w p hr,
    hop_lost gad w p, hop_far gad w p⟩

section general
variable {𝒜 Rm X Gf U Y Cn Dm Dt Hn M α : Type} {n : ℕ} [Fintype M] [AddCommGroup Rm] [AddCommGroup Dm] [Fintype Y]
  [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf]
  (H : Hop 𝒜 Rm X Gf U Y Cn Dm Dt Hn M n)
theorem Hop.testA_bind (A : 𝒜) (z : ℝ) (κ : Fin n → Bool) (P : PMF α) (L : α → Challenge n Rm U Dm Hn) :
    H.testA A z κ (fun q => P.bind fun r => L r q) = Ex P fun r => H.testA A z κ (L r) := by
  simp only [Hop.testA, Hop.marked, Ex_bind]
  rw [Ex_comm P]
  refine congrArg _ (funext fun b => ?_)
  simp only [Hop.marked, Ex_bind]
  rw [Ex_comm P]
  refine congrArg _ (funext fun sh => ?_)
  rw [Ex_comm P]
theorem Entries.anti {V : Table n M U Y X Hn Dm Dt} {δ δ' : ℝ≥0∞} {x e : ℝ} (h : Entries V δ' x e) (hδ : δ ≤ δ') :
    Entries V δ x e := fun ts θ asked L R hL => h ts θ asked L R (hL.trans hδ)
theorem nodes_nonneg {ι : Type} {c err : ℝ} {I : Finset ι} {z u : ι → ℝ} (h : Mark.Nodes c I z u err) : 0 ≤ err := by
  have g : Mark.Grows (E := Empty) (fun _ => 0) c := fun s => by simp [Mark.poly, (Real.exp_pos _).le]
  exact (abs_nonneg _).trans (h Empty _ _ g g rfl)
end general
theorem close_bound {g G af η sh n e err bad ε l l' a a' s s' v v' u u' t x : ℝ} (hg : g ≤ G) (G0 : 0 ≤ G) (af0 : 0 ≤ af)
    (e0 : 0 < η) (e1 : η ≤ 1) (s0 : 0 ≤ sh) (n0 : 0 ≤ n) (he : 0 ≤ e) (err0 : 0 ≤ err) (b0 : 0 ≤ bad) (hb : bad ≤ ε)
    (l0 : 0 ≤ l) (hl : l ≤ l') (a0 : 0 ≤ a) (ha : a ≤ a') (c0 : 0 ≤ s) (hs : s ≤ s') (v0 : 0 ≤ v) (hv : v ≤ v')
    (u0 : 0 ≤ u) (hu : u ≤ u') (t0 : 0 ≤ t) :
    g * (af + ((1 - η) * (sh / η * (a + t * bad + err) + η * s + v + 3 * n * bad +
      2 * n * ((2 ^ 10 * n + 1) * x ^ 2 + e + l)) + η * u + bad)) ≤
    G * (af + (1 - η) * (sh / η * (a' + t * ε + err) + η * s' + v' + 2 * n * ((2 ^ 10 * n + 1) * x ^ 2 + e + l')) +
      η * u' + (3 * n + 1) * ε) := by
  have q0 : 0 ≤ 1 - η := sub_nonneg.2 e1
  refine mul_le_mul hg ?_ (by positivity) G0
  have t1 : (1 - η) * (3 * n * bad) ≤ 3 * n * ε :=
    (mul_le_of_le_one_left (by positivity) (by linarith)).trans (by gcongr)
  have t2 : ∀ A B C D : ℝ, (1 - η) * (A + B + C) + D + bad = (1 - η) * (A + C) + D + ((1 - η) * B + bad) :=
    fun _ _ _ _ => by ring
  rw [t2, add_assoc af, add_assoc af]
  gcongr
  linarith

variable {ρ : Mldsa87.Row} (gad : Mat → Fin ρ.m → Vec 8 Fq) (w : Widths ρ) {n : ℕ} {Y Cn M : Type} [Fintype Y] [Nonempty Y]
  [Fintype Cn] [Nonempty Cn] [Fintype M] (p : Play ρ n Y Cn M)
theorem gaps_le (V₁ V₂ : ℝ) (test : Mat → (Fin ρ.m → Vec 8 Fq) → ℝ≥0∞) : |gaps V₁ V₂ test| ≤ sizes V₁ V₂ test :=
  Finset.abs_sum_le_sum_abs _ _
theorem gap_eq (hc : Columns) (V₁ V₂ : ℝ) {test : Mat → (Fin ρ.m → Vec 8 Fq) → ℝ≥0∞} (h : ∀ A D, test A D ≤ 1) :
    (hop gad w p).gap (fun _ => piPMF fun _ => gauss₂ √V₁ √V₂) test = gaps V₁ V₂ test := by
  have e : ∀ A R, ((hop gad w p).S A).D false R = fun i => image A (R i) := fun A R => funext fun i => add_zero _
  refine Eq.trans ?_ (hc _ _ _ _ (unif Mat) (gauss₂ √V₁ √V₂) image test h)
  simp only [Hop.gap, e]; rfl
theorem sides_eq (hc : Columns) (hh : Challenges) (hF : (hop gad w p).Fine) (σ : PMF (Fin n → Bool)) (z : ℝ) :
    (Ex (unif Mat) fun A => Ex σ fun κ => (hop gad w p).testA A z κ (sampled gad w false A)).toReal -
      (Ex (unif Mat) fun A => Ex σ fun κ => (hop gad w p).testA A z κ (sampled gad w true A)).toReal =
      gaps w.one.Z w.two.Z (fun A y => Ex σ fun κ => (hop gad w p).testA A z κ (lift gad w false A y)) -
      gaps w.one.Z w.two.Z fun A y => Ex σ fun κ => (hop gad w p).testA A z κ (lift gad w true A y) := by
  have one : ∀ b A y, (Ex σ fun κ => (hop gad w p).testA A z κ (lift gad w b A y)) ≤ 1 := fun b A y =>
    Ex_le_const _ fun κ => Ex_le_const _ fun m => Hop.marked_le_one _ hF A _ κ m
  have h1 := hc _ _ _ _ (unif Mat) (gauss₂ √w.one.Z √w.two.Z) image _ (one true)
  have h0 := hc _ _ _ _ (unif Mat) (gauss₂ √w.one.Z √w.two.Z) image _ (one false)
  have real : ∀ b A, (Ex (piPMF fun _ => gauss₂ √w.one.Z √w.two.Z) fun R => Ex σ fun κ =>
      (hop gad w p).testA A z κ (lift gad w b A fun i => image A (R i))) =
      Ex σ fun κ => (hop gad w p).testA A z κ (sampled gad w b A) := fun b A => by
    rw [Ex_comm]
    exact congrArg _ (funext fun κ => (Hop.testA_bind _ A z κ _ _).symm)
  have blind : ∀ A, (Ex (unif _) fun y => Ex σ fun κ => (hop gad w p).testA A z κ (lift gad w true A y)) =
      Ex (unif _) fun y => Ex σ fun κ => (hop gad w p).testA A z κ (lift gad w false A y) := fun A => by
    rw [Ex_comm, Ex_comm (unif _)]
    refine congrArg _ (funext fun κ => ?_)
    rw [← Hop.testA_bind, ← Hop.testA_bind]
    exact congrArg _ (funext fun q => lift_blind gad w hh A q)
  rw [gaps, gaps, ← h1, ← h0]
  simp only [gapOne, real]
  simp only [blind]
  exact (sub_sub_sub_cancel_right _ _ _).symm

theorem token_of (hJ : JO) (hc : Columns) (hh : Challenges) (hn : Narrows) (hr : Rare) : Token := by
  intro ρ gad w n Y Cn M ι _ _ _ _ _ p c x e err I z u n1 n2 e0 e1 f0 f1 he hs hE hN hz H drawn tA tS tN bound
  obtain ⟨k1, k2, k3, -, k5, k6, k7⟩ := facts_of hh hn hr ρ gad w n Y Cn M p
  have p0 : 0 ≤ (1 - p.φ) ^ ρ.K := pow_nonneg (by linarith) _
  have p1 : (1 - p.φ) ^ ρ.K ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hF : H.Fine := ⟨e0, e1, sub_nonneg.2 p1, sub_le_self _ p0, hs⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have one {t : ℝ} (h : 0 ≤ t) : 1 ≤ (Real.exp t).toNNReal := Real.one_le_toNNReal.2 (Real.one_le_exp h)
  have h := hJ _ _ _ _ _ _ _ _ _ _ _ ι n H (sampled gad w) (cellFactor ρ) (sumFactor ρ) (hintFactor ρ) (step ρ n) c x e
    (1 / (2 ^ 10 * n)) err I z u e0 e1 hF.η₂_nonneg hF.η₂_le (by exact_mod_cast (cellFactor_bounds ρ).1)
    (one (by positivity)) (one (by positivity)) (by positivity) he (step_ge ρ n) k1 k2 k3 hs
    (fun A hA => ⟨(hE A hA).1.anti (k7 f0 f1), (hE A hA).2⟩) hN hz
  have mass : ∀ A θ b μ, W (upon (H.V A) θ b) μ ≤ 1 := fun A θ b μ => W_le_one (upon_mass (hs A).mass θ b) μ
  have gS : ∀ b θ θ', H.gap H.PP (tS b θ θ') = gaps w.one.P w.two.P (tS b θ θ') := fun b θ θ' => gap_eq gad w p hc _ _
    fun A D => Ex_le_const _ fun κ => Ex_le_const _ fun R => Ex_le_const _ fun R' => mass _ _ _ _
  have gN : ∀ b θ, H.gap (fun A => (H.S A).PR) (tN b θ) = gaps ρ.vc1 ρ.vc2 (tN b θ) := fun b θ => gap_eq gad w p hc _ _
    fun A D => Ex_le_const _ fun κ => mass _ _ _ _
  have gU : ∀ θ, H.gap (fun A => (H.S A).PR) (fun A => H.testU A θ) = gaps ρ.vc1 ρ.vc2 fun A => H.testU A θ :=
    fun θ => gap_eq gad w p hc _ _ fun A D => W_le_one (hs A).mass _
  have ea : H.termA (kinds (step ρ n) n) (sampled gad w) I z u =
      max 0 (∑ j ∈ I, u j * (gaps w.one.Z w.two.Z (tA j false) - gaps w.one.Z w.two.Z (tA j true))) :=
    congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ (sides_eq gad w p hc hh hF _ _))
  have es : H.termS (kinds (step ρ n) n) = max 0 (-∑ θ, ∑ θ', gaps w.one.P w.two.P (tS false θ θ')) +
      max 0 (∑ θ, ∑ θ', gaps w.one.P w.two.P (tS true θ θ')) := by simp only [← gS]; rfl
  have ev : H.termN (kinds (step ρ n) n) =
      max 0 (∑ θ, (gaps ρ.vc1 ρ.vc2 (tN false θ) - gaps ρ.vc1 ρ.vc2 (tN true θ))) := by
    simp only [← gN, Finset.sum_sub_distrib]; rfl
  have eu : H.termU = max 0 (∑ θ, gaps ρ.vc1 ρ.vc2 fun A => H.testU A θ) := by simp only [← gU]; rfl
  have s0 : 0 ≤ H.share := by unfold Hop.share; positivity
  have y1 : (1 : ℝ) + 1 / (1 / (2 ^ 10 * n)) = 2 ^ 10 * n + 1 := by rw [one_div_one_div, add_comm]
  have hη : H.η₁ = p.η₁ := rfl
  replace h : H.before ≤ _ := h
  rw [ea, es, ev, eu, Hop.tok, y1, hη] at h
  have key : ∀ a s v t, _ ≤ a → _ ≤ s → _ ≤ v → _ ≤ t → H.before ≤ bound a s v t := fun a s v t ha hs hv ht => by
    refine h.trans ?_
    simp only [bound]
    rw [div_eq_mul_one_div (∑ j ∈ I, |u j|), div_eq_mul_one_div (3 * (n : ℝ) + 1)]
    exact close_bound (grow_le ρ w.row.2.2.1 w.row.2.2.2 n1 n2) (Real.exp_pos _).le ENNReal.toReal_nonneg e0 e1 s0 n0.le
      he (nodes_nonneg hN) ENNReal.toReal_nonneg k5 ENNReal.toReal_nonneg k6 (le_max_left _ _) ha
      (add_nonneg (le_max_left _ _) (le_max_left _ _)) hs (le_max_left _ _) hv (le_max_left _ _) ht
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have cut {κ : Type} (t : Finset κ) {f g : κ → ℝ} (h : ∀ k, |f k| ≤ g k) : |∑ k ∈ t, f k| ≤ ∑ k ∈ t, g k :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => h k)
  have top {s t : ℝ} (h : |s| ≤ t) : max 0 s ≤ t := max_le ((abs_nonneg _).trans h) ((le_abs_self _).trans h)
  have two {V₁ V₂ : ℝ} (T : Bool → Mat → (Fin ρ.m → Vec 8 Fq) → ℝ≥0∞) :
      |gaps V₁ V₂ (T false) - gaps V₁ V₂ (T true)| ≤ ∑ b, sizes V₁ V₂ (T b) := by
    rw [Fintype.sum_bool, add_comm]
    exact (abs_sub _ _).trans (add_le_add (gaps_le _ _ _) (gaps_le _ _ _))
  refine ⟨key _ _ _ _ le_rfl le_rfl le_rfl le_rfl, key _ _ _ _ (top (cut _ fun j => ?_)) ?_ ?_
    (top (cut _ fun θ => gaps_le _ _ _))⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (two (tA j)) (abs_nonneg _)
  · rw [Fintype.sum_bool, add_comm]
    exact add_le_add (top (cut _ fun θ => cut _ fun θ' => gaps_le _ _ _))
      (top ((abs_neg _).trans_le (cut _ fun θ => cut _ fun θ' => gaps_le _ _ _)))
  · rw [Finset.sum_comm]
    exact top (cut _ fun θ => two fun b => tN b θ)
end Rime.Lemmas.OneRound.Tok
