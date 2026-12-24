import Ogive.Proof.Plan.Attempt
import RimeCapped.Proof.Basics
import Common.Tools.Renyi
/-! # Stakes at each challenge give a stake of the attempt -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
open Rime (Challenge)
open RimeCapped (map_apply')
variable {ι β γ : Type} {α : ℝ}

/-- A common next step keeps a stake. -/
theorem Stake.bind {P Q : PMF β} {c g : ℝ≥0∞} (hα : 1 < α) (h : Stake α P Q c g) (K : β → PMF γ) : Stake α (P.bind K) (Q.bind K) c g := by
  obtain ⟨w, a, b, d⟩ := h
  refine ⟨fun y => ∑' x, w x * K x y, fun y => ?_, ?_, le_trans ?_ d⟩
  · rw [PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun x => mul_le_mul_left (a x) _
  · rw [ENNReal.tsum_comm]; simpa only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one] using b
  · refine (ENNReal.tsum_le_tsum fun y => ?_).trans (b := ∑' y, ∑' x, w x ^ α * Q x ^ (1 - α) * K x y) (le_of_eq ?_)
    · rw [PMF.bind_apply]
      refine (subadd hα _ _ ((Q.bind K).apply_ne_top y)).trans (le_of_eq (tsum_congr fun x => ?_))
      rw [ENNReal.mul_rpow_of_ne_top (ne_top_of_le_ne_top (P.apply_ne_top x) (a x)) ((K x).apply_ne_top y),
        ENNReal.mul_rpow_of_ne_top (Q.apply_ne_top x) ((K x).apply_ne_top y), mul_mul_mul_comm,
        split_rpow ((K x).apply_ne_top y) (by linarith)]
    · rw [ENNReal.tsum_comm]; simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
theorem Stake.map {P Q : PMF β} {c g : ℝ≥0∞} (hα : 1 < α) (h : Stake α P Q c g) (f : β → γ) : Stake α (P.map f) (Q.map f) c g :=
  h.bind hα _
/-- A common first step takes the mean of cuts and gains. -/
theorem Stake.mix (hα : 1 < α) (R : PMF ι) {P Q : ι → PMF β} {c g : ι → ℝ≥0∞} (h : ∀ i, Stake α (P i) (Q i) (c i) (g i)) :
    Stake α (R.bind P) (R.bind Q) (mean R c) (mean R g) := by
  choose w a b d using h
  refine ⟨fun y => ∑' i, R i * w i y, fun y => ?_, ?_, ?_⟩
  · rw [PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun i => mul_le_mul_right (a i y) _
  · rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left]
    exact (le_mean R fun i _ => b i).trans_eq (mean_add R _ _)
  · refine (ENNReal.tsum_le_tsum fun y => ?_).trans (b := ∑' y, ∑' i, R i * (w i y ^ α * Q i y ^ (1 - α))) ?_
    · rw [PMF.bind_apply]
      refine (subadd hα _ _ ((R.bind Q).apply_ne_top y)).trans (le_of_eq (tsum_congr fun i => ?_))
      rw [ENNReal.mul_rpow_of_ne_top (R.apply_ne_top i) (ne_top_of_le_ne_top ((P i).apply_ne_top y) (a i y)),
        ENNReal.mul_rpow_of_ne_top (R.apply_ne_top i) ((Q i).apply_ne_top y), mul_mul_mul_comm, split_rpow (R.apply_ne_top i) (by linarith)]
    · rw [ENNReal.tsum_comm]
      simp only [ENNReal.tsum_mul_left]
      exact mean_mono R fun i _ => d i

variable {ρ : Row}
/-- The values choose the challenge, or no challenge. -/
theorem Local.glue (hα : 1 < α) {real ideal : PMF (Shown ρ)} {μ ν : PMF (Fin 3 → ρ.Value)} (pk : (Fin 3 → ρ.Value) → Option Pick)
    (P Q : Challenge → PMF (Shown ρ)) {K : ℝ≥0∞} {cut gain : Challenge → ℝ≥0∞} (hK : RatioLe K μ ν) (hμ : ∀ c, (P c).map Prod.fst = μ)
    (hr : ∀ v z, real (v, z) = (pk v).elim (μ v * ind (z = none)) fun p => P p.c (v, z))
    (hi : ∀ v z, ideal (v, z) = (pk v).elim (ν v * ind (z = none)) fun p => Q p.c (v, z))
    (h : ∀ v p, pk v = some p → Local α (P p.c) (Q p.c) ν (cut p.c) (gain p.c)) :
    Stake α real ideal (mean ν fun v => (pk v).elim 0 (cut ·.c)) (mean ν fun v => (pk v).elim (K ^ α) (gain ·.c)) := by
  have α0 : 0 < α := by linarith
  have one (v) : ∃ w : Option (Vec 5 ℤ) → ℝ≥0∞, (∀ z, w z ≤ real (v, z)) ∧ μ v ≤ ∑' z, w z + ν v * (pk v).elim 0 (cut ·.c) ∧
      ∑' z, w z ^ α * ideal (v, z) ^ (1 - α) ≤ ν v * (pk v).elim (K ^ α) (gain ·.c) := by
    simp only [hr, hi]
    cases e : pk v with
    | none =>
      refine ⟨_, fun _ => le_rfl, ?_, ?_⟩
      · exact le_add_right ((ENNReal.le_tsum none).trans' (by simp [ind]))
      · rw [tsum_eq_single none fun z hz => by simp [ind, hz, α0]]
        simp only [Option.elim, ind, if_true, mul_one]
        refine (mul_le_mul_left (ENNReal.rpow_le_rpow (hK v) α0.le) _).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ α0.le, mul_assoc, split_rpow (ν.apply_ne_top v) α0, mul_comm]
    | some p =>
      obtain ⟨w, a, b⟩ := h v p e
      exact ⟨fun z => w (v, z), fun z => a _, hμ p.c ▸ (b v).1, (b v).2⟩
  choose w a b d using one
  refine ⟨fun y => w y.1 y.2, fun y => a _ _, ?_, ?_⟩
  · rw [ENNReal.tsum_prod', mean, ← ENNReal.tsum_add, ← μ.tsum_coe]; exact ENNReal.tsum_le_tsum b
  · rw [ENNReal.tsum_prod']; exact ENNReal.tsum_le_tsum d

variable {M : Model ρ} (Λ : Laws M) (A : Mat) (r : M.Rest) (s : Pair) (star : Vec 6 Fq) (k : M.Kind) (x : M.Known)
  (pk : (Fin 3 → ρ.Value) → Option Pick)
/-- The real and the ideal attempt, where the values choose the pick. -/
def realAt : PMF (Shown ρ) := do
  let y ← nonces Λ A k; let p := pk (valuesOf A k y)
  let b ← p.elim (pure false) fun p => Λ.verdict A r s k x p.c y
  pure (valuesOf A k y, if b then p.map fun p => (∑ i, y i).1 + scale p.c s.1 else none)
def idealAt : PMF (Shown ρ) := do
  let v ← Sim.values (M.hidden k)
  let z ← (pk v).elim (pure none) fun p => do
    let b ← RimeCapped.coin (M.rate A r k x p.c)
    let z ← Rime.Constants.onCoset A (Rime.Constants.wide #(M.hidden k) ρ.V (M.centre r k p.c)) (scale p.c star + ∑ i ∈ M.hidden k, ρ.point (v i))
    pure (if b then some z.1 else none)
  pure (v, z)
theorem realAt_apply (v z) : realAt Λ A r s k x pk (v, z) = (pk v).elim ((valuesOf A k <$> nonces Λ A k) v * ind (z = none))
    fun p => realPart Λ A r s k x p.c (v, z) := by
  rw [← mean_ind_eq, realAt, mean_bind']
  cases e : pk v with
  | none =>
    rw [Option.elim, map_apply', ← mean_mul_const]
    refine mean_congr _ fun y _ => ?_
    by_cases c : valuesOf A k y = v
    · simp [c, e, ind, eq_comm]
    · simp [c, ind]
  | some p =>
    rw [Option.elim, ← mean_ind_eq, realPart, mean_bind']
    refine mean_congr _ fun y _ => ?_
    by_cases c : valuesOf A k y = v
    · simp only [c, e, Option.elim, Option.map_some]
    · simp [c, ind]
theorem idealAt_apply (v z) : idealAt A r star k x pk (v, z) = (pk v).elim (Sim.values (M.hidden k) v * ind (z = none))
    fun p => idealPart A r star k x p.c (v, z) := by
  rw [← mean_ind_eq, idealAt, mean_bind']
  cases e : pk v with
  | none =>
    rw [Option.elim, ← mean_ind_eq _ v, ← mean_mul_const]
    refine mean_congr _ fun y _ => ?_
    by_cases c : y = v
    · simp [c, e, ind, eq_comm]
    · simp [c, ind]
  | some p =>
    rw [Option.elim, ← mean_ind_eq, idealPart, mean_bind']
    refine mean_congr _ fun y _ => ?_
    by_cases c : y = v
    · simp only [c, e, Option.elim, mean_bind', mean_pure']
    · simp [c, ind]
theorem realPart_fst (c : Challenge) : (realPart Λ A r s k x c).map Prod.fst = valuesOf A k <$> nonces Λ A k :=
  ext_mean fun g => by simp [realPart]

theorem frames : Frames := by
  intro ρ M Λ A g r s k x off α K cut gain hα hK h
  let pk (u : Option (Vec 5 ℤ)) (o : Fin 8 → Out) (v : Fin 3 → ρ.Value) : Option Pick :=
    u.bind fun u => pickAt (ρ := ρ) M.f g (vector A s r) (Sim.cellsAt (ρ := ρ) A (M.sum A k x off v) u) o
  let plan (u : Option (Vec 5 ℤ)) (o : Fin 8 → Out) (b : Shown ρ) : Plan M := ⟨b.1, M.sum A k x off b.1, u, o, pk u o b.1, b.2⟩
  have er : realPlan Λ A g r s k x off = M.shift.bind fun u => (unif _).bind fun o => (realAt Λ A r s k x (pk u o)).map (plan u o) :=
    ext_mean fun G => by
      simp only [realPlan, realAt, mean_bind', mean_bind, mean_map, mean_pure']
      rw [mean_comm]
      exact mean_congr _ fun u _ => mean_comm ..
  have ei : idealPlan A g r (image A s) k x off =
      M.shift.bind fun u => (unif _).bind fun o => (idealAt A r (image A s) k x (pk u o)).map (plan u o) :=
    ext_mean fun G => by
      simp only [idealPlan, idealAt, mean_bind', mean_bind, mean_map, mean_pure']
      rw [mean_comm]
      exact mean_congr _ fun u _ => mean_comm ..
  have em (F : Option Pick → ℝ≥0∞) : mean (pickLaw A g (vector A s r) k x off) F =
      mean M.shift fun u => mean (unif _) fun o => mean (Sim.values (M.hidden k)) fun v => F (pk u o v) := by
    simp only [pickLaw, pickFrom, mean_bind', mean_bind, mean_pure']
    rw [mean_comm]
    exact mean_congr _ fun u _ => mean_comm ..
  rw [er, ei, em, em]
  refine .mix hα _ fun u => .mix hα _ fun o => .map hα (Local.glue hα (pk u o) (realPart Λ A r s k x) (idealPart A r (image A s) k x) hK
    (realPart_fst Λ A r s k x) (realAt_apply Λ A r s k x _) (idealAt_apply A r _ k x _) fun v p e => h p.c ?_) _
  obtain ⟨u, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨_, _, fun j => g fun i => o j (i.castLE (by norm_num)), j, hj, by simp only [Table.at]⟩
end Ogive.Core
