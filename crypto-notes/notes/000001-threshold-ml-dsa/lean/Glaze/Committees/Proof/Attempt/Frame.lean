import Glaze.Committees.Proof.Core.Plan
import Glaze.Committees.Proof.Attempt.One
/-! # Stakes at each challenge give a stake of the attempt -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Real Ogive
open Finset hiding image
open scoped ENNReal
open Ogive.Three (Kind Known hiddenSet)
open Ogive.Core (Stake Picked pickAt pickFrom pickLaw valuesOf vector)
open Ogive.Local (fst_apply term_le)
open Rime (Challenge)
open Rime.Constants (wide onCoset)
open RimeCapped (map_apply' coin)
variable {V Z : Type} {α : ℝ}

/-- A stake at each value, relative to the law ν of values. -/
def Local (α : ℝ) (P Q : PMF (V × Z)) (ν : PMF V) (cut gain : ℝ≥0∞) : Prop :=
  ∃ w : V × Z → ℝ≥0∞, (∀ b, w b ≤ P b) ∧ ∀ v, P.map Prod.fst v ≤ ∑' z, w (v, z) + ν v * cut ∧ ∑' z, w (v, z) ^ α * Q (v, z) ^ (1 - α) ≤ ν v * gain
theorem local_of_le {P Q : PMF (V × Z)} {ν : PMF V} (ha : 1 < α) (hν : Q.map Prod.fst = ν) (w : V × Z → ℝ≥0∞) {K cut gain : ℝ≥0∞} (h1 : ∀ b, w b ≤ P b)
    (h2 : ∀ v, P.map Prod.fst v ≤ ∑' z, w (v, z) + ν v * cut) (h3 : ∀ b, w b ≤ K * Q b) (h4 : K ^ α ≤ gain) : Local α P Q ν cut gain := by
  refine ⟨w, h1, fun v => ⟨h2 v, ?_⟩⟩
  refine (ENNReal.tsum_le_tsum fun z => term_le ha (Q.apply_ne_top _) (h3 (v, z))).trans ?_
  rw [ENNReal.tsum_mul_left, ← fst_apply, hν, mul_comm]
  exact mul_le_mul_right h4 _
/-- The values choose the challenge, or no challenge. -/
theorem Local.glue (hα : 1 < α) {real ideal : PMF (V × Z)} {μ ν : PMF V} (z₀ : Z) (pk : V → Option Pick)
    (P Q : Challenge → PMF (V × Z)) {K : ℝ≥0∞} {cut gain : Challenge → ℝ≥0∞} (hK : RatioLe K μ ν) (hμ : ∀ c, (P c).map Prod.fst = μ)
    (hr : ∀ v z, real (v, z) = (pk v).elim (μ v * ind (z = z₀)) fun p => P p.c (v, z))
    (hi : ∀ v z, ideal (v, z) = (pk v).elim (ν v * ind (z = z₀)) fun p => Q p.c (v, z))
    (h : ∀ v p, pk v = some p → Local α (P p.c) (Q p.c) ν (cut p.c) (gain p.c)) :
    Stake α real ideal (mean ν fun v => (pk v).elim 0 (cut ·.c)) (mean ν fun v => (pk v).elim (K ^ α) (gain ·.c)) := by
  have α0 : 0 < α := by linarith
  have one (v) : ∃ w : Z → ℝ≥0∞, (∀ z, w z ≤ real (v, z)) ∧ μ v ≤ ∑' z, w z + ν v * (pk v).elim 0 (cut ·.c) ∧
      ∑' z, w z ^ α * ideal (v, z) ^ (1 - α) ≤ ν v * (pk v).elim (K ^ α) (gain ·.c) := by
    simp only [hr, hi]
    cases e : pk v with
    | none =>
      refine ⟨_, fun _ => le_rfl, ?_, ?_⟩
      · exact le_add_right ((ENNReal.le_tsum z₀).trans' (by simp [ind]))
      · rw [tsum_eq_single z₀ fun z hz => by simp [ind, hz, α0]]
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

/-- A law of a value and then of what it shows, at one value. -/
theorem pair_apply {Y : Type} (p : PMF Y) (f : Y → V) (k : Y → PMF Z) (v : V) (z : Z) :
    (p.bind fun y => (k y).map (f y, ·)) (v, z) = mean p fun y => ind (f y = v) * k y z := by
  rw [← mean_ind_eq, mean_bind]
  refine mean_congr _ fun y _ => ?_
  rw [mean_map, ← mean_ind_eq, ← mean_mul]
  exact mean_congr _ fun _ _ => by rw [← ind_and]; exact ind_congr Prod.ext_iff
theorem picked_apply {Y : Type} (p : PMF Y) (f : Y → V) (k : Challenge → Y → PMF Z) (z₀ : Z) (pk : V → Option Pick) (v : V) (z : Z) :
    (p.bind fun y => ((pk (f y)).elim (pure z₀) fun q => k q.c y).map (f y, ·)) (v, z) =
      (pk v).elim (p.map f v * ind (z = z₀)) fun q => (p.bind fun y => (k q.c y).map (f y, ·)) (v, z) := by
  rw [pair_apply]
  cases e : pk v with
  | none =>
    rw [Option.elim, ← mean_ind_eq (p.map f), mean_map, ← mean_mul_const]
    refine mean_congr _ fun y _ => ?_
    by_cases c : f y = v
    · rw [c, e, Option.elim, ← mean_ind_eq, mean_pure', ind_congr (eq_comm (a := z₀))]
    · simp [c]
  | some q =>
    rw [Option.elim, pair_apply]
    refine mean_congr _ fun y _ => ?_
    by_cases c : f y = v
    · rw [c, e, Option.elim]
    · simp [c]

variable {Γ : Setting} (τ : Test) (Λ : Laws) (A : Mat) (s : Pair) (r : Γ.Party → Pair) (k : Kind Γ) (x : Known Γ)
/-- What an attempt shows beside the values: the residue and the response. -/
abbrev Rest (ρ : Row) := Option ρ.Circle × Option (Vec 5 ℤ)
def realRest (c : Challenge) (y : Fin 3 → Pair) : PMF (Rest Γ.ρ) := (opens Λ A s r k x c y).map fun n => (n, reply τ s n y c)
def idealRest (c : Challenge) (v : Fin 3 → Γ.ρ.Value) : PMF (Rest Γ.ρ) := do
  let b ← coin ((model Γ τ).rate A r k x c)
  let z ← onCoset A (wide #(hiddenSet k.1) Γ.ρ.V ((model Γ τ).centre r k c)) (scale c (image A s) + ∑ i ∈ hiddenSet k.1, Γ.ρ.point (v i))
  pure (← redraw τ A r k x c b, if b then some z.1 else none)
def realPart (c : Challenge) : PMF ((Fin 3 → Γ.ρ.Value) × Rest Γ.ρ) :=
  (nonces Λ A k).bind fun y => (realRest τ Λ A s r k x c y).map (valuesOf (M := model Γ τ) A k y, ·)
def idealPart (c : Challenge) : PMF ((Fin 3 → Γ.ρ.Value) × Rest Γ.ρ) :=
  (Core.Sim.values (hiddenSet k.1)).bind fun v => (idealRest τ A s r k x c v).map (v, ·)
theorem realPart_fst (c : Challenge) : (realPart τ Λ A s r k x c).map Prod.fst = (nonces Λ A k).map (valuesOf (M := model Γ τ) A k) :=
  ext_mean fun g => by simp [realPart]
theorem idealPart_fst (c : Challenge) : (idealPart τ A s r k x c).map Prod.fst = Core.Sim.values (hiddenSet k.1) :=
  ext_mean fun g => by simp [idealPart]
theorem frames (g : Core.Table) (off : Γ.ρ.Wrap) {K : ℝ≥0∞} (cut gain : Challenge → ℝ≥0∞) (hα : 1 < α)
    (hK : RatioLe K ((nonces Λ A k).map (valuesOf (M := model Γ τ) A k)) (Core.Sim.values (hiddenSet k.1)))
    (h : ∀ c, Picked Γ.ρ .three c → Local α (realPart τ Λ A s r k x c) (idealPart τ A s r k x c) (Core.Sim.values (hiddenSet k.1)) (cut c) (gain c)) :
    Stake α (realPlan τ Λ A g s r k x off) (idealPlan τ A g s r k x off)
      (mean (pickLaw (M := model Γ τ) A g (vector (M := model Γ τ) A s r) k x off) (·.elim 0 (cut ·.c)))
      (mean (pickLaw (M := model Γ τ) A g (vector (M := model Γ τ) A s r) k x off) (·.elim (K ^ α) (gain ·.c))) := by
  let pk (o : Fin 8 → Out) (v : Fin 3 → Γ.ρ.Value) : Option Pick :=
    pickAt (ρ := Γ.ρ) .three g (vector (M := model Γ τ) A s r) (Core.Sim.cellsAt (ρ := Γ.ρ) A ((model Γ τ).sum A k x off v) 0) o
  let plan (o : Fin 8 → Out) (b : (Fin 3 → Γ.ρ.Value) × Rest Γ.ρ) : Plan Γ τ := (⟨b.1, (model Γ τ).sum A k x off b.1, some 0, o, pk o b.1, b.2.2⟩, b.2.1)
  have er : realPlan τ Λ A g s r k x off = (unif _).bind fun o => ((nonces Λ A k).bind fun y => ((pk o (valuesOf (M := model Γ τ) A k y)).elim
      (pure (none, none)) fun q => realRest τ Λ A s r k x q.c y).map (valuesOf (M := model Γ τ) A k y, ·)).map (plan o) := ext_mean fun G => by
    simp only [realPlan, mean_bind', mean_bind, mean_map, mean_pure']
    rw [mean_comm]
    refine mean_congr _ fun o _ => mean_congr _ fun y _ => ?_
    simp only [plan, pk]
    cases pickAt _ _ _ _ o <;> simp only [Option.elim, realRest, mean_map, mean_pure', Option.bind]
  have ei : idealPlan τ A g s r k x off = (unif _).bind fun o => ((Core.Sim.values (hiddenSet k.1)).bind fun v => ((pk o v).elim
      (pure (none, none)) fun q => idealRest τ A s r k x q.c v).map (v, ·)).map (plan o) := ext_mean fun G => by
    simp only [idealPlan, Core.idealPlan, mean_bind', mean_bind, mean_map, mean_pure', Option.bind_some]
    rw [mean_comm]
    refine mean_congr _ fun o _ => mean_congr _ fun v _ => ?_
    simp only [plan, pk, vector]
    cases pickAt _ _ _ _ o with
    | none => simp only [Option.elim, mean_pure']
    | some q =>
      simp only [Option.elim, idealRest, mean_bind', mean_pure']
      exact mean_congr _ fun b _ => by cases b <;> rfl
  have em (F : Option Pick → ℝ≥0∞) : mean (pickLaw (M := model Γ τ) A g (vector (M := model Γ τ) A s r) k x off) F =
      mean (unif _) fun o => mean (Core.Sim.values (hiddenSet k.1)) fun v => F (pk o v) := by
    simp only [pickLaw, pickFrom, mean_bind', mean_bind, mean_pure', Option.bind_some]
    exact mean_comm ..
  rw [er, ei, em, em]
  refine .mix hα _ fun o => .map hα (Local.glue hα (none, none) (pk o) (realPart τ Λ A s r k x) (idealPart τ A s r k x) hK
    (realPart_fst τ Λ A s r k x) (picked_apply _ _ _ _ _) (fun v z => (picked_apply _ id _ _ _ v z).trans (by rw [PMF.map_id]; rfl)) fun v p e => h p.c ?_) _
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨_, _, fun j => g fun i => o j (i.castLE (by norm_num)), j, hj, by simp only [Core.Table.at]⟩
end Glaze.Committees
