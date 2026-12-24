import Quantum.Proof.HidePlan
import Common.OracleGames.Proof.Relabel
import Common.OracleGames.Proof.WholeTop
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Tables drawn whole, for any types of values

Each value is taken in the support of its law, which is countable, so that lazy_eq_integral of Common.OracleGames.Proof.Mean serves. -/
noncomputable section
namespace Quantum.Hiding.Whole
open Classical Common MeasureTheory
open scoped ENNReal
variable {Z α β : Type} {V V' : Z → Type}

/-- A law on the support of p. -/
def restrict (p : PMF β) : PMF p.support :=
  ⟨fun b => p b.val, (hasSum_subtype_iff_of_support_subset (s := p.support) le_rfl).mpr p.hasSum_coe_one⟩
theorem restrict_map (p : PMF β) : (restrict p).map Subtype.val = p := by
  ext b
  rw [PMF.map_apply]
  by_cases hb : b ∈ p.support
  · rw [tsum_eq_single ⟨b, hb⟩ fun v hv => by
      have : b ≠ v.val := fun e => hv (Subtype.ext e.symm)
      simp [this]]
    rw [if_pos rfl]; rfl
  · have : p b = 0 := by simpa [PMF.mem_support_iff] using hb
    rw [this]
    refine ENNReal.tsum_eq_zero.mpr fun v => ?_
    have : b ≠ v.val := fun e => hb (e ▸ v.prop)
    simp [this]
/-- The program whose calls get values through m. -/
def relab (m : (z : Z) → V' z → V z) (p : Prog Z V α) : Prog Z V' α :=
  Prod.fst <$> p.serve (fun z _ => (fun v => (m z v, ())) <$> call (R := V') z) ()
theorem fixed_relab (g : (z : Z) → V' z) (m : (z : Z) → V' z → V z) (p : Prog Z V α) :
    fixed g (relab m p) = fixed (fun z => m z (g z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih =>
    show q.bind (fun b => fixed g (relab m (k b))) = q.bind fun b => fixed _ (k b)
    simp only [ih]
  | ask z k ih => exact ih (m z (g z))

theorem _root_.Quantum.Hiding.tables : Tables := by
  intro Z V ν
  let V' : Z → Type := fun z => (ν z).support
  let ν' : (z : Z) → PMF (V' z) := fun z => restrict (ν z)
  let : ∀ z, MeasurableSpace (V' z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V' z) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z, Countable (V' z) := fun z => (ν z).support_countable.to_subtype
  refine ⟨(z : Z) → V' z, inferInstance, whole ν', inferInstance, fun g z => (g z).val, fun g z => (g z).prop,
    fun α p φ => ⟨?_, ?_⟩⟩
  · have := measurable_fixed (relab (fun z (v : V' z) => v.val) p) φ
    simpa only [fixed_relab] using this
  · have e := relabelled Z Z α V V' ν ν' id (fun z (v : V' z) => v.val) p Function.injective_id
      fun z => restrict_map (ν z)
    rw [← e]
    change avg (lazy ν' (relab (fun z (v : V' z) => v.val) p) fun _ => none) φ = _
    rw [lazy_eq_integral ν' _ φ fun _ => none]
    refine lintegral_congr fun g => ?_
    have : cover (fun _ => none : (z : Z) → Option (V' z)) g = g := by funext z; rfl
    rw [this, fixed_relab]
end Quantum.Hiding.Whole
