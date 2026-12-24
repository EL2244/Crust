import Quantum.Proof.IndependentMean
import Quantum.Proof.RangeGame
import Quantum.Proof.RangeDegree
import Quantum.Proof.RangeTables
import Quantum.Proof.Finite
import Quantum.Proof.BaseMean
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Keyed tables serve for a tree that calls its own oracles alone -/
noncomputable section
namespace Quantum.Wise
open Classical Common Range
open scoped ENNReal
variable {Z κ α : Type} {V : Z → Type} {S : Regs}

theorem through_call (p : Prog Z V α) : through (fun z => (call z : Prog Z V (V z))) p = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem mean_table (v : (z : Z) → V z) (p : Prog Z V α) (φ : α → ℝ≥0∞) :
    mean (table v) p () (fun y => φ y.1) = ∑' a, fixed v p a * φ a := by
  have := fixed_through v (fun z => (call z : Prog Z V (V z))) v (fun _ => rfl) p
  rw [through_call] at this
  rw [this, tsum_map, mean]
theorem mean_lazy (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (φ : α → ℝ≥0∞) :
    mean (lazyHost ν fun z => (call z : Prog Z V (V z))) p (fun _ => none) (fun y => φ y.1) =
      ∑' a, lazy ν p (fun _ => none) a * φ a := by
  rw [mean_lazyHost, through_call]
theorem within_mono {L : (z : Z) → Set (V z)} {F F' : Finset Z} (h : ∀ z ∈ F, z ∈ F') {p : Prog Z V α} (hp : Within L F p) :
    Within L F' p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ⟨hp.1, fun b hb => ih b (hp.2 b hb)⟩
  | ask x k ih => exact ⟨h x hp.1, fun r hr => ih r (hp.2 r hr)⟩
/-- The indicator of one value. -/
def pt (b y : α) : ℝ≥0∞ := if y = b then 1 else 0
theorem pt_le (b y : α) : pt b y ≤ 1 := by unfold pt; split <;> simp
theorem tsum_point (p : PMF α) (a : α) : ∑' b, p b * pt a b = p a := by
  rw [tsum_eq_single a fun b hb => by simp [pt, hb]]; simp [pt]
variable [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] {ω : PMF κ} {tab : κ → (z : Z) → V z}
/-- The case of a tree inside a finite set of points. -/
theorem inside {t : Tree S Z V α} {F : Finset Z} {a : Z → Bool} {J q d N : ℕ} {ψ : S.Basis → ℂ} (hW : t.Within (fun _ => Set.univ) F)
    (ht : t.Caps (fun _ => true) (Law.Plain a · J) q d N) (hψ : mass ψ = 1) (hw : Wise ω tab (2 * J * q + N)) (E : α → Prop) :
    ∑' b, lazy (fun z => unif (V z)) (t.shadow ψ) (fun _ => none) b * (if E b then 1 else 0) =
      ∑' k, ω k * ∑' b, fixed (tab k) (t.shadow ψ) b * (if E b then 1 else 0) := by
  let g (u : (z : F) → V z) (z : Z) : V z := if h : z ∈ F then u ⟨z, h⟩ else Classical.arbitrary _
  let G (u : (z : F) → V z) : ℝ≥0∞ := mean (table (g u)) (t.shadow ψ) () fun y => if E y.1 then 1 else 0
  have le (u) : G u ≤ 1 := Range.mean_le_one _ _ _ _ fun y => by split <;> simp
  have fin (u) : G u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le u)
  have hw' := within_shadow hW ψ
  have at' (v : (z : Z) → V z) : ∑' b, fixed v (t.shadow ψ) b * (if E b then 1 else 0) = G fun c => v c := by
    rw [← mean_table v _ fun b => if E b then 1 else 0, mean,
      table_congr (g' := g fun c => v c) (fun z hz => (dif_pos hz : g (fun c => v c) z = _).symm) hw']
    rfl
  have deg : Deg (2 * J * q + N) fun u => (G u).toReal :=
    degree formed Z F α V (fun z => V z) S t F a J q d N g ψ E
      (fun z hz => ⟨⟨z, hz⟩, fun u u' e => by simp only [g, dif_pos hz, e]⟩) hW ht hψ
  have left := tables_named tables (V := V) (fun z : F => z.1) Subtype.val_injective (t.shadow ψ)
    (fun F' mem => within_mono (fun z hz => mem ⟨z, hz⟩) hw') _ G fin at'
  have right : ∑' k, ω k * G (fun c => tab k c) = ∑ u, ω.map (fun k (z : F) => tab k z) u * G u := by
    rw [← tsum_map ω (fun k (z : F) => tab k z) G, tsum_fintype]
  simp only [at', right]
  refine (ENNReal.toReal_eq_toReal_iff' ?_ ?_).1 ?_
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top ((mean_lazy _ _ _).symm.trans_le
      (Range.mean_le_one _ _ _ _ fun y => by split <;> simp))
  · exact ENNReal.sum_ne_top.2 fun u _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (fin u)
  · rw [left, ← mean_eq hw F deg, ENNReal.toReal_sum fun u _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (fin u)]
    simp only [ENNReal.toReal_mul]
theorem closed {t : Tree S Z V α} {a : Z → Bool} {J q d N : ℕ} {ψ : S.Basis → ℂ}
    (ht : t.Caps (fun _ => true) (Law.Plain a · J) q d N) (hψ : mass ψ = 1) (hw : Wise ω tab (2 * J * q + N)) :
    lazy (fun z => unif (V z)) (t.shadow ψ) (fun _ => none) = ω.bind fun k => fixed (tab k) (t.shadow ψ) := by
  ext b
  have key (η : ℝ≥0∞) (hη : 0 < η) :
      lazy (fun z => unif (V z)) (t.shadow ψ) (fun _ => none) b ≤ (ω.bind fun k => fixed (tab k) (t.shadow ψ)) b + η ∧
      (ω.bind fun k => fixed (tab k) (t.shadow ψ)) b ≤ lazy (fun z => unif (V z)) (t.shadow ψ) (fun _ => none) b + η := by
    obtain ⟨t', F, hW, hcaps, -, hm⟩ := finitePart Z α V S t (fun _ => Set.univ) η ψ (fun _ => Set.toFinite _) hη
      ⟨_, _, q, d, N, ht, fun f hf => plain_noDraw hf⟩
    have cut {σ : Type} : (fun y : Option α × σ => y.1.elim 0 fun x => pt b (x, y.2).1) = fun y => pt (some b) y.1 := by
      funext y; rcases y with ⟨_ | x, _⟩ <;> simp [pt]
    have e : ∑' o, lazy (fun z => unif (V z)) (t'.shadow ψ) (fun _ => none) o * pt (some b) o =
        ∑' k, ω k * ∑' o, fixed (tab k) (t'.shadow ψ) o * pt (some b) o :=
      inside hW (hcaps _ _ _ _ _ ht) hψ hw (· = some b)
    have l := hm _ (lazyHost (fun z => unif (V z)) fun z => (call z : Prog Z V (V z))) (fun _ => none) (fun y => pt b y.1)
      fun _ _ _ _ => trivial
    have r (k) := hm _ (table (tab k)) () (fun y => pt b y.1) fun _ _ _ _ => trivial
    simp only [cut, mean_lazy, mean_table, tsum_point] at l r e
    rw [PMF.bind_apply]
    refine ⟨(l.2 fun y => pt_le _ _).trans (by gcongr; exact e.trans_le (ENNReal.tsum_le_tsum fun k => by gcongr; exact (r k).1)), ?_⟩
    calc ∑' k, ω k * fixed (tab k) (t.shadow ψ) b ≤ ∑' k, ω k * (fixed (tab k) (t'.shadow ψ) (some b) + η) :=
          ENNReal.tsum_le_tsum fun k => by gcongr; exact (r k).2 fun y => pt_le _ _
      _ = ∑' k, ω k * fixed (tab k) (t'.shadow ψ) (some b) + η := by
          simp only [mul_add]; rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ω.tsum_coe, one_mul]
      _ ≤ _ := by gcongr; exact e.symm.trans_le l.1
  exact le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => (key η (by exact_mod_cast hη)).1)
    (ENNReal.le_of_forall_pos_le_add fun η hη _ => (key η (by exact_mod_cast hη)).2)
end Quantum.Wise
