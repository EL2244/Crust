import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.BoundSessions.Statement.Loose
import Rime.Proof.HashBytes.ReadShape
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {X S : Type} [Fintype X] [Nonempty X] [Fintype S]
theorem slot_mass (get : X → S) (set : X → S → X) (h : ∀ x s, get (set x s) = s) (h' : ∀ x s, set (set x s) (get x) = x)
    (c : S) {m : ℕ} (hm : m ≤ Fintype.card S) (m0 : 0 < m) : (unif X).toOuterMeasure {x | get x = c} ≤ (m : ℝ≥0∞)⁻¹ := by
  have i : Injective fun y : {x | get x = c} × S => set y.1.1 y.2 := fun a b e => by
    have s : a.2 = b.2 := by simpa only [h] using congrArg get e
    refine Prod.ext (Subtype.ext ?_) s
    have := congrArg (set · c) e
    have ha := h' a.1.1 a.2; have hb := h' b.1.1 b.2
    rw [a.1.2] at ha; rw [b.1.2] at hb
    exact ha.symm.trans (this.trans hb)
  have l := Fintype.card_le_of_injective _ i
  rw [Fintype.card_prod] at l
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.div_le_iff (by simp) (by simp), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by simpa using m0.ne')) (.inl (by simp))]
  exact_mod_cast (Nat.mul_le_mul_left _ hm).trans l
theorem small_eq : ENNReal.ofReal (1 / 2 ^ 256) = ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast]; norm_num
theorem card_key : 2 ^ 256 ≤ Fintype.card Key := by rw [Whole.card_B]; norm_num
theorem head_mass {L : ℕ} (h : 32 ≤ L) :
    (unif (B L)).toOuterMeasure {o | ∀ k, k.val < 32 → o k = 0} ≤ .ofReal (1 / 2 ^ 256) := by
  rw [small_eq]
  refine le_trans (MeasureTheory.measure_mono fun o ho => ?_) (slot_mass (X := B L) (S := Key) (fun o i => o ⟨i, i.2.trans_le h⟩)
    (fun o s j => if e : j.val < 32 then s ⟨j, e⟩ else o j) (fun _ _ => funext fun i => by simp)
    (fun _ _ => funext fun j => by by_cases e : j.val < 32 <;> simp [e]) 0 card_key (by positivity))
  exact funext fun i => ho _ i.2
theorem pad_mass {n : ℕ} : (unif (Fin n → Key)).toOuterMeasure {r | ∃ k, k.val = 0 ∧ r k = 0} ≤ .ofReal (1 / 2 ^ 256) := by
  rcases n with _ | n
  · simp
  rw [small_eq]
  refine le_trans (MeasureTheory.measure_mono fun o ⟨k, a, b⟩ => ?_) (slot_mass (S := Key) (· 0) (update · 0)
    (fun _ _ => by simp) (fun _ _ => by simp) 0 card_key (by positivity))
  rwa [show k = 0 from Fin.ext a] at b
theorem seed_mass : (unif Seed).toOuterMeasure {r | r = 0} ≤ .ofReal (1 / 2 ^ 256) := by
  rw [small_eq]
  exact slot_mass (S := Seed) id (fun _ s => s) (fun _ _ => rfl) (fun _ _ => rfl) 0 (by rw [Whole.card_B]; norm_num) (by positivity)
theorem some_mass [Nonempty S] {n : ℕ} (h : n ≤ 256) (c : S) (big : 2 ^ 264 ≤ Fintype.card S) :
    (unif (X × (Fin n → S))).toOuterMeasure {r | ∃ k, r.2 k = c} ≤ .ofReal (1 / 2 ^ 256) := by
  have one (k : Fin n) : (unif (X × (Fin n → S))).toOuterMeasure {r | r.2 k = c} ≤ ((2 ^ 264 : ℕ) : ℝ≥0∞)⁻¹ :=
    slot_mass (X := X × (Fin n → S)) (S := S) (·.2 k) (fun r s => (r.1, update r.2 k s)) (fun _ _ => by simp) (fun _ _ => by simp) c big (by positivity)
  rw [Set.ofPred_exists, small_eq]
  refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun k _ => one k).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv,
    ENNReal.div_le_iff (by simp) (by simp), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
  exact_mod_cast (show n * 2 ^ 256 ≤ 2 ^ 264 by omega)
theorem big_wide : 2 ^ 264 ≤ Fintype.card Wide := by
  rw [Whole.card_wide rfl, show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
theorem image_mass {n : ℕ} (h : n ≤ 256) :
    (unif (Dig × (Fin n → Wide))).toOuterMeasure {r | ∃ k, r.2 k = 0} ≤ .ofReal (1 / 2 ^ 256) := some_mass h 0 big_wide
theorem packs_law {A : Type} {L : ℕ} {law : PMF A} {read : Encoding.Stream → A} {pack} (h : Whole.Packs law read pack L) :
    (unif (B L)).map (fun o => read (Whole.stream o)) = law := by
  rw [← h.law, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, fun a r => h.back _ a (Whole.at_fill (h.short a) r)]
  exact (congrArg _ (funext fun a => PMF.map_const _ a)).trans (PMF.bind_pure _)
theorem wide_mass {L n : ℕ} (h : n ≤ 256) (l : 64 + 4416 * n ≤ L) : (unif (B L)).toOuterMeasure
    {o | ∃ k : Fin n, (Whole.stream o).wide (64 + 4416 * k) = 0} ≤ .ofReal (1 / 2 ^ 256) := by
  refine le_trans (le_of_eq ?_) (image_mass h)
  rw [← packs_law (Whole.packs_image l), PMF.toOuterMeasure_map_apply]; rfl
end Rime.BoundSessions.Model
