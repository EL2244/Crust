import Sylvanite.Proof.Math.Privacy.Close
import Sylvanite.Spec.Sample
import Sylvanite.Spec.Lemmas.Math.Sample.Prob
import Sylvanite.Spec.Lemmas.Eqns.Math.Sample.Prob
/-! Domination of one law by another, and lemmas on independent lists of samples. -/
namespace Sylvanite.Sample

open scoped ENNReal
open Sylvanite.Privacy Sylvanite.Spec.Sample

variable {α β : Type}

/-- No event is more than `c` times as likely under `p` as under `q`, up to `e`. -/
def Dom (c e : ℝ≥0∞) (p q : PMF α) : Prop := ∀ E : α → Prop, Pr p E ≤ c * Pr q E + e

namespace Dom
variable {c c' e e' : ℝ≥0∞} {p q r : PMF α}

theorem refl (p : PMF α) : Dom 1 0 p p := fun _ => by simp

theorem mono (h : Dom c e p q) (hc : c ≤ c') (he : e ≤ e') : Dom c' e' p q :=
  fun E => (h E).trans (by gcongr)

theorem of_apply (h : ∀ a, p a ≤ c * q a) : Dom c 0 p q := fun E => by
  classical
  rw [Pr_eq_tsum, Pr_eq_tsum, add_zero, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun a => by split <;> simp [h a]

theorem apply (h : Dom c e p q) (a : α) : p a ≤ c * q a + e := by
  have := h (· = a)
  simpa [Pr, PMF.toOuterMeasure_apply_singleton] using this

theorem trans (h : Dom c e p q) (h' : Dom c' e' q r) : Dom (c * c') (c * e' + e) p r := fun E =>
  calc Pr p E ≤ c * Pr q E + e := h E
    _ ≤ c * (c' * Pr r E + e') + e := by gcongr; exact h' E
    _ = _ := by ring

theorem map (h : Dom c e p q) (f : α → β) : Dom c e (p.map f) (q.map f) := fun E => by
  rw [Pr_map, Pr_map]; exact h _

/-- Domination carries over from events to functions with values in [0, 1]. -/
theorem tsum_le (h : Dom c e p q) {f : α → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) :
    ∑' a, p a * f a ≤ c * ∑' a, q a * f a + e := by
  classical
  have h1 := h fun a => c * q a < p a
  rw [Pr_eq_tsum, Pr_eq_tsum, ← ENNReal.tsum_mul_left] at h1
  have hfin : ∑' a, (if c * q a < p a then c * q a else 0) ≠ ∞ :=
    ne_top_of_le_ne_top p.tsum_coe_ne_top
      (ENNReal.tsum_le_tsum fun a => by split <;> simp_all [le_of_lt])
  have h2 : ∑' a, (if c * q a < p a then p a - c * q a else 0) ≤ e := by
    rw [← ENNReal.add_le_add_iff_left hfin, ← ENNReal.tsum_add]
    convert h1 using 2
    · ext a; split_ifs with ha
      · exact add_tsub_cancel_of_le ha.le
      · simp
    · exact tsum_congr fun a => by split_ifs <;> simp
  calc ∑' a, p a * f a
      ≤ ∑' a, (c * (q a * f a) + if c * q a < p a then p a - c * q a else 0) :=
        ENNReal.tsum_le_tsum fun a => by
          split_ifs with ha
          · calc p a * f a = (c * q a + (p a - c * q a)) * f a := by
                  rw [add_tsub_cancel_of_le ha.le]
              _ = c * (q a * f a) + (p a - c * q a) * f a := by ring
              _ ≤ c * (q a * f a) + (p a - c * q a) * 1 := by gcongr; exact hf a
              _ = _ := by rw [mul_one]
          · rw [add_zero, ← mul_assoc]; gcongr; exact not_lt.1 ha
    _ ≤ _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]; gcongr

theorem bind {f g : α → PMF β} (h : Dom c e p q) (h' : ∀ a, Dom c' e' (f a) (g a)) :
    Dom (c * c') (c' * e + e') (p.bind f) (q.bind g) := fun E => by
  rw [Pr_bind, Pr_bind]
  calc ∑' a, p a * Pr (f a) E ≤ ∑' a, p a * (c' * Pr (g a) E + e') :=
        ENNReal.tsum_le_tsum fun a => by gcongr; exact h' a E
    _ = c' * ∑' a, p a * Pr (g a) E + e' := by
        simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul,
          ← ENNReal.tsum_mul_left, mul_left_comm]
    _ ≤ c' * (c * ∑' a, q a * Pr (g a) E + e) + e' := by
        gcongr; exact h.tsum_le fun a => Pr_le_one _ _
    _ = _ := by ring

theorem close {δ : ℝ≥0∞} (h : Dom (1 + δ) e p q) : Close (δ + e) p q :=
  Close.of_le fun E =>
    calc Pr p E ≤ (1 + δ) * Pr q E + e := h E
      _ = Pr q E + (δ * Pr q E + e) := by ring
      _ ≤ Pr q E + (δ * 1 + e) := by gcongr; exact Pr_le_one _ _
      _ = _ := by rw [mul_one]

theorem of_close (h : Close e p q) : Dom 1 e p q := fun E => by simpa using (h E).1

end Dom

theorem seqL_append (ps qs : List (PMF α)) :
    seqL (ps ++ qs) = (seqL ps).bind fun a => (seqL qs).map (a ++ ·) := by
  induction ps with
  | nil => simp only [seqL, PMF.pure_bind, List.nil_append]; exact (PMF.map_id _).symm
  | cons p ps ih =>
    simp [seqL, ih, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

theorem iid_add (p : PMF α) (m n : ℕ) :
    iid p (m + n) = (iid p m).bind fun a => (iid p n).map (a ++ ·) := by
  rw [iid, List.replicate_add, seqL_append]; rfl

theorem length_of_mem_seqL {ps : List (PMF α)} {l : List α} (h : l ∈ (seqL ps).support) :
    l.length = ps.length := by
  induction ps generalizing l with
  | nil => simpa [seqL] using h
  | cons p ps ih =>
    simp only [seqL, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨a, -, l', hl, rfl⟩ := h
    simp [ih hl]

theorem length_of_mem_iid {p : PMF α} {n : ℕ} {l : List α} (h : l ∈ (iid p n).support) :
    l.length = n := by simpa using length_of_mem_seqL h

theorem Dom.iid {c : ℝ≥0∞} {p q : PMF α} (h : Dom c 0 p q) (n : ℕ) :
    Dom (c ^ n) 0 (iid p n) (iid q n) := by
  induction n with
  | zero => simpa using Dom.refl _
  | succ n ih => simpa [pow_succ', iid_succ] using h.bind fun a => ih.map (a :: ·)

theorem seqL_map_toFn [Zero α] {n : ℕ} (P : Fin n → PMF α) :
    (seqL (List.ofFn P)).map (toFn n) = piPMF P := by
  rw [← piPMF_map_ofFn, PMF.map_comp]
  have : toFn n ∘ List.ofFn = (id : (Fin n → α) → _) := by
    ext f i; simp [toFn]
  rw [this, PMF.map_id]

end Sylvanite.Sample
