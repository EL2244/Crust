import Quantum.Weak.Witness.Turns
import Quantum.Weak.Proof.LuckTop
/-! # A search that a weak test lets grow -/
noncomputable section
namespace Quantum.Weak.Witness
open Classical Common Matrix Reset Puncture Puncture.Witness
open Textbook (M measure)
open scoped ENNReal

/-- Amplitudes a and b on the inputs 0 and 1, with the answer in the state |0> - |1>. -/
def signed (a b : ℝ) (z : (Wit.one 2).Basis) : ℂ := (if z.1 0 = 0 then a else b : ℝ) * (if z.2.1 0 = 0 then 1 else -1) / (√2 : ℝ)
/-- The reflection in the first state, on the input. -/
def mirror (c s : ℝ) : Matrix (Wit.one 2).Basis (Wit.one 2).Basis ℂ := fun z z' => if z.2 = z'.2 then
  ((2 * (if z.1 0 = 0 then c else s) * (if z'.1 0 = 0 then c else s) - if z.1 0 = z'.1 0 then 1 else 0 : ℝ) : ℂ) else 0
def bit (x : Fin 2) : Prog (Fin 2) (fun _ => ZMod 2) (ZMod 2) := .ask x .ret
/-- Grover's steps: a query, then the reflection. -/
def steps (c s : ℝ) : ℕ → Tree (Wit.one 2) (Fin 2) (fun _ => ZMod 2) Unit
  | 0 => .ret ()
  | n + 1 => .layer {0} bit (.act 0 (fun _ => mirror c s) fun _ => steps c s n)
def seeker : Attacker Unit (Fin 2) (fun _ => ZMod 2) Unit :=
  ⟨Wit.one 2, signed (220 / 221) (21 / 221), fun _ => steps (220 / 221) (21 / 221) 4⟩
/-- The game marks the point 1. -/
def marks : Layer Unit (fun _ : Fin 2 => ZMod 2) Unit Unit (fun _ : Empty => Unit) Unit :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), fun _ => (fun _ => ((), ())) <$> Common.sample (.pure ()),
    fun x s => .ret (if x = 1 then 1 else 0, s), fun a _ => .ret a⟩
def blank : Host marks := fun _ s => .ret (0, s)
/-- Four steps of Grover's search under tests of pass 1/2, where e^(2y) = 3. The host blank agrees with the game off the
set, and the chance of a find passes 4 times the weight of its run. So Luck fails without its factor e^(2y). -/
def Grows : Prop := Fits marks .closed seeker (fun _ => true) (fun _ => true) (fun _ => true) 0 4 4 0 ∧
  (∀ s x, x ≠ 1 → blank x s = marks.host x s) ∧
  4 * weight (withHost marks blank) .closed () seeker (fun _ x => x = 1) none' 4 <
    found marks .closed () seeker (fun _ x => x = 1) none' (1 / 2)

theorem sum_input {β : Type} [AddCommMonoid β] (F : (Fin 1 → Fin 2) → β) : ∑ x, F x = F (fun _ => 0) + F (fun _ => 1) := by
  rw [← Fin.sum_univ_two fun x => F fun _ => x]
  exact Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun x => congrArg F (funext fun i => congrArg x (Subsingleton.elim _ _))
theorem mass_signed (a b : ℝ) : mass (signed a b) = a ^ 2 + b ^ 2 := by
  have n (x : ℝ) (y : ZMod 2) : ‖(x : ℂ) * (if y = 0 then 1 else -1) / (√2 : ℝ)‖ ^ 2 = x ^ 2 / 2 := by
    split_ifs <;> simp [div_pow]
  simp only [mass, signed, n, Fintype.sum_prod_type, sum_input]
  simp; ring
theorem mirror_mulVec (c s : ℝ) (ψ : (Wit.one 2).Basis → ℂ) (z) : (mirror c s *ᵥ ψ) z =
    mirror c s z (fun _ => 0, z.2) * ψ (fun _ => 0, z.2) + mirror c s z (fun _ => 1, z.2) * ψ (fun _ => 1, z.2) := by
  have one (x) : ∑ y, mirror c s z (x, y) * ψ (x, y) = mirror c s z (x, z.2) * ψ (x, z.2) :=
    Finset.sum_eq_single _ (fun y _ h => by simp [mirror, h.symm]) (by simp)
  rw [mulVec, dotProduct, Fintype.sum_prod_type, sum_input, one, one]
theorem mirror_signed (c s a b : ℝ) :
    mirror c s *ᵥ signed a b = signed (2 * c * (c * a + s * b) - a) (2 * s * (c * a + s * b) - b) := by
  funext z; rw [mirror_mulVec]
  rcases two (z.1 0) with h | h <;> simp [mirror, signed, h] <;> split_ifs <;> ring
theorem mirror_keeps {c s : ℝ} (u : c ^ 2 + s ^ 2 = 1) : (mirror c s)ᴴ * mirror c s = 1 := by
  have sym : (mirror c s)ᴴ = mirror c s := by
    ext z z'; simp only [conjTranspose_apply, mirror, eq_comm (a := z.2), eq_comm (a := z.1 0)]
    split_ifs <;> simp [mul_comm, mul_left_comm]
  have u' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast u
  ext z z'
  have same : z = z' ↔ z.1 0 = z'.1 0 ∧ z.2 = z'.2 := by
    rw [Prod.ext_iff]; exact and_congr_left' ⟨fun h => h ▸ rfl, fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h⟩
  rw [sym, mul_apply, show ∑ y, mirror c s z y * mirror c s y z' = (mirror c s *ᵥ fun y => mirror c s y z') z from rfl, mirror_mulVec]
  by_cases e : z.2 = z'.2
  · rcases two (z.1 0) with h | h <;> rcases two (z'.1 0) with h' | h' <;> simp [mirror, one_apply, same, h, h', e] <;>
      first | linear_combination (4 * (c : ℂ) ^ 2) * u' | linear_combination (4 * (s : ℂ) ^ 2) * u' | linear_combination (4 * (c : ℂ) * s) * u'
  · simp [mirror, one_apply, same, e]
theorem meets_bit (z : (Wit.one 2).Basis) : Meets (S := Wit.one 2) (· = 1) {0} bit z ↔ z.1 0 = 1 :=
  ⟨fun ⟨v, _, x, k, e, hx⟩ => by cases e; rw [Subsingleton.elim 0 v]; exact hx, fun h => ⟨0, by simp, _, _, rfl, h⟩⟩
theorem cut_signed (a b : ℝ) : cut (Meets (S := Wit.one 2) (· = 1) {0} bit) (signed a b) = signed 0 b := funext fun z => by
  unfold cut; split_ifs with m
  · simp [signed, (meets_bit z).1 m]
  · simp [signed, (two (z.1 0)).resolve_right fun h => m ((meets_bit z).2 h)]
theorem caps_steps {c s : ℝ} (u : c ^ 2 + s ^ 2 = 1) (n : ℕ) :
    (steps c s n).Caps (fun _ => true) (Law.Plain (fun _ => true) · 1) n n 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, by simp, by simp,
      by rw [Fin.sum_univ_one]; convert mirror_keeps u, fun _ => by simpa using ih⟩
theorem met_measure {S : Regs} {Q σ : Type} {R : Q → Type} (mine : σ → Q → Prop) (l) (f : S.X → Prog Q R S.V) (s) (ψ : S.Basis → ℂ) :
    ∑ o, met mine (some ({x | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (· = x) l f z}, s)) * M (measure S o *ᵥ ψ) =
      M (cut (Meets (mine s) l f) ψ) := by
  refine Eq.trans (Finset.sum_congr rfl fun o _ => ?_) (measure_met mine l f s ψ)
  by_cases m : ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (mine s) l f z
  · obtain ⟨z, rfl, hz⟩ := m
    refine congrArg (_ * M ·) (funext fun z' => ?_)
    rw [Textbook.measure, mulVec_diagonal, mulVec_diagonal]; split_ifs with g
    · rw [(Fintype.equivFin _).injective (Fin.castSucc_injective _ g), cut, if_pos hz]
    · simp
  · rw [met, Textbook.ind, if_neg, zero_mul, zero_mul]
    rintro ⟨_, ⟨⟩, x, ⟨z, g, v, hv, x', k, e', rfl⟩, hx⟩
    exact m ⟨z, g, v, hv, _, k, e', hx⟩
/-- The sum of the squared amplitudes on the point 1 before the tests. -/
def grown (c s w : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, a, b => b ^ 2 + grown c s w n (2 * c * (c * a - s * (w * b)) - a) (2 * s * (c * a - s * (w * b)) + w * b)
theorem grown_nonneg (c s w : ℝ) (n : ℕ) (a b : ℝ) : 0 ≤ grown c s w n a b := by
  induction n generalizing a b with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (sq_nonneg _) (ih _ _)
variable {ε : Type} (E : (y : Empty ⊕ marks.Z) → ε → PMF (Two (fun _ : Empty => Unit) marks.V y × ε))
  (val : ε → Prog (Empty ⊕ marks.Z) (Two (fun _ : Empty => Unit) marks.V) (ZMod 2) → ZMod 2) (hv : ∀ e v, val e (.ret v) = v)
include hv
theorem wt_steps (c s w : ℝ) (n : ℕ) (a b : ℝ) (e) : wt (S := Wit.one 2) E val marks.host (fun _ x => x = 1)
    (fun t x => x = 1 ∨ none' t x) w (steps c s n) (signed a b) () e = .ofReal (grown c s w n a b) := by
  induction n generalizing a b with
  | zero => simp [steps, wt, grown]
  | succ n ih =>
    have sh : shift {0} (adds (S := Wit.one 2) val marks.host bit () e) (scale w (Meets (S := Wit.one 2) (· = 1) {0} bit) (signed a b)) =
        signed a (-(w * b)) := funext fun z => by
      have v (x : Fin 2) : adds (S := Wit.one 2) val marks.host bit () e x = if x = 1 then 1 else 0 := hv _ _
      have y : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
      have m : (-1 : ZMod 2) = 1 := by decide
      unfold shift scale; simp only [v]; split_ifs with u
      · have h : z.1 0 = 1 := (meets_bit _).1 u
        rcases y (z.2.1 0) with g | g <;> simp [signed, h, g, m] <;> ring
      · simp [signed, (two (z.1 0)).resolve_right fun h => u ((meets_bit _).2 h)]
    change M (cut (Meets (S := Wit.one 2) (· = 1) {0} bit) (signed a b)) + ∑ _o : Fin 1, wt (S := Wit.one 2) E val marks.host _ _ w
      (steps c s n) (mirror c s *ᵥ shift {0} (adds (S := Wit.one 2) val marks.host bit () e)
        (scale w (Meets (S := Wit.one 2) (· = 1) {0} bit) (signed a b))) () e = _
    rw [Fin.sum_univ_one, sh, mirror_signed, ih, cut_signed, M, mass_signed, grown,
      ENNReal.ofReal_add (sq_nonneg _) (grown_nonneg ..)]
    congr 3 <;> ring
theorem sample_steps {c s : ℝ} (u : c ^ 2 + s ^ 2 = 1) (n j : ℕ) (e) : fm (S := Wit.one 2) E val
    (sample blank (fun _ x => x = 1) none' (steps c s n) () j) (met fun _ x => x = 1) (signed c s) e ≤ .ofReal (s ^ 2) := by
  induction n generalizing j with
  | zero => simp [steps, sample, fm_ret, met_none]
  | succ n ih =>
    rcases j with _ | j
    · refine (met_measure (S := Wit.one 2) (fun (_ : Unit) x => x = 1) {0} bit () (signed c s)).trans_le ?_
      rw [cut_signed, M, mass_signed, zero_pow two_ne_zero, zero_add]
    · have sh : shift {0} (adds (S := Wit.one 2) val blank bit () e) (signed c s) = signed c s := funext fun z => by
        have v (x : Fin 2) : adds (S := Wit.one 2) val blank bit () e x = 0 := hv _ _
        simp [shift, v]
      change ∑ _o : Fin 1, fm (S := Wit.one 2) E val (sample blank _ none' (steps c s n) () j) _
        (mirror c s *ᵥ shift {0} (adds (S := Wit.one 2) val blank bit () e) (signed c s)) e ≤ _
      rw [Fin.sum_univ_one, sh, mirror_signed, show c * c + s * s = 1 by linarith, show 2 * c * 1 - c = c by ring,
        show 2 * s * 1 - s = s by ring]
      exact ih j
omit hv
theorem sure_ret (g e) (v : ZMod 2) : sure (S := Wit.one 2) (G := Empty) (RG := fun _ => Unit) (V := marks.V) .closed g e (.ret v) = v := by
  have := law_sure (S := Wit.one 2) (a := fun _ => true) (k := 0) .closed (fun x => x.elim) g (f := .ret v) trivial e
  have := congrArg (· (v, e)) this
  by_contra h
  simp [lawWith, Ne.symm h] at this
theorem grows : Grows := by
  have u : (220 / 221 : ℝ) ^ 2 + (21 / 221) ^ 2 = 1 := by norm_num
  have fit : Sits marks .closed seeker (fun _ => true) (fun _ => true) (fun _ => true) 0 4 4 0 :=
    ⟨⟨(mass_signed _ _).trans u, fun _ => caps_steps u 4⟩, fun x s _ => ⟨.ret _, trivial, rfl⟩, fun x => x.elim⟩
  refine ⟨fit.fits, fun s x h => by simp [blank, marks, h], ?_⟩
  have f : found marks .closed () seeker (fun _ x => x = 1) none' (1 / 2) =
      (1 - (1 / 2) ^ 2) * grown (220 / 221) (21 / 221) (1 / 2) 4 (220 / 221) (21 / 221) := by
    refine (tested_eq fit (.pure ()) (fun _ => ((), ())) rfl _ none' (by norm_num) (by norm_num) _ _ fun g _ e =>
      (fm_found _ _ _ _ (by norm_num) _ _ _ _ _ _).trans (congrArg _ (wt_steps _ _ (sure_ret g) _ _ _ _ _ _ e))).trans ?_
    rw [avg_const, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (grown_nonneg ..)]
  have w (j : ℕ) : chance (withHost marks blank) .closed () (sampled (withHost marks blank) seeker (fun _ x => x = 1) none' j)
      (fun r => ∃ y ∈ r, ∃ x ∈ y.1, x = 1) ≤ (21 / 221) ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num), ← val_sterm]
    have := lift Env.closed marks.ν (∅ : Finset Unit) (sterm (withHost marks blank) seeker () (fun _ x => x = 1) none' j)
      (fun _ => ⟨.ret (), 0⟩) 0 0 (.ofReal ((21 / 221) ^ 2)) fun g e => by
        rw [at_sterm (h := blank) fit fun x s _ => ⟨.ret 0, trivial, rfl⟩]
        simp only [Finset.sum_empty, zero_add, add_zero]
        exact (wsum_le fun r _ => sample_steps _ _ (sure_ret g) u 4 j r.2).trans_eq (psum_const _ _)
    simpa using this
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => w j) (by norm_num)) ?_
  rw [f]; norm_num [grown]
end Quantum.Weak.Witness
