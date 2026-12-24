-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.CheckSumDeg`.
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckSumPw
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckSumReads
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Check
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Affine)
variable {G : Setup} (t : Task G) (y : Course)

theorem Pw.of_eq {n : ℕ} {g g' : ℕ → Kp} (h : Pw n g) (e : ∀ x, g x = g' x) : Pw n g' :=
  let ⟨p, hp, he⟩ := h; ⟨p, hp, fun x => (e x).symm.trans (he x)⟩
theorem Pw.ite {n : ℕ} {p : Prop} {_ : Decidable p} {g g' : ℕ → Kp} (h : Pw n g) (h' : Pw n g') :
    Pw n fun e => if p then g e else g' e := by
  by_cases hp : p
  · simpa only [if_pos hp] using h
  · simpa only [if_neg hp] using h'
theorem Pw.smul_const {n : ℕ} {g : ℕ → Fp} (h : Pw n fun e => algebraMap Fp Kp (g e)) (U : Kp) : Pw n fun e => g e • U :=
  (h.cmul U).of_eq fun e => by rw [Algebra.smul_def, mul_comm]
theorem Pw.weight_mem {ι : Type} (x : ι → ℕ) {s : Finset ι} {a : ι} (ha : a ∈ s) :
    Pw (#s - 1) fun e => algebraMap Fp Kp (MoulinMajority.weight x s a e).1 :=
  (Pw.weight x s a).mono (card_erase_of_mem ha).le
theorem omega_pw (r σ : Kp) (e : ℕ) : Pw (t.slots - 1) fun x => mixWeight t r σ e x := by
  unfold mixWeight
  exact Pw.sum _ fun s hs => Pw.smul_const ((Pw.weight_mem slotAt hs).mono (by rw [card_range])) _
variable {t} (d : ℕ) (c : Bool → ℕ → Vals)
theorem c₁x_pw (j : ℕ) : Pw d fun e => (c₁ t y (onCurve d c e) e).x j :=
  (Pw.affine (c₁x_affine t y j) d c).of_eq fun _ => rfl
theorem c₁y_pw (hk : t.slots - 1 ≤ d) (j : ℕ) : Pw d fun e => (c₁ t y (onCurve d c e) e).y j := by
  have hw := claim1_affine (y.l.map fun z => ((z.pairs, z.l), 0)) y.r₀.1
  simp only [c₁, first_y]
  exact Pw.ite (Pw.affine (hw.2.1 j) d c) (Pw.ite (Pw.const d 1) (Pw.ite ((omega_pw t _ _ _).mono hk) (Pw.const d 0)))
theorem c₃x_pw (j : ℕ) : Pw d fun e => (c₃ t y (onCurve d c e) e).x j := by
  cases j with
  | zero => exact Pw.affine (ch_affine t false 0) d c
  | succ j => exact Pw.folded_x _ (c₁x_pw y d c) 0 0 y.r₁ j
theorem c₃y_pw (hk : t.slots - 1 ≤ d) (j : ℕ) : Pw d fun e => (c₃ t y (onCurve d c e) e).y j := by
  cases j with
  | zero => exact Pw.affine (ch_affine t false 8) d c
  | succ j => exact Pw.folded_y _ (c₁y_pw y d c hk) 0 0 y.r₁ j
theorem masked₁_pw (hk : t.slots - 1 ≤ d) (m : ℕ) : Pw (2 * d) fun e => (plan t).second.masked (c₁ t y (onCurve d c e) e) 0 m :=
  Pw.masked _ (c₁x_pw y d c) (c₁y_pw y d c hk) m
theorem masked₃_pw (hk : t.slots - 1 ≤ d) (m : ℕ) : Pw (2 * d) fun e => (plan t).fourth.masked (c₃ t y (onCurve d c e) e) 0 m :=
  Pw.masked _ (c₃x_pw y d c) (c₃y_pw y d c hk) m
theorem Pw.masked_aff (R : Fold) {C : Dealt → InnerProduct} (hC : ClaimAffine C)
    {ρ : Dealt → ℕ → Kp} (hρ : ∀ m, Check.Affine fun v => ρ v m) (m f : ℕ) (c : Bool → ℕ → Vals) :
    Pw (2 * f) fun e => R.masked (C (onCurve f c e)) (ρ (onCurve f c e)) m := by
  simp only [Fold.masked, Fold.H, Fold.ext]
  refine Pw.sub (Pw.sum _ fun j _ => ?_) ((Pw.affine (hρ m) f c).mono (by omega))
  simpa only [two_mul] using (Pw.affine (Aff.thru _ _ (fun _ => hC.1 _) _) f c).mul
    (Pw.affine (Aff.thru _ _ (fun _ => hC.2.1 _) _) f c)
end MoulinHelped.Adaptive.Packed.Check
