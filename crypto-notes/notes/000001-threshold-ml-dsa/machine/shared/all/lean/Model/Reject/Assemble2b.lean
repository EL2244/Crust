import Model.Reject.Assemble1
import Model.Reject.Assemble0
import Model.Reject.Assemble2a
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

namespace Asm
open Classical

def HidAt (N : Nat) (ε : ℝ) : Prop := ∀ ν b s α, Adm ν → Small s α →
    (∀ y, ab (LH (gr.h N) (gr.K N) ν b s α y
      - gr.E 𝐧 N (fun y' => LL (gr.h N) (gr.K N) (merge (vis b) y y') * Om ν b s α y')) ≤ ε) ∧
    ab (gr.E 𝐧 N (Om ν b s α) - om1 b s α) ≤ ε ∧
    ab (gr.E 𝐧 N (fun y => Om ν b s α y * Om ν b s α y) - om2 ν b s α) ≤ ε

noncomputable def Aok (A : Nat → Nat → (Nat → Int) → ℝ) (ok : Nat → (Nat → Int) → Prop) : Nat → Nat → (Nat → Int) → ℝ :=
  fun j v x => iv (ok j x) * A j v x
noncomputable def Aup (ν : Nat → Int) (p : Nat → ℝ) (A : Nat → Nat → (Nat → Int) → ℝ) (ok : Nat → (Nat → Int) → Prop) :
    Nat → Nat → (Nat → Int) → ℝ := fun j v x =>
  if Aok A ok j v x ≤ p v * exp (tht ν j x) * (1 - eta) then p v * exp (tht ν j x) * (1 - eta) else Aok A ok j v x
noncomputable def Lup (N : Nat) (ν : Nat → Int) (p : Nat → ℝ) (A : Nat → Nat → (Nat → Int) → ℝ)
    (ok : Nat → (Nat → Int) → Prop) (v : Nat → Nat) (b : Nat → Bool) (y : Nat → ℝ) : ℝ :=
  Lw (gr.h N) (gr.K N) ν p (fun _ => 1) (Aup ν p A ok) (fun j v x => 1 - Aok A ok j v x) v b y
noncomputable def FF (N : Nat) (y : Nat → ℝ) : ℝ := LL (gr.h N) (gr.K N) y - 1

variable {N : Nat} {ε : ℝ} {ν : Nat → Int}

namespace Pw

theorem LH_expand (hid : HidAt N ε) (hν : Adm ν) {b : Nat → Bool} {s : Nat → ℝ} {α : Nat → Nat → ℝ} (hs : Small s α)
    (y : Nat → ℝ) : ab (LH (gr.h N) (gr.K N) ν b s α y - (gr.E 𝐧 N (Om ν b s α)
      + gr.E 𝐧 N (fun y' => FF N (merge (vis b) y y') * Om ν b s α y'))) ≤ ε := by
  have h := (hid ν b s α hν hs).1 y
  have e : (fun y' => LL (gr.h N) (gr.K N) (merge (vis b) y y') * Om ν b s α y')
      = fun y' => Om ν b s α y' + FF N (merge (vis b) y y') * Om ν b s α y' := by
    funext y'; unfold FF; grind
  rw [e, (gr.mean_E 𝐧 N).add] at h
  exact h

theorem LH_upper (hid : HidAt N ε) (hν : Adm ν) {b : Nat → Bool} {s : Nat → ℝ} {α : Nat → Nat → ℝ} (hs : Small s α)
    (y : Nat → ℝ) {a : ℝ} (ha : 0 ≤ a) (h2 : om2 ν b s α + ε ≤ a * a) :
    LH (gr.h N) (gr.K N) ν b s α y ≤ om1 b s α + 2 * ε + Ga (gr.E 𝐧 N) (vis b) (FF N) y * a := by
  have h := LH_expand hid hν (b := b) hs y
  obtain ⟨_, h3, h4⟩ := hid ν b s α hν hs
  have k := ab_ER_mul (vs := vis b) (gr.mean_E 𝐧 N) (FF N) (Om ν b s α) y ha
    (by have := (le_ab (gr.E 𝐧 N (fun y => Om ν b s α y * Om ν b s α y) - om2 ν b s α)).1; grind)
  have a1 := Std.le_trans (le_ab _).1 h
  have a2 := Std.le_trans (le_ab _).1 h3
  have a3 := Std.le_trans (le_ab _).1 k
  grind

theorem LH_ideal (hid : HidAt N ε) (hν : Adm ν) {b : Nat → Bool} {s : Nat → ℝ} {α : Nat → Nat → ℝ} (hs : Small s α)
    (y : Nat → ℝ) {a : ℝ} (ha : 0 ≤ a) (h1 : om1 b s α = 1) (h2 : om2 ν b s α - 1 + 3 * ε ≤ a * a) :
    ab (LH (gr.h N) (gr.K N) ν b s α y - (1 + ER (gr.E 𝐧 N) (vis b) (FF N) y))
      ≤ 2 * ε + Ga (gr.E 𝐧 N) (vis b) (FF N) y * a := by
  have hE := gr.mean_E 𝐧 N
  have h := LH_expand hid hν (b := b) hs y
  obtain ⟨_, h3, h4⟩ := hid ν b s α hν hs
  rw [h1] at h3
  have sq : gr.E 𝐧 N (fun y' => (Om ν b s α y' - 1) * (Om ν b s α y' - 1))
      = gr.E 𝐧 N (fun y' => Om ν b s α y' * Om ν b s α y') - 2 * gr.E 𝐧 N (Om ν b s α) + 1 := by
    have e : (fun y' => (Om ν b s α y' - 1) * (Om ν b s α y' - 1))
        = fun y' => (Om ν b s α y' * Om ν b s α y' + -2 * Om ν b s α y') + 1 := by funext y'; grind
    rw [e, hE.add, hE.add, hE.smul, hE.const]; grind
  have b1 := Std.le_trans (le_ab _).1 h4
  have b2 := Std.le_trans (le_ab _).2 h3
  have b3 := Std.le_trans (le_ab _).1 h3
  have k := ab_ER_mul (vs := vis b) hE (FF N) (fun y' => Om ν b s α y' - 1) y ha (by rw [sq]; grind)
  have sp : gr.E 𝐧 N (fun y' => FF N (merge (vis b) y y') * Om ν b s α y')
      = ER (gr.E 𝐧 N) (vis b) (FF N) y + gr.E 𝐧 N (fun y' => FF N (merge (vis b) y y') * (Om ν b s α y' - 1)) := by
    unfold ER; rw [← hE.add]; congr 1; funext y'; grind
  rw [sp] at h
  have a1 := Std.le_trans (le_ab _).1 h
  have a2 := Std.le_trans (le_ab _).2 h
  have a3 := Std.le_trans (le_ab _).1 k
  have a4 := Std.le_trans (le_ab _).2 k
  apply ab_le <;> grind

theorem adm_zero : Adm (fun _ => 0) := by
  refine ⟨⟨fun _ _ => rfl, fun _ => Nat.zero_le _⟩, fun j _ => ?_⟩
  have e : ipb j (dh fun _ => 0) (dh fun _ => 0) = 0 := by
    unfold ipb
    apply sumTo_eq_zero; intro t _
    unfold dh; rw [Ring.intCast_zero]; grind
  rw [e]; unfold Bh2; grind

theorem ab_ten {a : ℝ} (h1 : a ≤ 10) (h2 : -10 ≤ a) : ab a ≤ 10 := ab_le h1 (by grind)

theorem small_v5 {s : Nat → ℝ} {a0 a1 a2 a3 a4 : Nat → ℝ} (h : ∀ j, j < 4 → ab (s j) ≤ 10 ∧ ab (a0 j) ≤ 10 ∧
    ab (a1 j) ≤ 10 ∧ ab (a2 j) ≤ 10 ∧ ab (a3 j) ≤ 10 ∧ ab (a4 j) ≤ 10) :
    Small s (fun j => v5 (a0 j) (a1 j) (a2 j) (a3 j) (a4 j)) := fun j hj => by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h j hj
  refine ⟨h0, fun t ht => ?_⟩
  match t with
  | 0 => exact h1
  | 1 => exact h2
  | 2 => exact h3
  | 3 => exact h4
  | _ + 4 => exact h5

theorem cX_v5 (ν : Nat → Int) (a0 a1 a2 a3 a4 : Nat → ℝ) (j : Nat) (x : Nat → Int) :
    cX ν (fun j => v5 (a0 j) (a1 j) (a2 j) (a3 j) (a4 j)) j x
      = a0 j + a1 j * exp (tht ν j x) + a2 j * Xc ν j (-1) x + a3 j * Xc ν j 87 x + a4 j * Xc ν j (-152) x := by
  have e1 := exp_tht ν j 1 x
  rw [Semiring.one_mul, show r2 * (1 * (1 - 1)) * ipb j (dh ν) (dh ν) / 2 = 0 by grind, exp_zero, Semiring.one_mul] at e1
  unfold cX
  simp only [sum5, v5, cs, Xc_zero, ← e1]
  grind

end Pw
open Pw

theorem L0_near (hid : HidAt N ε) (b : Nat → Bool) (y : Nat → ℝ) :
    ab (L0 (gr.h N) (gr.K N) b y - (1 + ER (gr.E 𝐧 N) (vis b) (FF N) y)) ≤ ε := by
  have hs : Small (fun _ => 1) (fun _ => v5 1 0 0 0 0) :=
    small_v5 (a0 := fun _ => 1) (a1 := fun _ => 0) (a2 := fun _ => 0) (a3 := fun _ => 0) (a4 := fun _ => 0)
      (fun _ _ => by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ab_ten (by grind) (by grind))
  have h := LH_expand hid adm_zero (b := b) hs y
  have eO : Om (fun _ => 0) b (fun _ => 1) (fun _ => v5 1 0 0 0 0) = fun _ => 1 := by
    funext y'
    unfold Om
    rw [prodTo_congr (g := fun _ => (1 : ℝ)) (fun j _ => ?_), prodTo_one]
    split
    · rfl
    · unfold cM
      have : Mc (fun _ => 0) j 0 y' = 1 := by
        unfold Mc; rw [← exp_zero]; congr 1; grind
      simp only [sum5, v5, cs, this]; grind
  have eL : LH (gr.h N) (gr.K N) (fun _ => 0) b (fun _ => 1) (fun _ => v5 1 0 0 0 0) y = L0 (gr.h N) (gr.K N) b y := by
    unfold LH L0
    congr 1; funext x
    apply prodTo_congr; intro j _
    split
    · exact Semiring.one_mul _
    · have := cX_v5 (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) j x
      rw [this]; grind
  rw [eO, eL, (gr.mean_E 𝐧 N).const] at h
  simp only [Semiring.mul_one] at h
  exact h

end Asm
end Rej
