import Model.Reject.Assemble2b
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

variable {N : Nat} {ε : ℝ} {ν : Nat → Int} {p : Nat → ℝ} {A : Nat → Nat → (Nat → Int) → ℝ}
  {ok : Nat → (Nat → Int) → Prop} {Cw : Nat → ℝ}

namespace Pw

noncomputable def sJ (ν : Nat → Int) (j : Nat) : ℝ := ipb j (dh ν) (dh ν)
noncomputable def aB (P : Nat → ℝ) : Nat → Nat → ℝ := fun j => v5 (1 - P j)⁻¹ (-(P j * (1 - P j)⁻¹)) 0 0 0
noncomputable def aD (ν : Nat → Int) (P : Nat → ℝ) : Nat → Nat → ℝ := fun j =>
  v5 0 (eta * (P j * (1 - P j)⁻¹)) 0 (A3 (sJ ν j) (1 - P j)⁻¹) (A4 (sJ ν j) (1 - P j)⁻¹)
noncomputable def aT (ν : Nat → Int) (P : Nat → ℝ) (i : Nat) : Nat → Nat → ℝ := fun j =>
  v5 (if j = i then 0 else (1 - P j)⁻¹)
    (if j = i then eta * (P j * (1 - P j)⁻¹) else -(P j * (1 - P j)⁻¹) + 2 * (eta * (P j * (1 - P j)⁻¹))) 0
    (if j = i then A3 (sJ ν j) (1 - P j)⁻¹ else 2 * A3 (sJ ν j) (1 - P j)⁻¹)
    (if j = i then A4 (sJ ν j) (1 - P j)⁻¹ else 2 * A4 (sJ ν j) (1 - P j)⁻¹)
noncomputable def sT (i j : Nat) : ℝ := if j = i then eta else 1 + 2 * eta

theorem cX_aB (ν : Nat → Int) (P : Nat → ℝ) (j : Nat) (x : Nat → Int) :
    cX ν (aB P) j x = (1 - P j * exp (tht ν j x)) * (1 - P j)⁻¹ := by
  have := cX_v5 ν (fun j => (1 - P j)⁻¹) (fun j => -(P j * (1 - P j)⁻¹)) (fun _ => 0) (fun _ => 0) (fun _ => 0) j x
  unfold aB; rw [this]; grind

theorem cX_aD (ν : Nat → Int) (P : Nat → ℝ) (j : Nat) (x : Nat → Int) :
    cX ν (aD ν P) j x = (eta * (P j * exp (tht ν j x)) + Ch * exp (87 * tht ν j x) + Cl * exp (-152 * tht ν j x))
      * (1 - P j)⁻¹ := by
  have := cX_v5 ν (fun _ => 0) (fun j => eta * (P j * (1 - P j)⁻¹)) (fun _ => 0) (fun j => A3 (sJ ν j) (1 - P j)⁻¹)
    (fun j => A4 (sJ ν j) (1 - P j)⁻¹) j x
  unfold aD; rw [this, exp_tht ν j 87 x, exp_tht ν j (-152) x]
  unfold A3 A4 sJ; grind

theorem cX_aT (ν : Nat → Int) (P : Nat → ℝ) (i j : Nat) (x : Nat → Int) :
    cX ν (aT ν P i) j x = if j = i then cX ν (aD ν P) j x else cX ν (aB P) j x + 2 * cX ν (aD ν P) j x := by
  unfold cX aT aD aB
  simp only [sum5, v5]
  split <;> grind

theorem Kb_shR (h : ℝ) (K : Nat) (ν : Nat → Int) {b : Nat → Bool} {j : Nat} (hb : b j = true) (y x : Nat → ℝ) :
    Kb h K j (fun i => y i - dh ν i) x = Kb h K j (fun i => y i - shR ν b i) x := by
  unfold Kb
  apply prodTo_congr; intro t ht
  have : shR ν b (2816 * j + t) = dh ν (2816 * j + t) := by
    unfold shR vis; rw [show (2816 * j + t) / 2816 = j by omega, if_pos hb]
  simp only [this]

theorem Aok_facts (hT : TestSide ν p A ok Cw) {j v : Nat} (hj : j < 4) (hv : v < 𝐏ₙ) (x : Nat → Int) :
    0 ≤ Aok A ok j v x ∧ Aok A ok j v x ≤ 1 ∧ Aok A ok j v x ≤ p v * exp (tht ν j x) * (1 + eta) := by
  have a := hT.A_range j v x
  have u := hT.up j v x hj hv
  have q := mul_nonneg' (mul_nonneg' (show 0 ≤ p v by have := (hT.p_range v hv).1; grind)
    (Std.le_of_lt (exp_pos (tht ν j x)))) (show 0 ≤ 1 + eta by unfold eta; grind)
  unfold Aok
  by_cases h : ok j x
  · rw [iv_true h, Semiring.one_mul]; exact ⟨a.1, a.2, u h⟩
  · rw [iv_false h, Semiring.zero_mul]; exact ⟨Std.le_refl _, by grind, q⟩

theorem factor (hT : TestSide ν p A ok Cw) {v : Nat → Nat} (hv : Noise.InRange 𝐏ₙ 4 v) (b : Nat → Bool) (y : Nat → ℝ)
    (x : Nat → Int) {j : Nat} (hj : j < 4) :
    let f := if b j then Aup ν p A ok j (v j) x / p (v j) * Kb (gr.h N) (gr.K N) j y (ctr ν x)
      else (1 - Aok A ok j (v j) x) / (1 - p (v j))
    let g := if b j then 1 * Kb (gr.h N) (gr.K N) j (fun i => y i - shR ν b i) (xh x) else cX ν (aB fun j => p (v j)) j x
    let d := if b j then eta * Kb (gr.h N) (gr.K N) j (fun i => y i - shR ν b i) (xh x)
      else cX ν (aD ν fun j => p (v j)) j x
    0 ≤ f ∧ f - g ≤ d ∧ g - f ≤ d := by
  obtain ⟨p0, p1⟩ := hT.p_range (v j) (hv j hj)
  obtain ⟨o0, o1, o2⟩ := Aok_facts hT hj (hv j hj) x
  have ep := exp_pos (tht ν j x)
  have et : 0 ≤ eta ∧ eta ≤ 1 := by unfold eta; constructor <;> grind
  have pe := mul_pos' (show 0 < p (v j) by grind) ep
  have pee := mul_nonneg' (Std.le_of_lt pe) et.1
  by_cases hb : b j = true
  · simp only [hb, if_true]
    rw [← Kb_shR _ _ ν hb, ← tilt_Kb, Field.div_eq_mul_inv]
    have k := Kb_pos (gr.pos N) (gr.K N) j y (ctr ν x)
    have ip := Noise.inv_pos' (show 0 < p (v j) by grind)
    have m := Field.mul_inv_cancel (a := p (v j)) (by grind)
    have u : p (v j) * exp (tht ν j x) * (1 - eta) ≤ Aup ν p A ok j (v j) x ∧
        Aup ν p A ok j (v j) x ≤ p (v j) * exp (tht ν j x) * (1 + eta) := by
      unfold Aup; split <;> constructor <;> grind
    have w := Std.le_of_lt (mul_pos' ip k)
    have u1 := mul_le_right w u.1
    have u2 := mul_le_right w u.2
    have z := mul_nonneg' (mul_nonneg' (Std.le_of_lt ep) (Std.le_of_lt k)) (show 0 ≤ 1 - eta by grind)
    generalize Aup ν p A ok j (v j) x = U at *
    generalize Kb (gr.h N) (gr.K N) j y (ctr ν x) = K at *
    generalize exp (tht ν j x) = e at *
    generalize (p (v j))⁻¹ = i at *
    generalize p (v j) = q at *
    have e1 : q * e * (1 - eta) * (i * K) = e * K * (1 - eta) := by grind
    have e2 : q * e * (1 + eta) * (i * K) = e * K * (1 + eta) := by grind
    rw [e1] at u1; rw [e2] at u2
    refine ⟨?_, ?_, ?_⟩ <;> grind
  · simp only [hb, Bool.false_eq_true, if_false]
    rw [cX_aB, cX_aD, Field.div_eq_mul_inv]
    obtain ⟨m, i0, i1⟩ := inv_range p0 p1
    have lo := hT.lowH j (v j) x hj (hv j hj)
    have t3 := mul_nonneg' (show 0 ≤ Ch by unfold Ch; grind) (Std.le_of_lt (exp_pos (87 * tht ν j x)))
    have t4 := mul_nonneg' (show 0 ≤ Cl by unfold Cl; grind) (Std.le_of_lt (exp_pos (-152 * tht ν j x)))
    have ip : 0 ≤ (1 - p (v j))⁻¹ := by grind
    change _ - Aok A ok j (v j) x ≤ _ at lo
    generalize Aok A ok j (v j) x = a at *
    generalize Ch * exp (87 * tht ν j x) = T3 at *
    generalize Cl * exp (-152 * tht ν j x) = T4 at *
    generalize p (v j) * exp (tht ν j x) = r at *
    have k0 := mul_nonneg' (show 0 ≤ 1 - a by grind) ip
    have k1 := mul_le_right ip (show (1 - a) - (1 - r) ≤ eta * r + T3 + T4 by grind)
    have k2 := mul_le_right ip (show (1 - r) - (1 - a) ≤ eta * r + T3 + T4 by grind)
    generalize (1 - p (v j))⁻¹ = i at *
    refine ⟨?_, ?_, ?_⟩ <;> grind

theorem tele (hT : TestSide ν p A ok Cw) {v : Nat → Nat} (hv : Noise.InRange 𝐏ₙ 4 v) (b : Nat → Bool) (y : Nat → ℝ) :
    ab (Lup N ν p A ok v b y - LH (gr.h N) (gr.K N) ν b (fun _ => 1) (aB fun j => p (v j)) (fun i => y i - shR ν b i))
      ≤ sumTo 4 (fun i => LH (gr.h N) (gr.K N) ν b (sT i) (aT ν (fun j => p (v j)) i) (fun i => y i - shR ν b i)) := by
  unfold Lup Lw LH
  rw [← mean_block.sub, ← mean_block.sumTo]
  refine Std.le_trans ((Pos.of_mean mean_block).ab_le _) (mean_block.mono _ _ (fun x => ?_))
  rw [Semiring.one_mul]
  refine Std.le_trans (prod_tele 4 _ _ _ (fun j hj => (factor (N := N) hT hv b y x hj).1)
    (fun j hj => (factor (N := N) hT hv b y x hj).2)) ?_
  apply sumTo_le; intro i _
  apply Std.le_of_eq
  apply prodTo_congr; intro j _
  rw [cX_aT]; unfold sT
  split <;> split <;> grind

variable {P : Nat → ℝ}

theorem coef (hν : Adm ν) (hP : ∀ j, j < 4 → 1 / 2 ≤ P j ∧ P j ≤ pmax) {j : Nat} (hj : j < 4) :
    (0 ≤ sJ ν j ∧ sJ ν j ≤ Bh2) ∧ P j * (1 - P j)⁻¹ = (1 - P j)⁻¹ - 1 ∧ (2 ≤ (1 - P j)⁻¹ ∧ (1 - P j)⁻¹ ≤ 25446 / 10000) ∧
    (0 ≤ A3 (sJ ν j) (1 - P j)⁻¹ ∧ A3 (sJ ν j) (1 - P j)⁻¹ ≤ 62 / 10 ^ 17) ∧
    (0 ≤ A4 (sJ ν j) (1 - P j)⁻¹ ∧ A4 (sJ ν j) (1 - P j)⁻¹ ≤ 1 / 10 ^ 43) := by
  obtain ⟨m, i0, i1⟩ := inv_range (hP j hj).1 (hP j hj).2
  have s1 : sJ ν j ≤ Bh2 := hν.2 j hj
  have := A_range s1 (show 0 ≤ (1 - P j)⁻¹ by grind) i1
  exact ⟨⟨ipb_nonneg _ _, s1⟩, by grind, ⟨i0, i1⟩, this⟩

theorem small_aT (hν : Adm ν) (hP : ∀ j, j < 4 → 1 / 2 ≤ P j ∧ P j ≤ pmax) (i : Nat) : Small (sT i) (aT ν P i) := by
  apply small_v5; intro j hj
  obtain ⟨_, e, ⟨i0, i1⟩, ⟨a0, a1⟩, b0, b1⟩ := coef hν hP hj
  rw [e]; unfold sT eta
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply ab_ten <;> (try split) <;> grind

theorem om1_aT (hν : Adm ν) (hP : ∀ j, j < 4 → 1 / 2 ≤ P j ∧ P j ≤ pmax) (b : Nat → Bool) {i : Nat} (hi : i < 4) :
    om1 b (sT i) (aT ν P i) ≤ 63401 / 10 ^ 17 := by
  have key : ∀ j, j < 4 → 0 ≤ (if b j then sT i j else sumTo 5 (aT ν P i j)) ∧
      (if b j then sT i j else sumTo 5 (aT ν P i j)) ≤ if j = i then (634 / 10 ^ 15 : ℝ) else (1 + 2 * (634 / 10 ^ 15) : ℝ) := by
    intro j hj
    obtain ⟨_, e, ⟨i0, i1⟩, ⟨a0, a1⟩, b0, b1⟩ := coef hν hP hj
    unfold aT sT
    simp only [sum5, v5]
    rw [e]; unfold eta
    split <;> split <;> constructor <;> grind
  have := prod_ite hi (fun j hj => (key j hj).1) (fun j hj => (key j hj).2)
  unfold om1; grind

theorem om2_aT (hν : Adm ν) (hP : ∀ j, j < 4 → 1 / 2 ≤ P j ∧ P j ≤ pmax) (b : Nat → Bool) {i : Nat} (hi : i < 4) :
    om2 ν b (sT i) (aT ν P i) ≤ 25 / 10 ^ 16 := by
  have key : ∀ j, j < 4 → ab (if b j then sT i j * sT i j else Qf (aT ν P i j) (sJ ν j))
      ≤ if j = i then (25 / 10 ^ 22 : ℝ) else (100 : ℝ) := by
    intro j hj
    obtain ⟨⟨s0, s1⟩, e, ⟨i0, i1⟩, ⟨a0, a1⟩, b0, b1⟩ := coef hν hP hj
    obtain ⟨x0, x1, x2, x3, x4⟩ := exp_cs s1
    have bd : ∀ {a c X B : ℝ}, a ≤ c → -c ≤ a → 0 < X → X ≤ B → ab a * X ≤ c * B := fun h1 h2 h3 h4 =>
      Noise.mul_le_mul4 (ab_nonneg _) (ab_le h1 (by grind)) (Std.le_of_lt h3) h4
    by_cases hb : b j = true
    · rw [if_pos hb, ab_of_nonneg (sq_nn _)]
      unfold sT eta; split <;> grind
    · rw [if_neg hb]
      by_cases hji : j = i
      · have := Qf_le (α := aT ν P i j) (w := v5 (0 * 2) (64 / 10 ^ 14 * 2) (0 * 2) (62 / 10 ^ 17 * 65536)
          (1 / 10 ^ 43 * 140737488355328)) s0 (fun t ht => by
            unfold aT; simp only [if_pos hji]; rw [e]
            match t with
            | 0 => exact bd (Std.le_refl _) (by simp only [v5]; grind) (exp_pos _) x0
            | 1 => exact bd (by simp only [v5]; unfold eta; grind) (by simp only [v5]; unfold eta; grind) (exp_pos _) x1
            | 2 => exact bd (Std.le_refl _) (by simp only [v5]; grind) (exp_pos _) x2
            | 3 => exact bd a1 (by simp only [v5]; grind) (exp_pos _) x3
            | 4 => exact bd b1 (by simp only [v5]; grind) (exp_pos _) x4)
        rw [if_pos hji]
        simp only [sum5, v5] at this
        grind
      · have := Qf_le (α := aT ν P i j) (w := v5 (26 / 10 * 2) (16 / 10 * 2) (0 * 2) (1 / 10 ^ 14 * 65536)
          (1 / 10 ^ 42 * 140737488355328)) s0 (fun t ht => by
            unfold aT; simp only [if_neg hji]; rw [e]
            match t with
            | 0 => exact bd (by simp only [v5]; grind) (by simp only [v5]; grind) (exp_pos _) x0
            | 1 => exact bd (by simp only [v5]; unfold eta; grind) (by simp only [v5]; unfold eta; grind) (exp_pos _) x1
            | 2 => exact bd (Std.le_refl _) (by simp only [v5]; grind) (exp_pos _) x2
            | 3 => exact bd (by simp only [v5]; grind) (by simp only [v5]; grind) (exp_pos _) x3
            | 4 => exact bd (by simp only [v5]; grind) (by simp only [v5]; grind) (exp_pos _) x4)
        rw [if_neg hji]
        simp only [sum5, v5] at this
        grind
  have h1 := prod_ite hi (fun j _ => ab_nonneg _) key
  rw [← ab_prodTo] at h1
  have h2 := Std.le_trans (le_ab _).1 h1
  have e : om2 ν b (sT i) (aT ν P i)
      = prodTo 4 (fun j => if b j then sT i j * sT i j else Qf (aT ν P i j) (sJ ν j)) := rfl
  rw [e]; grind

theorem ideal (hid : HidAt N ε) (hε : ε ≤ 1 / 10 ^ 18) (hν : Adm ν) (hP : ∀ j, j < 4 → 1 / 2 ≤ P j ∧ P j ≤ pmax)
    (b : Nat → Bool) (y : Nat → ℝ) :
    ab (LH (gr.h N) (gr.K N) ν b (fun _ => 1) (aB P) y - (1 + ER (gr.E 𝐧 N) (vis b) (FF N) y))
      ≤ 2 * ε + Ga (gr.E 𝐧 N) (vis b) (FF N) y * (605 / 10 ^ 5) := by
  have e : (fun j t => if t = 1 ∨ t = 2 then (aB P j 1 + aB P j 2) / 2 else aB P j t)
      = fun j => v5 (1 - P j)⁻¹ (-(P j * (1 - P j)⁻¹) / 2) (-(P j * (1 - P j)⁻¹) / 2) 0 0 := by
    funext j t
    match t with
    | 0 => rfl
    | 1 => simp only [aB, v5, true_or, if_true]; grind
    | 2 => simp only [aB, v5, or_true, if_true]; grind
    | 3 => rfl
    | _ + 4 => rw [if_neg (by omega)]; rfl
  rw [LH_flip _ _ ν b _ _ y (fun _ => ⟨rfl, rfl⟩), e]
  apply LH_ideal hid hν
  · apply small_v5; intro j hj
    obtain ⟨_, e, ⟨i0, i1⟩, _⟩ := coef hν hP hj
    rw [e]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply ab_ten <;> grind
  · grind
  · unfold om1
    rw [prodTo_congr (g := fun _ => (1 : ℝ)) (fun j hj => ?_), prodTo_one]
    obtain ⟨_, e, _⟩ := coef hν hP hj
    split
    · rfl
    · simp only [sum5, v5]; grind
  · have key : ∀ j, j < 4 → 0 ≤ (if b j then (1 : ℝ) * 1 else
        Qf (v5 (1 - P j)⁻¹ (-(P j * (1 - P j)⁻¹) / 2) (-(P j * (1 - P j)⁻¹) / 2) 0 0) (sJ ν j)) ∧
        (if b j then (1 : ℝ) * 1 else
        Qf (v5 (1 - P j)⁻¹ (-(P j * (1 - P j)⁻¹) / 2) (-(P j * (1 - P j)⁻¹) / 2) 0 0) (sJ ν j)) ≤ 1 + 912 / 10 ^ 8 := by
      intro j hj
      obtain ⟨⟨s0, s1⟩, e, ⟨i0, i1⟩, _⟩ := coef hν hP hj
      obtain ⟨c0, c1⟩ := cosh_le s0 s1
      split
      · constructor <;> grind
      · rw [Qf_sym, e]
        generalize (1 - P j)⁻¹ = i at *
        have q0 : 0 ≤ i - 1 := by grind
        have q1 : i - 1 ≤ 15446 / 10000 := by grind
        have q := Noise.mul_le_mul4 (mul_nonneg' q0 q0) (Noise.mul_le_mul4 q0 q1 q0 q1) c0 c1
        have q' := mul_nonneg' (mul_nonneg' q0 q0) c0
        generalize exp (sJ ν j) + exp (-sJ ν j) = C at *
        constructor <;> grind
    have h1 := prodTo_le (g := fun _ => (1 + 912 / 10 ^ 8 : ℝ)) (fun j hj => (key j hj).1) (fun j hj => (key j hj).2)
    rw [prod4 (fun _ => (1 + 912 / 10 ^ 8 : ℝ))] at h1
    have e2 : om2 ν b (fun _ => 1) (fun j => v5 (1 - P j)⁻¹ (-(P j * (1 - P j)⁻¹) / 2) (-(P j * (1 - P j)⁻¹) / 2) 0 0)
        = prodTo 4 (fun j => if b j then (1 : ℝ) * 1 else
          Qf (v5 (1 - P j)⁻¹ (-(P j * (1 - P j)⁻¹) / 2) (-(P j * (1 - P j)⁻¹) / 2) 0 0) (sJ ν j)) := rfl
    rw [e2]; grind

end Pw
open Pw

theorem Lup_near (hid : HidAt N ε) (hε : ε ≤ 1 / 10 ^ 18) (hν : Adm ν) (hT : TestSide ν p A ok Cw) {v : Nat → Nat}
    (hv : Noise.InRange 𝐏ₙ 4 v) (b : Nat → Bool) (y : Nat → ℝ) :
    ab (Lup N ν p A ok v b y - (1 + ER (gr.E 𝐧 N) (vis b) (FF N) (fun i => y i - shR ν b i)))
      ≤ 254 / 10 ^ 14 + 606 / 10 ^ 5 * Ga (gr.E 𝐧 N) (vis b) (FF N) (fun i => y i - shR ν b i) := by
  have hP : ∀ j, j < 4 → 1 / 2 ≤ p (v j) ∧ p (v j) ≤ pmax := fun j hj => hT.p_range _ (hv j hj)
  have h1 := tele (N := N) hT hv b y
  have h2 := ideal hid hε hν hP b (fun i => y i - shR ν b i)
  have g0 := (Ga_spec (vs := vis b) (gr.mean_E 𝐧 N) (FF N) (fun i => y i - shR ν b i)).1
  have h3 := sumTo_le (n := 4) (g := fun _ => 63401 / 10 ^ 17 + 2 * ε
      + Ga (gr.E 𝐧 N) (vis b) (FF N) (fun i => y i - shR ν b i) * (1 / 10 ^ 7)) (fun i hi => by
    have a := LH_upper hid hν (b := b) (small_aT hν hP i) (fun i => y i - shR ν b i) (a := 1 / 10 ^ 7) (by grind)
      (by have := om2_aT hν hP b hi; grind)
    have c := om1_aT hν hP b hi
    exact Std.le_trans a (by grind))
  rw [sumTo_const, Noise.cast_lit 4] at h3
  have h4 := Std.le_trans h1 h3
  have a1 := Std.le_trans (le_ab _).1 h4
  have a2 := Std.le_trans (le_ab _).2 h4
  have a3 := Std.le_trans (le_ab _).1 h2
  have a4 := Std.le_trans (le_ab _).2 h2
  apply ab_le <;> grind

end Asm
end Rej
