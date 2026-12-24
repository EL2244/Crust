import Model.Lighter.TeTC
import Model.Smooth.ThetaNum
/-! What the checks give. -/
set_option exponentiation.threshold 500
namespace Lighter.TeT
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Sig.Noise (SC SC_pos Iv le_of_mul_le)
open Rej.Num (force force_eq)
theorem fI_eq {α : Type} (I : Iv) (k : Iv → α) : fI I k = k I := by unfold fI; rw [force_eq, force_eq]
theorem nI_mem (n : Nat) : (nI n).mem (n : ℝ) := by
  have := Iv.ratio_mem (K := ℝ) n (b := 1) (by decide)
  rw [Noise.cast_one, show (n : ℝ) / 1 = n by grind] at this; exact this
theorem go_spec {F A : List Nat} {cu cl : Nat} {r : Iv} {ρ : ℝ} (hr : r.mem ρ) : ∀ (f n : Nat) (I : Iv), I.mem (ρ ^ n) →
    go F A cu cl r.lo r.hi f n I.lo I.hi = true → ∀ j, n ≤ j → j < n + f → ∃ J : Iv, J.mem (ρ ^ j) ∧ okn F A cu cl j J.lo J.hi = true := by
  intro f
  induction f with
  | zero => intro n I _ _ j h1 h2; omega
  | succ f ih =>
    intro n I hI h j h1 h2
    have h' : (okn F A cu cl n I.lo I.hi && force (I.lo * r.lo / SC) fun lo' => force (I.hi * r.hi / SC + 1) fun hi' =>
      force (n + 1) fun n' => go F A cu cl r.lo r.hi f n' lo' hi') = true := h
    rw [force_eq, force_eq, force_eq, Bool.and_eq_true] at h'
    by_cases e : j = n
    · exact ⟨I, e ▸ hI, e ▸ h'.1⟩
    · exact ih (n + 1) (I.mul r) (by rw [Semiring.pow_succ]; exact Iv.mul_mem hI hr) h'.2 j (by omega) (by omega)
theorem two_mem : (nI 2).mem (2 : ℝ) := by have := nI_mem 2; rw [Noise.cast_lit] at this; exact this
theorem PdI_mem {D Q B X : Iv} {d b x : ℝ} (hd : D.mem d) (hq : Q.mem (d + 1)) (hb : B.mem b) (hx : X.mem x)
    (h : B.hi ≤ ((nI 2).mul X).lo) : (PdI D Q B X).mem (Pd d b x) :=
  Iv.add_mem (Iv.add_mem (Iv.mul_mem (Iv.mul_mem hd hd) (Iv.mul_mem hx hx))
    (Iv.mul_mem (Iv.mul_mem hq hd) (Iv.mul_mem hb (Iv.sub_mem (Iv.mul_mem two_mem hx) hb h))))
    (Iv.mul_mem two_mem (Iv.mul_mem (Iv.mul_mem hq hq) (Iv.mul_mem hb hb)))
theorem solve {w y z : ℝ} (hw : 0 < w) (h : w * y = z) : y = z * w⁻¹ := by
  have : w ≠ 0 := fun e => by rw [e] at hw; grind
  rw [← h]; grind
theorem closed_spec {cu cl ku kl : Nat} {u l h : Iv} {μ η : ℝ} (hu : u.mem μ) (hl : l.mem (μ ^ 𝐒)) (hh : h.mem η)
    (c : closed cu cl ku kl u l h = true) :
    ((10 ^ 22 : Nat) : ℝ) * ((cu : ℝ) * η * QQ 𝐒 μ) ≤ ((ku * 2 ^ 100 : Nat) : ℝ) ∧
    ((kl * 2 ^ 100 : Nat) : ℝ) ≤ ((10 ^ 22 : Nat) : ℝ) * ((cl : ℝ) * η * (2 * (mm 𝐒 μ * mm 𝐒 μ * (mm 𝐒 μ * mm 𝐒 μ)) - QQ 𝐒 μ)) := by
  unfold closed at c
  simp only [fI_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩ := c
  have hq := Iv.mul_mem hu hu
  have hd := Iv.sub_mem hq Iv.one_mem c1
  have hb := Iv.sub_mem hl Iv.one_mem c2
  have ha := Iv.add_mem Iv.one_mem (Iv.mul_mem (nI_mem 8388607) hl)
  have hx := Iv.sub_mem (nI_mem 8388609) hl c4
  have hq' : (u.mul u).mem (μ * μ - 1 + 1) := by rw [show μ * μ - 1 + 1 = μ * μ by grind]; exact hq
  have hp := Iv.sub_mem (Iv.mul_mem (PdI_mem hd hq' hb hx c5) (Iv.mul_mem hl hl)) (PdI_mem hd hq' hb ha c6) c7
  have hw := Iv.mul_mem (Iv.mul_mem (Iv.mul_mem hd hd) hd) (nI_mem (𝐒 * 𝐒 * 𝐒))
  have hz := Iv.mul_mem (Iv.sub_mem hu Iv.one_mem c3) (nI_mem 𝐒)
  have e1 : ((8388607 : Nat) : ℝ) = ((𝐒 : Nat) : ℝ) - 1 := by rw [Noise.cast_lit, Noise.cast_lit]; grind
  have e2 : ((8388609 : Nat) : ℝ) = ((𝐒 : Nat) : ℝ) + 1 := by rw [Noise.cast_lit, Noise.cast_lit]; grind
  have hQ := Iv.mul_mem hp (Iv.inv_mem hw c8)
  have hm := Iv.mul_mem hb (Iv.inv_mem hz c9)
  have pw := Iv.mem_pos hw c8
  rw [Noise.cast_mul, Noise.cast_mul] at hQ pw
  rw [e1, e2, ← solve pw (QQ_eq (by decide))] at hQ
  rw [← solve (Iv.mem_pos hz c9) (mm_eq (by decide))] at hm
  have hM := Iv.mul_mem two_mem (Iv.mul_mem (Iv.mul_mem hm hm) (Iv.mul_mem hm hm))
  exact ⟨Iv.le_ratio (Iv.mul_mem (Iv.mul_mem (nI_mem cu) hh) hQ) c11,
    Iv.ratio_le (Iv.mul_mem (Iv.mul_mem (nI_mem cl) hh) (Iv.sub_mem hM hQ c10)) c12⟩
theorem ePos_mem {a b : Nat} (hb : 0 < b) (h : a < b) : (ePos a b).mem (exp ((a : ℝ) / (b : ℝ))) :=
  enc_pos Sm.isExp (S := SC) (k := 100) SC_pos hb (Nat.lt_of_lt_of_le h (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
theorem eNeg_mem {a b : Nat} (hb : 0 < b) (h : a < b) : (eNeg a b).mem (exp (-((a : ℝ) / (b : ℝ)))) :=
  enc_neg Sm.isExp (S := SC) (k := 100) SC_pos hb (Nat.le_trans (Nat.le_of_lt h) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
theorem okn_spec {F A : List Nat} {cu cl n : Nat} {J : Iv} {y g : ℝ} (hJ : J.mem y) (h : okn F A cu cl n J.lo J.hi = true)
    (hg : g * (((𝐔 : Nat) : ℝ) * ((𝐔 : Nat) : ℝ)) = (GN F A n : Nat)) :
    ((2 ^ 100 : Nat) : ℝ) * g ≤ (cu : ℝ) * y ∧ (n ≤ 16 * (F.length - 1) → (cl : ℝ) * y ≤ ((2 ^ 100 : Nat) : ℝ) * g) ∧
    (n % 16 = 0 → 2 * ((F.getD (n / 16) 0 : Nat) : ℝ) ≤ 2 * ((F.getD 0 0 : Nat) : ℝ) * y + 1) := by
  unfold okn at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, bne_iff_ne] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have pU : (0 : ℝ) < ((𝐔 : Nat) : ℝ) * ((𝐔 : Nat) : ℝ) := mul_pos' (Noise.cast_pos (by decide)) (Noise.cast_pos (by decide))
  have pS := Noise.cast_pos (K := ℝ) SC_pos
  refine ⟨?_, fun hn => ?_, fun hn => ?_⟩
  · have c := Noise.cast_le (K := ℝ) h1
    rw [Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, ← hg] at c
    have d := mul_le_right (Std.le_of_lt pU) (mul_le_left (Noise.cast_nonneg (K := ℝ) cu) hJ.1)
    apply le_of_mul_le (mul_pos' pS pU)
    generalize ((𝐔 : Nat) : ℝ) * ((𝐔 : Nat) : ℝ) = U at *
    generalize ((2 ^ 100 : Nat) : ℝ) = T at *
    grind
  · have c := Noise.cast_le (K := ℝ) (h2.resolve_left (by omega))
    rw [Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, ← hg] at c
    have d := mul_le_right (Std.le_of_lt pU) (mul_le_left (Noise.cast_nonneg (K := ℝ) cl) hJ.2)
    apply le_of_mul_le (mul_pos' pS pU)
    generalize ((𝐔 : Nat) : ℝ) * ((𝐔 : Nat) : ℝ) = U at *
    generalize ((2 ^ 100 : Nat) : ℝ) = T at *
    grind
  · have c := Noise.cast_le (K := ℝ) (h3.resolve_left (by omega))
    rw [Noise.cast_add, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Noise.cast_lit 2] at c
    have d := mul_le_left (Noise.cast_nonneg (K := ℝ) (F.getD 0 0)) hJ.1
    apply le_of_mul_le pS
    grind
end Lighter.TeT
