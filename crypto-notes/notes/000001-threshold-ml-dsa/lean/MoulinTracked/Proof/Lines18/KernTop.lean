import MoulinTracked.Proof.Lines18.KernC0a
import MoulinTracked.Proof.Lines18.KernC0b
import MoulinTracked.Proof.Lines18.KernC1a
import MoulinTracked.Proof.Lines18.KernC1b
import MoulinTracked.Proof.Lines18.KernC1c
import MoulinTracked.Proof.Lines18.KernC1d
import MoulinTracked.Proof.Lines18.KernC2a
import MoulinTracked.Proof.Lines18.KernC2b
import MoulinTracked.Proof.Lines18.KernC2c
import MoulinTracked.Proof.Lines18.KernC2d
import MoulinTracked.Proof.Lines18.KernOkA
import MoulinTracked.Proof.Lines18.KernOkB
import MoulinTracked.Proof.Lines18.KernSum
import MoulinTracked.Proof.Lines18.QuadTop

open Finset

set_option exponentiation.threshold 500

namespace MoulinTracked.Proof.Lines18.Kern

open Moulin.Proof.Renyi MoulinTracked.Proof.Lines18.High

lemma lev_ok : LevOK l1 al be where
  ua := ub_of (q := 165 / 331 / 11391608) (by norm_num [al]) (by decide +kernel)
  da := ub_of (q := -(165 / 331 / 11391608)) (by norm_num [al]) (by decide +kernel)
  ub := ub_of (q := 165 / 11391608) (by norm_num [be]) (by decide +kernel)
  db := ub_of (q := -(165 / 11391608)) (by norm_num [be]) (by decide +kernel)
  J := rfl
  r0 := rfl
  pos := by norm_num [al]
  top := by norm_num [al]
  fall := by norm_num [al, be]

lemma tab_ok : TabOK tb al be := tabOK lev_ok fun p hp => by
  rcases lt_or_ge p 400 with h | h
  · exact okFrom_at okA p.zero_le (by omega)
  · exact okFrom_at okB h (by omega)

lemma cn_ok : (√(1 - (165 / 166) ^ 2))⁻¹ * (2 : ℝ) ^ 64 ≤ cn1 := by
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 (by norm_num)), ← div_le_iff₀ (by norm_num [cn1])]
  exact Real.le_sqrt_of_sq_le (by norm_num [cn1])

lemma typ0 : TypOK t0 0 0 := ⟨by decide +kernel, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
lemma setA0 : SettOK sA0 t0 (5 / 4) (1) (49 / 50) :=
  settOK (w := 5 / 4) (x := 1) (κ := 49 / 50) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
lemma setB0 : SettOK sB0 t0 (9 / 2) (2 / 5) (3 / 5) :=
  settOK (w := 9 / 2) (x := 2 / 5) (κ := 3 / 5) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
lemma typ1 : TypOK t1 1 3 := ⟨by decide +kernel, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
lemma setA1 : SettOK sA1 t1 (5 / 4) (1) (49 / 50) :=
  settOK (w := 5 / 4) (x := 1) (κ := 49 / 50) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
lemma setB1 : SettOK sB1 t1 (9 / 2) (2 / 5) (3 / 5) :=
  settOK (w := 9 / 2) (x := 2 / 5) (κ := 3 / 5) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
lemma typ2 : TypOK t2 2 0 := ⟨by decide +kernel, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
lemma setA2 : SettOK sA2 t2 (5 / 4) (1) (49 / 50) :=
  settOK (w := 5 / 4) (x := 1) (κ := 49 / 50) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
lemma setB2 : SettOK sB2 t2 (9 / 2) (2 / 5) (3 / 5) :=
  settOK (w := 9 / 2) (x := 2 / 5) (κ := 3 / 5) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

def phiA : ℕ → ℚ
  | 0 => 35309 / 10 ^ 7
  | 1 => 935757 / 10 ^ 7
  | _ => -6228 / 10 ^ 7

def phiB : ℕ → ℚ
  | 0 => -27958 / 10 ^ 7
  | 1 => -2451 / 10 ^ 7
  | _ => -29730 / 10 ^ 7

theorem lineA : LineBoundW (DeltaW (nHat (1))) (5 / 4) (49 / 50) 32 fun t => phiA t := fun a => by
  have ht := (Zero.typ a).lt
  obtain h | h | h : lineType a = 0 ∨ lineType a = 1 ∨ lineType a = 2 := by omega
  · have c0a' := c0a
    have c0b' := c0b
    simp only [Bool.and_eq_true] at c0a' c0b'
    exact line_le (h ▸ typ0) tab_ok cn_ok setA0 (by decide) (h1 := 40) rfl [(0, 21, 333765052406681), (21, 19, 527547949168463872)]
      (by simp only [List.forall_mem_cons]; exact ⟨c0a'.1, c0b'.1.1, nofun⟩) (by decide) c0b'.2.1
      (by rw [h]; decide +kernel)
  · have c1a' := c1a
    have c1b' := c1b
    have c1c' := c1c
    have c1d' := c1d
    simp only [Bool.and_eq_true] at c1a' c1b' c1c' c1d'
    exact line_le (h ▸ typ1) tab_ok cn_ok setA1 (by decide) (h1 := 35) rfl [(0, 9, 1990904862615528), (9, 9, 28605619951078), (18, 9, 29585831061194492), (27, 8, 542672256360070912)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a'.1, c1b'.1, c1c'.1, c1d'.1.1, nofun⟩) (by decide) c1d'.2.1
      (by rw [h]; decide +kernel)
  · have c2a' := c2a
    have c2b' := c2b
    have c2c' := c2c
    have c2d' := c2d
    simp only [Bool.and_eq_true] at c2a' c2b' c2c' c2d'
    exact line_le (h ▸ typ2) tab_ok cn_ok setA2 (by decide) (h1 := 30) rfl [(0, 8, 279636168336542), (8, 8, 101568921958919), (16, 7, 31644826402333332), (23, 7, 485719030511861376)]
      (by simp only [List.forall_mem_cons]; exact ⟨c2a'.1, c2b'.1, c2c'.1, c2d'.1.1, nofun⟩) (by decide) c2d'.2.1
      (by rw [h]; decide +kernel)

theorem lineB : LineBoundW (DeltaW (nHat (2 / 5))) (9 / 2) (3 / 5) 72 fun t => phiB t := fun a => by
  have ht := (Zero.typ a).lt
  obtain h | h | h : lineType a = 0 ∨ lineType a = 1 ∨ lineType a = 2 := by omega
  · have c0a' := c0a
    have c0b' := c0b
    simp only [Bool.and_eq_true] at c0a' c0b'
    exact line_le (h ▸ typ0) tab_ok cn_ok setB0 (by decide) (h1 := 40) rfl [(0, 21, 4888072095129), (21, 19, 524057686106870848)]
      (by simp only [List.forall_mem_cons]; exact ⟨c0a'.2, c0b'.1.2, nofun⟩) (by decide) c0b'.2.2
      (by rw [h]; decide +kernel)
  · have c1a' := c1a
    have c1b' := c1b
    have c1c' := c1c
    have c1d' := c1d
    simp only [Bool.and_eq_true] at c1a' c1b' c1c' c1d'
    exact line_le (h ▸ typ1) tab_ok cn_ok setB1 (by decide) (h1 := 35) rfl [(0, 9, 1080706534), (9, 9, 10540321235039), (18, 9, 24600676603850256), (27, 8, 497479798568576832)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a'.2, c1b'.2, c1c'.2, c1d'.1.2, nofun⟩) (by decide) c1d'.2.2
      (by rw [h]; decide +kernel)
  · have c2a' := c2a
    have c2b' := c2b
    have c2c' := c2c
    have c2d' := c2d
    simp only [Bool.and_eq_true] at c2a' c2b' c2c' c2d'
    exact line_le (h ▸ typ2) tab_ok cn_ok setB2 (by decide) (h1 := 30) rfl [(0, 8, 1489923775), (8, 8, 79171051979794), (16, 7, 30254761987672268), (23, 7, 485731942752904640)]
      (by simp only [List.forall_mem_cons]; exact ⟨c2a'.2, c2b'.2, c2c'.2, c2d'.1.2, nofun⟩) (by decide) c2d'.2.2
      (by rw [h]; decide +kernel)

lemma nHat_one : nHat 1 = nT (165 / 166) := by funext l T; simp [nHat]

theorem genA : genW (nT (165 / 166)) (5 / 4) ≤ Real.exp 320 :=
  Quad.gen_A (nHat_one ▸ lineA) (genW_eq _ _) (by norm_num [phiA])

theorem genB : genW (nHat (2 / 5)) (9 / 2) ≤ Real.exp (181 / 10) :=
  Quad.gen_B lineB (genW_eq _ _) (by norm_num [phiB])

end MoulinTracked.Proof.Lines18.Kern
