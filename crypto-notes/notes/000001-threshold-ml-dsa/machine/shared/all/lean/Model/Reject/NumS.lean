import Model.Reject.NumC
import Model.Reject.Shift
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

set_option exponentiation.threshold 400

namespace Num
namespace NumSAux

def csq (a b : Nat) : Nat := Nat.sqrt (a / b + 1) + 1

theorem csq_spec (a : Nat) {b : Nat} (hb : 0 < b) : (a : ℝ) ≤ (csq a b : ℝ) * (csq a b : ℝ) * (b : ℝ) := by
  rw [← Noise.cast_mul, ← Noise.cast_mul]
  apply Noise.cast_le
  have h1 : a < (a / b + 1) * b := by
    have := Nat.div_add_mod a b; have := Nat.mod_lt a hb
    rw [Nat.add_mul, Nat.mul_comm (a / b)]; omega
  have h2 := Nat.lt_succ_sqrt (a / b + 1)
  exact Nat.le_trans (Nat.le_of_lt h1) (Nat.mul_le_mul_right b (Nat.le_of_lt h2))

def gN (n r : Nat) : Nat := csq (n * n * eH.getD r 0 * 2 ^ 320) (fact (2 * r) * 2 ^ 120 * n ^ (2 * r))
def bN (n m j : Nat) : Nat :=
  csq (fact (m - (j + 1)) * dfact ((m - (j + 1) + 1) / 2) * n ^ (m - (j + 1)) * dfact (j + 1) * 11046 ^ (j + 1) * 2 ^ 80)
    (n ^ ((m - (j + 1) + 1) / 2) * 1000000 ^ (j + 1))
def rowN (n r : Nat) : Nat := sumTo (2 * r) (fun j => choose (2 * r) (j + 1) * bN n (2 * r) j)
def totN (n : Nat) : Nat := sumTo 9 (fun r => gN n r * rowN n r)

theorem tot_check : totN 11264 * 10 ^ 15 < 342 * 2 ^ 200 := by decide +kernel

theorem two_pow_cast (k : Nat) : ((2 ^ k : Nat) : ℝ) = 2 ^ k := by rw [cast_pow, Noise.cast_lit 2]

theorem b_ok {n : Nat} (hn : 0 < n) (m j : Nat) :
    (fact (m - (j + 1)) : ℝ) * (((dfact ((m - (j + 1) + 1) / 2) : Nat) : ℝ) / ((n ^ ((m - (j + 1) + 1) / 2) : Nat) : ℝ)
      * (n : ℝ) ^ (m - (j + 1))) * ((dfact (j + 1) : ℝ) * (11046 / 1000000 : ℝ) ^ (j + 1))
      ≤ (bN n m j : ℝ) / 2 ^ 40 * ((bN n m j : ℝ) / 2 ^ 40) := by
  have p1 : 0 < n ^ ((m - (j + 1) + 1) / 2) := Nat.pow_pos hn
  have p2 : 0 < 1000000 ^ (j + 1) := Nat.pow_pos (by decide)
  have a := csq_spec (fact (m - (j + 1)) * dfact ((m - (j + 1) + 1) / 2) * n ^ (m - (j + 1)) * dfact (j + 1)
    * 11046 ^ (j + 1) * 2 ^ 80) (Nat.mul_pos p1 p2)
  rw [show csq _ _ = bN n m j from rfl] at a
  simp only [Noise.cast_mul] at a
  rw [two_pow_cast, cast_pow n (m - (j + 1)), cast_pow 11046, cast_pow 1000000, Noise.cast_lit 11046,
    Noise.cast_lit 1000000] at a
  have q1 := Noise.cast_pos (K := ℝ) p1
  have q2 : (0 : ℝ) < 1000000 ^ (j + 1) := Noise.pow_pos' (by grind) _
  have e : (11046 / 1000000 : ℝ) ^ (j + 1) * 1000000 ^ (j + 1) = 11046 ^ (j + 1) := by
    rw [← CommSemiring.mul_pow]; congr 1; grind
  rw [← e] at a
  have e2 : ((dfact ((m - (j + 1) + 1) / 2) : Nat) : ℝ) / ((n ^ ((m - (j + 1) + 1) / 2) : Nat) : ℝ)
      * ((n ^ ((m - (j + 1) + 1) / 2) : Nat) : ℝ) = ((dfact ((m - (j + 1) + 1) / 2) : Nat) : ℝ) :=
    Field.div_mul_cancel (by grind)
  rw [← e2] at a
  generalize ((dfact ((m - (j + 1) + 1) / 2) : Nat) : ℝ) / ((n ^ ((m - (j + 1) + 1) / 2) : Nat) : ℝ) = Kq at *
  generalize ((n ^ ((m - (j + 1) + 1) / 2) : Nat) : ℝ) = Nq at *
  generalize (11046 / 1000000 : ℝ) ^ (j + 1) = Dq at *
  generalize (1000000 : ℝ) ^ (j + 1) = Tq at *
  generalize (n : ℝ) ^ (m - (j + 1)) = Pq at *
  generalize (fact (m - (j + 1)) : ℝ) = Fq at *
  generalize (dfact (j + 1) : ℝ) = Gq at *
  generalize (bN n m j : ℝ) = B at *
  apply Noise.le_of_mul_le (c := Nq * Tq * 2 ^ 80) (mul_pos' (mul_pos' q1 q2) (by grind))
  grind

theorem g_ok {n : Nat} (hn : 0 < n) {c : Nat → ℝ} (hc : Coef c) {r : Nat} (hr : r ≤ 65) :
    ab ((n : ℝ) * (c (2 * r) / (fact (2 * r) : ℝ)) * (1 / (n : ℝ)) ^ r) ≤ (gN n r : ℝ) / 2 ^ 160 := by
  have p1 : 0 < fact (2 * r) * 2 ^ 120 * n ^ (2 * r) :=
    Nat.mul_pos (Nat.mul_pos (fact_pos _) (Nat.two_pow_pos _)) (Nat.pow_pos hn)
  have a := csq_spec (n * n * eH.getD r 0 * 2 ^ 320) p1
  rw [show csq _ _ = gN n r from rfl] at a
  simp only [Noise.cast_mul] at a
  rw [two_pow_cast, two_pow_cast, cast_pow n, show 2 * r = r + r by omega, Semiring.pow_add, ← show 2 * r = r + r by omega] at a
  have b := hc.le r hr
  rw [at', e2] at b
  have q0 := Noise.cast_pos (K := ℝ) hn
  have q1 := Noise.cast_pos (K := ℝ) (fact_pos (2 * r))
  have q2 := Noise.pow_pos' q0 r
  have e : (1 / (n : ℝ)) ^ r * (n : ℝ) ^ r = 1 := by
    rw [← CommSemiring.mul_pow, show 1 / (n : ℝ) * (n : ℝ) = 1 by grind, Semiring.one_pow]
  have e2 : c (2 * r) / (fact (2 * r) : ℝ) * (fact (2 * r) : ℝ) = c (2 * r) := Field.div_mul_cancel (by grind)
  have e3 : c (2 * r) * c (2 * r) / (fact (2 * r) : ℝ)
      = c (2 * r) / (fact (2 * r) : ℝ) * (c (2 * r) / (fact (2 * r) : ℝ)) * (fact (2 * r) : ℝ) := by grind
  rw [e3] at b
  have g0 := Noise.cast_nonneg (K := ℝ) (gN n r)
  apply le_of_pow_le 1 (by grind)
  rw [Semiring.pow_succ, Semiring.pow_one, Semiring.pow_succ, Semiring.pow_one, ab_sq]
  clear e2 e3
  have b' := mul_le_left (c := (n : ℝ) * (n : ℝ) * 2 ^ 320) (mul_nonneg' (sq_nn _) (by grind)) b
  generalize c (2 * r) / (fact (2 * r) : ℝ) = u at *
  generalize (fact (2 * r) : ℝ) = Fq at *
  generalize (1 / (n : ℝ)) ^ r = I at *
  generalize (n : ℝ) ^ r = Pq at *
  generalize ((eH.getD r 0 : Nat) : ℝ) = E at *
  generalize (gN n r : ℝ) = Gq at *
  generalize (n : ℝ) = nn at *
  apply Noise.le_of_mul_le (c := Fq * 2 ^ 120 * (Pq * Pq) * 2 ^ 320)
    (mul_pos' (mul_pos' (mul_pos' q1 (by grind)) (mul_pos' q2 q2)) (by grind))
  have e4 : Fq * 2 ^ 120 * (Pq * Pq) * 2 ^ 320 * (nn * u * I * (nn * u * I))
      = nn * nn * 2 ^ 320 * (u * u * Fq * 2 ^ 120) * ((I * Pq) * (I * Pq)) := by grind
  rw [e4, e]
  grind

theorem shift_gen {n : Nat} {U : Nat → Nat → ℝ} (h : Hada n U) (g : GSeq) {c : Nat → ℝ} (hc : Coef c) (δ : Nat → ℝ)
    (hD : sumTo n (fun i => δ i * δ i) ≤ 11046 / 1000000) :
    NormEv g n 1 (fun _ y => sumTo 9 (fun r => piece n U c 1 (2 * r) (fun i => y i + δ i))
      - sumTo 9 (fun r => piece n U c 1 (2 * r) y)) ((totN n : ℝ) / 2 ^ 200) := by
  have hK : Share n (fun m => ((dfact ((m + 1) / 2) : Nat) : ℝ) / ((n ^ ((m + 1) / 2) : Nat) : ℝ)) :=
    fun m π hπ => count_par_le h.1 m π hπ
  have row : ∀ r, sumTo (2 * r) (fun j => (choose (2 * r) (j + 1) : ℝ) * ((bN n (2 * r) j : ℝ) / 2 ^ 40))
      = (rowN n r : ℝ) / 2 ^ 40 := fun r => by
    rw [rowN, cast_sumTo, Field.div_eq_mul_inv, ← sumTo_mul_right]
    exact sumTo_congr (fun j _ => by rw [Noise.cast_mul]; grind)
  have r0 : ∀ r, (0 : ℝ) ≤ (rowN n r : ℝ) / 2 ^ 40 := fun r => by
    have := Noise.cast_nonneg (K := ℝ) (rowN n r); grind
  have one : ∀ r, r < 9 → NormEv g n 1 (fun _ y => piece n U c 1 (2 * r) (fun i => y i + δ i) - piece n U c 1 (2 * r) y)
      ((gN n r : ℝ) / 2 ^ 160 * ((rowN n r : ℝ) / 2 ^ 40)) := fun r hr => by
    have a := normEv_shift g hK (2 * r) δ hD (fun j => (bN n (2 * r) j : ℝ) / 2 ^ 40)
      (fun j => by have := Noise.cast_nonneg (K := ℝ) (bN n (2 * r) j); grind) (fun j _ => b_ok h.1 (2 * r) j)
    rw [row] at a
    refine ((a.smul (by decide) (r0 r) ((n : ℝ) * (c (2 * r) / (fact (2 * r) : ℝ)) * (1 / (n : ℝ)) ^ r)).mono
      (mul_le_right (r0 r) (g_ok h.1 hc (by omega)))).congr (fun _ y => ?_)
    rw [piece_one h, piece_one h]; grind
  have all := normEv_sumTo (by decide) 9 (fun r _ => mul_nonneg'
    (by have := Noise.cast_nonneg (K := ℝ) (gN n r); grind) (r0 r)) one
  have tot : sumTo 9 (fun r => (gN n r : ℝ) / 2 ^ 160 * ((rowN n r : ℝ) / 2 ^ 40)) = (totN n : ℝ) / 2 ^ 200 := by
    rw [totN, cast_sumTo, Field.div_eq_mul_inv, ← sumTo_mul_right]
    exact sumTo_congr (fun r _ => by rw [Noise.cast_mul]; grind)
  rw [tot] at all
  exact all.congr (fun _ y => sumTo_sub _ _ _)

theorem tot_lt : ((totN 11264 : Nat) : ℝ) / 2 ^ 200 < 342 / 10 ^ 15 := by
  have a := Noise.cast_lt (K := ℝ) tot_check
  rw [Noise.cast_mul, Noise.cast_mul, two_pow_cast, cast_pow, Noise.cast_lit 10, Noise.cast_lit 342] at a
  generalize ((totN 11264 : Nat) : ℝ) = t at *
  grind

theorem shR_cut {ν : Nat → Int} (hν : Supp 𝐧 ν) (b : Nat → Bool) :
    shR ν b = shR ν (fun j => if j < 4 then b j else false) := by
  funext i
  by_cases hi : i < 11264
  · have e : vis (fun j => if j < 4 then b j else false) i = vis b i := if_pos (show i / 2816 < 4 by omega)
    rw [shR, shR, e]
  · have z : dh ν i = 0 := by
      rw [dh, hν i (by omega), Ring.intCast_zero, Semiring.zero_mul, Field.div_eq_mul_inv, Semiring.zero_mul]
    simp only [shR, z, ite_self]

end NumSAux
open NumSAux

attribute [local irreducible] totN piece in
theorem shift_main {c : Nat → ℝ} (hc : Coef c) : Ev (fun N => ∀ ν b, Adm ν → gr.E 𝐧 N (fun y =>
    (sumTo 9 (fun r => piece 𝐧 UH c 1 (2 * r) (fun i => y i - shR ν b i)) - sumTo 9 (fun r => piece 𝐧 UH c 1 (2 * r) y)) ^ 2)
      ≤ (342 / 10 ^ 15) ^ 2) := by
  have one : ∀ ν b, Adm ν → Ev (fun N => gr.E 𝐧 N (fun y =>
      (sumTo 9 (fun r => piece 𝐧 UH c 1 (2 * r) (fun i => y i - shR ν b i)) - sumTo 9 (fun r => piece 𝐧 UH c 1 (2 * r) y)) ^ 2)
        ≤ (342 / 10 ^ 15) ^ 2) := fun ν b hν => by
    have hD : sumTo 𝐧 (fun i => -shR ν b i * -shR ν b i) ≤ 11046 / 1000000 := by
      have a := shR_sq hν b
      rw [sumTo_congr (g := fun i => shR ν b i * shR ν b i) (fun i _ => by grind)]
      unfold Bh2 at a; grind
    have a := shift_gen hada_UH gr hc (fun i => -shR ν b i) hD _ tot_lt
    have e : ∀ y : Nat → ℝ, (fun i => y i + -shR ν b i) = fun i => y i - shR ν b i := fun y => by funext i; grind
    simp only [e, Nat.mul_one] at a
    exact a
  refine (ev_forall_vec 𝐧 40000 (P := fun ν N => ∀ b, (∀ j, 4 ≤ j → b j = false) → Adm ν → gr.E 𝐧 N (fun y =>
      (sumTo 9 (fun r => piece 𝐧 UH c 1 (2 * r) (fun i => y i - shR ν b i)) - sumTo 9 (fun r => piece 𝐧 UH c 1 (2 * r) y)) ^ 2)
        ≤ (342 / 10 ^ 15) ^ 2) (fun ν _ => ev_forall_pat 4 (fun b _ => ?_))).mono (fun N h ν b hν => ?_)
  · by_cases hν : Adm ν
    · exact (one ν b hν).mono (fun _ h _ => h)
    · exact ev_of_forall (fun _ h => absurd h hν)
  · rw [shR_cut hν.1.1 b]
    exact h ν hν.1 _ (fun j hj => if_neg (by omega)) hν

end Num
end Rej
