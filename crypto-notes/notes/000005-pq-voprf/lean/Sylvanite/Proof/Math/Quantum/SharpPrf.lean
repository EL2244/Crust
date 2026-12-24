import Sylvanite.Proof.Math.Quantum.SharpBase
import Sylvanite.Proof.Math.Quantum.PrfAt
/-! Pseudorandomness and password guessing in amplitude form, with separate counts. -/
open ENNReal
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Quantum Suite Suite.QPrf Model Scheme Bridge Seeding Points Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N}

namespace QPrf
variable {u : ℕ} {d : (C.suite N).ServerKey} {X : QExtractor C N (u + 1)} {M : Reg (TQ C N)}
  {α : Type} {Xk : (C.suite N).pk.Sim} {Y : PMF Xk.Z} {rs : P.MatA → PMF (C.suite N).H.RA}
  {K cc cv qL qE qV l : ℕ} [Nonempty (Fin (C.suite N).P.m)]
  (h : PrfHyp T Xk Y rs K cc cv) (hX : X.Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
  {A₁ : Rest M α} (hL : ∀ m, Lite wLite (A₁ m) qL) (hE : ∀ m, Calls (A₁ m) Srv.wEval qE)
  (hV : ∀ m, Calls (A₁ m) Srv.wValue qV) (hl : qL + 2 ^ 9 * (qE + 1) + 2 * qV ≤ l)
include h hl

/-- The chance of a search when the symbols are random. -/
theorem guess_few (two m) : guessErr (C.suite N) (64 * Consts.wideMax P) two m (qL + qE) qE qV ≤
    (if two then (l : ℝ≥0∞) / m else 1) * (2 ^ num(level))⁻¹ +
      (l + 2 ^ 43 * (u + 1) : ℕ) ^ 3 * (512 * (2 ^ num(fpBits - 1))⁻¹) := by
  obtain ⟨r, c, -, -, -, hn, -⟩ := h.key
  have s : 2 * P.nMain + P.nChk ≤ 511 := hn.slots
  have : qE * P.nMain ≤ qE * 256 := Nat.mul_le_mul_left _ (by omega)
  refine (guess_closed' (T := l) (wideMax_tiny hn.p.1) hn.l two (by
    change _ + (qE * P.nMain + 1) ≤ l; omega)).trans ?_
  gcongr; exact Nat.le_add_right ..

include hX hL hE hV

theorem sumP_steps (two m) [NeZero m] (hm : qE ≤ m) {x}
    (hs : (search T d X A₁ two m).Steps K (l + 2 ^ 43 * (u + 1)) x
      (if two then (l : ℝ≥0∞) / m else 1)) :
    rt (Ex (phase T (u + 1)) (sumP T d X A₁ two m)) ≤ rt (u + 1 : ℕ) *
      (rt (K * (x + ((if two then (l : ℝ≥0∞) / m else 1) + 1) / 2 ^ num(level))) + rekeying (u + 1) l) := by
  obtain ⟨r, c, -, -, -, hn, -⟩ := h.key
  have ht : P.keyTries = 256 := hn.tries
  rw [sumP_eq]
  exact total_at h (family_like hX two m)
    (fun ks i => (family_lite (T := T) (d := d) hX hL hE hV h.spread h.fold two m hm ks i).1)
    (by rw [afterT, ht]; exact after_le h.cpk (Nat.add_le_add_right hl _)) hs

omit hX hL hE hV in
theorem small_few {n} (hn : l ≤ n) :
    rt (Suite.QPrf.zeroErr (qL + qE + qE + 2 * qV) (Consts.wideMax P) (64 * Consts.wideMax P)) +
      openErr (3 * (qL + qE)) (P.nMain * qE) (Consts.wideMax P) ≤ n * rt n / 2 ^ num(digestBits / 2 - 6) := by
  obtain ⟨r, c, -, -, -, hk, -⟩ := h.key
  have s : 2 * P.nMain + P.nChk ≤ 511 := hk.slots
  have hw : Consts.wideMax P ≤ (2 ^ num(fpBits - 1))⁻¹ := wideMax_tiny hk.p.1
  generalize Consts.wideMax P = w at *
  have h1 : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have c (a b : ℕ) (h : a ≤ b) : (a : ℝ≥0∞) ≤ b := by exact_mod_cast h
  have z : rt (Suite.QPrf.zeroErr (qL + qE + qE + 2 * qV) w (64 * w)) ≤ n * rt n * (2 ^ num(digestBits / 2 + 8))⁻¹ := by
    refine rt_le_pow _ 536 num(fpBits - 1) num(digestBits / 2 + 8) num(fpBits - 17 - digestBits) ?_ (by norm_num) rfl
    grw [Suite.QPrf.zeroErr, c (qL + qE + qE + 2 * qV + 2) n (by omega), hw, ← cube_eq]
    calc _ ≤ 8 * (n : ℝ≥0∞) ^ 2 * (n * (3 * (2 ^ num(fpBits - 1))⁻¹) + n * (64 * (2 ^ num(fpBits - 1))⁻¹)) := by
          gcongr _ * (?_ + _); exact le_mul_of_one_le_left' h1
      _ = _ := by ring
  have n1 : P.nMain * qE ≤ n := by
    have : P.nMain * qE ≤ 256 * qE := Nat.mul_le_mul_right _ (by omega)
    omega
  have x1 : rt (2 * (P.nMain * qE : ℕ) * w) ≤ rt n * (2 ^ num(digestBits / 2 + 8))⁻¹ :=
    rt_le_pow _ 2 num(fpBits - 1) num(digestBits / 2 + 8) num(fpBits - 17 - digestBits) (by grw [c _ _ n1, hw, rt_sq]; exact le_of_eq (by ring))
      (by norm_num) rfl
  have x2 : rt (8 * ((3 * (qL + qE) : ℕ) + (P.nMain * qE : ℕ)) * w) ≤ rt n * (2 ^ num(digestBits / 2 + 8))⁻¹ :=
    rt_le_pow _ 32 num(fpBits - 1) num(digestBits / 2 + 8) num(fpBits - 17 - digestBits) (by
      grw [c _ _ n1, c (3 * (qL + qE)) (3 * n) (by omega), hw, rt_sq]
      exact le_of_eq (by push_cast; ring)) (by norm_num) rfl
  grw [openErr, z, x1, x2, c (3 * (qL + qE)) (3 * n) (by omega), div_eq_mul_inv,
    ← two_pow_inv_le (a := num(digestBits / 2 + 8)) (b := num(digestBits / 2 - 6)) 31 14 (by norm_num) rfl]
  exact le_of_eq (by push_cast; ring)

end QPrf
end Sylvanite.Final
