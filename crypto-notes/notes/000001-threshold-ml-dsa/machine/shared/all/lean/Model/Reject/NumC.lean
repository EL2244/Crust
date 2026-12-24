import Model.Reject.Chi
import Model.Reject.NumC2
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

namespace Num

def eH : List Nat := [
  0, 0, 7244980230892823,
  247330867701799156, 679301197943953153, 24077978893628651041188,
  7894437259468849041606288, 580091169723875962198860399, 4812799017115021881853427652,
  3772333401279146790013784957, 35478785045456191744735048041, 180711117918399566713820236236,
  106918368556114032265375451869, 10037541732110983122387540124, 283487355626342389662818633010,
  409401956355727464994161992697, 122999739672299775060169107103, 17806672114679179692494683465,
  269462002372016233181739028911, 386791527536923895276671051284, 204951879402814537795935722262,
  27788601426394178385510503434, 3236877165074602865949939532, 13999623605457554087148993174,
  1028462192494736003437048887, 11542556029879772356856426807, 37579193609859311043639951627,
  28264389321961225763103027359, 1751989273207538844645536225, 13986901505208989450915455008,
  52771551265317945979304845869, 54996397746077965640413669026, 15106031845155441941055110934,
  4432323017760850796416554126, 71190952135447028695612324885, 168475020397915867895964812062,
  206806685509666511025684025797, 155526410276630222366294738028, 67221039202755344784715385962,
  10181356489765071907988712277, 737828616053054758005204215, 7539758784594771138155920468,
  4356861758796301081330106334, 410384709169781403888722771, 18775229757543752160986998128,
  58491061180774427606455813754, 88816233350391890137726614302, 81073328668621897846192837690,
  40730741588743165720546801777, 4675748275371274233641100894, 6978848705544894097883823820,
  47539499813640024930305242242, 92755832258217695166283556664, 105602209619229251761264655835,
  76710315590954204377121552390, 30126300567509390993186165440, 1528577684630994247775047392,
  9394821598184961244976475097, 42617401466187023088631708886, 72118789859749020153792040497,
  74634977392639631639036241467, 49387673549038492576081553132, 16396118698378348961023411310,
  104360285127600238853824963, 11846507202019069812968680614, 43387910535161608842919640448]
def CHI : Nat := 4891559024488490412286009981832
def RESTN : Nat := 2662388790656460023837554393322

namespace CoefAux
def okAt (P M : List Nat) (k : Nat) : Bool :=
  Nat.ble (numN (P.getD k 0) (M.getD k 0) k * 2 ^ 120) (eH.getD k 0 * denN k) &&
    Nat.ble ((eH.getD k 0 - 1) * denN k) (numN (P.getD k 0) (M.getD k 0) k * 2 ^ 120)
def chk (P M : List Nat) : Bool := (List.range 65).all fun i => okAt P M (i + 1)
theorem chk_ok : chk GP GM = true := by decide +kernel
theorem sums_ok : 368 * 2 ^ 120 ≤ CHI * 10 ^ 8 ∧ CHI + 30 = RESTN + sumTo 30 (fun i => eH.getD (i + 1) 0) := by
  decide +kernel

attribute [local irreducible] GP GM numN denN eH CHI RESTN

theorem both {j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ 65) :
    e2 cf (2 * j) * 2 ^ 120 ≤ at' eH j ∧ ((eH.getD j 0 - 1 : Nat) : ℝ) ≤ e2 cf (2 * j) * 2 ^ 120 := by
  have c := List.all_eq_true.1 chk_ok (j - 1) (List.mem_range.2 (by omega))
  rw [show j - 1 + 1 = j by omega, okAt, Bool.and_eq_true] at c
  have a := of_ble c.1
  have b := of_ble c.2
  have p := Noise.cast_pos (K := ℝ) (denN_pos j)
  rw [Noise.cast_mul, Noise.cast_mul, cast_pow, Noise.cast_lit 2, ← e2_formula (by omega)] at a b
  unfold at'
  generalize ((eH.getD j 0 - 1 : Nat) : ℝ) = u at *
  generalize ((eH.getD j 0 : Nat) : ℝ) = w at *
  generalize e2 cf (2 * j) = x at *
  generalize (2 : ℝ) ^ 120 = t at *
  exact ⟨Noise.le_of_mul_le p (by grind), Noise.le_of_mul_le p (by grind)⟩

theorem e2_nonneg (c : Nat → ℝ) (d : Nat) : 0 ≤ e2 c d := by
  rw [e2, Field.div_eq_mul_inv]
  exact mul_nonneg' (sq_nn _) (Noise.inv_nonneg' (Noise.cast_nonneg _))

theorem even_le_all {e : Nat → ℝ} (h : ∀ d, 0 ≤ e d) (L : Nat) : sumTo L (fun j => e (2 * j)) ≤ sumTo (2 * L) e := by
  induction L with
  | zero => rw [sumTo_zero, Nat.mul_zero, sumTo_zero]; exact Std.le_refl _
  | succ L ih =>
    rw [sumTo_succ, show 2 * (L + 1) = 2 * L + 1 + 1 by omega, sumTo_succ, sumTo_succ]
    have := h (2 * L + 1); grind

theorem all_le_cut {e : Nat → ℝ} (h : ∀ d, 0 ≤ e d) {M : Nat} (h0 : ∀ d, M < d → e d = 0) (T : Nat) :
    sumTo T e ≤ sumTo (M + 1) e := by
  have a := sumTo_split T (M + 1) e
  have b := sumTo_split (M + 1) T e
  rw [sumTo_eq_zero (f := fun i => e (M + 1 + i)) (fun i _ => h0 _ (by omega)), Nat.add_comm] at b
  have c := sumTo_nonneg (n := M + 1) (f := fun i => e (T + i)) (fun i _ => h _)
  grind

theorem tot_ct (M L : Nat) : sumTo L (fun j => e2 (ct M) (2 * j)) * 2 ^ 120 ≤ (CHI : ℝ) := by
  have a := even_le_all (e2_nonneg (ct M)) L
  have b := all_le_cut (e2_nonneg (ct M)) (M := M) (fun d hd => by
    rw [e2, (cut_ct M).2 d hd, Semiring.zero_mul, Field.div_eq_mul_inv, Semiring.zero_mul]) (2 * L)
  have c := chi_le M
  have d := Noise.cast_le (K := ℝ) sums_ok.1
  rw [Noise.cast_mul, Noise.cast_mul, cast_pow, cast_pow, Noise.cast_lit 368, Noise.cast_lit 2, Noise.cast_lit 10] at d
  unfold chi at c
  have t : (0 : ℝ) < 2 ^ 120 := Noise.pow_pos' (by grind) _
  have e := mul_le_right (Std.le_of_lt t) (Std.le_trans a (Std.le_trans b c))
  generalize (2 : ℝ) ^ 120 = z at *
  grind
end CoefAux
open CoefAux

theorem cf_odd {d : Nat} (h : d % 2 = 1) : cf d = 0 := by rw [cf_eq, hm_odd h]; grind
theorem e2_even_le {j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ 65) : e2 cf (2 * j) * 2 ^ 120 ≤ at' eH j := (both h1 h2).1
theorem e2_even_ge {j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ 65) : at' eH j - 1 ≤ e2 cf (2 * j) * 2 ^ 120 := by
  refine Std.le_trans ?_ (both h1 h2).2
  have := Noise.cast_le (K := ℝ) (show eH.getD j 0 ≤ eH.getD j 0 - 1 + 1 by omega)
  rw [Noise.cast_add, Noise.cast_one] at this
  unfold at'; grind

structure Coef (c : Nat → ℝ) : Prop where
  odd : ∀ d, d % 2 = 1 → c d = 0
  le : ∀ j, j ≤ 65 → e2 c (2 * j) * 2 ^ 120 ≤ at' eH j
  tot : ∀ L, sumTo L (fun j => e2 c (2 * j)) * 2 ^ 120 ≤ (CHI : ℝ)
  rest : ∀ L, sumTo L (fun i => e2 c (2 * (31 + i))) * 2 ^ 120 ≤ (RESTN : ℝ)

attribute [local irreducible] eH CHI RESTN in
theorem coef_ct {M : Nat} (hM : 131 ≤ M) : Coef (ct M) := by
  have same : ∀ j, 1 ≤ j → j ≤ 65 → e2 (ct M) (2 * j) = e2 cf (2 * j) := fun j h1 h2 => by
    rw [e2, e2, ct, if_pos (by omega)]
  refine ⟨fun d hd => ?_, fun j hj => ?_, tot_ct M, fun L => ?_⟩
  · unfold ct; split
    · exact cf_odd hd
    · rfl
  · cases j with
    | zero =>
      rw [e2, Nat.mul_zero, (cut_ct M).1, Semiring.zero_mul, Field.div_eq_mul_inv, Semiring.zero_mul, Semiring.zero_mul]
      exact at_nonneg _ _
    | succ j => rw [same _ (by omega) hj]; exact e2_even_le (by omega) hj
  · have a := tot_ct M (30 + 1 + L)
    rw [sumTo_split, sumTo_succ'] at a
    have b : sumTo 30 (fun i => at' eH (i + 1) - 1) ≤ sumTo 30 (fun i => e2 (ct M) (2 * (i + 1)) * 2 ^ 120) :=
      sumTo_le (fun i hi => by rw [same _ (by omega) (by omega)]; exact e2_even_ge (by omega) (by omega))
    rw [sumTo_sub, sumTo_const, sumTo_mul_right, Noise.cast_lit 30] at b
    have c := congrArg (fun z : Nat => (z : ℝ)) sums_ok.2
    simp only [Noise.cast_add, cast_sumTo] at c
    rw [Noise.cast_lit 30] at c
    have z := mul_nonneg' (e2_nonneg (ct M) (2 * 0)) (Std.le_of_lt (Noise.pow_pos' (show (0 : ℝ) < 2 by grind) 120))
    unfold at' at b
    generalize (2 : ℝ) ^ 120 = t at *
    generalize sumTo 30 (fun i => ((eH.getD (i + 1) 0 : Nat) : ℝ)) = S at *
    generalize sumTo 30 (fun i => e2 (ct M) (2 * (i + 1))) = U at *
    generalize sumTo L _ = R at *
    grind

end Num
end Rej
