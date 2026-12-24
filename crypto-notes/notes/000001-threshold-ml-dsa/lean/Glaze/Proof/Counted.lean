import Glaze.Proof.NoAdvantage

/-! # Glaze: the bound with no advantage, at counts that hold the calls of honest code -/
set_option exponentiation.threshold 600
namespace Glaze.Proof
open Glaze Glaze.Terms

/-- Under the premises of `NoAdvantage` the bound is at most `2^{-65.5}` up to `Q_h = 2¹²⁰`. `Q_h` counts the calls of honest code,
so `2⁷²` attempts need far over `2⁶⁴` of them, and `2¹²⁰` leaves `2⁴⁸` for each attempt. -/
theorem noAdvantageCounted (t : Terms) (h : t.OnRows) (hm : t.m ≤ 7) (R0 : 0 ≤ t.R) (R1 : t.R ≤ 1.03) (a1 : t.prf = 0)
    (a2 : t.mlwe₆ = 0) (a3 : t.rlwe = 0) (a4 : t.mlwe₃₈ = 0) (a5 : t.grid = 0) (a6 : t.st = 0) (hq : t.Qh ≤ 2 ^ 120) :
    t.bound t.core ≤ bits 65.5 := by
  refine (bound_idle h hm R0 R1 a1 a2 a3 a4 a5 a6 (q := 2 ^ 120) (by exact_mod_cast hq)).trans (le_trans ?_ le_bits_65_5)
  rw [idleAt]; norm_num

end Glaze.Proof
