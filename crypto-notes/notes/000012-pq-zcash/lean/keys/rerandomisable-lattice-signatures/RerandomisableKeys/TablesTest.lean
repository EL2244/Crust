import RerandomisableKeys.TablesRules
/-! On integers the rules are the shifts of Appendix B, and they give the values that signer.c prints in checks.out. -/
namespace EitherOrderSigning.ManyMessageSet.Tables
theorem floor16 (n : ℤ) : ⌊(n : ℝ) / 16⌋ = n >>> (4 : ℕ) := by
  rw [Int.shiftRight_eq_div_pow, show (16 : ℝ) = (16 : ℕ) by norm_num, Int.floor_div_natCast, Int.floor_intCast]
theorem on_integers (V a j : ℤ) (h : |a| < 2 ^ 35) : let c := ctr (V >>> (4 : ℕ)) (a >>> (4 : ℕ))
    fwdAt V a j = fwd (V >>> (4 : ℕ)) ((a - c * V) >>> (4 : ℕ)) (j + c) ∧ bwdAt V a j = bwd (V >>> (4 : ℕ)) ((a - c * V) >>> (4 : ℕ)) (j + c) := by
  have e : centre V a = ctr (V >>> (4 : ℕ)) (a >>> (4 : ℕ)) := by rw [centre, if_pos (by exact_mod_cast h), floor16, floor16]
  simp only [fwdAt, bwdAt, e, ← floor16, Int.cast_sub, Int.cast_mul, and_self]
def line (V a : ℤ) : ℤ × List ℤ × List ℤ := let c := ctr (V >>> (4 : ℕ)) (a >>> (4 : ℕ))
  (c, (List.range 19).map fun d => fwd (V >>> (4 : ℕ)) ((a - c * V) >>> (4 : ℕ)) (d - 9), (List.range 19).map fun d => bwd (V >>> (4 : ℕ)) ((a - c * V) >>> (4 : ℕ)) (d - 9))
example : line 557200000 (0) = (0,
    [256, 256, 317, 7141, 360304, 9168623, 113708701, 686854563, 2020727831, 2895490783, 2020727831, 686854563, 113708701, 9168623, 360304, 7141, 317, 256, 256],
    [0, 0, 0, 3328, 180586, 4601623, 57071970, 344743099, 1014235552, 1453294980, 1014235552, 344743099, 57071970, 4601623, 180586, 3328, 0, 0, 0]) := by decide +kernel
example : line 580000001 (-1234567890) = (-2,
    [256, 256, 269, 2561, 156397, 4998232, 75657589, 541620194, 1833687455, 2935911115, 2223041302, 796047974, 134808893, 10796763, 409172, 7577, 317, 256, 256],
    [0, 0, 0, 1029, 78242, 2508437, 37973505, 271847633, 920356978, 1473582535, 1115779938, 399549029, 67662496, 5418813, 205114, 3547, 0, 0, 0]) := by decide +kernel
example : line 610790000 (20000000003) = (33,
    [256, 256, 257, 857, 56743, 2402526, 46430740, 407856265, 1628295593, 2954487850, 2436429716, 913163017, 155548539, 12042428, 423962, 7030, 303, 256, 256],
    [0, 0, 0, 174, 28224, 1205610, 23304079, 204709365, 817267498, 1482906478, 1222883016, 458330953, 78072058, 6044032, 212537, 3272, 0, 0, 0]) := by decide +kernel
example : line 600000007 (-34359738367) = (-57,
    [256, 256, 257, 1001, 65221, 2607508, 48222334, 411037359, 1614689260, 2923274176, 2439062588, 937884087, 166206737, 13574622, 511188, 9118, 325, 256, 256],
    [0, 0, 0, 246, 32479, 1308494, 24203309, 206306007, 810438261, 1467239866, 1224204497, 470738856, 83421579, 6813065, 256317, 4320, 0, 0, 0]) := by decide +kernel
end EitherOrderSigning.ManyMessageSet.Tables
#print axioms EitherOrderSigning.ManyMessageSet.Tables.on_integers
