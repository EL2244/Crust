import Mathlib
/-! # Suites 7 and 11: the table of bounds, one entry for each row -/
namespace Rime.Estimates.Num
/-- The two orders, 1,024 and 4,096. -/
def order (high : Bool) : ℕ := if high then 4096 else 1024
/-- The entry at the chosen order. -/
def pick (high : Bool) (x : ℕ × ℕ) : ℕ := if high then x.2 else x.1
/-- The bound on the term of rejection at both orders, for each number of corrupt parties from 0 on, and 1,000 times the
bound on M/(M - 1). -/
structure Entry where (lam : List (ℕ × ℕ)) (flip : ℕ)
/-- One entry for each row, in the order of rows. -/
def tableFlags : List Entry := [
  ⟨[(333, 1481), (365, 1625), (365, 1625)], 2550⟩,
  ⟨[(228, 1007), (294, 1299), (338, 1491), (338, 1491)], 2387⟩,
  ⟨[(220, 959), (299, 1305), (361, 1578), (361, 1578)], 2228⟩,
  ⟨[(66, 285), (101, 437), (145, 629), (185, 804), (185, 804)], 2088⟩,
  ⟨[(59, 256), (96, 415), (146, 631), (198, 855), (202, 869)], 1968⟩,
  ⟨[(25, 109), (43, 189), (73, 318), (117, 507), (167, 718), (178, 767)], 1879⟩,
  ⟨[(19, 89), (35, 159), (65, 287), (117, 507), (196, 847), (295, 1268), (333, 1429)], 1795⟩,
  ⟨[(157, 687), (157, 687)], 2448⟩,
  ⟨[(153, 665), (153, 665)], 2276⟩,
  ⟨[(166, 719), (166, 719)], 2158⟩,
  ⟨[(107, 459), (141, 608), (141, 608)], 2016⟩,
  ⟨[(84, 354), (126, 535), (143, 607)], 1790⟩,
  ⟨[(43, 183), (76, 321), (118, 500), (138, 585)], 1746⟩]
end Rime.Estimates.Num
