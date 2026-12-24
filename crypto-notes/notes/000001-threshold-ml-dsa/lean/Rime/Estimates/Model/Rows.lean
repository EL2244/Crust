import Rime.Estimates.Model.Functions
/-! # Suites 7 and 11: the rows

The fields are T, N, the law of a piece, K, V, hid, lnMZ, nom, tilt, off and nb, then ve1, ve2, wout, win and the own
estimate (vo1, vo2, wown). The eight rows of suite 11 above five parties are not listed. -/
namespace Rime.Estimates
/-- The seven rows of suite 7: Gaussian pieces with estimates, up to 7 of 10. -/
def estimateRows : List Row := [
  ⟨⟨3, 5, .gauss 47899 1990, 10, 150200000, 21618, 172340000000, 456400000, 34, -41025384416, 9⟩,
    213, 144, 133067, 50051, none⟩,
  ⟨⟨4, 5, .gauss 25508 1075, 20, 121200000, 22520, 16848000000, 47900000, 34, -40745720020, 7⟩,
    0, 0, 0, 0, some (213, 143, 53469)⟩,
  ⟨⟨4, 7, .gauss 44065 1852, 25, 123700000, 22741, 679210000000, 2078000000, 32, -38770903018, 10⟩,
    440, 296, 163119, 48241, none⟩,
  ⟨⟨5, 7, .gauss 48629 2033, 66, 104700000, 23482, 157310000000, 504200000, 32, -38805325196, 9⟩,
    329, 222, 91275, 22856, some (593, 399, 76219)⟩,
  ⟨⟨5, 9, .gauss 38449 1617, 90, 106800000, 23705, 17469000000000, 59520000000, 30, -36780326544, 12⟩,
    782, 526, 559622, 122797, none⟩,
  ⟨⟨6, 9, .gauss 43013 1796, 274, 93100000, 24334, 652380000000, 2312000000, 30, -36579223665, 10⟩,
    461, 306, 158927, 55407, none⟩,
  ⟨⟨7, 10, .gauss 40010 1685, 480, 83200000, 24931, 624740000000, 2350000000, 30, -36937000000, 10⟩,
    592, 398, 126882, 31682, some (1372, 923, 82055)⟩]
/-- The six rows of suite 11 with N ≤ 5, which are those of suite 2 with N > T: stock pieces and no estimates. -/
def stockRows : List Row := [
  ⟨⟨2, 3, .uniform, 6, 225500000, 21498, 30320000000, 98850000, 32, -31857919919, 6⟩, 0, 0, 0, 0, none⟩,
  ⟨⟨2, 4, .uniform, 7, 228200000, 21623, 33810000000, 118700000, 32, -32546188428, 7⟩, 0, 0, 0, 0, none⟩,
  ⟨⟨2, 5, .uniform, 8, 230900000, 21748, 36810000000, 138400000, 32, -32667521254, 7⟩, 0, 0, 0, 0, none⟩,
  ⟨⟨3, 4, .uniform, 18, 166900000, 22748, 29300000000, 118700000, 32, -32387274638, 7⟩, 0, 0, 0, 0, none⟩,
  ⟨⟨3, 5, .uniform, 28, 170700000, 22997, 321900000000, 1503000000, 30, -30623116821, 9⟩, 0, 0, 0, 0, none⟩,
  ⟨⟨4, 5, .uniform, 78, 133900000, 23621, 29160000000, 144200000, 32, -31197568697, 7⟩, 0, 0, 0, 0, none⟩]
/-- The 13 rows of the claims. Inside this namespace the list hides that of the masked form. -/
def rows : List Row := estimateRows ++ stockRows
end Rime.Estimates
