import Graupel.Statement.Lock
/-! # Graupel with tokens: the test on a returned token, and how often a guess passes it

A crew is the set of
parties that evaluate and sign on a batch, and T is its size here. In forms 1 and 3 (Graupel/Turns/Whole/Statement/Protocol) each
member of the crew adds a fresh token to its share of the lock, at places of its own. The coordinator returns the sums x
at these places, and the member sends its response only if the score of x - tk is at most a bound. This file gives the
rows (places and bound for each size of the crew) and the score. It claims that a value x which does not depend on the
token passes with chance 2 ^ -192 at most.

The figure is for one reply to one member on one attempt, and it is not the level of the scheme. By a union bound k
replies pass with k 2 ^ -192. This is 2 ^ -132 for 2 ^ 60 attempts with one reply each, 2 ^ -125 if each of 128 members
counts, and 2 ^ -64 for 2 ^ 128 replies.

The claims are counts, and they give one side of the test. They do not say that an honest reply passes. They read no protocol, and they do
not say that the token is uniform, hidden or tested once in a run. They do not cover the other two numbers of a row (the
bits for w and the guard on z), nor form 0, whose lock carries unlock strings and no token. -/
namespace Graupel.Turns
open Finset Common

/-- The rows. An entry holds the size of the crew, the places of a token and the bound. The claims of this file do not fix these numbers: each bound can rise by 1 or more, and it can
fall by much more. -/
def rows : List (ℕ × ℕ × ℕ) := [
  (2, 37, 1383), (3, 39, 1447), (4, 41, 1503), (5, 42, 1533), (6, 43, 1568), (7, 44, 1583),
  (8, 45, 1617), (9, 46, 1632), (10, 47, 1664), (11, 48, 1695), (12, 49, 1720), (13, 49, 1711),
  (14, 50, 1742), (15, 50, 1736), (16, 51, 1764), (17, 52, 1782), (18, 52, 1783), (19, 53, 1800),
  (20, 53, 1809), (21, 54, 1833), (22, 54, 1838), (23, 55, 1858), (24, 55, 1863), (25, 56, 1877),
  (26, 56, 1879), (27, 56, 1876), (28, 57, 1897), (29, 57, 1896), (30, 58, 1927), (31, 58, 1929),
  (32, 58, 1928), (33, 59, 1946), (34, 59, 1945), (35, 59, 1948), (36, 60, 1970), (37, 60, 1960),
  (38, 60, 1967), (39, 61, 1988), (40, 61, 1996), (41, 61, 1989), (42, 62, 2017), (43, 62, 2015),
  (44, 62, 2017), (45, 63, 2037), (46, 63, 2034), (47, 63, 2035), (48, 64, 2061), (49, 64, 2053),
  (50, 64, 2062), (51, 64, 2051), (52, 65, 2080), (53, 65, 2074), (54, 65, 2078), (55, 66, 2099),
  (56, 66, 2106), (57, 66, 2096), (58, 66, 2094), (59, 67, 2128), (60, 67, 2129), (61, 67, 2136),
  (62, 67, 2131), (63, 68, 2145), (64, 68, 2150), (65, 68, 2142), (66, 68, 2143), (67, 69, 2161),
  (68, 69, 2164), (69, 69, 2167), (70, 69, 2167), (71, 70, 2189), (72, 70, 2196), (73, 70, 2196),
  (74, 70, 2184), (75, 71, 2208), (76, 71, 2207), (77, 71, 2205), (78, 71, 2207), (79, 72, 2231),
  (80, 72, 2231), (81, 72, 2225), (82, 72, 2229), (83, 72, 2237), (84, 73, 2257), (85, 73, 2257),
  (86, 73, 2263), (87, 73, 2254), (88, 73, 2256), (89, 74, 2266), (90, 74, 2273), (91, 74, 2276),
  (92, 74, 2272), (93, 75, 2297), (94, 75, 2296), (95, 75, 2302), (96, 75, 2309), (97, 75, 2304),
  (98, 76, 2317), (99, 76, 2314), (100, 76, 2318), (101, 76, 2315), (102, 76, 2316), (103, 77, 2340),
  (104, 77, 2339), (105, 77, 2341), (106, 77, 2337), (107, 77, 2337), (108, 78, 2364), (109, 78, 2361),
  (110, 78, 2365), (111, 78, 2360), (112, 78, 2364), (113, 78, 2357), (114, 79, 2378), (115, 79, 2378),
  (116, 79, 2377), (117, 79, 2378), (118, 79, 2386), (119, 80, 2405), (120, 80, 2413), (121, 80, 2410),
  (122, 80, 2407), (123, 80, 2402), (124, 81, 2424), (125, 81, 2415), (126, 81, 2422), (127, 81, 2428),
  (128, 81, 2430)]
/-- The number of places of a token in a crew of T members. It is 0 outside the table, for T < 2 or T > 128. -/
def places (T : ℕ) : ℕ := ((rows.lookup T).getD (0, 0)).1
/-- The largest score that passes the test in a crew of T members. It is 0 outside the table, where a token is empty and
its score is 0. So the bare comparison of score and bound passes each reply there, and a game must limit T. -/
def bound (T : ℕ) : ℕ := ((rows.lookup T).getD (0, 0)).2
/-- A token, or a reply, has one value modulo 128 at each place. The type stands for the member's check on the length
and form of a reply. A shorter reply passes more often, and an empty one has the score 0. -/
abbrev Token (T : ℕ) := Fin (places T) → ZMod 128
/-- The number of places of the lock: those of each member, and twelve that no member owns. -/
def lockLength (T : ℕ) : ℕ := places T * T + 12

/-- A value modulo 128, centred in [-64, 63]. -/
def centred (d : ZMod 128) : ℤ := if d.val < 64 then d.val else d.val - 128
/-- The score of one value, ⌊(32 d - T) ^ 2 / (10 T)⌋ for the centred value d. A member sends seven of eleven bits, and
each of the T roundings adds 1 / 2 to 16 d in the mean, so the centre is T / 32. The variance of d grows with T, and the
divisor 10 T scales it. -/
def placeScore (T : ℕ) (d : ZMod 128) : ℕ := (32 * centred d - T).natAbs ^ 2 / (10 * T)
/-- The score of a vector is the sum of the scores of its values. -/
def score {n : ℕ} (T : ℕ) (d : Fin n → ZMod 128) : ℕ := ∑ k, placeScore T (d k)
/-- The number of vectors on n places whose score in a crew of T members is at most b. There are 128 ^ n vectors. -/
def passing (T n b : ℕ) : ℕ := #{d : Fin n → ZMod 128 | score T d ≤ b}
/-- The member's test on a reply x, in a form that refuses each reply outside the table. -/
def Accepted (T : ℕ) (x tk : Token T) : Prop := 2 ≤ T ∧ T ≤ 128 ∧ score T (x - tk) ≤ bound T

/-- On each row at most a share 2 ^ -192 of all vectors pass. Equivalently, for each fixed x, a uniform token passes the
test on x - tk with chance 2 ^ -192 at most. -/
def Guess : Prop := ∀ T, 2 ≤ T → T ≤ 128 →
  passing T (places T) (bound T) * 2 ^ 192 ≤ 128 ^ places T ∧
  ∀ x : Token T, (unif (Token T)).toOuterMeasure {tk | score T (x - tk) ≤ bound T} ≤ 1 / 2 ^ 192
/-- The same bound for each T, where the test itself limits the size of the crew. -/
def Guarded : Prop := ∀ T (x : Token T), (unif (Token T)).toOuterMeasure {tk | Accepted T x tk} ≤ 1 / 2 ^ 192
/-- The lock has at most 10,380 places, which take 41 lines of 256, and it is never longer than the lock with unlock
strings for the same number of parties. -/
def Length : Prop := ∀ T, 2 ≤ T → T ≤ 128 → lockLength T ≤ 10380 ∧ lockLength T ≤ lockPlaces T
/-- The coordinator takes an attempt as passed if the score of the twelve places that no member owns is at most 800. A
uniform vector on twelve places has such a score with chance under 2 ^ -23 on each row, and under 2 ^ -46 in crews of up
to nine. The figure is for members that follow the protocol, since a member that sees the other shares first can set
these sums. No claim on forgery rests on this test. -/
def EmptyPlaces : Prop := ∀ T, 2 ≤ T → T ≤ 128 →
  passing T 12 800 * 2 ^ 23 < 128 ^ 12 ∧ (T ≤ 9 → passing T 12 800 * 2 ^ 46 < 128 ^ 12)
/-- Twelve values of the score, for crews of 9 and of 17, as a check. -/
def CheckValues : Prop :=
  ([-64, -1, 0, 1, 2, 63] : List (ZMod 128)).map (placeScore 9) = [47013, 18, 0, 5, 33, 44756] ∧
  ([-64, -1, 0, 1, 2, 63] : List (ZMod 128)).map (placeScore 17) = [25083, 14, 1, 1, 12, 23505]
end Graupel.Turns
