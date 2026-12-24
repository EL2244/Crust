import Aggregate.Outer.Statement.Opening
/-! # Round errors of the outer proof's opening for 24 systems

This module lists 24 parameter sets of the outer proof and checks them in the kernel, on exact rationals with q =
2^128 and five points. Each set meets the target 2^-142 in the lines of steps 2, 6 and 7 of the outer verifier, which
are the first points of level 0, the nonce `gm` and the opening, as tabulated in section 9 of specs/aggregate-proof-system.md. The check also holds each level's
parameters in range, puts its agreement above the Johnson bound and
puts its list bound at or above the computed one. `modLevel` and `lessQuery` remove one query from a level, for the controls in Outer/Proof/Systems/Top.lean and
More/Proof/Systems.lean. The module also counts the rounds of the opening from a level on. -/


namespace Aggregate.Iop.Levels

/-- The 24 systems checked here, in one list, each with its byte, its parameters `mu`, `sl`, `gm` and its levels. The last
twelve are the systems of the ring digest. A level lists the fold count `k`, the exponent `rate` of the code rate
2^-rate, the grinding value `gq` of the queries, the query count `t`, the agreement `A` and the list bound `L`. -/
def classes : List (ℕ × Kind) := [
  (185, ⟨20, 8, 401, [⟨6, 11, 411, 21, 772707, 538⟩, ⟨5, 15, 86, 16, 93175, 63839⟩]⟩),
  (187, ⟨20, 8, 401, [⟨6, 8, 342, 30, 265977, 522⟩, ⟨5, 13, 402, 19, 46671, 13999⟩]⟩),
  (189, ⟨22, 9, 465, [⟨6, 9, 218, 26, 1538342, 295⟩, ⟨4, 13, 89, 18, 372557, 9825⟩, ⟨4, 15, 150, 16, 46835, 18807⟩]⟩),
  (191, ⟨22, 9, 465, [⟨6, 8, 87, 30, 1076211, 289⟩, ⟨4, 10, 86, 24, 131538, 4880⟩, ⟨4, 14, 151, 17, 33099, 15048⟩]⟩),
  (231, ⟨20, 9, 465, [⟨6, 11, 411, 21, 772707, 538⟩, ⟨5, 15, 86, 16, 93175, 63839⟩]⟩),
  (233, ⟨20, 9, 465, [⟨6, 8, 342, 30, 265977, 522⟩, ⟨5, 13, 402, 19, 46671, 13999⟩]⟩),
  (235, ⟨22, 9, 465, [⟨6, 9, 218, 26, 1538342, 295⟩, ⟨4, 12, 86, 20, 263266, 8072⟩, ⟨4, 16, 150, 15, 66283, 23074⟩]⟩),
  (237, ⟨22, 9, 465, [⟨6, 8, 87, 30, 1076211, 289⟩, ⟨4, 10, 86, 24, 131538, 4880⟩, ⟨4, 13, 402, 19, 23335, 36850⟩]⟩),
  (247, ⟨20, 9, 465, [⟨6, 11, 214, 22, 774219, 513⟩, ⟨5, 16, 86, 15, 131818, 71481⟩]⟩),
  (249, ⟨20, 9, 465, [⟨6, 9, 213, 27, 379079, 489⟩, ⟨5, 14, 87, 17, 65870, 53729⟩]⟩),
  (251, ⟨22, 10, 18, [⟨6, 9, 218, 26, 1538342, 295⟩, ⟨4, 13, 89, 18, 372557, 9825⟩, ⟨4, 16, 150, 15, 66283, 23074⟩]⟩),
  (253, ⟨22, 10, 18, [⟨6, 8, 87, 30, 1076211, 289⟩, ⟨4, 10, 86, 24, 131538, 4880⟩, ⟨4, 14, 151, 17, 33099, 15048⟩]⟩),
  (17, ⟨20, 8, 401, [⟨6, 11, 411, 21, 772707, 538⟩, ⟨5, 15, 86, 16, 93175, 63839⟩]⟩),
  (19, ⟨20, 8, 401, [⟨6, 8, 342, 30, 265977, 522⟩, ⟨5, 13, 402, 19, 46671, 13999⟩]⟩),
  (21, ⟨22, 9, 465, [⟨6, 9, 218, 26, 1538342, 295⟩, ⟨4, 13, 89, 18, 372557, 9825⟩, ⟨4, 15, 150, 16, 46835, 18807⟩]⟩),
  (23, ⟨22, 9, 465, [⟨6, 8, 87, 30, 1076211, 289⟩, ⟨4, 10, 86, 24, 131538, 4880⟩, ⟨4, 14, 151, 17, 33099, 15048⟩]⟩),
  (113, ⟨20, 8, 401, [⟨6, 11, 411, 21, 772707, 538⟩, ⟨5, 15, 86, 16, 93175, 63839⟩]⟩),
  (115, ⟨20, 8, 401, [⟨6, 8, 342, 30, 265977, 522⟩, ⟨5, 13, 402, 19, 46671, 13999⟩]⟩),
  (117, ⟨22, 9, 465, [⟨6, 9, 218, 26, 1538342, 295⟩, ⟨4, 12, 86, 20, 263266, 8072⟩, ⟨4, 16, 150, 15, 66283, 23074⟩]⟩),
  (119, ⟨22, 9, 465, [⟨6, 8, 87, 30, 1076211, 289⟩, ⟨4, 10, 86, 24, 131538, 4880⟩, ⟨4, 13, 402, 19, 23335, 36850⟩]⟩),
  (25, ⟨20, 9, 465, [⟨6, 11, 214, 22, 774219, 513⟩, ⟨5, 16, 86, 15, 131818, 71481⟩]⟩),
  (27, ⟨20, 9, 465, [⟨6, 9, 213, 27, 379079, 489⟩, ⟨5, 14, 87, 17, 65870, 53729⟩]⟩),
  (121, ⟨22, 10, 18, [⟨6, 9, 218, 26, 1538342, 295⟩, ⟨4, 13, 89, 18, 372557, 9825⟩, ⟨4, 16, 150, 15, 66283, 23074⟩]⟩),
  (123, ⟨22, 10, 18, [⟨6, 8, 87, 30, 1076211, 289⟩, ⟨4, 10, 86, 24, 131538, 4880⟩, ⟨4, 14, 151, 17, 33099, 15048⟩]⟩)]

/-- The statement that a system meets the bound `κ` at field size `q` with `nz` points. It claims that the line of the
nonce `gm` in step 6 is at most `κ`, and that the levels pass `levelsOk`. That check holds each level's parameters in
range, puts its agreement above the Johnson bound and its `L` at or above the list bound, and bounds each of its lines
by `κ`. It also bounds the line of a final round, 2/q times the pass chance of 15 bits, by `κ`. -/
def ClassOk (q nz : ℕ) (κ : ℚ) (kd : Kind) : Prop := gmLine q kd ≤ κ ∧ levelsOk q nz κ kd.mu kd.levels

theorem pow1 : powG 1 = 14 := by decide +kernel
theorem pow2 : powG 2 = 15 := by decide +kernel
theorem pow4 : powG 4 = 16 := by decide +kernel

/-- The binomial coefficient C(n, 2), written as `n * (n - 1) / 2`. The kernel can evaluate this form at large `n`, such
as 2^25, where `Nat.choose` is too slow. -/
def c2 (n : ℕ) : ℕ := n * (n - 1) / 2

/-- The error of a round of points for a code of length `N`, degree bound `D`, list size `L`, `nz` points and `c` folds
left after the coming one. It is ((q^2 L)^3 r^nz) / ((3q/2)(3q/2 - 1)(3q/2 - max(q, C(N, 2)))) + C(L, 2) C(nz, 2)
r^(nz - 2), with r = `rho q D (2 ^ c)`. It equals `pointsLine`, with C(n, 2) computed by `c2`. -/
def pointsF (q N D L nz c : ℕ) : ℚ :=
  ((q : ℚ) ^ 2 * L) ^ 3 * rho q D (2 ^ c) ^ nz /
    (((3 * q / 2 : ℕ) : ℚ) * (((3 * q / 2 : ℕ) : ℚ) - 1) * (((3 * q / 2 : ℕ) : ℚ) - (max q (c2 N) : ℕ))) +
  (c2 L : ℚ) * (c2 nz : ℚ) * rho q D (2 ^ c) ^ (nz - 2)

theorem pointsLine_eq : pointsLine = pointsF := by
  funext q N D L nz c; simp only [pointsLine, pointsF, eD, eN, bigK, c2, Nat.choose_two_right]

theorem bigK_eq : bigK = fun q N => max q (c2 N) := by
  funext q N; simp only [bigK, c2, Nat.choose_two_right]

/-- The error of a fold at level `l`, whose table has `n` variables, when `c` folds of the level remain after it. It is
(2q + floor(3q/2) + L) / q^2, plus `pointsF` for the next points with `c - 1` folds left when `c` is not 0, all times
`pass g`. Here `g` is the grinding value of each fold, and the code has length 2^(n + rate) and degree bound 2^n - 1 +
k. -/
def foldAt (q nz n : ℕ) (l : Lv) (g c : ℕ) : ℚ :=
  (((2 * q + 3 * q / 2 + l.L : ℕ) : ℚ) / (q : ℚ) ^ 2 +
    if c = 0 then 0 else pointsF q (2 ^ (n + l.rate)) (2 ^ n - 1 + l.k) l.L nz (c - 1)) * pass g

/-- The error of the first points of level `l`, whose table has `n` variables. It is `pointsF` for a code of length 2^(n +
rate) and degree bound 2^n - 1 + k, with `k - 1` folds left. No nonce precedes this round. -/
def firstAt (q nz n : ℕ) (l : Lv) : ℚ := pointsF q (2 ^ (n + l.rate)) (2 ^ n - 1 + l.k) l.L nz (l.k - 1)

/-- The error of the round of queries at level `l`, whose table has `n` variables. It is ((A + k - 2) / 2^(n + rate))^t +
1/q, times the pass chance `pass l.gq` of the level's nonce. -/
def indexAt (q n : ℕ) (l : Lv) : ℚ :=
  ((((l.A + l.k - 2 : ℕ) : ℚ) / ((2 ^ (n + l.rate) : ℕ) : ℚ)) ^ l.t + 1 / q) * pass l.gq

/-- The list of error lines of level `l`: its first points, a merge at `pass (powG 1) / q`, its round of queries, then its
`k` folds with 0 to k - 1 folds left. Each fold uses `g` bits of grinding. At `g` = 16 this list equals `Lv.lines`, by
`lines_eq`. -/
def linesG (q nz n : ℕ) (l : Lv) (g : ℕ) : List ℚ :=
  [firstAt q nz n l, pass (powG 1) / q, indexAt q n l] ++ (List.range l.k).map (foldAt q nz n l g)

theorem lines_eq (q nz n : ℕ) (l : Lv) : l.lines q nz n = linesG q nz n l 16 := by
  simp only [Lv.lines, linesG, firstAt, indexAt, pointsLine_eq, pow4]
  rfl

/-- A Boolean test that level `l`, whose table has `n` variables, is admissible and meets `κ`, with `g` bits of grinding a
fold. With N = 2^(n + rate) and D = 2^n - 1 + k, it requires 1 <= k <= 2^n, n + rate <= 27, a valid grinding value
`gq`, N D < (A - 1)^2, A + k <= N, `listBound N D A` <= L and max(q, C(N, 2)) < 3q/2. It also requires every line of
`linesG` to be at most `κ`, and at `g` = 16 it is equivalent to `Lv.Ok`. -/
def okB (q nz n : ℕ) (κ : ℚ) (l : Lv) (g : ℕ) : Bool :=
  let N := 2 ^ (n + l.rate)
  let D := 2 ^ n - 1 + l.k
  decide (1 ≤ l.k) && decide (l.k ≤ 2 ^ n) && decide (n + l.rate ≤ 27) && decide (l.gq % 64 ≤ 56) &&
    decide (l.gq / 64 < 8) && decide (N * D < (l.A - 1) ^ 2) && decide (l.A + l.k ≤ N) &&
    decide (listBound N D l.A ≤ l.L) && decide (max q (c2 N) < 3 * q / 2) &&
    (linesG q nz n l g).all fun x => decide (x ≤ κ)

theorem ok_iff (q nz n : ℕ) (κ : ℚ) (l : Lv) : l.Ok q nz n κ ↔ okB q nz n κ l 16 = true := by
  simp only [okB, Lv.Ok, lines_eq, bigK_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc]

/-- A Boolean test that a list of levels meets `κ`, starting from `b` variables, with `g` bits of grinding a fold. Each
level needs k <= b and `okB` at n = b - k, and the rest is tested from b - k. When no level is left, it requires the
error of a last round, 2/q times `pass 15`, to be at most `κ`. -/
def levelsB (q nz : ℕ) (κ : ℚ) (g : ℕ) : ℕ → List Lv → Bool
  | _, [] => decide (2 / (q : ℚ) * pass 15 ≤ κ)
  | b, l :: rest => decide (l.k ≤ b) && okB q nz (b - l.k) κ l g && levelsB q nz κ g (b - l.k) rest

theorem levels_iff (q nz : ℕ) (κ : ℚ) : ∀ (b : ℕ) (ls : List Lv),
    levelsOk q nz κ b ls ↔ levelsB q nz κ 16 b ls = true
  | _, [] => by simp [levelsOk, levelsB, pow2]
  | b, l :: rest => by
      simp only [levelsOk, levelsB, Bool.and_eq_true, decide_eq_true_eq, ok_iff, levels_iff q nz κ _ rest,
        and_assoc]

/-- A Boolean test that a parameter set meets `κ`, with `g` bits of grinding a fold. It requires the line of the round of
`gm` to be at most `κ`, and `levelsB` to hold on the set's levels from `mu` variables. At `g` = 16 it is equivalent to
`ClassOk`, by `class_iff`. -/
def classB (q nz : ℕ) (κ : ℚ) (g : ℕ) (kd : Kind) : Bool :=
  decide (gmLine q kd ≤ κ) && levelsB q nz κ g kd.mu kd.levels

theorem class_iff (q nz : ℕ) (κ : ℚ) (kd : Kind) : ClassOk q nz κ kd ↔ classB q nz κ 16 kd = true := by
  simp only [ClassOk, classB, Bool.and_eq_true, decide_eq_true_eq, levels_iff]

/-- The target error of each round after its nonce, 2^-142. -/
def target : ℚ := 1 / 2 ^ 142

theorem classes_ok_b : classes.all (fun c => classB (2 ^ 128) 5 target 16 c.2) = true := by
  decide +kernel

theorem classes_ok : ∀ c ∈ classes, ClassOk (2 ^ 128) 5 target c.2 := by
  intro c hc
  rw [class_iff]
  exact List.all_eq_true.1 classes_ok_b c hc

instance (q nz : ℕ) (κ : ℚ) (kd : Kind) : Decidable (ClassOk q nz κ kd) :=
  decidable_of_iff _ (class_iff q nz κ kd).symm

/-- The parameter set `kd` with the level at position `i` of its list replaced by its image under `g`. All other fields
and levels stay unchanged, and an index past the end changes nothing. -/
def modLevel (kd : Kind) (i : ℕ) (g : Lv → Lv) : Kind := { kd with levels := kd.levels.modify i g }

/-- The level `l` with one query less: its count `t` becomes `t - 1`. The other parameters of the level stay unchanged. -/
def lessQuery (l : Lv) : Lv := { l with t := l.t - 1 }

/-- `openRounds` counts the rounds of the opening from a level on, given the number of variables before that level, and
gives 0 for an empty list of levels. A level with `k` at least 1 contributes 2 k rounds: k folds, k - 1 merges and the
round of its queries. A level that is not last adds one round for the next level's first points, and the last level
adds one final round for each variable left after its folds. -/
def openRounds : ℕ → List Lv → ℕ
  | _, [] => 0
  | before, [l] => 2 * (l.k - 1) + 1 + 1 + (before - l.k)
  | before, l :: l' :: rest => 2 * (l.k - 1) + 1 + 2 + openRounds (before - l.k) (l' :: rest)

end Aggregate.Iop.Levels
