import GyreHelped.Proof.Layer.Closed
/-! # The signing layer's bound at the design's numbers

`Layer.Unforgeable` bounds a forger's chance by that of a forger of the stock signer, three terms of decision MLWE for each
hand-off (one of them subtracted), one term for the matrix for each hand-off, `n/2^299` and `Q/|F|`. This file evaluates
the terms beside the stock signer's at the design's numbers: a lock field of `q^11` elements, as the design's `𝔽_{q^11}`,
at most `2^e` hand-offs and at most `2^64` calls of `G`. If the advantage of each of the bound's named distinguishers is at
most `2^-k` in absolute value (the premise is on these written programs, `Online.lieTest` and `prep.test` for each
hand-off, as `Common.Hardness` reads a term, and not on all distinguishers) and the matrix term is at most `2^-r`, the forger's chance exceeds the stock forger's by at most

  `3 · 2^e / 2^k + 2^e / 2^r + 2^e / 2^299 + 2^-188`  (`layer_bits`).

Since `q^11 > 2^252`, the calls of `G` cost `2^64/q^11 < 2^-188`. The same bound holds with ML-DSA-65's own MLWE instance in
place of the masks' (`layer_bits65`), for the distinguishers that add a fresh widening to their sample. The matrix term's mean
over a uniform matrix is under `2^-394` (`Gyre.Online.small'`); for a fixed ExpandA, `r` is a premise on that function. The
reduction asks the stock signer for at most one signature for each hand-off (`Layer.Asks`), so at most `2^e`.

**Two readings of the MLWE terms.** The count of terms is the same, `3n`; what differs is the problem that each term is read
against, and so the margin to quote. A signature takes about `1/0.181 = 5.5` hand-offs at the measured rate of acceptance,
so `2^64` signatures take about `2^66.5` hand-offs, and `3n` is about `2^68` (at `n = 2^64` hand-offs it is `2^65.6`).
* *The masks' own instance* (`layer_bits`, rung 3 of security/ladder.md). The masks are wider than the key, and section 2 of proofs/gyre.md prices this instance
  at 75 to 88 bits above ML-DSA-65's own (estimated, by a published estimator). So the terms
  stay 7 to 20 bits under one term of ML-DSA-65's own instance at `2^64` signatures (in core-SVP near `2^-201` against `2^-181`; estimated), and the loss of 68 bits is covered.
* *ML-DSA-65's own instance* (`layer_bits65`, rung 2). Each term is one of the key's own instance. Nothing covers the count
  here: at about 182 bits for that instance (the primal attack in Table 2 of security/margins.md), the terms leave about `182 - 68 = 114` bits at `2^64`
  signatures (estimated).

Both readings are of one proved bound. The second, about 114 bits in core-SVP at `2^64` signatures,
rests on ML-DSA-65's own instance alone; the first holds beside the further assumption on the masks' instance, and is quoted
only with that assumption named.

**The stock signer.** The bound's stock forger faces a signer with `L ≥ 6` passes, and the claims hold for every such `L`.
FIPS 204's signer has `L ≥ 814`, which is the instance to quote. The stock game shows `t` whole, with `t₀`; the step that
removes `t₀` (`Common.LowBits`) is not composed here. -/
noncomputable section
namespace GyreHelped.Witness
open Classical Finset Common Common.Regularity
open GyreHelped.Layer (LockField Forger game toOnline)
open scoped BigOperators

/-- Three signed terms for each of `n` steps, each at most `ε` in absolute value, add up to at most `n · 3ε`. -/
theorem sum_three_le (n : ℕ) (x y z : ℕ → ℝ) (ε : ℝ) (h : ∀ τ < n, |x τ| ≤ ε ∧ |y τ| ≤ ε ∧ |z τ| ≤ ε) :
    ∑ τ ∈ range n, (x τ - y τ + z τ) ≤ n * (3 * ε) := by
  calc ∑ τ ∈ range n, (x τ - y τ + z τ) ≤ ∑ _τ ∈ range n, 3 * ε := sum_le_sum fun τ hτ => by
        obtain ⟨hx, hy, hz⟩ := h τ (mem_range.1 hτ)
        have := abs_le.1 hx; have := abs_le.1 hy; have := abs_le.1 hz; linarith
    _ = n * (3 * ε) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- `2^252 < q^11`: a field of `q^11` elements has more than `2^252`. -/
theorem two_pow_lt_q11 : (2 : ℝ) ^ 252 < (q : ℝ) ^ 11 := by norm_num [q]

/-- At most `2^64` calls of `G` into a field of `q^11` elements cost less than `2^-188`. -/
theorem guesses_le (lock : LockField) (hF : Fintype.card lock.F = q ^ 11) (Q : ℕ) (hQ : Q ≤ 2 ^ 64) :
    (Q : ℝ) / Fintype.card lock.F ≤ 1 / 2 ^ 188 := by
  have hQ' : (Q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hQ
  rw [hF, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have := two_pow_lt_q11
  nlinarith

/-- `n` matrix terms, each at most `2^-r`, with `n ≤ 2^e`. -/
theorem matrix_le (n e r : ℕ) (hn : n ≤ 2 ^ e) (E : ℝ) (hE : E ≤ 1 / 2 ^ r) : (n : ℝ) * E ≤ 2 ^ e / 2 ^ r := by
  have hn' : (n : ℝ) ≤ 2 ^ e := by exact_mod_cast hn
  rcases le_or_gt E 0 with h | h
  · have : (n : ℝ) * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    have : (0 : ℝ) ≤ 2 ^ e / 2 ^ r := by positivity
    linarith
  · calc (n : ℝ) * E ≤ 2 ^ e * E := mul_le_mul_of_nonneg_right hn' h.le
      _ ≤ 2 ^ e * (1 / 2 ^ r) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ = 2 ^ e / 2 ^ r := by ring

/-- The terms beside the stock forger's, for either instance. -/
theorem rest_le (n e k : ℕ) (hn : n ≤ 2 ^ e) (s : ℝ) (hs : s ≤ n * (3 * (1 / 2 ^ k))) : s ≤ 3 * 2 ^ e / 2 ^ k := by
  have hn' : (n : ℝ) ≤ 2 ^ e := by exact_mod_cast hn
  have : (n : ℝ) * (3 * (1 / 2 ^ k)) ≤ 2 ^ e * (3 * (1 / 2 ^ k)) := mul_le_mul_of_nonneg_right hn' (by positivity)
  calc s ≤ 2 ^ e * (3 * (1 / 2 ^ k)) := hs.trans this
    _ = 3 * 2 ^ e / 2 ^ k := by ring

/-- **The layer's bound at the design's numbers, on the masks' own instance.** For `N < q` holders, a lock field of `q^11` elements, a forger
that makes at most `2^e` hand-offs and `2^64` calls of `G`, the bound's three distinguishers of each hand-off with advantages
against MLWE at the masks' distribution at most `2^-k` in absolute value, and a matrix term at most `2^-r`, the forger wins at most `3 · 2^e / 2^k + 2^e / 2^r + 2^e / 2^299 + 2^-188`
more often than the forger of the stock signer. -/
theorem layer_bits (H : Bytes → Out) (expandA : Rho → Mat) (lock : LockField) (hF : Fintype.card lock.F = q ^ 11)
    (N T n Q L e k r : ℕ) (B : Forger H expandA lock N) (hB : B.Bounds n Q) (hN : N < q) (hL : 6 ≤ L)
    (hn : n ≤ 2 ^ e) (hQ : Q ≤ 2 ^ 64)
    (hk : ∀ τ < n,
      |(World.plain H expandA).mlwe maskKey (Online.lieTest H expandA true (toOnline H expandA T B) τ)| ≤ 1 / 2 ^ k ∧
      |(World.plain H expandA).mlwe maskKey (Online.lieTest H expandA false (toOnline H expandA T B) τ)| ≤ 1 / 2 ^ k ∧
      |(World.plain H expandA).mlwe maskKey
        (prep.test H expandA L (Online.toWrapped H expandA (toOnline H expandA T B)) τ)| ≤ 1 / 2 ^ k)
    (hr : 𝔼 rho, min 1 (7 / 4 * fine (expandA rho)) ≤ 1 / 2 ^ r) :
    (World.plain H expandA).Pr (game H expandA T B) ≤
      (World.plain H expandA).euf65 true L
        (prep.toStock H expandA L (Online.toWrapped H expandA (toOnline H expandA T B))) +
      3 * 2 ^ e / 2 ^ k + 2 ^ e / 2 ^ r + 2 ^ e / 2 ^ 299 + 1 / 2 ^ 188 := by
  have h := Layer.unforgeable H expandA lock N T n Q L B hB hN hL
  dsimp only at h
  have hs : ∑ τ ∈ range n, ((World.plain H expandA).mlwe maskKey (Online.lieTest H expandA true (toOnline H expandA T B) τ) -
      (World.plain H expandA).mlwe maskKey (Online.lieTest H expandA false (toOnline H expandA T B) τ) +
      (World.plain H expandA).mlwe maskKey
        (prep.test H expandA L (Online.toWrapped H expandA (toOnline H expandA T B)) τ)) ≤ 3 * 2 ^ e / 2 ^ k :=
    rest_le n e k hn _ (sum_three_le n _ _ _ _ hk)
  have hm := matrix_le n e r hn _ hr
  have hg := guesses_le lock hF Q hQ
  have hd : (n : ℝ) / 2 ^ 299 ≤ 2 ^ e / 2 ^ 299 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  linarith

/-- **The layer's bound at the design's numbers, on ML-DSA-65's own instance** (rung 2): the same, with each MLWE term one of
ML-DSA-65's own instance for the bound's distinguisher with a fresh widening added, at advantages at most `2^-k` in absolute value. -/
theorem layer_bits65 (H : Bytes → Out) (expandA : Rho → Mat) (lock : LockField) (hF : Fintype.card lock.F = q ^ 11)
    (N T n Q L e k r : ℕ) (B : Forger H expandA lock N) (hB : B.Bounds n Q) (hN : N < q) (hL : 6 ≤ L)
    (hn : n ≤ 2 ^ e) (hQ : Q ≤ 2 ^ 64)
    (hk : ∀ τ < n,
      |(World.plain H expandA).mlwe65
        (Ladder.widenM widening (Online.lieTest H expandA true (toOnline H expandA T B) τ))| ≤ 1 / 2 ^ k ∧
      |(World.plain H expandA).mlwe65
        (Ladder.widenM widening (Online.lieTest H expandA false (toOnline H expandA T B) τ))| ≤ 1 / 2 ^ k ∧
      |(World.plain H expandA).mlwe65
        (Ladder.widenM widening (prep.test H expandA L (Online.toWrapped H expandA (toOnline H expandA T B)) τ))| ≤
        1 / 2 ^ k)
    (hr : 𝔼 rho, min 1 (7 / 4 * fine (expandA rho)) ≤ 1 / 2 ^ r) :
    (World.plain H expandA).Pr (game H expandA T B) ≤
      (World.plain H expandA).euf65 true L
        (prep.toStock H expandA L (Online.toWrapped H expandA (toOnline H expandA T B))) +
      3 * 2 ^ e / 2 ^ k + 2 ^ e / 2 ^ r + 2 ^ e / 2 ^ 299 + 1 / 2 ^ 188 := by
  have h := Layer.unforgeable65 H expandA lock N T n Q L B hB hN hL
  dsimp only at h
  have hs : ∑ τ ∈ range n, ((World.plain H expandA).mlwe65
        (Ladder.widenM widening (Online.lieTest H expandA true (toOnline H expandA T B) τ)) -
      (World.plain H expandA).mlwe65 (Ladder.widenM widening (Online.lieTest H expandA false (toOnline H expandA T B) τ)) +
      (World.plain H expandA).mlwe65
        (Ladder.widenM widening (prep.test H expandA L (Online.toWrapped H expandA (toOnline H expandA T B)) τ))) ≤
      3 * 2 ^ e / 2 ^ k :=
    rest_le n e k hn _ (sum_three_le n _ _ _ _ hk)
  have hm := matrix_le n e r hn _ hr
  have hg := guesses_le lock hF Q hQ
  have hd : (n : ℝ) / 2 ^ 299 ≤ 2 ^ e / 2 ^ 299 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  linarith

end GyreHelped.Witness
