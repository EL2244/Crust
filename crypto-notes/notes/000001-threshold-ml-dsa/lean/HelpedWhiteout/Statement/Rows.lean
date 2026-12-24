import HelpedWhiteout.Statement.Bound
import ShortLived.Draw
/-! # The parameters of the specification on rung 2, and the bound in numbers

The number `m` of makers fixes all parameters by rules on integers. The sum of all pieces has the widths 28,000 and 18,000 up to 50 makers,
and 56,000 and 18,000 above. Key and pieces come from the sampler of `ShortLived.Draw`, where a coefficient is a weighted sum of base draws
of deviation 12.8. The key has the weights `(1, 5)` in both parts, and so the width 65.3. The budget is the largest that leaves the key widths above 8.9 and 6.
These integer weights move the budget by up to 1.6% against the exact widths that proofs/whiteout-helped.md prints.
The row of the specification on rung 3 leaves a second width under 2, and `Rounded` covers it. -/
noncomputable section
namespace HelpedWhiteout.Rows
open Common Common.Hop Finset ShortLived

/-- The bits of a rounded image, 11 or more: rounding takes at most 2% of the second variance. -/
def bits (m : ℕ) : ℕ := 23 - Nat.findGreatest (fun d => 100 * m * (4 ^ d / 12) ≤ 2 * 18000 ^ 2) 12
/-- The weights whose squares sum to at most `n`: a fixed chain, and the largest last weight that fits. -/
def weights (n : ℕ) : List ℕ :=
  if n ≤ 122167 then [1, 7, 49, (n - 2451).sqrt] else if n ≤ 6105083 then [1, 7, 49, 346, (n - 122167).sqrt]
  else [1, 7, 49, 346, 2446, (n - 6105083).sqrt]
/-- A piece has the variance of the sum, less that of `c s`, over `m`, in units of `12.8² = 4096/25`. -/
def first (m : ℕ) : List ℕ := weights ((25 * (if m ≤ 50 then 28000 else 56000) ^ 2 - 4096 * 49 * 26) / (4096 * m))
/-- In the second part it also leaves room for the rounding. -/
def second (m : ℕ) : List ℕ :=
  weights ((12 * (25 * 18000 ^ 2 - 4096 * 49 * 26) - 25 * m * 4 ^ (23 - bits m)) / (12 * 4096 * m))
def squares (ws : List ℕ) : ℕ := (ws.map (· ^ 2)).sum
/-- The largest `B` with `B/(σ² - 4) < 1/a² - 1/π²` in both parts, for `a = (8.9, 6)` and `π² = 26 · 4096/25`. -/
def budget (m : ℕ) : ℕ := min (((4096 * squares (first m) - 100) * 10451575 - 1) / (25 * 843554816))
  (((4096 * squares (second m) - 100) * 105596 - 1) / (25 * 3833856))
/-- Base draw number `n` of a string of bytes. -/
def baseAt {c : ℕ} (v : Fin c → Fin 256) (n : ℕ) : ℤ :=
  Draw.signed (Draw.num fun i => if h : 16 * n + i < c then v ⟨16 * n + i, h⟩ else 0)
/-- `k` polynomials from draw number `o` on. Each reads 256 draws for its first weight, then 256 for the second, and so on. -/
def polys {c : ℕ} (v : Fin c → Fin 256) (o : ℕ) (ws : List ℕ) (k : ℕ) : Vec k ℤ := fun i =>
  ∑ t : Fin ws.length, ws[t] * baseAt v (o + 256 * (ws.length * i.divNat + t) + i.modNat)
theorem primes (m : ℕ) : (if m ≤ 50 then 2 ^ 18 - 5 else 2 ^ 19 - 1 : ℕ).Prime := by split <;> norm_num
/-- A group on these rules, with the peak 640, any largest batch (the specification stops at 102) and any rule of steering. -/
def setting (N T f m most : ℕ) (C : Finset (Fin N)) (pick : Mat → Vec 6 Fq → ZMod 512 × Fin 16) : Setting where
  N := N; T := T; f := f; m := m; p := if m ≤ 50 then 2 ^ 18 - 5 else 2 ^ 19 - 1; P := 640; most := most
  b := bits m; B := budget m; coins := 4096 * (5 * (first m).length + 6 * (second m).length); prime := primes m; C := C
  π1 := Draw.spread [1, 5]; π2 := Draw.spread [1, 5]; σ1 := Draw.spread (first m); σ2 := Draw.spread (second m)
  key := Draw.pair [1, 5] [1, 5]
  draw v := (polys v 0 (first m) 5, polys v (1280 * (first m).length) (second m) 6)
  pick := pick
/-- **The rows meet the premises,** with a sampler's excess of `2^-77` and early images within `2^-220` of uniform. The budgets at the sizes
that the specification prints are these, and one more unit of budget fails the test in each row. -/
def RowsFit : Prop :=
  (∀ N T f m most C pick, #C ≤ f → f < T → N ≤ 128 → 2 ≤ m → m ≤ 100 →
    (setting N T f m most C pick).Meets (1 / 2 ^ 77) (1 / 2 ^ 220) 8.9 6) ∧
  Flurry.splitting 8.9 6 ≤ 1.6094 ∧ [3, 5, 13, 25, 50, 100].map budget = [2929806, 1771517, 675647, 352329, 175686, 88501] ∧
  ∀ m, 2 ≤ m → m ≤ 100 → 1 / 6 ^ 2 - 1 / Draw.spread [1, 5] ^ 2 ≤ (budget m + 1 : ℝ) / (Draw.spread (second m) ^ 2 - 4)
/-- **The bound in numbers,** for classical adversaries under static corruption: up to 128 holders and 100 makers, `2^128` hash calls in all,
and `2^64` calls of the sessions, which are `2^57.3` moves at batches of 102. It covers runs in which at most `g = 2 m - N - f - 1` honest disks
are set back, or recover at a time (`Operated`). At 128 holders this needs `f ≤ 71`, and `g` is 0 at 17 of 25 with `f = 16` and 21 makers. Beside MSIS, a win costs ML-DSA-65's own MLWE and SelfTargetMSIS at the factor 1.61, and `2^-127`, half of
which is the search for a pair key of 256 bits. SelfTargetMSIS has two calls of `H`. Its published form adds `1.61 · oracleLoss`
(`Ladder.Pruned`), and the small terms are then under `2^-126`, which is computed and joined by no claim. -/
def Figures : Prop := ∀ N T f m most C pick, #C ≤ f → f < T → N ≤ 128 → 2 ≤ m → m ≤ 100 → let G := setting N T f m most C pick
  ∀ (w q qS : ℕ) (𝒜 : Adversary G w), Sends Move.isAsk 𝒜 qS → (∀ i, Law.Calls Move.isAsk (𝒜 i) q) →
  hashes G q qS w ≤ 2 ^ 128 → requests G qS ≤ 2 ^ 64 → odds 𝒜 Wins ≤ twinTerm 𝒜 +
    1.61 * (|World.rom.mlwe65 (Sessions.toKey 8.9 6 (front 𝒜))| + World.rom.stmsis65 (Sessions.toSis (front 𝒜))) + 1 / 2 ^ 127
end HelpedWhiteout.Rows
