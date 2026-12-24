import MoulinCores.Statement.Test

/-! # Frazil: rows, tables, the coin and the test

Frazil is Moulin's test on tables from seeds (proofs/frazil.md). This file holds the constants of section 1 for all rows of Table 1,
the two tables of a nonce, the coin, and the kit and the verdict in three rounds. All maps are functions of values. -/
noncomputable section
namespace MoulinTables
open Common Common.Negacyclic Finset Classical
open MoulinCores (Chal byMass restAtZero nearest sideSquares bits)

/-- The modulus `P`, a prime of 48.8 bits. -/
abbrev prime : ℕ := 60392640 * q + 1
abbrev Fp := ZMod prime

/-- The rows of Table 1. -/
inductive Row | three | two | twoFine | twoSmall
namespace Row
variable (r : Row)
/-- The ring `2^n` of the wide part. The narrow part has `2^(n - 1)`. -/
def n : Row → ℕ | three | twoSmall => 17 | _ => 18
def k₂ : Row → ℕ | three => 43 | twoSmall => 44 | _ => 86
def k₁ : ℕ := 12 * r.k₂
def v₂ : Row → ℝ | twoSmall => 6.8 | _ => 8
def v₁ : ℝ := r.v₂ / 3
/-- The steps `Δ₁` and `Δ₂`. -/
def step₁ : ℝ := r.k₁ * q / 2 ^ r.n
def step₂ : ℝ := r.k₂ * q / 2 ^ (r.n - 1)
/-- The fair bits of the wide table. The narrow one has `t₂ = 59`. -/
def t₁ : Row → ℕ | twoSmall => 47 | _ => 48
/-- `V_s,1` and `V_s,2`. -/
def smooth₁ : ℝ := (match r with | twoSmall => 3.1 | _ => 2.6) * r.step₁ ^ 2
def smooth₂ : ℝ := (match r with | twoSmall => 1.72 | _ => 1.7) * r.step₂ ^ 2
/-- `g₀`. -/
def gain : ℕ := (prime - 1) / (2 * r.k₁ * q)
/-- The circle `L`, in nats. -/
def circle : ℝ := 2 ^ r.n / (r.v₁ * r.step₁)
/-- The level `Λ`, a multiple of `B = 3140/√v₁ Δ₁`. -/
def level : ℝ := (match r with | three => 9.13 | twoSmall => 9.14 | _ => 9.12) * (3140 / (√r.v₁ * r.step₁))
/-- The number `G` of cells, and `k₀`. -/
def cells : Row → ℕ | three => 128 | two => 16 | _ => 32
def k₀ : Row → ℕ | three => 4 | _ => 1
/-- The digits of `E_lo` above its fair bit: width and compared bits. -/
def digits : Row → List (ℕ × ℕ)
  | three => [(4, 27), (5, 32), (5, 37)] | two => [(4, 27), (4, 31), (4, 35), (5, 40)] | _ => [(4, 27), (4, 31), (4, 35), (4, 39)]
/-- `-log₂ ε_t`. -/
def testBits : Row → ℝ | three => 42.4 | twoSmall => 41 | _ => 39.4

/-! ## The tables -/
/-- The 57 leading bits of a number. -/
def leading (x : ℕ) : ℕ := x - x % 2 ^ (x.size - 57)
/-- The masses of the magnitudes of the wide part, in units of `2^-(t₁ + 3)`. -/
def wideMasses : Fin 16 → ℕ := restAtZero (r.t₁ + 3) fun m => ⌊2 ^ (r.t₁ + 3) * (2 * (gauss √r.v₁ 0 (m.val : ℤ)).toReal)⌋₊
/-- The masses of the magnitudes of the narrow part, in units of `2^-(t₂ + 4) = 2^-63`. -/
def narrowMasses : Fin 32 → ℕ := restAtZero 63 fun m =>
  (match r with | twoSmall => id | _ => leading) ⌊2 ^ 63 * (2 * (gauss √r.v₂ 0 (m.val : ℤ)).toReal)⌋₊
/-- A magnitude with a fair sign. -/
def signed {n : ℕ} (w : Fin (n + 1) → ℕ) : PMF ℤ := do let m ← byMass w; let s ← unif Bool; pure (if s then -(m.val : ℤ) else m.val)
/-- The nonce `(x₁, x₂)`, with independent places. -/
def table : PMF Pair := indep₂ (fun _ => signed r.wideMasses) fun _ => signed r.narrowMasses

/-! ## The coin -/
/-- The masses of a digit of width `w` at the bit `s`, in units of `2^-(w + t)`. -/
def digitMasses (s w t : ℕ) : Fin (2 ^ w - 1 + 1) → ℕ :=
  let f (j : Fin (2 ^ w - 1 + 1)) : ℝ := Real.exp (-(2 ^ s * j.val * r.circle / 2 ^ 22))
  restAtZero (w + t) fun j => nearest (2 ^ (w + t) * f j / ∑ l, f l)
/-- The digits from the bit `s` on. -/
def above : ℕ → List (ℕ × ℕ) → PMF ℕ
  | _, [] => pure 0
  | s, d :: l => do let j ← byMass (r.digitMasses s d.1 d.2); pure (2 ^ s * j.val + (← above (s + d.1) l))
/-- The largest value of `E_hi`. -/
def top : ℕ := r.cells - 1 - r.k₀
/-- The masses of `E_hi`, in units of `2^-44/G`. The last value holds the whole tail. -/
def highMasses : Fin (r.top + 1) → ℕ := let ρ := Real.exp (-(r.circle / r.cells))
  restAtZero (44 + Nat.log 2 r.cells) fun j => nearest (2 ^ 44 * r.cells * ρ ^ j.val * if j.val = r.top then 1 else 1 - ρ)
/-- The coin `(E_lo, E_hi)`. -/
def coin : PMF (ℕ × ℕ) := do
  let b ← unif (Fin 2); let lo ← r.above 1 r.digits; let hi ← byMass r.highMasses
  pure (b.val + lo, hi.val)
/-- `E = E_lo + 2^22 E_hi/G`. -/
def total (E : ℕ × ℕ) : ℕ := E.1 + 2 ^ 22 / r.cells * E.2
end Row

/-! ## Tests on the key and the challenge -/
/-- `∑ x_l s_l*`. -/
def cross {m : ℕ} (x s : Vec m ℤ) : Fin 256 → ℤ := ∑ l, mul (elt x l) (conj (elt s l))
/-- `Γ`. -/
def gram (s : Pair) : Fin 256 → ℤ := cross s.1 s.1 + 12 * cross s.2 s.2
/-- `u`. -/
def product (x s : Pair) : Fin 256 → ℤ := cross x.1 s.1 + 2 * cross x.2 s.2
def KeyTest (s : Pair) : Prop := gram s 0 ≤ 138100 ∧ sideSquares (gram s) ≤ 1912958658
def Admitted (c : Chal) : Prop := sideSquares (mul c (conj c)) ≤ 1250
/-- An admitted value with at most 49 coefficients `±1` and zeros elsewhere, as SampleInBall gives. -/
def Fit (c : Chal) : Prop := Admitted c ∧ (∀ i, |c i| ≤ 1) ∧ ∑ i, |c i| ≤ 49
/-- The shift `(ν₁, ν₂) = (c s₁, c s₂)`. -/
def shift (c : Chal) (s : Pair) : Pair := (scale c s.1, scale c s.2)
/-- The log-ratio `θ(x)`. -/
def logRatio (r : Row) (ν x : Pair) : ℝ :=
  -(2 * r.step₁ * (∑ i, x.1 i * ν.1 i : ℤ) + (∑ i, ν.1 i ^ 2 : ℤ)) / (2 * r.v₁ * r.step₁ ^ 2) -
    (2 * r.step₂ * (∑ i, x.2 i * ν.2 i : ℤ) + (∑ i, ν.2 i ^ 2 : ℤ)) / (2 * r.v₂ * r.step₂ ^ 2)

/-! ## Nonces and kits in three rounds, with `m` known pieces and one hidden piece -/
variable {m : ℕ}
abbrev Short := ZMod (2 ^ 17)
abbrev Dial := ZMod (2 ^ 22)
/-- What the adversary knows of the mask `r` of `u`: its pieces, and `e_u = u - r`. -/
structure Cover (m : ℕ) where (known : Fin m → Fin 256 → Short) (reply : Fin 256 → Short)
/-- A nonce, the hidden piece of `r` and the mask `μ`. -/
structure Nonce (m : ℕ) extends Cover m where (x : Pair) (hidden : Fin 256 → Short) (mask : Vec 5 Fq)
/-- What the adversary knows of a kit: its pieces `r̂_U` with their `υ_U`, and `e_o`. -/
structure Face (m : ℕ) where (known : Fin m → Fp × Fp) (reply : Dial)
/-- A kit: the hidden pieces and the coin. -/
structure Kit (m : ℕ) extends Face m where (hidden : Fp × Fp) (coin : ℕ × ℕ)
/-- `⌊P v/2^17⌉`. -/
def up (v : Short) : ℕ := (prime * v.val + 2 ^ 16) / 2 ^ 17
/-- A scaled piece. -/
def scaled (x : Fp × Fp) : ℕ := (2 ^ 22 * x.1.val + x.2.val) / prime
/-- `⌊P e_o/2^22⌉`. -/
def widened (e : Dial) : ℕ := (prime * e.val + 2 ^ 21) / 2 ^ 22
/-- `û`. -/
def Nonce.second (n : Nonce m) (i : Fin 256) : Fp := (∑ U, up (n.known U i) + up (n.hidden i) + up (n.reply i) : ℕ)
/-- `ϱ`, from the known and the hidden pieces. -/
def scaledSum (known : Fin m → Fp × Fp) (hidden : Fp × Fp) : Dial := (∑ U, scaled (known U) + scaled hidden : ℕ)
/-- `r̂`. -/
def Kit.mask (κ : Kit m) : Fp := ∑ U, (κ.known U).1 + κ.hidden.1 + widened κ.reply
/-- The cell of `o = e_o + E_lo + ϱ`. -/
def Kit.cell (κ : Kit m) (r : Row) : ℕ := (κ.reply + κ.coin.1 + scaledSum κ.known κ.hidden).val / (2 ^ 22 / r.cells)
/-- The verdict bit `b_j`. The difference of cells is lifted to `[k₀ - G + 1, k₀]`. -/
def Kit.Passes (κ : Kit m) (r : Row) (j : ℤ) : Prop := 0 ≤ (κ.cell r - j - r.k₀ - 1) % r.cells + r.k₀ - r.cells + 1 + κ.coin.2
/-- `T(c)`. -/
def statistic (s : Pair) (n : Nonce m) (c : Chal) : Fp :=
  ∑ i, c i * n.second i + Row.three.gain * (∑ i, mul c (conj c) i * gram s i : ℤ)
/-- `Λ'/L` for `n₀ = m + 1` seeds: level and margin, rounded up to a multiple of `2^-40`. -/
def lead (m : ℕ) : ℝ := ⌈2 ^ 40 * (Row.three.level / Row.three.circle + 10.9 * √(m + 1) / 2 ^ 22 + 25 * (m + 2) / prime)⌉ / 2 ^ 40
/-- The margin `η = Λ' - Λ`. -/
def margin (m : ℕ) : ℝ := Row.three.circle * lead m - Row.three.level
/-- The index `j₀` of the verdict bit, before it is reduced. -/
def index (m : ℕ) (D : Fp) : ℤ := ⌈128 * ((D.val : ℝ) / prime + lead m)⌉
/-- The sum of the errors of the known scaled pieces. -/
def Face.error (φ : Face m) : ℝ := ∑ U, ((scaled (φ.known U) : ℝ) - 2 ^ 22 * (φ.known U).1.val / prime)
/-- The known error. -/
def knownError (r : Cover m) (φ : Face m) (c : Chal) : ℝ :=
  let off (v : Short) : ℝ := up v - prime * v.val / 2 ^ 17
  (∑ i, c i * (∑ U, off (r.known U i) + off (r.reply i))) / prime - φ.error / 2 ^ 22 +
    ((widened φ.reply : ℝ) - prime * φ.reply.val / 2 ^ 22) / prime
/-- `p̄ = exp(-Λ - ω)`. It reads no secret. -/
def passRate (r : Cover m) (φ : Face m) (c : Chal) (D : Fp) : ℝ :=
  Real.exp (-(Row.three.circle * (index m D / 128 - D.val / prime + knownError r φ c)))

end MoulinTables
