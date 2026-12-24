import Mathlib.Data.Nat.Log

/-! # The program that bounds the costs on cells

Values are integers in the unit `2^-512`, weights of the table in the unit `2^-128`, places in the unit 1/100 and exponents in the unit
1/275,400,000. -/
namespace MoulinCores.Moment

/-- Evaluates `x` before it is used. -/
def force {α : Type} (x : ℕ) (k : ℕ → α) : α := match x with | 0 => k 0 | n + 1 => k (n + 1)
def one : ℕ := 2 ^ 512
/-- A power by squares, with each product rounded down and raised by `e`. -/
def power (e : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, k, acc => force (if k % 2 = 1 then (acc * b) >>> 512 + e else acc) fun acc =>
    force ((b * b) >>> 512 + e) fun b => force (k / 2) fun k => power e f b k acc
def raise (e b k : ℕ) : ℕ := force k fun k => force (k.log2 + 1) fun f => force one fun u => power e f b k u
def downHi : ℕ := 13407807881257746316712108900124838199902854791209564777822293329382279308489031960183152835872953742449114355508823961756531335228535516310073837246694587
def downLo : ℕ := 13407807881257746316712108900124838199902854791209546859864355906948594848950787412628927862708975865252835155596016251421561893940972469290127664389768378
def upHi : ℕ := 13407807978627448059214629808165069017033442601861899832637366076549494372955892057494228715773382091640715476676528062531226115165514678612664553986764971
def upLo : ℕ := 13407807978627448059214629808165069017033442601861881914679428654115809913417647509940003742609404214444436276763720352196256673877951631592718381129838762
/-- Upper and lower bounds on the exponential of `-k`, with a cut at a large `k`. -/
def fallHi (k : ℕ) : ℕ := force k fun k => if k < 18874800000 then raise 1 downHi k else 2 ^ 414
def fallLo (k : ℕ) : ℕ := force k fun k => if k < 18874800000 then raise 0 downLo k else 0
def packed : ℕ := 0x1c96c32f7e43e0be88309c52f1e4a54e21a936181dca2dd1251353f9c26f4da02203df07158b9fc885a60bf2dce2687b220a4ba6313d740eaf1ce3bd32c7907b220af623b60ae865b2789e93fbef8647220b0698e672e45ae40d1a1721ff5767220b06e7a89d5ba6989a0db873edb515220b06ef934b85465bebca274e919a11220b06ef852a94b8e18795a5052e702a220b06efc3400f00957129ce70a2edf5220b06efc59355e257485ba4ac27cc95220b06efc57c072eacd2714a499ee7b6220b06efc5981640b5384a24a647cacc220b06efc59cbbdba31e7eb0c8c09f8e220b06efc59daca7c17e9cc4ca73b3c7220b06efc59dbe317928e609e1a0cbcc220b06efc59dbef5a9376fc3a2772344220b06efc59dc0b580823e0ab39754c3220b06efc59dc0916a0d6e3d320d3cd0220b06efc59dc0bbb4cbbcb59485c457220b06efc59dc0b6723bf2c5e66d177b220b06efc59dc0ba61148d22e7f04fd7220b06efc59dc0bafe292a5278a9db01220b06efc59dc0bc0cc62a72e698e828220b06efc59dc0bb7ca3ab30255db772220b06efc59dc0bbedfbb2b35c88a24e220b06efc59dc0bc108fa6b6e36195a6220b06efc59dc0bbfb14968632376f39220b06efc59dc0c27ffffffffffffc00
def wtLo (x : ℕ) : ℕ := (packed >>> (128 * x)) % 2 ^ 128
def wtHi (x : ℕ) : ℕ := wtLo x + 2048
/-- The size of `i - c`. -/
def dist (i c : ℕ) : ℕ := (i - c) + (c - i)
def gapHi (i : ℕ) : ℕ := if dist i 60 ≤ 28 then wtHi 0 - wtLo (dist i 60) else wtHi 0
def total (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => force (acc + f n) fun acc => total f n acc
/-- `a` times an upper bound on the weight at the distance `d`. -/
def times (a d : ℕ) : ℕ := force a fun a => if a = 0 then 0 else a * fallHi (9630 * (d * d))
def slopeOf (R S : ℕ) : ℕ := (R * 107 / 15300 + 1 + (7 * 2 ^ 640 / 2500000000000 + 1)) * one / S + 1
def riseHi (l u : ℕ) : ℕ := total (fun i => gapHi i * times (100 * i + 100 - l) (100 * i + 100 - u)) 121 0
def fallSide (l u : ℕ) : ℕ := total (fun i => gapHi i * times (u - (100 * i + 100)) (l - (100 * i + 100))) 121 0
def excessHi (up : ℕ) : ℕ := force (up + 2 ^ 412) fun up =>
  if up ≤ 2 ^ 498 then up * up * 1001 / (2000 * one) + 1 else force (up * 2701674000 / one + 1) fun τ =>
    (raise 1 upHi τ - one - τ * one / 275400000) * 10000 / 962361 + 1
def priceHi (up dn : ℕ) : ℕ := max (excessHi up) ((dn + 2 ^ 412) * (dn + 2 ^ 412) / (2 * one) + 1)
def weigh (w F p : ℕ) : ℕ := (240 * w + 1) * (F * p) / (24000 * 2 ^ 1152) + 1

/-- A cell of width `w` from `lo` on, near the centre. -/
def near (lo w : ℕ) (k : ℕ → Bool) : Bool :=
  force (lo + w) fun hi =>
  force (total (fun i => wtHi (dist i 28) * times 1 ((lo + 2800 - 100 * i) + (100 * i - (hi + 2800)))) 57 0) fun S =>
  force (total (fun i => wtLo (dist i 28) * force (max (hi + 2800 - 100 * i) (100 * i - (lo + 2800))) fun d => fallLo (9630 * (d * d))) 57 0) fun s =>
  force (slopeOf (riseHi (lo + 6099) (hi + 6100)) s) fun p₁ => force (slopeOf (fallSide (lo + 6099) (hi + 6100)) s) fun n₁ =>
  force (slopeOf (riseHi (lo + 6100) (hi + 6101)) s) fun p₂ => force (slopeOf (fallSide (lo + 6100) (hi + 6101)) s) fun n₂ =>
  decide (0 < s) && decide (n₁ ≤ one) && decide (p₂ ≤ one) && decide (hi ≤ 2900) &&
    force (weigh w (raise 1 downHi (1819 * (lo * lo)) * S) (priceHi p₁ (100 * n₁ / 99 + 1) + priceHi n₂ (100 * p₂ / 99 + 1))) k
def relExp (g j : ℕ) : ℕ := 963000 * j * (2 * g + 100 * j - 5600)
def relHi (g : ℕ) : ℕ := total (fun j => wtHi (dist j 28) * fallHi (relExp g j)) 57 0
def meanHi (g : ℕ) : ℕ := total (fun j => wtHi (dist j 28) * j * fallHi (relExp g j)) 57 0
/-- A cell from 28 on. -/
def edge (lo w : ℕ) (k : ℕ → Bool) : Bool :=
  force (lo + w) fun hi =>
  force (total (fun j => wtLo (dist j 28) * fallLo (relExp hi j)) 57 0) fun s =>
  force (107 * ((2 * (hi - 2800) + 1) * one / 200 + 1 + (meanHi (lo - 1) * one / s + 1)) / 153 + 1) fun M =>
  decide (0 < s) && decide (2800 ≤ lo) &&
    force (weigh w (raise 1 downHi (1819 * (lo * lo) + 9630 * ((lo - 2800) * (lo - 2800))) * relHi (lo - 1))
      (priceHi M (one / 280 + 1) + priceHi (one / 280 + 1) M)) k
/-- `n` cells in a row, whose bounds total at most `T` with `acc`. -/
def run (cell : ℕ → ℕ → (ℕ → Bool) → Bool) (w T : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, acc => decide (acc ≤ T)
  | n + 1, lo, acc => cell lo w fun b => force (acc + b) fun acc => force (lo + w) fun lo => run cell w T n lo acc

end MoulinCores.Moment
