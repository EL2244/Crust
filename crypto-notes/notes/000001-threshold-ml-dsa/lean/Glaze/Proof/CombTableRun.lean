import Glaze.Proof.CombTableArith

/-! # The comb's figures: the computation -/
namespace Glaze.Proof.Table

/-- Bounds on the computed sums for `k = 1, …, 64`, in units of `2⁻⁶⁴`. -/
def bounds : List ℕ :=
  [15484129, 2590161, 5296987, 4748714, 3954993, 20096079,
   15998337, 13238694, 15131939, 24501057, 18259465, 50151486,
   41480356, 63298365, 78532803, 96477178, 56738540, 77602221,
   459709080, 224063521, 242091904, 1578185173, 1334037479, 2549442085,
   11080608105, 19040059654, 20286794938, 43153389698, 23999252955, 66388761859,
   143029402024, 216190322679, 679110413576, 2251290627846, 838104555639, 7334897327361,
   2796937850635, 5539172819826, 4427005404125, 6859978085219, 8254495522107, 3097286741534,
   5598068551138, 8691896454440, 5550047812946, 3262844837334, 3545684558492, 17442653042254495328,
   16114781208728343653, 13158735539183423273, 9196334974694986114, 7076788118183519679, 9845684307083371728, 13287870553958144475,
   13949435718818037665, 11477404089985598292, 9996580637272529968, 13282458829887335586, 15412544079272678787, 13324112845419372782,
   12799512411305352351, 16603512036964688477, 16493209899568621396, 14756028920297859245]

/-- `run` with the later sums checked first. -/
def runBack : List ℕ → ℕ → List (GaussianInt × GaussianInt) → Bool
  | [], _, _ => true
  | b :: bs, d, l => step l fun l' s => forceN (d * sc) fun d' =>
      runBack bs d' l' && decide ((s.re * s.re + s.im * s.im) * 2 ^ 128 ≤ ((b * d' : ℕ) : ℤ) * ((b * d' : ℕ) : ℤ))

theorem runBack_eq (bs : List ℕ) : ∀ d, runBack bs d = run bs d := by
  induction bs with
  | nil => intro d; rfl
  | cons b bs ih => intro d; funext l; simp only [run, runBack, ih, Bool.and_comm]

theorem runBack_ok : start combIntegers (runBack bounds sc) = true := by decide +kernel

theorem run_ok : start combIntegers (run bounds sc) = true := runBack_eq bounds sc ▸ runBack_ok

theorem growth_ok : 17744509 * (sc : ℤ) ≤ (combIntegers.map fun n => (growth n).re).sum * 100000 ∧
    (combIntegers.map fun n => (growth n).re).sum * 100000 ≤ 17744510 * (sc : ℤ) := by decide +kernel

/-- `r^{k²}` rounded up, in units of `2⁻¹⁰⁰`, for `r = 1088007951510 / 2⁴⁰`. -/
def weight (k : ℕ) : ℕ := 1088007951510 ^ (k * k) * 2 ^ 100 / 2 ^ (40 * (k * k)) + 1

theorem total_ok : ((List.range 64).map fun i => (bounds.getD i 0 + 47300) * weight (i + 1)).sum ≤ 13063 * 10 ^ 35 := by
  decide +kernel

theorem range_ok : combIntegers.length = 128 ∧ bounds.length = 64 ∧ ∀ n ∈ combIntegers, n < den := by decide +kernel

end Glaze.Proof.Table
