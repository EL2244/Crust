import Model.Lighter.Model
/-! Four-fold smoothing of a periodic exponential. -/
namespace Lighter.TeT
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Sig.Noise (avg_congr avg_le avg_add avg_sub avg_mul_left avg_mul_right avg_const avg_comm avg_eq sum_threshold)
noncomputable def pf (S : Nat) (μ : ℝ) (i : Int) : ℝ := μ ^ (i % S).toNat
noncomputable def cv (S : Nat) (μ : ℝ) (s : Int) : ℝ := avg S fun v => pf S μ v * pf S μ (s - v)
noncomputable def mm (S : Nat) (μ : ℝ) : ℝ := avg S fun v => μ ^ v
noncomputable def QQ (S : Nat) (μ : ℝ) : ℝ := avg S fun s => cv S μ s * cv S μ s
variable {S : Nat} {μ : ℝ}

theorem pf_per (i : Int) : pf S μ (i + S) = pf S μ i := by unfold pf; rw [Int.add_emod_right]
theorem pf_of {i : Int} {k : Nat} (h : i % S = k) : pf S μ i = μ ^ k := by unfold pf; rw [h]; rfl
theorem pf_nat {v : Nat} (h : v < S) : pf S μ v = μ ^ v := pf_of (Int.emod_eq_of_lt (by omega) (by omega))
theorem avg_shift (f : Int → ℝ) (hf : ∀ i, f (i + S) = f i) (k : Int) : avg S (fun i => f (i + k)) = avg S (fun i => f i) := by
  rw [avg_eq, avg_eq]; exact congrArg (· * _) (sumTo_shift S f hf k)
theorem avg_reflect (f : Int → ℝ) (hf : ∀ i, f (i + S) = f i) (k : Int) : avg S (fun i => f (k - i)) = avg S (fun i => f i) := by
  rw [avg_eq, avg_eq]; exact congrArg (· * _) (sumTo_reflect S f hf k)
theorem cv_per (s : Int) : cv S μ (s + S) = cv S μ s :=
  avg_congr fun v _ => by rw [show s + S - v = s - v + S by omega, pf_per]
theorem avg_pf : avg S (fun i => pf S μ i) = mm S μ := avg_congr fun _ h => pf_nat h
theorem cv_mean : avg S (fun s => cv S μ s) = mm S μ * mm S μ := by
  have a : avg S (fun s => cv S μ s) = avg S fun v => avg S fun s => pf S μ v * pf S μ ((s : Int) - v) :=
    avg_comm S S fun s v => pf S μ v * pf S μ ((s : Int) - v)
  have b : ∀ v : Nat, avg S (fun s => pf S μ v * pf S μ ((s : Int) - v)) = pf S μ v * mm S μ := fun v => by
    rw [avg_mul_left, ← avg_pf, ← avg_shift (pf S μ) pf_per (-(v : Int))]
    exact congrArg _ (avg_congr fun s _ => by rw [Int.sub_eq_add_neg])
  rw [a, avg_congr fun v _ => b v, avg_mul_right, avg_pf]

theorem four (r : Int) : avg S (fun a => avg S fun b => avg S fun c => μ ^ a * μ ^ b * μ ^ c * pf S μ (r - a - b - c))
    = avg S fun s => cv S μ s * cv S μ (r - s) := by
  have h1 : ∀ a b : Nat, a < S → b < S → avg S (fun c => μ ^ a * μ ^ b * μ ^ c * pf S μ (r - a - b - c))
      = pf S μ a * (pf S μ b * cv S μ (r - a - b)) := fun a b ha hb => by
    unfold cv
    rw [← avg_mul_left, ← avg_mul_left]
    exact avg_congr fun c hc => by rw [pf_nat ha, pf_nat hb, pf_nat hc]; grind
  have h2 : ∀ a : Nat, avg S (fun b => pf S μ a * (pf S μ b * cv S μ (r - a - b)))
      = avg S fun s => pf S μ a * pf S μ ((s : Int) - a) * cv S μ (r - s) := fun a => by
    rw [← avg_shift (fun i => pf S μ a * pf S μ (i - a) * cv S μ (r - i)) (fun i => by
      show pf S μ a * pf S μ (i + S - a) * cv S μ (r - (i + S)) = _
      rw [show i + S - a = i - a + S by omega, pf_per, ← cv_per (r - (i + S)), show r - (i + S) + S = r - i by omega]) a]
    exact avg_congr fun b _ => by
      show _ = pf S μ a * pf S μ ((b : Int) + a - a) * cv S μ (r - (b + a))
      rw [show (b : Int) + a - a = b by omega, show r - ((b : Int) + a) = r - a - b by omega]; grind
  rw [avg_congr fun a ha => (avg_congr fun b hb => h1 a b ha hb).trans (h2 a),
    avg_comm S S fun a s => pf S μ a * pf S μ ((s : Int) - a) * cv S μ (r - s)]
  exact avg_congr fun s _ => avg_mul_right S _ _

theorem sq_nn (a : ℝ) : 0 ≤ a * a := Sig.Nonce.sq_nonneg' a
theorem smooth (hS : 0 < S) (r : Int) : 2 * (mm S μ * mm S μ * (mm S μ * mm S μ)) - QQ S μ ≤ avg S (fun s => cv S μ s * cv S μ (r - s)) ∧
    avg S (fun s => cv S μ s * cv S μ (r - s)) ≤ QQ S μ := by
  have q2 : avg S (fun s => cv S μ (r - s) * cv S μ (r - s)) = QQ S μ :=
    avg_reflect (fun i => cv S μ i * cv S μ i) (fun i => by show cv S μ (i + S) * cv S μ (i + S) = _; rw [cv_per]) r
  have m2 : avg S (fun s => cv S μ (r - s)) = mm S μ * mm S μ := (avg_reflect (cv S μ) cv_per r).trans cv_mean
  have m1 := cv_mean (S := S) (μ := μ)
  have q1 : avg S (fun s => cv S μ s * cv S μ s) = QQ S μ := rfl
  generalize mm S μ * mm S μ = M at *
  constructor
  · have := avg_le (N := S) (f := fun s => (-(1 / 2 : ℝ) * (cv S μ s * cv S μ s) + -(1 / 2) * (cv S μ (r - s) * cv S μ (r - s)))
        + (2 * M * cv S μ s + 2 * M * cv S μ (r - s)) - 2 * (M * M)) (g := fun s => cv S μ s * cv S μ (r - s)) fun s _ => by
      have := sq_nn (cv S μ s + cv S μ (r - s) - 2 * M); grind
    rw [avg_sub, avg_add, avg_add, avg_add, avg_mul_left, avg_mul_left, avg_mul_left, avg_mul_left, avg_const hS, q1, q2, m1, m2] at this
    grind
  · have := avg_le (N := S) (g := fun s => (1 / 2 : ℝ) * (cv S μ s * cv S μ s) + (1 / 2) * (cv S μ (r - s) * cv S μ (r - s)))
        (f := fun s => cv S μ s * cv S μ (r - s)) fun s _ => by
      have := sq_nn (cv S μ s - cv S μ (r - s)); grind
    rw [avg_add, avg_mul_left, avg_mul_left, q1, q2] at this
    grind

theorem avg_mul_S (hS : 0 < S) (f : Nat → ℝ) : (S : ℝ) * avg S f = sumTo S f := by
  have := Noise.cast_ne (K := ℝ) hS
  rw [avg_eq]; grind
theorem cv_eq (hS : 0 < S) {s : Nat} (hs : s < S) :
    (S : ℝ) * cv S μ s = μ ^ s * (1 + ((S : ℝ) - 1) * μ ^ S - (μ ^ S - 1) * s) := by
  unfold cv
  rw [avg_mul_S hS, sumTo_congr (g := fun v => if v < s + 1 then μ ^ s else μ ^ s * μ ^ S) fun v hv => ?_, sum_threshold (by omega),
    Noise.cast_sub (by omega), Noise.cast_add, Noise.cast_one]
  · grind
  · rw [pf_nat hv]
    by_cases h : v < s + 1
    · rw [if_pos h, pf_of (k := s - v) (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega), ← Semiring.pow_add,
        show v + (s - v) = s by omega]
    · rw [if_neg h, ← pf_per, pf_of (k := s + S - v) (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega), ← Semiring.pow_add,
        ← Semiring.pow_add, show v + (s + S - v) = s + S by omega]

noncomputable def Pd (d b x : ℝ) : ℝ := d * d * (x * x) + (d + 1) * d * (b * (2 * x - b)) + 2 * ((d + 1) * (d + 1) * (b * b))
theorem tele (a b d : ℝ) (n : Nat) :
    d * d * d * sumTo n (fun s => (a - b * s) * (a - b * s) * (d + 1) ^ s) = Pd d b (a - b * n) * (d + 1) ^ n - Pd d b a := by
  induction n with
  | zero => rw [sumTo_zero, Noise.cast_zero, Semiring.pow_zero]; grind
  | succ n ih =>
    rw [sumTo_succ, Semiring.left_distrib, ih, Noise.cast_add, Noise.cast_one, Semiring.pow_succ]
    unfold Pd; generalize (d + 1) ^ n = y; grind
theorem pow_sq (μ : ℝ) (n : Nat) : (μ * μ - 1 + 1) ^ n = μ ^ n * μ ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ, Semiring.pow_succ, ih]; grind
theorem QQ_eq (hS : 0 < S) : (μ * μ - 1) * (μ * μ - 1) * (μ * μ - 1) * ((S : ℝ) * S * S) * QQ S μ
    = Pd (μ * μ - 1) (μ ^ S - 1) ((S : ℝ) + 1 - μ ^ S) * (μ ^ S * μ ^ S) - Pd (μ * μ - 1) (μ ^ S - 1) (1 + ((S : ℝ) - 1) * μ ^ S) := by
  have t := tele (1 + ((S : ℝ) - 1) * μ ^ S) (μ ^ S - 1) (μ * μ - 1) S
  have a : (S : ℝ) * S * ((S : ℝ) * QQ S μ) = sumTo S fun s => (1 + ((S : ℝ) - 1) * μ ^ S - (μ ^ S - 1) * s)
      * (1 + ((S : ℝ) - 1) * μ ^ S - (μ ^ S - 1) * s) * (μ * μ - 1 + 1) ^ s := by
    unfold QQ
    rw [avg_mul_S hS, ← sumTo_mul_left]
    exact sumTo_congr fun s hs => by
      have := cv_eq (μ := μ) hS hs
      rw [pow_sq]
      calc (S : ℝ) * S * (cv S μ s * cv S μ s) = ((S : ℝ) * cv S μ s) * ((S : ℝ) * cv S μ s) := by grind
        _ = _ := by rw [this]; grind
  rw [← a, pow_sq, show 1 + ((S : ℝ) - 1) * μ ^ S - (μ ^ S - 1) * S = (S : ℝ) + 1 - μ ^ S by grind] at t
  rw [← t]; grind
theorem mm_eq (hS : 0 < S) : (μ - 1) * (S : ℝ) * mm S μ = μ ^ S - 1 := by
  have := Noise.geom_sum μ S
  unfold mm
  rw [← avg_mul_S hS] at this; rw [← this]; grind
end Lighter.TeT
