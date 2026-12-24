import Model.Sign.OField
set_option linter.unusedSectionVars false
namespace Sig.Noise
open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

/-- Put u in front of the vector U. -/
def vcons (u : Nat) (U : Nat → Nat) : Nat → Nat
  | 0 => u
  | i + 1 => U i

def InRange (N m : Nat) (U : Nat → Nat) : Prop := ∀ i, i < m → U i < N

theorem InRange.vcons {N m u : Nat} {U : Nat → Nat} (hu : u < N) (h : InRange N m U) :
    InRange N (m + 1) (vcons u U) := by
  intro i hi
  cases i with
  | zero => exact hu
  | succ i => exact h i (by omega)

section
variable {K : Type _} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

/-- The mean of f over a uniform number in [0, N). -/
def avg (N : Nat) (f : Nat → K) : K := sumTo N f / (N : K)

/-- The mean of F over m independent uniform numbers U 0, …, U (m-1) in [0, N) (later entries are 0). -/
def avgVec (N : Nat) : Nat → ((Nat → Nat) → K) → K
  | 0, F => F (fun _ => 0)
  | m + 1, F => avg N (fun u => avgVec N m (fun U => F (vcons u U)))

theorem avg_eq (N : Nat) (f : Nat → K) : avg N f = sumTo N f * (N : K)⁻¹ := by
  unfold avg; rw [Field.div_eq_mul_inv]

theorem avg_congr {N : Nat} {f g : Nat → K} (h : ∀ i, i < N → f i = g i) : avg N f = avg N g := by
  rw [avg_eq, avg_eq, sumTo_congr h]

theorem avg_le {N : Nat} {f g : Nat → K} (h : ∀ i, i < N → f i ≤ g i) : avg N f ≤ avg N g := by
  rw [avg_eq, avg_eq]; exact mul_le_right (inv_nonneg' (cast_nonneg N)) (sumTo_le h)

theorem avg_add (N : Nat) (f g : Nat → K) : avg N (fun i => f i + g i) = avg N f + avg N g := by
  rw [avg_eq, avg_eq, avg_eq, sumTo_add]; grind

theorem avg_sub (N : Nat) (f g : Nat → K) : avg N (fun i => f i - g i) = avg N f - avg N g := by
  rw [avg_eq, avg_eq, avg_eq, sumTo_sub]; grind

theorem avg_mul_left (N : Nat) (c : K) (f : Nat → K) : avg N (fun i => c * f i) = c * avg N f := by
  rw [avg_eq, avg_eq, sumTo_mul_left]; grind

theorem avg_mul_right (N : Nat) (c : K) (f : Nat → K) : avg N (fun i => f i * c) = avg N f * c := by
  rw [avg_eq, avg_eq, sumTo_mul_right]; grind

theorem avg_const {N : Nat} (hN : 0 < N) (c : K) : avg N (fun _ => c) = c := by
  have := Field.mul_inv_cancel (cast_ne (K := K) hN)
  rw [avg_eq, sumTo_const]; grind

theorem avg_sumTo (N n : Nat) (f : Nat → Nat → K) :
    avg N (fun u => sumTo n (fun d => f d u)) = sumTo n (fun d => avg N (f d)) := by
  rw [avg_eq, sumTo_comm, ← sumTo_mul_right]
  exact sumTo_congr (fun d _ => by rw [avg_eq])

theorem avg_comm (N M : Nat) (f : Nat → Nat → K) :
    avg N (fun u => avg M (fun v => f u v)) = avg M (fun v => avg N (fun u => f u v)) := by
  have h1 : avg N (fun u => avg M (fun v => f u v)) =
      avg N (fun u => sumTo M (fun v => f u v)) * (M : K)⁻¹ := by
    rw [← avg_mul_right]; exact avg_congr (fun u _ => avg_eq _ _)
  rw [h1, avg_sumTo N M (fun v u => f u v), ← avg_eq]

theorem sum_threshold {N t : Nat} (h : t ≤ N) (a b : K) :
    sumTo N (fun u => if u < t then a else b) = (t : K) * a + ((N - t : Nat) : K) * b := by
  have e : N = t + (N - t) := by omega
  have h1 : sumTo t (fun u => if u < t then a else b) = sumTo t (fun _ => a) :=
    sumTo_congr (fun i hi => if_pos hi)
  have h2 : sumTo (N - t) (fun i => if t + i < t then a else b) = sumTo (N - t) (fun _ => b) :=
    sumTo_congr (fun i _ => if_neg (by omega))
  conv => lhs; rw [e]
  rw [sumTo_split, h1, h2, sumTo_const, sumTo_const]

theorem avg_threshold {N t : Nat} (h : t ≤ N) (a b : K) :
    avg N (fun u => if u < t then a else b) = (t : K) / N * a + ((N - t : Nat) : K) / N * b := by
  rw [avg_eq, sum_threshold h, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind

theorem avgVec_congr {N : Nat} : ∀ (m : Nat) {F G : (Nat → Nat) → K},
    (∀ U, InRange N m U → F U = G U) → avgVec N m F = avgVec N m G := by
  intro m
  induction m with
  | zero => intro F G h; exact h _ (fun i hi => absurd hi (by omega))
  | succ m ih => intro F G h; exact avg_congr (fun u hu => ih (fun U hU => h _ (hU.vcons hu)))

theorem avgVec_le {N : Nat} : ∀ (m : Nat) {F G : (Nat → Nat) → K},
    (∀ U, InRange N m U → F U ≤ G U) → avgVec N m F ≤ avgVec N m G := by
  intro m
  induction m with
  | zero => intro F G h; exact h _ (fun i hi => absurd hi (by omega))
  | succ m ih => intro F G h; exact avg_le (fun u hu => ih (fun U hU => h _ (hU.vcons hu)))

theorem avgVec_const {N : Nat} (hN : 0 < N) (c : K) : ∀ m : Nat, avgVec N m (fun _ => c) = c := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    show avg N (fun _ => avgVec N m (fun _ => c)) = c
    rw [ih, avg_const hN]

theorem avgVec_mul_left {N : Nat} (c : K) : ∀ (m : Nat) (F : (Nat → Nat) → K),
    avgVec N m (fun U => c * F U) = c * avgVec N m F := by
  intro m
  induction m with
  | zero => intro F; rfl
  | succ m ih =>
    intro F
    show avg N (fun u => avgVec N m (fun U => c * F (vcons u U))) = c * avg N _
    rw [← avg_mul_left]; exact avg_congr (fun u _ => ih _)

theorem avgVec_mul_right {N : Nat} (c : K) (m : Nat) (F : (Nat → Nat) → K) :
    avgVec N m (fun U => F U * c) = avgVec N m F * c := by
  have : avgVec N m (fun U => F U * c) = avgVec N m (fun U => c * F U) :=
    avgVec_congr m (fun U _ => by grind)
  rw [this, avgVec_mul_left]; grind

theorem avgVec_sumTo {N : Nat} (n : Nat) : ∀ (m : Nat) (F : Nat → (Nat → Nat) → K),
    avgVec N m (fun U => sumTo n (fun d => F d U)) = sumTo n (fun d => avgVec N m (F d)) := by
  intro m
  induction m with
  | zero => intro F; rfl
  | succ m ih =>
    intro F
    show avg N (fun u => avgVec N m (fun U => sumTo n (fun d => F d (vcons u U)))) = _
    rw [avg_congr (fun u _ => ih (fun d U => F d (vcons u U))), avg_sumTo]
    rfl

theorem avgVec_avg {N : Nat} (M m : Nat) (F : Nat → (Nat → Nat) → K) :
    avgVec N m (fun U => avg M (fun r => F r U)) = avg M (fun r => avgVec N m (F r)) := by
  have h1 : avgVec N m (fun U => avg M (fun r => F r U)) =
      avgVec N m (fun U => sumTo M (fun r => F r U) * (M : K)⁻¹) :=
    avgVec_congr m (fun U _ => avg_eq _ _)
  rw [h1, avgVec_mul_right, avgVec_sumTo, avg_eq]

theorem avgVec_nonneg {N : Nat} (m : Nat) {F : (Nat → Nat) → K} (hN : 0 < N)
    (h : ∀ U, InRange N m U → 0 ≤ F U) : 0 ≤ avgVec N m F := by
  have := avgVec_le (F := fun _ => (0 : K)) (G := F) m h
  rwa [avgVec_const hN] at this

structure Flat (J : Nat) (g : Int → K) (c b : K) : Prop where
  per : ∀ i, g (i + J) = g i
  mean : avg J (fun i => g i) = c
  dev : ∀ i, c - b ≤ g i ∧ g i ≤ c + b

theorem abs_mul_bound {x y a b : K} (hx1 : -a ≤ x) (hx2 : x ≤ a) (hy1 : -b ≤ y) (hy2 : y ≤ b) :
    -(a * b) ≤ x * y ∧ x * y ≤ a * b := by
  have h1 := mul_nonneg' (a := a + x) (b := b + y) (by grind) (by grind)
  have h2 := mul_nonneg' (a := a - x) (b := b - y) (by grind) (by grind)
  have h3 := mul_nonneg' (a := a + x) (b := b - y) (by grind) (by grind)
  have h4 := mul_nonneg' (a := a - x) (b := b + y) (by grind) (by grind)
  constructor <;> grind

theorem Flat.conv {J : Nat} (hJ : 0 < J) {ψ : Nat → K} {m a : K} {g : Int → K} {c b : K}
    (hm : avg J ψ = m) (ha : ∀ u, u < J → m - a ≤ ψ u ∧ ψ u ≤ m + a) (hg : Flat J g c b) :
    Flat J (fun ρ => avg J (fun u => ψ u * g (ρ - u))) (m * c) (a * b) := by
  have refl : ∀ ρ : Int, avg J (fun u => g (ρ - u)) = c := by
    intro ρ; rw [← hg.mean, avg_eq, avg_eq, sumTo_reflect J g hg.per]
  have shift : ∀ k : Int, avg J (fun i => g (i + k)) = c := by
    intro k; rw [← hg.mean, avg_eq, avg_eq, sumTo_shift J g hg.per]
  refine ⟨fun i => avg_congr (fun u _ => ?_), ?_, fun ρ => ?_⟩
  · rw [← hg.per (i - u)]; congr 2; omega
  · rw [avg_comm]
    have : ∀ u : Nat, avg J (fun i => ψ u * g ((i : Int) - u)) = ψ u * c := by
      intro u; rw [avg_mul_left, ← shift (-u)]; rfl
    rw [avg_congr (fun u _ => this u), avg_mul_right, hm]
  · have e : avg J (fun u => ψ u * g (ρ - u)) =
        avg J (fun u => (ψ u - m) * (g (ρ - u) - c)) + m * c := by
      have h1 : avg J (fun u => (ψ u - m) * (g (ρ - u) - c)) =
          avg J (fun u => (ψ u * g (ρ - u) - m * g (ρ - u)) - (ψ u * c - m * c)) :=
        avg_congr (fun u _ => by grind)
      rw [h1, avg_sub, avg_sub, avg_sub, avg_mul_left, avg_mul_right, refl, hm, avg_const hJ]; grind
    have bd : ∀ u, u < J → -(a * b) ≤ (ψ u - m) * (g (ρ - u) - c) ∧ (ψ u - m) * (g (ρ - u) - c) ≤ a * b := by
      intro u hu
      have := ha u hu
      have := hg.dev (ρ - u)
      exact abs_mul_bound (by grind) (by grind) (by grind) (by grind)
    have lo := avg_le (f := fun _ => -(a * b)) (fun u hu => (bd u hu).1)
    have hi := avg_le (g := fun _ => a * b) (fun u hu => (bd u hu).2)
    rw [avg_const hJ] at lo hi
    show m * c - a * b ≤ avg J _ ∧ avg J _ ≤ m * c + a * b
    rw [e]; constructor <;> grind

end
end Sig.Noise
