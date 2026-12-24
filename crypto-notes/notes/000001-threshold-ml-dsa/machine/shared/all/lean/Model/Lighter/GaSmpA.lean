import Model.Lighter.GaMass
import Model.Skel.Core
/-! One attempt: its record against the record made from the outcome. -/
namespace Lighter
open Skel Skel.Dist Sig E2E Classical Lean.Grind
open Sig.Assemble (coef toq Rq ofInts coef_add coef_ofInts coef_toq ofInts_coef ofInts_congr)
attribute [local irreducible] unifNat draws prodF sumTo

theorem roundTo_add (N k : Int) : roundTo (N + 𝐩 * k) = roundTo N + k := by unfold roundTo; omega
theorem coef_ext' {a b : Rq} (h : ∀ j, j < 256 → coef a j = coef b j) : a = b := by
  rw [← ofInts_coef a, ← ofInts_coef b]
  exact ofInts_congr fun j hj => by rw [h j hj]
theorem toq_polys' (s : Nat → Int) (i : Nat) : toq (polys s i) = polysQ s i :=
  coef_ext' fun j hj => by
    unfold polys polysQ
    rw [coef_toq, coef_ofInts _ hj, NP.coeff_ofCoeffs _ hj]
theorem toq_mul (a b : NP Int) : toq (a * b) = toq a * toq b := (NP.isHom_map NP.isHom_intCast).map_mul _ _
theorem polysQ_shift {z y s : Nat → Int} {c : NP Int} {d i : Nat} (h : ∀ n, n < d → z n = y n + Row.shift s c n)
    (hi : 256 * i + 256 ≤ d) : polysQ z i = polysQ y i + toq c * polysQ s i := by
  rw [← toq_polys' s i, ← toq_mul]
  refine coef_ext' fun j hj => ?_
  have e := h (256 * i + j) (by omega)
  unfold Row.shift at e
  rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega] at e
  rw [coef_add, coef_toq]
  unfold polysQ
  rw [coef_ofInts _ hj, coef_ofInts _ hj, e]
  omega
theorem ring_shift (a b c u w : Rq) : a + c * b + (u + c * w) - c * (b + w) = a + u := by grind
theorem ring_mul (a y c s : Rq) : a * (y + c * s) = a * y + c * (a * s) := by grind
theorem Level.abar_shift (Λ : Level) (A : Mat) {z y s : Nat → Int} {c : NP Int} (h : ∀ n, n < Λ.d → z n = y n + Row.shift s c n) :
    (fun i => if i < Λ.k then Λ.abar A z i - toq c * Λ.abar A s i else 0) = Λ.abar A y := by
  funext i
  unfold Level.abar
  by_cases hi : i < Λ.k
  · simp only [hi, if_true]
    have hd : Λ.d = 256 * Λ.l + 256 * Λ.k := rfl
    have e1 : Λ.mul A (polysQ z) i = Λ.mul A (polysQ y) i + toq c * Λ.mul A (polysQ s) i := by
      unfold Level.mul
      rw [← sumTo_mul_left, ← sumTo_add]
      exact sumTo_congr fun m hm => by rw [polysQ_shift h (by omega), ring_mul]
    rw [e1, polysQ_shift h (i := Λ.l + i) (by omega)]
    exact ring_shift _ _ _ _ _
  · simp only [hi, if_false]

namespace Layer
variable {K : Layer} {sb : Ball} {A : Mat} {s : Nat → Int}
theorem le_scale {F x : Rat} (hF : 1 ≤ F) (hx : 0 ≤ x) : x ≤ F * x := by
  have := Rat.mul_le_mul_of_nonneg_right hF hx
  rwa [Rat.one_mul] at this
/-- An accepted attempt. -/
theorem accepted {R : Row} (hL : R.toLevel = K.toLevel) (f : Nat) (x xa : Nat → Int) (ys : List Y) (v : Nat × Nat) (j : Bool) (g : Rec → Rat) :
    (R.rounded f x xa).E (fun y => g (.fresh ys (K.abar A y) v (K.outOf s y (K.pairOf sb ys) (some j)))) =
    (R.eLaw f).E fun z => (K.post sb A (K.abar A s) R f xa ys (v, some (j, fun n => if n < R.d then
      𝐪 * R.lam n * x n + 𝐩 * Row.shift s (if j then (K.pairOf sb ys).2 else (K.pairOf sb ys).1) n + z n else 0))).E g := by
  have hd : R.toLevel.d = K.toLevel.d := by rw [hL]
  simp only [Row.rounded, post, E_bind, E_map]
  refine E_congr _ fun e => E_congr _ fun κ => ?_
  generalize hc : (if j then (K.pairOf sb ys).2 else (K.pairOf sb ys).1) = c
  have h : ∀ n, n < K.toLevel.d → (fun n => if n < K.toLevel.d then roundTo ((if n < R.toLevel.d then
      𝐪 * R.lam n * x n + 𝐩 * Row.shift s c n + e n else 0) - 𝐪 * R.lam n * xa n + κ n) else 0) n =
      (fun n => if n < R.toLevel.d then roundTo (𝐪 * R.lam n * (x n - xa n) + e n + κ n) else 0) n + Row.shift s c n := fun n hn => by
    have hn' : n < R.toLevel.d := by omega
    simp only [hn, hn', if_true]
    rw [← roundTo_add]
    congr 1
    grind
  rw [K.toLevel.abar_shift A h]
  congr 2
  unfold outOf
  simp only [Option.map_some, hc]
  congr 2
  funext i
  by_cases hi : i < K.l
  · simp only [hi, if_true]
    have hd' : K.toLevel.d = 256 * K.l + 256 * K.k := rfl
    exact (polysQ_shift h (by omega)).symm
  · simp only [hi, if_false]
theorem outcome_le {F : Rat} (hF : 1 ≤ F) {R : Row} (hL : R.toLevel = K.toLevel) {f : Nat} {x xa : Nat → Int}
    (hA : Dom F ((R.rounded f x xa).map (K.abar A)) K.flat) (ys : List Y) (v : Nat × Nat) (o : Option Bool) {g : Rec → Rat} (hg : ∀ r, 0 ≤ g r) :
    (R.rounded f x xa).E (fun y => g (.fresh ys (K.abar A y) v (K.outOf s y (K.pairOf sb ys) o))) ≤
    F * (R.eLaw f).E fun z => (K.post sb A (K.abar A s) R f xa ys (v, o.map fun j => (j, fun n => if n < R.d then
      𝐪 * R.lam n * x n + 𝐩 * Row.shift s (if j then (K.pairOf sb ys).2 else (K.pairOf sb ys).1) n + z n else 0))).E g := by
  cases o with
  | none =>
    have := hA (fun w => g (.fresh ys w v none)) fun _ => hg _
    simp only [E_map] at this
    simp only [outOf, Option.map_none, post, E_map, E_const, R.eLaw_mass f, Rat.one_mul]
    exact this
  | some j =>
    rw [accepted hL]
    simp only [Option.map_some]
    exact le_scale hF (E_nonneg _ fun _ => E_nonneg _ hg)
theorem rej1_mass (R : Row) (s : Nat → Int) (f : Nat) (c : Two) (x : Nat → Int) : (R.rej1 s f c x).mass = 1 := by
  have h1 := R.noiseLaw_mass
  have h2 : (unifNat 𝐩ₙ).mass = 1 := unifNat_mass (by decide)
  have h3 := R.eLaw_mass f
  unfold mass at *
  simp only [Row.rej1, E_bind, E_map, h1, h2, h3]
theorem entry_dom {F : Rat} (hF : 1 ≤ F) {R : Row} (hL : R.toLevel = K.toLevel) {f : Nat} {x xa : Nat → Int}
    (hA : Dom F ((R.rounded f x xa).map (K.abar A)) K.flat) (void : Bool) :
    Dom F (K.recOf sb A s (if void then .done else .fresh R f x xa))
      (ysLaw.bind fun ys => (R.rej1 s f (K.pairOf sb ys) x).bind fun o => if void then .pure .done else K.post sb A (K.abar A s) R f xa ys o) := by
  intro g hg
  cases void with
  | true =>
    simp only [if_true, recOf, E_bind, E_pure, E_const, rej1_mass, ysLaw_mass, Rat.one_mul]
    exact le_scale hF (hg _)
  | false =>
    simp only [Bool.false_eq_true, if_false, recOf, Row.rej1, E_bind, E_map]
    rw [← E_mul_left]
    refine E_mono _ fun ys => ?_
    rw [E_congr _ fun y => R.trial_eq _ _ _, E_comm, ← E_mul_left]
    refine E_mono _ fun e => ?_
    rw [E_comm, ← E_mul_left]
    refine E_mono _ fun v => ?_
    rw [E_comm, ← E_mul_left]
    refine E_mono _ fun v' => ?_
    exact outcome_le hF hL hA ys (v, v') _ hg
end Layer
end Lighter
