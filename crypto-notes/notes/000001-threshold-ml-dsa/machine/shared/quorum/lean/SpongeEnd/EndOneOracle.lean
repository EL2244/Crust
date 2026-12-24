import SpongeEnd.End
import SpongeEnd.JoinPass
import SpongeKem.Uses
import OneOracle.Join
/-! The end theorems with SelfTargetMSIS in its form with one oracle. -/
namespace Threshold.Moulin.Perm.OneOracle
open Skel Processor Sponge
open Moulin.OneOracle (way dual reads covers grow)

theorem cost_le (e : Entry) : ∃ n, n ≤ 2 ^ 31 ∧ (text JCode.entry e).cost = some n := (cost e).imp fun _ h => ⟨Nat.le_of_lt h.1, h.2⟩
theorem perm_wrap {C C' R : Type} {f : C → C'} {an} {A : AdvP C R} {q} (h : A.Budget isPerm q) : (wrapP f an A).Budget isPerm q :=
  wrapP_budget (fun _ => Nat.le_refl 0) (fun _ => Nat.le_refl 1) h
theorem late_wrap {C X R : Type} {f : C → Nat} {a n an} {A : AdvP (Adaptive (C × X)) R} (h : A.Budget (onCmd (Adaptive.cost (f ·.1) a)) n) :
    (wrapP On.bare an A).Budget (onCmd (·.cost f a)) n := wrapP_cmd (fun c => by cases c <;> exact Nat.le_refl _) h
variable {m l : Nat} {W : Num → Com} {z : Size} (hW : ∀ d, (W d).Fit)
include hW
/-- The solvers read the table of SampleInBall at most three times for each query of their budget. -/
theorem uses {A} (h : Keeps (moulin JCode.entry) JCode.entry (fun f _ => f) A z l) :
    reads (3 * (z.q + 2 ^ 33 * (z.n + 1))) (reduction m W A z l).solve :=
  have ⟨_, b0, b, b1, _⟩ := fixed_le carried hW h
  Ora.reduce_reads cost m W h.2.1 b0 b b1 fun xa O => Ora.padR_rp xa fits cost_le O W _ _ _ (perm_wrap h.2.2.1)
    (wrapP_cmd (fun _ => Nat.le_refl _) h.2.2.2.2.1) (wrapP_cmd (fun _ => Nat.le_refl _) h.2.2.2.2.2.1)
theorem usesA {A} (h : Keeps (moulin JCode.entry) JCode.entry Adaptive.cost A z l) :
    reads (3 * (z.q + 2 ^ 34 * (z.n + 1))) (reductionA m W A z l).solve :=
  have ⟨_, b0, b, b1, _⟩ := falling_le carried hW h
  Ora.reduceA_reads cost m W b0 b b1 fun xa O => Ora.padA_rp xa fits cost_le O W _ _ (perm_wrap h.2.2.1)
    (late_wrap h.2.2.2.2.1) (late_wrap h.2.2.2.2.2.1)
omit hW
theorem wide4 {x a b c d e f p : Rat} (l : a ≤ b) (h : x ≤ 21 / 20 * (a + c + d + e + f) + p) : x ≤ 21 / 20 * (b + c + d + e + f) + p := by grind
theorem under {x R ν} (c : Bool) (p : reads (3 * (z.q + 2 ^ 34 * (z.n + 1))) R.solve) (h : Under dual x R m z l ν) : Under (way c) x R m z l ν :=
  have t := covers c p h.2.1
  ⟨wide4 (Rat.add_le_add_right.2 (grow _ Rat.natCast_nonneg (by decide +kernel) t.1)) h.1, t.2, h.2.2⟩
attribute [local irreducible] reduction reductionA
/-- **The four theorems with SelfTargetMSIS in its form with one oracle.** -/
theorem secure (c : Bool) : Secure (moulin JCode.entry) JCode.entry moulinK (way c) reduction := fun m W A z l hW hm h =>
  have s := Perm.secure m W A z l hW hm h
  have t := covers c (uses hW h) s.2.1
  ⟨wide4 (grow _ Rat.natCast_nonneg (by decide +kernel) t.1) s.1, t.2, s.2.2⟩
theorem secureA (c : Bool) : SecureA (moulin JCode.entry) JCode.entry moulinK (way c) reductionA := fun m W A z l ν hW hm h =>
  under c (usesA (fun d => (hW d).1) h) (Perm.secureA m W A z l ν hW hm h)
theorem priced (c : Bool) : Priced (moulin JCode.entry) JCode.entry moulinK (way c) reduction := priced_of (secure c)
theorem pricedA (c : Bool) : PricedA (moulin JCode.entry) JCode.entry moulinK (way c) reductionA := pricedA_of (secureA c)
end Threshold.Moulin.Perm.OneOracle
