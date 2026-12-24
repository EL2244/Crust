import NistP.Protocol.Exceptional
import NistP.Protocol.StickyTurn

/-!
# Loops that give up only at an exceptional addition

The converse of the sticky zero. If doublings never set `Z = 0` and an addition sets it only for equal or opposite
operands, a loop that meets no such addition ends with `Z ≠ 0`.
-/
namespace NistP.Vartime
open Finset

section
variable {S Q A : Type*} [AddCommGroup A]

/-- Values of an accumulator: `acc i` before the addition of `col i`, which is an ordinary one. -/
structure Ordinary (g : ℕ → ℕ) (col acc : ℕ → A) (m : ℕ) : Prop where
  next : ∀ i < m, acc i = (2 : ℤ) ^ g i • (acc (i + 1) + col (i + 1))
  ne : ∀ i < m, acc i ≠ col i ∧ acc i ≠ -col i

theorem Ordinary.mono {g : ℕ → ℕ} {col acc : ℕ → A} {m : ℕ} (h : Ordinary g col acc (m + 1)) :
    Ordinary g col acc m := ⟨fun i hi => h.next i (by omega), fun i hi => h.ne i (by omega)⟩

theorem ordinary_of_not_exceptional {P : ℕ → A} {steps : List PosStep} (hr : rising steps)
    (h : ¬ Exceptional P steps) : Ordinary (stepGap steps) (fun i => (steps.getD i default).operand P)
      (accBefore P steps) (steps.length - 1) :=
  ⟨fun _ hi => accBefore_succ P hr (by omega), fun i hi => not_or.1 fun e => h ⟨i, by omega, e⟩⟩

theorem Exceptional.of_map {B : Type*} [AddCommGroup B] (e : A →+ B) (he : Function.Injective e)
    {P : ℕ → A} {steps : List PosStep} (h : Exceptional (fun t => e (P t)) steps) : Exceptional P steps := by
  obtain ⟨i, hi, h⟩ := h
  refine ⟨i, hi, ?_⟩
  simp only [accBefore, PosStep.operand, ← map_zsmul, ← map_sum, ← map_neg, he.eq_iff] at h ⊢
  exact h

/-- The operations set the mark only for an addition of equal or opposite points of the subgroup `H`. -/
structure StickyOps.Decisive (o : StickyOps S Q A) (H : AddSubgroup A) : Prop where
  dbl : ∀ {s P}, P ∈ H → o.rel s P → ¬ o.zero s → ¬ o.zero (o.dbl s)
  add : ∀ {s q P T}, o.rel s P → o.relQ q T → ¬ o.zero s → P ≠ T → P ≠ -T → ¬ o.zero (o.add s q)

namespace StickyOps.Decisive
variable {o : StickyOps S Q A} {H : AddSubgroup A} (h : o.Decisive H)
include h

theorem iterate (d : ℕ) {s : S} {P : A} (hH : P ∈ H) (hs : o.rel s P) (hz : ¬ o.zero s) :
    ¬ o.zero (o.dbl^[d] s) := by
  induction d generalizing s P with
  | zero => exact hz
  | succ d ih =>
    have := h.dbl hH hs hz
    exact ih (H.add_mem hH hH) (o.dbl_exact hs hz this) this

theorem runDown {g : ℕ → ℕ} {q : ℕ → Q} {col acc : ℕ → A} {m : ℕ} (ho : Ordinary g col acc m)
    (hH : ∀ i ≤ m, acc i + col i ∈ H) (hq : ∀ i < m, o.relQ (q i) (col i)) {s : S}
    (hs : o.rel s (acc m + col m)) (hz : ¬ o.zero s) :
    ¬ o.zero (o.runDown g q m s) ∧ o.rel (o.runDown g q m s) (acc 0 + col 0) := by
  induction m generalizing s with
  | zero => exact ⟨hz, hs⟩
  | succ m ih =>
    have h1 := h.iterate (g m) (hH _ le_rfl) hs hz
    have h2 := (o.iterate_dbl _ h1).2 _ hs
    rw [← ho.next m (by omega)] at h2
    have h3 := h.add h2 (hq m (by omega)) h1 (ho.ne m (by omega)).1 (ho.ne m (by omega)).2
    exact ih ho.mono (fun i hi => hH i (by omega)) (fun i hi => hq i (by omega))
      (o.add_exact h2 (hq m (by omega)) h1 h3) h3

end StickyOps.Decisive

/-- The same for formulas that turn the sign. -/
structure TurnOps.Decisive (o : TurnOps S Q A) (H : AddSubgroup A) : Prop where
  dbls : ∀ {s P} (d), P ∈ H → o.rel s P → ¬ o.zero s → ¬ o.zero (o.dbls d s)
  add : ∀ {s q P T}, o.rel' s P → o.relQ q T → ¬ o.zero s → P ≠ T → P ≠ -T → ¬ o.zero (o.add s q)

theorem TurnOps.signed_mem {H : AddSubgroup A} {P : A} (h : P ∈ H) (b : Bool) : TurnOps.signed b P ∈ H := by
  cases b
  exacts [h, H.neg_mem h]

theorem TurnOps.Decisive.runDown {o : TurnOps S Q A} {H : AddSubgroup A} (h : o.Decisive H) {g : ℕ → ℕ}
    {q : ℕ → Q} {col acc : ℕ → A} {m : ℕ} (ho : Ordinary g col acc m) (hH : ∀ i ≤ m, acc i + col i ∈ H)
    (hq : ∀ i < m, o.relQ (q i) (col i)) {s : S × Bool}
    (hs : o.rel s.1 (TurnOps.signed s.2 (acc m + col m))) (hz : ¬ o.zero s.1) :
    ¬ o.zero (o.runDown g q m s).1 ∧
      o.rel (o.runDown g q m s).1 (TurnOps.signed (o.runDown g q m s).2 (acc 0 + col 0)) := by
  induction m generalizing s with
  | zero => exact ⟨hz, hs⟩
  | succ m ih =>
    have h1 := h.dbls (g m) (TurnOps.signed_mem (hH _ le_rfl) _) hs hz
    have h2 := o.dbls_exact (g m) hs h1
    rw [TurnOps.signed_dbls, ← ho.next m (by omega)] at h2
    obtain ⟨n1, n2⟩ := ho.ne m (by omega)
    have hq' := hq m (by omega)
    have h3 : ¬ o.zero (o.addBit (o.dblsBit (g m) s) (q m)).1 := by
      have key (b : Bool) (h2 : o.rel' (o.dbls (g m) s.1) (TurnOps.signed b (acc m))) :
          ¬ o.zero (o.addBit (o.dbls (g m) s.1, b) (q m)).1 := by
        cases b
        · exact h.add h2 hq' h1 n1 n2
        · exact h.add h2 (o.neg_exact hq') h1 (fun e => n1 (neg_injective e)) fun e => n2 (neg_injective e)
      exact key _ h2
    exact ih ho.mono (fun i hi => hH i (by omega)) (fun i hi => hq i (by omega))
      (o.addBit_exact (s := o.dblsBit (g m) s) h2 hq' h3) h3

end

section Curves
variable {F : Type*} [Field F] [DecidableEq F] {a b : F} {H : AddSubgroup (Pt a b)}

/-- STATUS: On a group of points in which only zero doubles to zero, and from `Z ≠ 0`, the Jacobian doubling never gives
`Z = 0`, and the mixed addition gives it only for equal or opposite points. -/
theorem jacobianOps_decisive (hH : ∀ P ∈ H, P + P = 0 → P = 0) : (jacobianOps a b).Decisive H where
  dbl := by
    rintro ⟨X, Y, Z⟩ P hP hs hz e
    exact IsAff.ne_zero hs (hH P hP ((jacDbl_z_eq_zero_iff hz hs).1 e))
  add := by
    rintro ⟨X, Y, Z⟩ ⟨x, y⟩ P T hs hq hz h1 h2 e
    exact ((jacAdd_z_eq_zero_iff hz hs hq).1 e).elim h1 h2

private theorem tanDbl_ne (hH : ∀ P ∈ H, P + P = 0 → P = 0) (t : Bool) {s : F × F × F × F} {P : Pt a b}
    (hP : P ∈ H) (h : TanRel true s P) (hz : s.2.2.1 ≠ 0) : (tanDbl t s).2.2.1 ≠ 0 := by
  obtain ⟨X, N, Z, L⟩ := s
  obtain ⟨x, y, hA, -, hN, -⟩ := h
  simp only at hN hz
  have hy : 2 * y ≠ 0 := fun e => hA.ne_zero (hH P hP (hA.add_self_eq_zero_iff.2 e))
  simp only [tanDbl, hN]
  exact mul_ne_zero hz (mul_ne_zero hy (pow_ne_zero 3 hz))

/-- STATUS: The same for the doubling and the addition in tangent coordinates that turn the sign. -/
theorem tangentOps_decisive (h2 : (2 : F) ≠ 0) (hH : ∀ P ∈ H, P + P = 0 → P = 0) :
    (tangentOps a b h2).Decisive H where
  dbls := by
    intro s P d hP hs hz
    cases d with
    | zero => exact hz
    | succ d =>
      have key (d : ℕ) : ((tanDbl true)^[d] s).2.2.1 ≠ 0 := by
        induction d with
        | zero => exact hz
        | succ d ih =>
          rw [Function.iterate_succ_apply']
          exact tanDbl_ne hH true (H.zsmul_mem hP _) (tanDbl_iterate d hs ih) ih
      exact tanDbl_ne hH false (H.zsmul_mem hP _) (tanDbl_iterate d hs (key d)) (key d)
  add := by
    rintro ⟨X, N, Z, L⟩ ⟨x', u⟩ P T ⟨x, y, hP, hX, -, -⟩ hq (hz : Z ≠ 0) h1 h2
    simp only at hX
    have hx : x ≠ x' := fun e => ((hP.x_eq_iff hq).1 e).elim h1 h2
    change Z * (Z * Z * x' - X) ≠ 0
    rw [hX, show Z * Z * x' - x * Z ^ 2 = (x' - x) * Z ^ 2 by ring]
    exact mul_ne_zero hz (mul_ne_zero (sub_ne_zero.2 hx.symm) (pow_ne_zero 2 hz))

end Curves

theorem _root_.NistP.Curve.eq_zero_of_add_self {C : Curve} {P : C.Point} (h : P + P = 0) : P = 0 := by
  rw [← two_zsmul, C.primeExponent.zsmul_eq_zero_iff] at h
  have := C.two_lt_n
  exact h.resolve_left (not_dvd_of_abs_lt (by decide) (by rw [abs_lt]; omega))

end NistP.Vartime
