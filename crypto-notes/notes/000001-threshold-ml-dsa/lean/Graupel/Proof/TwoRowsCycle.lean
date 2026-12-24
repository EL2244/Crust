import Graupel.Proof.RowsCycle
import Graupel.Proof.RowsSbar
import Graupel.Proof.TwoRowsLimbs
import Graupel.Proof.TwoRowsLock
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Two.Rows
open Finset Function Graupel.Proof.Rows

theorem row_facts : ∀ r ∈ allRows, 2 ^ 30 < r.Q ∧ chainPrime 0 ∈ r.primes ∧ (r.kind.keyed → ∃ p ∈ r.primes, ¬ p ∣ r.gadget p) := by
  decide +kernel
def none : All := ⟨0, 0, 0, 0, 0, 0⟩
variable {r : Row} (hr : r ∈ allRows)
include hr
theorem ne_of_limb {x x' : SkSecret} {s s' γ γ'} {p : ℕ} (hp : p ∈ r.primes)
    (h : RingSk.reduce p (r.limb x s γ p) ≠ RingSk.reduce p (r.limb x' s' γ' p)) : r.payload x s γ ≠ r.payload x' s' γ' := fun e => by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (r.payload x s γ)
  exact h (((payload_iff hr x s γ y).1 hy p hp).symm.trans ((payload_iff hr x' s' γ' y).1 (hy.trans e) p hp))
theorem keyed_ne (k : r.kind.keyed) {v : Parts} (hv : RingSk.element v = 1) (u s γ) : r.payload (v, u) s γ ≠ r.payload (0, u) s γ := by
  obtain ⟨p, hp, nd⟩ := (row_facts r hr).2.2 k
  refine ne_of_limb hr hp ?_
  have ne := cut_ne (row_prime hr p hp) nd
  cases e : r.kind with
  | moved m =>
    obtain ⟨σ, hσ, -⟩ := maps_held r hr m e
    simpa [Row.limb, e, hσ, hv, elt_zero] using ne
  | square => simpa [Row.limb, e, hv, elt_zero] using ne
  | switch => simpa [Row.limb, e, hv, elt_zero] using ne
  | _ => simp [e, RowKind.keyed] at k
theorem reads_target : Reads (fun x => r.payload (x.S, x.w) x.s x.γ) r.kind.target := by
  obtain ⟨v, hv⟩ := elt_surjective 1
  have big := (row_facts r hr).1
  by_cases k : r.kind.keyed
  · rw [show r.kind.target = .S by revert k; cases r.kind <;> simp [RowKind.keyed, RowKind.target]]
    exact ⟨none, { none with S := v }, keyed_ne hr k hv _ _ _⟩
  cases e : r.kind with
  | seed b =>
    refine ⟨none, { none with w := fun _ => v }, fun h => one_ne (Q := r.Q) (by omega) ?_⟩
    have := congrArg (RingSk.reduce r.Q Rows.tp * ·) h
    simp only [fun x s γ => (((phases_held r hr).2 x s γ).1 b e).1] at this
    simpa [All.put, RowKind.target, none, hv, elt_zero] using this
  | sbar i =>
    refine ⟨none, { none with s := 1 }, fun h => ?_⟩
    have := congrArg (RingSk.reduce r.Q Rows.tp ^ 4 * ·) h
    simp only [fun x s γ => ((phases_held r hr).2 x s γ).2 i e] at this
    have := Int.modEq_iff_dvd.1 ((cut_elt_iff ..).1 this 0 0).symm
    simp only [All.put, RowKind.target, none, keyRowSum, polyConj, poly_one, poly_zero, Fin.val_zero, Nat.zero_div, row_zero,
      show Fin.ofNat 256 0 = 0 from rfl, if_true, mul_one, Pi.zero_apply, mul_zero, sum_const_zero, sub_zero] at this
    have sum := (by decide +kernel : ∀ i, 0 < |∑ j, Wit.rowZero i j| ∧ |∑ j, Wit.rowZero i j| < 2 ^ 30) i
    have := Int.le_of_dvd sum.1 ((dvd_abs ..).2 this)
    omega
  | gamma =>
    refine ⟨none, { none with γ := 1 }, ne_of_limb hr (row_facts r hr).2.1 fun h => ?_⟩
    simp only [Row.limb, e, mul_comm (RingSk.element _), ← Int.cast_natCast (R := RingSk) (roundedQuotient P4), ← elt_smul] at h
    have := (cut_elt_iff ..).1 h 0 0
    simp only [All.put, RowKind.target, none, Pi.smul_apply, Pi.single_eq_same, padded] at this
    exact absurd this (by decide +kernel)
  | _ => simp [e, RowKind.keyed] at k
omit hr
theorem same_of_ne (r : Row) {n : Name} (h : n ≠ r.kind.target) (x y : All) :
    r.payload ((x.put y n).S, (x.put y n).w) (x.put y n).s (x.put y n).γ = r.payload (x.S, x.w) x.s x.γ := by
  obtain ⟨kind, _, _, _⟩ := r
  cases kind <;> cases n <;> first | exact absurd rfl h | simp only [Row.payload, Row.limb, All.put]
theorem row_reads (r : Row) (hr : r ∈ allRows) (n : Name) : Reads (fun x => r.payload (x.S, x.w) x.s x.γ) n ↔ n = r.kind.target :=
  ⟨fun ⟨x, y, h⟩ => by_contra fun ne => h (same_of_ne r ne x y), fun e => e ▸ reads_target hr⟩
theorem pay_reads {k : RowKind} (h : ∃ r ∈ rowsUnderSk, r.kind = k) : Reads (fun x => payloadSk (x.S, x.w) x.s x.γ) k.target := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨x, y, h⟩ := reads_target (List.mem_of_mem_filter hr)
  exact ⟨x, y, fun e => h (congrFun e ⟨i, hi⟩)⟩
theorem cut8_smul (c : ℤ) (v : Coefficients) : LockRing.element (c • v) = c * LockRing.element v := by rw [LockRing.element, RingOk.element_smul, map_mul, map_intCast]; rfl
theorem cut8_zero : LockRing.element 0 = 0 := by rw [LockRing.element, Bind.elt_zero, map_zero]
theorem lock_ne : lockPart 0 1 0 ≠ 0 ∧ lockPart 1 1 2 ≠ 0 := by
  have ne : LockRing.element (lockInRows 1) * lockGadget 0 ≠ 0 := fun e => by
    rw [mul_comm, ← Int.cast_natCast (R := LockRing) (lockGadget _), ← cut8_smul, ← cut8_zero] at e
    exact absurd ((ZMod.intCast_eq_intCast_iff ..).1 ((cut8_iff ..).1 e 0)) (by decide +kernel)
  exact ⟨fun e => ne ((if_pos rfl).symm.trans e), fun e => ne ((if_pos rfl).symm.trans e)⟩
theorem lock_zero (h : ℕ) (r) : lockPart h 0 r = 0 := by
  have : lockInRows 0 = 0 := funext fun _ => by simp [lockInRows]
  simp only [lockPart, Pi.zero_apply, this, cut8_zero, zero_mul, ite_self]
theorem cycle_held : Cycle := by
  refine ⟨row_reads, fun n => ⟨fun ⟨x, y, h⟩ => ⟨fun e => h (by rw [e]; rfl), fun e => h (by rw [e]; rfl)⟩, fun h => ?_⟩,
    fun n => ⟨fun ⟨x, y, h⟩ => ?_, ?_⟩, fun n => ⟨fun ⟨x, y, h⟩ => ?_, ?_⟩, fun _ => ⟨fun ⟨_, _, h⟩ => h rfl, fun ⟨_, _, h⟩ => h rfl⟩⟩
  · cases n
    · exact pay_reads (k := .square) (by decide +kernel)
    · exact pay_reads (k := .seed 0) (by decide +kernel)
    · exact pay_reads (k := .sbar 0) (by decide +kernel)
    · exact pay_reads (k := .gamma) (by decide +kernel)
    · exact absurd rfl h.1
    · exact absurd rfl h.2
  · cases n
    · exact .inl rfl
    · refine absurd ?_ h
      simp only [payloadOkKey, All.put, fun i => switch_same (switch_kind i) x.S y.w x.w]
    · exact .inr (.inl rfl)
    · exact absurd rfl h
    · exact absurd rfl h
    · exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · obtain ⟨v, hv⟩ := elt_surjective 1
      let i : Fin rowsUnderOk.length := ⟨0, by decide +kernel⟩
      exact ⟨none, { none with S := v }, fun e => keyed_ne (List.mem_of_mem_filter (List.getElem_mem i.2))
        ((congrArg RowKind.keyed (switch_kind i)).trans rfl) hv _ _ _ (add_right_cancel (congrFun (congrArg Prod.fst e) i))⟩
    · exact ⟨none, { none with s := 1 }, fun e => loaded (add_right_cancel (congrArg (·.2.1) e))⟩
    · exact ⟨none, { none with D := 1 }, fun e => lock_ne.1 ((add_left_cancel (show 0 + lockPart 0 1 0 = 0 + lockPart 0 0 0 from
        congrFun (congrArg (fun z : rowsOk.R => z.2.2.2) e) 0)).trans (lock_zero ..))⟩
  · cases n
    case D => rfl
    all_goals exact absurd rfl h
  · rintro rfl
    exact ⟨none, { none with D := 1 }, fun e => lock_ne.2 ((show lockPart 1 1 2 = lockPart 1 0 2 from
      congrFun (congrArg (fun z : rowsOk.R => z.2.2.2) e) 2).trans (lock_zero ..))⟩
end Graupel.Proof.Two.Rows
