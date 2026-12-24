import Small.A64
/-! The decoder of AArch64 once more, in a form that the kernel evaluates faster: it looks only at the rows for the top byte of the word. -/
namespace Small.A64
open Bridge
open Isa.A64 Isa.A64.Decode

def fits (k : Nat) (r : Row) : Bool := Nat.beq (Nat.land k (Nat.shiftRight r.mask.toNat 24)) (Nat.shiftRight r.value.toNat 24)
def hits (w : Nat) (r : Row) : Bool := Nat.beq (Nat.land w r.mask.toNat) r.value.toNat && (r.read (.ofNat 32 w)).ok
def rowsFor (k : Nat) : List Row := rows.filter (fits k)
def operationF (w : Nat) : Option Mop :=
  let k := Nat.shiftRight w 24
  let go (k : Nat) := ((rowsFor k).find? (hits w)).bind fun r =>
    let x := r.read (.ofNat 32 w)
    let i := { mn := .a x.ins, ops := x.off.toList.map (operand x.ins) }
    if Machine.plain i w then of i else none
  Nat.casesOn k (go 0) fun n => go (Nat.succ n)

theorem hits_eq (w : Nat) (r : Row) : hits w r = (.ofNat 32 w &&& r.mask == r.value && (r.read (.ofNat 32 w)).ok) := by
  have e : w &&& r.mask.toNat = w % 2 ^ 32 &&& r.mask.toNat := by
    rw [← Nat.mod_eq_of_lt r.mask.isLt, ← Nat.and_mod_two_pow, Nat.mod_eq_of_lt r.mask.isLt,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right r.mask.isLt)]
  unfold hits
  congr 1
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat, ← e]
  rfl
theorem fits_of_hits {w : Nat} {r : Row} (h : hits w r = true) : fits (Nat.shiftRight w 24) r = true := by
  have e : w &&& r.mask.toNat = r.value.toNat := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 h).1
  refine Nat.beq_eq ▸ ?_
  show w >>> 24 &&& r.mask.toNat >>> 24 = r.value.toNat >>> 24
  rw [← e, Nat.shiftRight_and_distrib]
theorem operationF_eq : operationF = operation := by
  funext w
  have e : (rowsFor (Nat.shiftRight w 24)).find? (hits w) = rows.find? (hits w) := by
    rw [rowsFor, List.find?_filter]
    congr 1
    funext r
    cases h : hits w r
    · simp
    · simp only [fits_of_hits h, and_self, decide_true]
  unfold operationF operation decode
  simp only [← hits_eq, ← e, Option.bind_map]
  cases Nat.shiftRight w 24 <;> rfl
def fast : Target := { target with decode := fun w => (operationF w).map (·, 4) }
theorem fast_eq : fast = target := by rw [fast, operationF_eq]; rfl

end Small.A64
