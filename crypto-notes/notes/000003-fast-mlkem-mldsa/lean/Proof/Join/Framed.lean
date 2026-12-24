import TCB.Joined
/-! # Calls have frames -/
namespace PQ.Join
open Isa Isa.Core Isa.X86

def small (p : Program) : Bool :=
  Nat.blt p.code.length (2 ^ 32) && Nat.ble p.data.length (2 ^ 20) && p.data.all fun d => Nat.beq (2 ^ 32 % d.align) 0 && Nat.ble d.size (2 ^ 32)

/-- The stack is at 2^33, datum j at 2^33 (2 + j), block b at 2^33 (b + 2^21). -/
def frame (a64 : Bool) (p : Program) (ret : W) : Frame where
  env := ⟨fun a => (p.code[a.toNat]?).map (·, a + 1), fun | .code i => .ofNat 64 i | .data j => .ofNat 64 (2 ^ 33 * (2 + j))⟩
  block b := 2 ^ 33 * (2 ^ 21 + b)
  fn _ := 0
  sp := if a64 then 0x200000200 else 0x200000208
  ret := ret

def memory (ρ : Frame) (p : Program) (m : NistP.Edge.Mem) : Mem := fun a =>
  let k := a.toNat / 2 ^ 33
  let o := a.toNat % 2 ^ 33
  if k < 2 ^ 21 then byteOf (p.data.getD (k - 2) default).words o else
    match m.cell (k - 2 ^ 21) o with
    | .byte x => x.toBitVec
    | .part v i => byteOf [ρ.word v] i
    | .unset => 0

def registers (ρ : Frame) (a64 : Bool) (args : List NistP.Edge.Val) (l : Loc) : W :=
  if l = (Frame.abi a64).sp then ρ.sp else if !a64 && l = Loc.mxcsr then 0x1fbf else
    ρ.word (args.getD (((List.range 8).map (Frame.abi a64).arg).idxOf l) .unset)

def range : Spot → Nat → Nat → Prop
  | .stack, a, n => 2 ^ 33 ≤ a ∧ a + n ≤ 2 ^ 33 + 520
  | .link, a, n => a = 2 ^ 33 + 520 ∧ n = 8
  | .data j, a, n => j < 2 ^ 20 ∧ a = 2 ^ 33 * (2 + j) ∧ n ≤ 2 ^ 32
  | .block b, a, n => b < 2 ^ 20 ∧ a = 2 ^ 33 * (2 ^ 21 + b) ∧ n ≤ 2 ^ 32

theorem framed {B : Build} (h : B.asm.all small = true) : B.Framed := fun p hp entry args m len sz hm => by
  have h := List.all_eq_true.1 h p hp
  simp only [small, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, Nat.beq_eq] at h
  generalize B.a64 = a64 at *
  let ρ := frame a64 p 0
  let s : State := ⟨registers ρ a64 args, memory ρ p m, .ofNat 64 entry⟩
  have data {j : Nat} {d} (e : p.data[j]? = some d) : j < 2 ^ 20 ∧ d.align ∣ 2 ^ 32 ∧ d.size ≤ 2 ^ 32 :=
    ⟨by have := (List.getElem?_eq_some_iff.1 e).1; omega, (h.2 d (List.mem_of_getElem? e)).imp_left Nat.dvd_of_mod_eq_zero⟩
  have block {b : Nat} {x} (e : m[b]? = some x) : b < 2 ^ 20 ∧ _ := ⟨by have := (Array.getElem?_eq_some_iff.1 e).1; omega, hm x (Array.mem_of_getElem? e)⟩
  have sym {j} (lt : j < 2 ^ 20) : (BitVec.ofNat 64 (2 ^ 33 * (2 + j))).toNat = 2 ^ 33 * (2 + j) := by rw [BitVec.toNat_ofNat]; omega
  have many {n k} (h : n ∣ 2 ^ 32) : n ∣ 2 ^ 33 * k := Nat.dvd_trans h (Nat.dvd_trans (by decide) (Nat.dvd_mul_right ..))
  have sp (r) : (frame a64 p r).sp.toNat = 2 ^ 33 + if a64 then 512 else 520 := by cases a64 <;> rfl
  have spot {r w a} (e : (frame a64 p r).spot a64 p m w = some a) : range w a.1 a.2.1 := by
    have := sp r
    cases w <;> simp only [Frame.spot, Option.map_eq_some_iff] at e
    · obtain rfl := Option.some.inj e; simp only [range]; split at this <;> omega
    · cases a64 <;> cases e; exact ⟨this, rfl⟩
    · obtain ⟨d, e, rfl⟩ := e; exact ⟨(data e).1, sym (data e).1, (data e).2.2⟩
    · obtain ⟨x, e, rfl⟩ := e; exact ⟨(block e).1, rfl, (block e).2.1⟩
  refine ⟨frame a64 p (if a64 then s.reg A64.link else s.mem.word ρ.sp 8 0), s, fun i ins hi => ?_, fun w a e => ?_, fun w w' a a' ne e e' _ => ?_,
    fun b x e => ?_, fun j d e => ⟨?_, fun o lt => ?_⟩, fun b o => ?_, rfl, fun i v e => ?_, ?_, rfl, ?_⟩
  · have : i < p.code.length := (List.getElem?_eq_some_iff.1 hi).1
    simp [frame, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega), hi, BitVec.ofNat_add]
  · have := spot e; cases w <;> simp only [range] at this <;> omega
  · have x := spot e; have y := spot e'
    cases w <;> cases w' <;> simp only [range, ne_eq, Spot.data.injEq, Spot.block.injEq, not_true] at ne x y <;> omega
  · rw [(block e).2.2.2]; exact many (block e).2.2.1
  · exact sym (data e).1 ▸ many (data e).2.1
  · have := data e
    have k : (BitVec.ofNat 64 (2 ^ 33 * (2 + j)) + .ofNat 64 o).toNat = 2 ^ 33 * (2 + j) + o := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    show memory ρ p m (BitVec.ofNat 64 (2 ^ 33 * (2 + j)) + .ofNat 64 o) = _
    simp only [memory, k, show (2 ^ 33 * (2 + j) + o) / 2 ^ 33 = 2 + j by omega, show (2 ^ 33 * (2 + j) + o) % 2 ^ 33 = o by omega,
      ite_eq_left (show 2 + j < 2 ^ 21 by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, e, Option.getD_some]
  · by_cases c : m.cell b o = .unset
    · rw [c]; trivial
    obtain ⟨x, e, lt⟩ : ∃ x, m[b]? = some x ∧ o < x.cells.size := by
      rcases e : m[b]? with _ | x
      · simp [NistP.Edge.Mem.cell, e] at c
      · exact ⟨x, rfl, Nat.lt_of_not_le fun k => by simp [NistP.Edge.Mem.cell, e, Array.getElem?_eq_none k] at c⟩
    have := block e
    have k : (BitVec.ofNat 64 (2 ^ 33 * (2 ^ 21 + b) + o)).toNat = 2 ^ 33 * (2 ^ 21 + b) + o := by rw [BitVec.toNat_ofNat]; omega
    have : memory ρ p m (.ofNat 64 (2 ^ 33 * (2 ^ 21 + b) + o)) = match m.cell b o with
        | .byte x => x.toBitVec
        | .part v i => byteOf [ρ.word v] i
        | .unset => 0 := by
      simp only [memory, k, show (2 ^ 33 * (2 ^ 21 + b) + o) / 2 ^ 33 = 2 ^ 21 + b by omega, show (2 ^ 33 * (2 ^ 21 + b) + o) % 2 ^ 33 = o by omega,
        ite_eq_right (show ¬2 ^ 21 + b < 2 ^ 21 by omega), Nat.add_sub_cancel_left]
    split <;> rename_i e <;> rw [e] at this <;> first | exact this | trivial
  · have lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 e).1 len
    obtain ⟨x, y, z⟩ := (by decide : ∀ a64 : Bool, ∀ i < if a64 then 8 else 6, (Frame.abi a64).arg i ≠ (Frame.abi a64).sp ∧
      ¬(!a64 && (Frame.abi a64).arg i = Loc.mxcsr) = true ∧ ((List.range 8).map (Frame.abi a64).arg).idxOf ((Frame.abi a64).arg i) = i) a64 i lt
    simp only [s, registers, ite_eq_right x, ite_eq_right y, z, List.getD_eq_getElem?_getD, e, Option.getD_some]
    rfl
  · exact ⟨ite_eq_left rfl, by rw [sp]; cases a64 <;> decide⟩
  · rintro rfl; rfl

end PQ.Join
