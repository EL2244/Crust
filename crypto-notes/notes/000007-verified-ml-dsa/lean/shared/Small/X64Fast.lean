import Small.X64
/-! The decoder of x86-64 once more, in a form that the kernel evaluates faster: bytes and prefixes are evaluated once. -/
namespace Small.X64
open Bridge
open Isa Isa.Core Isa.X86 Isa.X86.Dec

section
variable {α : Type}
def nat (n : Nat) (k : Nat → α) : α := Nat.casesOn n (k 0) fun m => k (Nat.succ m)
def bits {w : Nat} (b : BitVec w) (k : BitVec w → α) : α := nat b.toNat fun v => k (.ofNat w v)
def bool (b : Bool) (k : Bool → α) : α := Bool.casesOn b (k false) (k true)
def head (h : Hd) (k : Hd → α) : α :=
  bool h.o66 fun a => bool h.f2 fun b => bool h.f3 fun c => bool h.rex fun d => bool h.w fun e =>
  bits h.r fun r => bits h.x fun x => bits h.b fun y => bits h.op fun o => nat h.k fun n => k ⟨a, b, c, d, e, r, x, y, o, n⟩
def spelt : Nat → Nat → (Bytes → α) → α
  | 0, _, k => k []
  | n + 1, w, k => nat (Nat.mod w 256) fun v => nat (Nat.div w 256) fun u => spelt n u fun l => k (.ofNat 8 v :: l)
theorem nat_eq (n : Nat) (k : Nat → α) : nat n k = k n := by cases n <;> rfl
theorem bits_eq {w : Nat} (b : BitVec w) (k : BitVec w → α) : bits b k = k b := by simp [bits, nat_eq]
theorem bool_eq (b : Bool) (k : Bool → α) : bool b k = k b := by cases b <;> rfl
theorem head_eq (h : Hd) (k : Hd → α) : head h k = k h := by simp only [head, bool_eq, bits_eq, nat_eq]
theorem spelt_eq (n : Nat) : ∀ (w : Nat) (k : Bytes → α), spelt n w k = k (spell w n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro w k
    rw [spelt]
    rw [nat_eq, nat_eq, ih, spell, show BitVec.ofNat 8 (Nat.mod w 256) = .ofNat 8 w from BitVec.eq_of_toNat_eq (Nat.mod_mod w 256)]
    rfl
end
def first (bs : Bytes) (h : Hd) : List HRow → Option (Instr × Nat)
  | [] => none
  | r :: l => match r.is bs h with
    | true => some (r.ins bs h, r.len bs h)
    | false => first bs h l
theorem first_eq (bs h l) : first bs h l = (l.find? (·.is bs h)).map fun r => (r.ins bs h, r.len bs h) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.find?_cons, first]
    cases r.is bs h
    · exact ih
    · rfl
def lookF (bs : Bytes) : Option (Instr × Nat) :=
  match ehd bs, vhd bs, hd bs with
  | none, none, some h => head h fun h => if h.op = 0x62 ∨ h.op = 0xC4 ∨ h.op = 0xC5 then none else first bs h legacyRows
  | _, _, _ => look bs
theorem lookF_eq (bs : Bytes) : lookF bs = look bs := by
  unfold lookF
  split
  · next a b c => rw [head_eq, first_eq, look, a, b, c]; rfl
  · rfl
theorem take_spell (n : Nat) : ∀ w k, k ≤ n → (spell w n).take k = spell w k ∧ (spell w n).length = n := by
  induction n with
  | zero => intro w k h; cases Nat.le_zero.1 h; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro w k h
    cases k with
    | zero => exact ⟨rfl, congrArg (· + 1) (ih _ 0 (Nat.zero_le _)).2⟩
    | succ k => exact ⟨congrArg (_ :: ·) (ih _ k (by omega)).1, congrArg (· + 1) (ih _ 0 (Nat.zero_le _)).2⟩
def whole (n w : Nat) : Option (Instr × Nat) := spelt n w fun bs => (lookF bs).filter fun y => Nat.beq y.2 n
def decodeF (w : Nat) : Option (Mop × Nat) :=
  ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].findSome? fun n => nat (Nat.mod w (Nat.pow 256 n)) (whole n)).bind fun x =>
    if 0 < x.2 ∧ x.2 ≤ 15 then (of x.1).map (·, x.2) else none
theorem spell_mod (n : Nat) : ∀ w, spell (w % 256 ^ n) n = spell w n := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro w
    rw [spell, spell, Nat.pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1
    exact BitVec.eq_of_toNat_eq (Nat.mod_mul_right_mod w 256 _)
theorem decodeF_eq : decodeF = decode := by
  funext w
  have all {f g : Nat → Option (Instr × Nat)} : ∀ l : List Nat, (∀ n ∈ l, f n = g n) → l.findSome? f = l.findSome? g := fun l h => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.findSome?_cons, List.findSome?_cons, h a List.mem_cons_self, ih fun n m => h n (List.mem_cons_of_mem _ m)]
  unfold decodeF decode X86.decode
  refine congrArg (Option.bind · _) (all (List.range' 1 15) fun n m => ?_)
  have l : n ≤ 15 := by have := List.mem_range'_1.1 m; omega
  rw [nat_eq, whole, spelt_eq, lookF_eq, (take_spell 15 w n l).1, (take_spell 15 w n l).2, show Nat.mod w (Nat.pow 256 n) = w % 256 ^ n from rfl, spell_mod]
  congr 1
  funext y
  rw [decide_eq_true l, Bool.and_true, Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]
def fast : Target := { target with decode := decodeF }
theorem fast_eq : fast = target := by rw [fast, decodeF_eq]; rfl

end Small.X64
