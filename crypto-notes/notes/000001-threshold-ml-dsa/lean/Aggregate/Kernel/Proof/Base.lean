import Aggregate.Circuit.Statement.Fidelity.Limbs

namespace Aggregate.Iop.Fidelity.Kernel

structure Chk where
  plain : Nat → Lc Q → Lc Q → Lc Q → Bool
  grp : Nat → List (Lc Q × Lc Q) → Lc Q → Bool
  lin : Nat → Lc Q → Bool
  unit : Nat → Bool
  and : Nat → Bool

structure Ok (K : Chk) (s : Sh Q) : Prop where
  bad : s.bad = false
  plain : ∀ r ∈ s.plain, K.plain r.1 r.2.1 r.2.2.1 r.2.2.2 = true
  grp : ∀ r ∈ s.grp, K.grp r.1 r.2.1 r.2.2 = true
  lin : ∀ r ∈ s.lin, K.lin r.1 r.2 = true
  unit : ∀ u ∈ s.ran, K.unit u = true
  ands : ∀ n ∈ s.ands, n < s.nand
  and : ∀ n, n < s.nand → K.and n = true

@[reducible] def nv (x : UInt64) : Nat := x.toBitVec.toFin.1
def mk64 (n : Nat) (h : n < 2 ^ 64) : UInt64 := ⟨⟨⟨n, h⟩⟩⟩

def u0 : UInt64 := mk64 0 (by decide)
def u1 : UInt64 := mk64 1 (by decide)
def q0 : Q := ⟨u0, u0, u0, u0⟩
def q1 : Q := ⟨u1, u0, u0, u0⟩
def qy : Q := ⟨u0, u1, u0, u0⟩
def qy2 : Q := ⟨u0, u0, u1, u0⟩
def qy3 : Q := ⟨u0, u0, u0, u1⟩

def pack (p : Q) : Nat :=
  Nat.lor (Nat.lor (nv p.a) (Nat.shiftLeft (nv p.b) 64))
    (Nat.lor (Nat.shiftLeft (nv p.c) 128) (Nat.shiftLeft (nv p.d) 192))

def force {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl

end Aggregate.Iop.Fidelity.Kernel
