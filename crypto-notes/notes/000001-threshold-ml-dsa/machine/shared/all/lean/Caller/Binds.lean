import Caller.Base
/-! The line of an approval binds what it names, unless two of the strings that were hashed for it collide. -/
namespace Threshold.Caller

/-- What the line of a key run names: entry, numbers, task, both namings with their descriptions, and the hash of the public key. -/
structure Named where
  (e d other : Nat) (task : Bytes) (own their : Bytes × Bytes) (key : Bytes)
def Named.line (n : Named) (mark : Bytes) : Bytes :=
  let h (y : Bytes × Bytes) := marked mark (word y.1 y.2)
  approval n.e n.d n.other n.task (if n.e = 3 then List.replicate 64 0 else h n.own) (if n.e = 1 then List.replicate 64 0 else h n.their) n.key mark
def Named.hashed (n : Named) (mark : Bytes) : List Bytes :=
  n.line mark :: [n.own, n.their].flatMap fun y => [y.1, y.2, sha3 y.1 ++ sha3 y.2, mark ++ word y.1 y.2]
def Named.Ok (n : Named) : Prop := n.e ∈ [1, 3, 4] ∧ (∀ v ∈ n.task, v < 256) ∧ ∀ v ∈ n.key, v < 256
/-- None of the nine pairs of strings that were hashed at one place for the two lines is a collision. -/
def Named.Apart (n n' : Named) (mark : Bytes) : Prop := ∀ p ∈ (n.hashed mark).zip (n'.hashed mark), sha3 p.1 = sha3 p.2 → p.1 = p.2
/-- Two lines with one hash name the same run, but for a collision. -/
def Binds : Prop := ∀ (n n' : Named) (mark : Bytes), n.Ok → n'.Ok → sha3 (n.line mark) = sha3 (n'.line mark) → n.Apart n' mark →
  n.e = n'.e ∧ n.d = n'.d ∧ n.other = n'.other ∧ n.key = n'.key ∧ (n.e ≠ 1 → n.task.take 64 = n'.task.take 64 ∧ n.their = n'.their) ∧ (n.e ≠ 3 → n.own = n'.own)
end Threshold.Caller
