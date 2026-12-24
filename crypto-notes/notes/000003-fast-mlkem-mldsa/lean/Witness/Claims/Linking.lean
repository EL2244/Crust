import TCB.Link
import TCB.Standins
import Witness.Claims.Run
import Proof.Routine.Extract
/-! # A linked file runs as it does alone -/
namespace PQ.Linking
open NistP.Edge Controls Port
open Top (u64 calling)

def s32 : Ty := ⟨32, true, false⟩
/-- Numbers and pointers pass through private functions, the first of which adds the byte in the constant data of its file. -/
def num (n : Nat) : Code := calling "add" [.num n]
def same (c : Code) : Code := calling "same" [c]
def at' (x o : Nat) : Code := .step 1 u64 (same (.get x)) (num o)

/-- Each form of code that has operands, with calls in all of them. -/
def every : Code :=
  .scope 0 (num 15) 8 <| [
    .set 1 (.alloca (num 15)), .fill (at' 0 0) (num 2) (num 7), .copy false (at' 1 0) (at' 0 0) (num 3),
    .apart (at' 0 0) (num 1) (at' 0 2) (num 1), .store 1 (.narrow (at' 1 1) (num 0)) (.cast s32 u64 (num 8)), .set 2 (num 0),
    .loop (.ite (.bin .lt s32 (.get 2) (num 2)) (same (.get 2)) (.seq (num 0) .brk)) (.set 2 (.bin .add s32 (same (.get 2)) (num 0))),
    .ite (.bin .lt s32 (num 0xfffffffe) (num 0)) (.set 2 (.bin .sub s32 (.get 2) (num 0))) .stop,
    .call (.ite (num 0) (.fn "add") (.fn "same")) (.arg (num 0) .nil), calling "outside" [num 0, num 1]].foldr .seq
    (.ret (.bin .add u64 (.bin .mul u64 (num 99) (.get 2)) (.bin .add u64 (.load 1 (at' 1 1)) (.load 1 (at' 1 2)))))

def adding (more : List (String × Func)) (k : Nat) : Program :=
  ⟨("add", ⟨1, 1, .ret (.bin .add u64 (.get 0) (.load 1 (.glob 0)))⟩) :: more, [(1, [.val 1 (.int k)])]⟩

def file : Program := adding [("same", ⟨1, 1, .ret (.get 0)⟩), ("fastpq_every", ⟨0, 3, every⟩)] 1
def other : Program := adding [("fastpq_other", ⟨0, 0, .ret (num 0)⟩)] 20
def top : Program := adding [("main", ⟨0, 0, .ret (.bin .add u64 (num 0) (.bin .add u64 (calling "fastpq_every" []) (calling "fastpq_other" [])))⟩),
  ("private", ⟨0, 0, .ret (same (.num 1))⟩)] 100
def library : Program := link top [("o", other), ("f", file)]

def run (P : Program) (f : String) : Out :=
  big P (fun g _ m => if g = "outside" then some (.unset, m) else none) (fun _ _ _ => []) 100 (.call f []) #[]
    (P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none, 0⟩ : Block)).toArray

def seen : Out → Option (End × List Event)
  | .ends e _ _ l => some (e, l)
  | _ => none

/-- The blocks come after the data of the two other files, and the private functions bear the name of the file. -/
def moved : Event → Event
  | .touch b o n => .touch (2 + b) o n
  | .call "add" l => .call "f.add" l
  | .call "same" l => .call "f.same" l
  | e => e

theorem alone : (seen (run file "fastpq_every")).map (·.1) = some (.ok [.int 212]) :=
  of_decide_eq_true (by kernel_rfl)

theorem linked : seen (run library "fastpq_every") = (seen (run file "fastpq_every")).map fun x => (x.1, x.2.map moved) :=
  of_decide_eq_true (by kernel_rfl)

/-- Each file uses its own `add` and its own data, and the private functions of a file are out of reach of the others. -/
theorem separate : (seen (run library "main")).map (·.1) = some (.ok [.int 332]) ∧ run library "private" matches .stuck :=
  of_decide_eq_true (by kernel_rfl)

def computing (o : Op) (a b : Nat) : Program := link ⟨[], []⟩ [("f", ⟨[("fastpq_f", ⟨0, 0, .ret (.bin o s32 (.num a) (.num b))⟩)], []⟩)]

/-- Signed sums, products and shifts wrap around; the quotient of the least number by -1 has no value. -/
theorem wraps : (∀ x ∈ [(Op.add, 0x7fffffff, 1, 0x80000000), (.sub, 0x80000000, 1, 0x7fffffff), (.mul, 0x10000, 0x10000, 0), (.shl, 0xffffffff, 1, 0xfffffffe)],
      (seen (run (computing x.1 x.2.1 x.2.2.1) "fastpq_f")).map (·.1) = some (.ok [.int x.2.2.2])) ∧
    ∀ o ∈ [Op.div, .mod], run (computing o 0x80000000 0xffffffff) "fastpq_f" matches .stuck :=
  of_decide_eq_true (by kernel_rfl)

theorem distinct : Distinct library := ⟨by decide +kernel, by simp [library, link, append, top, other, file, adding, Val.nat]⟩

/-- A function that two files define, and pointers in constant data, which linking does not move. -/
theorem clashes : ¬Distinct (link other [("o", other)]) ∧ ¬Distinct ⟨[], [(8, [.val 8 (.fn "add")])]⟩ ∧ ¬Distinct ⟨[], [(8, [.val 8 (.ptr ⟨0, 0, 8, 0⟩)])]⟩ :=
  ⟨fun h => absurd h.1 (by decide +kernel), fun h => (nomatch h.2 _ (.head _) _ _ (.head _)), fun h => nomatch h.2 _ (.head _) _ _ (.head _)⟩

end PQ.Linking
