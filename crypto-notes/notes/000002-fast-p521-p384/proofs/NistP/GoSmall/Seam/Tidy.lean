import NistP.GoSmall.Check.Tree
/-! # What only the trees can say of the arguments of a call -/
namespace NistP.GoSmall.Seam
open Trace

/-- Places, lengths or counts from 2^32 on, or below zero. -/
def vast (k : Call) : Bool := k.args.any fun
  | .cell a | .items a | .int (.ofNat a) => Nat.ble 4294967296 a
  | .int (.negSucc _) => true
  | .cells a n | .tab _ a n => Nat.ble 4294967296 (Nat.add a n)
  | _ => false

/-- The two groups of cells in a trioSpace are different cells. -/
def grouped (k : Call) : Bool := match k.args with | .cells u n :: .items _ :: .cells w _ :: _ => u + n ≤ w && n != 0 | _ => true

/-- Behind the space, table and digits of a lookup stand where Go has them (`Vector.looked` takes them in any order). -/
def ordered (k : Call) : Bool :=
  let untabled (r : List Arg) := r.all fun | .tab .. => false | _ => true
  match k.args with
  | .cells .. :: .items _ :: .cells .. :: r => match r.drop 8 with
    | _ :: .tab .. :: .items _ :: _ => true
    | r => untabled r
  | .items _ :: .cells .. :: r => match r.drop 11 with
    | _ :: _ :: .tab .. :: .items n :: r => Nat.beq r.length (n + 1)
    | a :: b :: .items n :: r => untabled (a :: b :: r) || match r.drop n with | [.tab ..] => true | _ => false
    | r => untabled r
  | _ => true

/-- A unit on words, which arm64 alone has. -/
def armed (k : Call) : Bool := match k.args with
  | [.cell _] | [.cell _, .cell _] | [.cell _, .cell _, .cell _] => false
  | .cell _ :: _ => ["scanThree", "mulWords", "sqrWords", "addWords", "subWords", "doubleWords", "stepsWords"].contains k.name
  | _ => false

def counted (k : Call) : Bool := k.args.all fun | .const _ => false | _ => true

/-- Arguments have the kinds of Go's parameters where the plans take others too: entry has two arrays, no digit is negative, split is given nine words,
and woven a whole list of constants. -/
def ending : List Arg → Bool
  | .int (.negSucc _) :: .tab .. :: _ => false
  | _ :: .tab .. :: .cells .. :: .cells .. :: _ => true
  | _ :: .tab .. :: .cells .. :: _ | .int _ :: .cells .. :: .int _ :: _ => false
  | _ => true
def listed : List Arg → Bool
  | .cells .. :: _ :: _ :: .items n :: l => Nat.beq l.length n && l.all fun | .const _ => true | _ => false
  | _ => true
def typed (k : Call) : Bool := ending k.args.reverse && match k.args with | .items _ :: .cells .. :: r => listed (r.drop 11) | _ => true

/-- The lists that touch and writeDER read are as long as they say. -/
def lists (k : Call) : Bool := match k.args with
  | .tab .. :: .items n :: r => Nat.beq r.length (n + 1)
  | .items n :: .const c :: r => match (Arg.const c :: r).drop n with | .items m :: x => Nat.beq x.length m | _ => true
  | _ => true

def tidy' (arm : Bool) (k : Call) : Bool := !vast k && (grouped k && (ordered k && (!armed k || arm && counted k)))
def tidy (arm : Bool) (k : Call) : Bool := tidy' arm k && (typed k && lists k)
theorem tidy_typed {a k} (h : tidy a k = true) : typed k = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1
theorem tidy_lists {a k} (h : tidy a k = true) : lists k = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).2
theorem tidy_small {a k} (h : tidy a k = true) : ¬ vast k = true := by replace h := (Bool.and_eq_true_iff.1 h).1; simp [tidy'] at h; simp [h.1]
theorem tidy_grouped {a k} (h : tidy a k = true) : grouped k = true := by replace h := (Bool.and_eq_true_iff.1 h).1; simp [tidy'] at h; exact h.2.1
theorem tidy_ordered {a k} (h : tidy a k = true) : ordered k = true := by replace h := (Bool.and_eq_true_iff.1 h).1; simp [tidy'] at h; exact h.2.2.1
theorem tidy_armed {k} (h : tidy false k = true) : armed k = false := by replace h := (Bool.and_eq_true_iff.1 h).1; simp [tidy'] at h; exact h.2.2.2
theorem tidy_counted {a k} (h : tidy a k = true) (e : armed k = true) : counted k = true := by replace h := (Bool.and_eq_true_iff.1 h).1; simp [tidy', e] at h; exact h.2.2.2.2
theorem tidy_arm {a k} (h : tidy a k = true) : tidy true k = true := by
  simp only [tidy, tidy', Bool.and_eq_true, Bool.or_eq_true, true_and] at h ⊢; exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.imp_right (·.2)⟩, h.2⟩

end NistP.GoSmall.Seam
