import CallerProg.Code
import Lang.ShipKit
import Lang.CNames
import Lang.LogicRefl
import Lang.LinkDef
import Lang.WfSound
import Lang.Loud
import Lang.Heap
import Lang.CTime
/-! What holds of the printed tests of the calling program. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Lang.Kit Threshold.Caller

theorem mem_entries (e : Test) : e ∈ entries := by cases e <;> simp [entries]
/-- The procedures that the entries call and the tables that they read, by the keys of their names. -/
def called : List (Nat × Proc) := known shipped
def procs : List Proc := called.map (·.2)
def tabs : List (Nat × Table) := ((procs ++ shipped).flatMap (·.tables)).foldl (fun l t => if (l.lookup (key t.name)).isSome then l else (key t.name, t) :: l) []
theorem found {α : Type} {l : List (Nat × α)} {u : List α} {k : α → Nat} (h : u.map (fun q => l.lookup (k q)) = u.map some) (q : α) (hq : q ∈ u) :
    q ∈ l.map (·.2) :=
  have ⟨_, _, e, _⟩ := List.lookup_eq_some_iff.1 (List.map_inj_left.1 h q hq)
  List.mem_map.2 ⟨(k q, q), by simp [e], rfl⟩
theorem calls : ((procs ++ shipped).flatMap (·.body.direct)).map (fun q => called.lookup (key q.head.name)) =
    ((procs ++ shipped).flatMap (·.body.direct)).map some := by kernel_rfl
theorem uses : ((procs ++ shipped).flatMap (·.tables)).map (fun t => tabs.lookup (key t.name)) = ((procs ++ shipped).flatMap (·.tables)).map some := by
  kernel_rfl
theorem calls_in : ∀ p ∈ procs ++ shipped, ∀ q ∈ p.body.direct, q ∈ procs := fun p hp q hq => found calls q (List.mem_flatMap.2 ⟨p, hp, hq⟩)
theorem tables_in : ∀ p ∈ procs ++ shipped, ∀ t ∈ p.tables, t ∈ tabs.map (·.2) := fun p hp t ht => found uses t (List.mem_flatMap.2 ⟨p, hp, ht⟩)
def globals : List String := (tabs.map (·.2)).map (·.name) ++ (procs ++ shipped).map (·.head.name)
theorem globals_nodup : globals.Nodup := nodup_of_key (C.uniq_ok (show C.uniq 65521 (globals.map key) = true by decide +kernel))
theorem names_apart : (procs ++ shipped).all (fun p => p.head.names.all fun n => !(globals.map key).contains (key n)) = true := by decide +kernel
theorem fine : procs.all (·.fine) = true ∧ shipped.all (·.top) = true := by decide +kernel

/-- The entries ask no oracle, so that linking changes nothing. -/
theorem unlinked : shipped.map (·.link) = shipped := by kernel_rfl
/-- The program passes the static check on which the printer rests. -/
theorem printable : (Program.check shipped).isOk = true :=
  check_ok (L := procs) (List.all_eq_true.1 fine.1) calls_in (List.all_eq_true.1 fine.2) tables_in globals_nodup
    fun p hp n h => .inl (not_mem (List.all_eq_true.1 (List.all_eq_true.1 names_apart p hp) n h))
/-- It passes the type check for secrets. -/
theorem checked : shipped.all (·.entryChecked) = true := by decide +kernel
/-- Values of the printed entries fit their static widths, and stores and replies are bytes. -/
theorem widths (O : Oracle) (p : Proc) (hp : p ∈ shipped) (ins : List Bytes)
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) : trace O p.tight ins = trace O p ins ∧ ∀ e ∈ trace O p ins, e.Words :=
  widths_sound printable hp hi fun _ _ _ _ => rfl
/-- Values that are printed plainly are public. -/
theorem loud (p : Proc) (hp : p ∈ shipped) : p.loud.entryChecked = true ∧ ∀ O ins, marks O p.loud ins = marks O p ins :=
  ⟨Proc.loud_checked (List.all_eq_true.1 checked p hp), fun O ins => Proc.loud_marks O p ins⟩
/-- Arrays passed by reference, as in the printed text, give the same events. -/
theorem references (O : Oracle) (p : Proc) (hp : p ∈ shipped) (ins : List Bytes) :
    heapTrace O p ins = trace O p ins := references_sound printable hp O ins
/-- The tree from which the C text is printed, run by the rules of C99, has the events of a call that does not fault. -/
theorem printed (O : Oracle) (p : Proc) (hp : p ∈ shipped) (ins : List Bytes)
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) (hn : .fault ∉ trace O p ins) :
    C.events O p ins = marks O p ins := C.printed_sound printable hp O hi hn
/-- What is seen of an event from outside: not the secret part of a store, and not the private part of a reply. -/
def outside : Ev Store → Ev Bytes
  | .leak l => .leak l | .hash d l n => .hash d l n | .reveal l => .reveal l | .commit s => .commit s.1
  | .reply a _ => .reply a [] | .fault => .fault
/-- **Timing of the C text.** Two calls of a printed entry on the same public inputs that reveal, commit and reply the same show
the same in the tree from which the C text is printed. -/
theorem printed_time (O : Oracle) (p : Proc) (hp : p ∈ shipped) (pub inp msg sec sec' priv priv' coins coins' : Bytes)
    (hl : sec.length = sec'.length ∧ priv.length = priv'.length ∧ coins.length = coins'.length) (ins ins' : List Bytes)
    (e : ins = [pub, sec, inp, msg, priv, coins]) (e' : ins' = [pub, sec', inp, msg, priv', coins'])
    (hi : ∀ b ∈ ins ++ ins', b.length < 2 ^ 64 ∧ AllBelow 256 b) (hn : Ev.fault ∉ trace O p ins ∧ Ev.fault ∉ trace O p ins')
    (h : (marks O p ins).map outside = (marks O p ins').map outside) :
    (C.timed O p ins).map outside = (C.timed O p ins').map outside :=
  C.entry_time printable hp (List.all_eq_true.1 checked p hp) O
    ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ hl e e' hi hn h
def cKeys : List Nat := C.outerKeys (tabs.map (·.2)) procs shipped
/-- In the C text, names and the numbers of the trees stand for the same things, and no name hides another. -/
theorem names_match (P : Program) (h : Program.check shipped = .ok P) : C.Names P :=
  C.names_ok h calls_in tables_in globals_nodup (show C.uniq 65521 cKeys = true by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (List.all_eq_true.1 (show (procs ++ shipped).all (C.good cKeys) = true by decide +kernel))
end Threshold.CCode
