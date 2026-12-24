import MoulinProg.ShipFine
import MoulinProg.ShipFineB
import MoulinProg.ShipTypes
import MoulinProg.StaticC
import MoulinProg.ShipNamesC
import Lang.LogicRefl
import Lang.Link
import Lang.WfSound
import Lang.Loud
import Lang.Heap
import MoulinProg.NamesRust
import Lang.CTime
import Lang.RTime
/-! What holds of the printed program. -/
namespace Threshold.MoulinProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JCode

theorem linkable (e : Moulin.Entry) : (entry e).body.linkable = true := (JPf.entry_bare' e).2
/-- **Linking.** The entry with Keccak in the place of xof has the events of the entry under the oracle Keccak, with the
leakage of the sponge, a function of lengths, in the place of each call. -/
theorem linked (O : Oracle) (e : Moulin.Entry) (ins : List Bytes) :
    trace O (entry e).link ins = expand (trace keccakOracle (entry e) ins) := link_trace O _ (linkable e) ins
theorem linked_asm (O : Oracle) (ins : List Bytes) :
    trace O j_asm.link ins = expand (trace keccakOracle j_asm ins) := link_trace O _ (by decide +kernel) ins
/-- Keccak itself is called only inside the four procedures of ML-KEM, which ask no oracle. -/
theorem apart (e : Moulin.Entry) : KemApart.apart (entry e).body = true ∧ KemApart.apart j_asm.body = true := ⟨JPf.entry_apart e, JPf.asm_apart⟩
/-- The printed program is the list of the linked entries and Assemble. -/
theorem shipped : JCode.shipped = (entries.map fun e => (entry e).link) ++ [j_asm.link] := rfl
/-- It passes the static check on which the printers rest. -/
theorem printable : (Program.check JCode.shipped).isOk = true :=
  check_ok (L := JPf.linkL) (all_parts fine0 fine1 fine2 fine3) calls_in (List.all_eq_true.1 tops_fine) tables_in globals_nodup
    fun p hp n h => (Bool.or_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 apart_all p hp) n h)).imp
      (fun o m => C.out_ok o (List.mem_map_of_mem m)) not_mem
/-- It passes the type check for secrets, with Keccak linked. -/
theorem shipped_checked : JCode.shipped.all (·.entryChecked) = true := linked_checked
/-- Values of the printed entries fit their static widths, and stores and replies are bytes. -/
theorem widths (O : Oracle) (p : Proc) (hp : p ∈ JCode.shipped) (ins : List Bytes)
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) : trace O p.tight ins = trace O p ins ∧ ∀ e ∈ trace O p ins, e.Words :=
  widths_sound printable hp hi fun _ _ _ _ => rfl
/-- Values that are printed plainly are public: the entry that shows them in its leakage passes the type check and has the same
other events. -/
theorem loud (p : Proc) (hp : p ∈ JCode.shipped) :
    p.loud.entryChecked = true ∧ ∀ O ins, marks O p.loud ins = marks O p ins :=
  ⟨Proc.loud_checked (List.all_eq_true.1 shipped_checked p hp), fun O ins => Proc.loud_marks O p ins⟩
/-- Arrays passed by reference, as in the printed text, give the same events. -/
theorem references (O : Oracle) (p : Proc) (hp : p ∈ JCode.shipped) (ins : List Bytes) :
    heapTrace O p ins = trace O p ins := references_sound printable hp O ins
/-- The tree from which the C text is printed, run by the rules of C99, has the events of a call that does not fault. -/
theorem printed (O : Oracle) (p : Proc) (hp : p ∈ JCode.shipped) (ins : List Bytes)
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) (hn : .fault ∉ trace O p ins) :
    C.events O p ins = marks O p ins := C.printed_sound printable hp O hi hn
/-- The same for the tree from which the Rust text is printed: it runs without a panic. -/
theorem printed_rust (O : Oracle) (p : Proc) (hp : p ∈ JCode.shipped) (ins : List Bytes)
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) (hn : .fault ∉ trace O p ins) :
    Rust.events O p ins = marks O p ins := Rust.printed_sound printable hp O hi hn
/-- What is seen of an event from outside: not the secret part of a store, and not the private part of a reply. -/
def outside : Ev Store → Ev Bytes
  | .leak l => .leak l | .hash d l n => .hash d l n | .reveal l => .reveal l | .commit s => .commit s.1
  | .reply a _ => .reply a [] | .fault => .fault
/-- **Timing of the C text.** Two calls of a printed entry on the same public inputs that reveal, commit and reply the same show
the same in the tree from which the C text is printed. -/
theorem printed_time (O : Oracle) (p : Proc) (hp : p ∈ JCode.shipped) (pub inp msg sec sec' priv priv' coins coins' : Bytes)
    (hl : sec.length = sec'.length ∧ priv.length = priv'.length ∧ coins.length = coins'.length) (ins ins' : List Bytes)
    (e : ins = [pub, sec, inp, msg, priv, coins]) (e' : ins' = [pub, sec', inp, msg, priv', coins'])
    (hi : ∀ b ∈ ins ++ ins', b.length < 2 ^ 64 ∧ AllBelow 256 b) (hn : Ev.fault ∉ trace O p ins ∧ Ev.fault ∉ trace O p ins')
    (h : (marks O p ins).map outside = (marks O p ins').map outside) :
    (C.timed O p ins).map outside = (C.timed O p ins').map outside :=
  C.entry_time printable hp (List.all_eq_true.1 shipped_checked p hp) O
    ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ hl e e' hi hn h
/-- The same for the Rust text, in a release build. -/
theorem printed_time_rust (O : Oracle) (p : Proc) (hp : p ∈ JCode.shipped) (pub inp msg sec sec' priv priv' coins coins' : Bytes)
    (hl : sec.length = sec'.length ∧ priv.length = priv'.length ∧ coins.length = coins'.length) (ins ins' : List Bytes)
    (e : ins = [pub, sec, inp, msg, priv, coins]) (e' : ins' = [pub, sec', inp, msg, priv', coins'])
    (hi : ∀ b ∈ ins ++ ins', b.length < 2 ^ 64 ∧ AllBelow 256 b) (hn : Ev.fault ∉ trace O p ins ∧ Ev.fault ∉ trace O p ins')
    (h : (marks O p ins).map outside = (marks O p ins').map outside) :
    (Rust.timed O p ins).map outside = (Rust.timed O p ins').map outside :=
  Rust.entry_time printable hp (List.all_eq_true.1 shipped_checked p hp) O
    ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ hl e e' hi hn h
/-- In the C text, names and the numbers of the trees stand for the same things, and no name hides another. -/
theorem names_match (P : Program) (h : Program.check JCode.shipped = .ok P) : C.Names P := c_names h
/-- The same for the Rust text. -/
theorem names_match_rust (P : Program) (h : Program.check JCode.shipped = .ok P) : Rust.NamesMatch P := shipped_names_rust h
end Threshold.MoulinProg
