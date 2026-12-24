import NistP.Small.Check.Reading
import NistP.Machine.X86.Twins
import Mathlib.Data.Nat.ModEq
import Isa.ReachTactic
import Isa.Kernel.Quote
import NistP.Kernel.Ours
import NistP.Kernel.Written
/-! # The check of a text, in shares -/
namespace NistP.Small.Reading
open Isa Isa.Core Isa.X86 Lean Elab

abbrev Table := List (Nat × String × Sym × Nat)
def key (n : String) : Nat := n.toList.foldl (256 * · + ·.toNat) 0
def keyed (t : List (String × Sym × Nat)) : Table := t.map fun e => (key e.1, e)
/-- Names are found by their keys. -/
def quick (k : Table) (n : String) : P (Sym × Nat) := match k.lookup (key n) with
  | some e => if e.1 == n then pure e.2 else look (k.map (·.2)) n
  | none => look (k.map (·.2)) n
def distinct : List Nat → Bool
  | [] => true
  | a :: r => r.all (!Nat.beq a ·) && distinct r

theorem lookup_mem {α β} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | (x, y) :: r, h => by
    rw [List.lookup_cons] at h; split at h
    · rename_i e; cases h; exact (beq_iff_eq.1 e) ▸ .head _
    · exact .tail _ (lookup_mem h)
theorem lookup_of {α β} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, (l.map (·.1)).Nodup → (a, b) ∈ l → l.lookup a = some b
  | (x, y) :: r, d, m => by
    rw [List.map_cons, List.nodup_cons] at d
    rcases List.mem_cons.1 m with e | m
    · cases e; simp [List.lookup_cons]
    · have : (a == x) = false := beq_eq_false_iff_ne.2 fun e => d.1 (e ▸ List.mem_map_of_mem (f := (·.1)) m)
      rw [List.lookup_cons, this]; exact lookup_of d.2 m
theorem quick_eq {k : Table} (d : ((k.map (·.2)).map (·.1)).Nodup) : quick k = look (k.map (·.2)) := funext fun n => by
  unfold quick; split
  · rename_i e h
    split
    · rename_i q; cases beq_iff_eq.1 q
      rw [look, lookup_of d (List.mem_map_of_mem (f := (·.2)) (lookup_mem h))]
    · rfl
  · rfl
theorem distinct_nodup : ∀ {l}, distinct l = true → l.Nodup
  | [], _ => .nil
  | a :: r, h => by
    simp only [distinct, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.2 ⟨fun m => by simpa using h.1 a m, distinct_nodup h.2⟩
def apart (l : List Nat) : Bool := (List.range 61).all fun j => distinct (l.filter fun x => Nat.beq (x % 61) j)
theorem apart_nodup {l} (h : apart l = true) : l.Nodup := List.nodup_iff_count.2 fun a => by
  have := List.nodup_iff_count.1 (distinct_nodup (List.all_eq_true.1 h (a % 61) (List.mem_range.2 (Nat.mod_lt _ (by decide))))) a
  rwa [List.count_filter (by simp)] at this
def chars (l : List (List Nat)) : List Str := l.map (·.map Char.ofNat)
def spelled (k : Table) : List (List Nat) := k.map (·.2.1.toList.map Char.toNat)
theorem named {k : Table} (l : List Str) (a : (k.map (·.2)).map (·.1) = l.map String.ofList) (b : apart (l.map (·.foldl (256 * · + ·.toNat) 0)) = true) : ((k.map (·.2)).map (·.1)).Nodup := by
  refine List.Pairwise.of_map key (fun _ _ h e => h (congrArg key e)) (show List.Nodup _ from ?_)
  rw [a, List.map_map, show key ∘ String.ofList = (·.foldl (256 * · + ·.toNat) 0) from funext fun x => by simp [key]]
  exact apart_nodup b

/-- A place in the reading: the state, and the numbers of lines, instructions, labels, blocks and names before it -/
structure Mark where
  s : Place
  n : List Nat
  deriving Inhabited
def Mark.at (a : Mark) (i : Nat) := a.n.getD i 0
def Read.after (r : Read) (a : Mark) : Read := ⟨r.code.drop (a.at 1), r.labels.drop (a.at 2), r.data.drop (a.at 3), r.names.drop (a.at 4)⟩
def slice {α} (l : List α) (a b : Nat) := (l.drop a).take (b - a)
def part (raw : Str → P RawInstr) (k : Table) (r : Read) (a b : Mark) (l : List Str) : Bool :=
  (List.range 5).all (fun i => Nat.ble (a.at i) (b.at i)) && (lines raw (quick k) a.s l).any fun x => x.1 == b.s && x.2.code == slice r.code (a.at 1) (b.at 1) &&
    x.2.labels == slice r.labels (a.at 2) (b.at 2) && x.2.data == slice r.data (a.at 3) (b.at 3) && x.2.names == slice r.names (a.at 4) (b.at 4)
def Part (raw : Str → P RawInstr) (k : Table) (text : List String) (r : Read) (m : List Mark) (i : Nat) : Prop :=
  ∃ l : List Str, slice text ((m.getD i ⟨{}, []⟩).at 0) ((m.getD (i + 1) ⟨{}, []⟩).at 0) = l.map String.ofList ∧ part raw k r (m.getD i ⟨{}, []⟩) (m.getD (i + 1) ⟨{}, []⟩) l = true
theorem Part.of {raw k text r m i} {l : List Str} (a : slice text ((m.getD i ⟨{}, []⟩).at 0) ((m.getD (i + 1) ⟨{}, []⟩).at 0) = l.map String.ofList)
    (b : part raw k r (m.getD i ⟨{}, []⟩) (m.getD (i + 1) ⟨{}, []⟩) l = true) : Part raw k text r m i := ⟨l, a, b⟩
def ended (text : List String) (r : Read) (a : Mark) : Bool :=
  (text.drop (a.at 0)).isEmpty && (r.after a).code.isEmpty && (r.after a).labels.isEmpty && (r.after a).data.isEmpty && (r.after a).names.isEmpty

theorem Read.assoc (a b c : Read) : a ++ b ++ c = a ++ (b ++ c) := by
  show Read.mk (_ ++ _ ++ _) (_ ++ _ ++ _) (_ ++ _ ++ _) (_ ++ _ ++ _) = Read.mk (_ ++ (_ ++ _)) (_ ++ (_ ++ _)) (_ ++ (_ ++ _)) (_ ++ (_ ++ _))
  simp only [List.append_assoc]
theorem lines_append {raw look} : ∀ {s a b}, lines raw look s (a ++ b) = (lines raw look s a).bind fun x => (lines raw look x.1 b).map fun y => (y.1, x.2 ++ y.2)
  | s, [], b => by simp only [List.nil_append, lines, Option.bind_some]; cases lines raw look s b <;> rfl
  | s, l :: a, b => by
    simp only [List.cons_append, lines, lines_append]
    cases line raw look s l <;> simp only [Option.bind_none, Option.bind_some]
    rename_i x; cases lines raw look x.1 a <;> simp only [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some]
    rename_i y; cases lines raw look y.1 b <;> simp only [Option.map_none, Option.map_some]
    rw [Read.assoc]
theorem slice_drop {α} {l : List α} {a b} (h : Nat.ble a b = true) : slice l a b ++ l.drop b = l.drop a := by
  have := Nat.le_of_ble_eq_true h
  rw [slice, show l.drop b = (l.drop a).drop (b - a) by rw [List.drop_drop]; congr 1; omega, List.take_append_drop]

theorem rest {raw k text r m n} (e : ended text r (m.getD n ⟨{}, []⟩) = true) (h : ∀ i < n, Part raw k text r m i) :
    ∀ j i, i + j = n → (lines raw (quick k) (m.getD i ⟨{}, []⟩).s ((text.drop ((m.getD i ⟨{}, []⟩).at 0)).map String.toList)).map (·.2) = some (r.after (m.getD i ⟨{}, []⟩))
  | 0, i, q => by
    cases q
    simp only [ended, Bool.and_eq_true, List.isEmpty_iff] at e
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, f⟩ := e
    rw [Nat.add_zero] at *
    rw [a]; generalize r.after _ = x at *; cases x; simp_all [lines]
  | j + 1, i, q => by
    obtain ⟨l, a, b⟩ := h i (by omega)
    have z := rest e h j (i + 1) (by omega)
    simp only [part, Bool.and_eq_true, List.all_eq_true, List.mem_range, Option.any_eq_true, beq_iff_eq] at b
    obtain ⟨le, x, hx, ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩ := b
    rw [← slice_drop (le 0 (by omega)), a, List.map_append, show (l.map String.ofList).map String.toList = l by simp [Function.comp_def], lines_append, hx, Option.bind_some, b0]
    obtain ⟨y, hy, e'⟩ := Option.map_eq_some_iff.1 z
    rw [hy]; simp only [Option.map_some, e']; congr 1
    show Read.mk .. = Read.mk ..
    simp only [Read.after, b1, b2, b3, b4, slice_drop (le 1 (by omega)), slice_drop (le 2 (by omega)), slice_drop (le 3 (by omega)), slice_drop (le 4 (by omega))]

theorem reads {raw t s text r} {k : Table} {m : List Mark} {n j} (t' : k.map (·.2) = t) (d : ((k.map (·.2)).map (·.1)).Nodup) (last : (text.drop j).getLast? = some "")
    (first : m.getD 0 ⟨{}, []⟩ = ⟨s, [j, 0, 0, 0, 0]⟩) (e : ended text r (m.getD n ⟨{}, []⟩) = true) (h : ∀ i < n, Part raw k text r m i) : Reads raw t s (text.drop j) r := by
  have := rest e h n 0 (by omega)
  rw [first, quick_eq d, t'] at this
  exact ⟨last, t' ▸ d, this⟩

/-- The marks at the lines at (a search) -/
def marks (raw : Str → P RawInstr) (s : Place) (text : List String) (cuts : List Nat) : List Mark × List (String × Nat × Nat) := Id.run do
  let mut (a, out, names) : Mark × List Mark × List (String × Nat × Nat) := (⟨s, [cuts.headD 0, 0, 0, 0, 0]⟩, [], [])
  let mut text := text.drop (cuts.headD 0)
  for b in cuts.tail do
    let x := (lines raw (fun _ => pure (.code 0, 0)) a.s ((text.take (b - a.at 0)).map String.toList)).getD ({}, {})
    text := text.drop (b - a.at 0)
    (a, out, names) := (⟨x.1, [b, a.at 1 + x.2.code.length, a.at 2 + x.2.labels.length, a.at 3 + x.2.data.length, a.at 4 + x.2.names.length]⟩, a :: out, names ++ x.2.names)
  return ((a :: out).reverse, names)

/-- `text_chars x "file" a b` defines x, lines a to b - 1 as lists. -/
elab "text_chars " n:ident f:str a:num b:num : command => do
  let l := ((((← Isa.readSource f.getString).splitOn "\n").drop a.getNat).take (b.getNat - a.getNat)).map (·.toList)
  Command.liftTermElabM do
    let x := (← getCurrNamespace) ++ n.getId
    let ty := toTypeExpr (List Str)
    let mut r := toExpr ([] : List Str)
    for (c, i) in (chunks 200 l).zipIdx.reverse do
      r ← Isa.Kernel.addPlain (x ++ .mkSimple s!"from{i}") ty (c.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) (toTypeExpr Str) (toExpr a) r) r)
    discard <| Isa.Kernel.addPlain x ty r

end NistP.Small.Reading
