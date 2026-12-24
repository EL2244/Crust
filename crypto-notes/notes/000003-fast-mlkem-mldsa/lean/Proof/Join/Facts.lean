import Proof.Join.Defs
import Proof.Top.Backs
import Mathlib.Tactic.DeriveCountable
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List
/-! # Traces of contracts, names of stand-ins, and a second memory for each call -/
namespace PQ.Join
open NistP.Edge PQ.Top

instance : Countable Char := ⟨Char.toNat, fun _ _ => Char.toNat_inj.1⟩
instance : Countable String := ⟨⟨_, (Countable.exists_injective_nat' (α := List Char)).choose_spec.comp fun _ _ => String.toList_inj.1⟩⟩
deriving instance Countable for Ptr, Val, Event

/-! ## The leakage of a contract can be read from the trace -/

def Touches (t : List Event) : Prop := ∀ e ∈ t, ∃ b o n, e = .touch b o n

theorem touches (g : Sig) (m a) : Touches (g.touched m a) := fun _ h => let ⟨_, _, e⟩ := List.mem_map.1 h; ⟨_, _, _, e.symm⟩

theorem spelled_inj : ∀ {s s' t t'}, Touches t → Touches t' → spelled s ++ t = spelled s' ++ t' → s = s' ∧ t = t'
  | [], [], _, _, _, _, e => ⟨rfl, e⟩
  | [], b :: _, t, _, h, _, e => by
    obtain ⟨_, _, _, k⟩ := h (.word b.length) (by rw [show t = _ from e]; exact List.mem_cons_self ..); cases k
  | b :: _, [], _, t, _, h, e => by
    obtain ⟨_, _, _, k⟩ := h (.word b.length) (by rw [show t = _ from e.symm]; exact List.mem_cons_self ..); cases k
  | a :: s, b :: s', t, t', h, h', e => by
    simp only [spelled, List.flatMap_cons, List.cons_append, List.append_assoc, List.cons.injEq, Event.word.injEq] at e
    obtain ⟨x, y⟩ := List.append_inj e.2 (by simp [e.1])
    obtain rfl := List.map_injective_iff.2 (fun x y k => BitVec.eq_of_toNat_eq (Event.word.inj k)) x
    obtain ⟨rfl, rfl⟩ := spelled_inj h h' y
    exact ⟨rfl, rfl⟩

theorem spelled_ne {s t n} (h : Touches t) : spelled s ++ t ≠ [.touch 0 0 0, .word n] := fun e => by
  cases s with
  | nil => obtain ⟨_, _, _, k⟩ := h (.word n) (by rw [show t = _ from e]; simp); cases k
  | cons => simp [spelled] at e

theorem unmarked {s t} (h : Touches t) : (spelled s ++ t).countP mark = 0 := List.countP_eq_zero.2 fun e he => by
  rcases List.mem_append.1 he with he | he
  · simp only [spelled, List.mem_flatMap, List.mem_cons, List.mem_map] at he
    obtain ⟨_, _, rfl | ⟨_, _, rfl⟩⟩ := he <;> simp [mark]
  · obtain ⟨_, _, _, rfl⟩ := h e he; simp [mark]

open Classical in
noncomputable def unspell (l : List Event) : List Bytes × List Event := epsilon fun x => Touches x.2 ∧ spelled x.1 ++ x.2 = l

theorem unspell_eq {s t} (h : Touches t) : unspell (spelled s ++ t) = (s, t) :=
  have := Classical.epsilon_spec (p := fun x : List Bytes × List Event => Touches x.2 ∧ spelled x.1 ++ x.2 = spelled s ++ t) ⟨(s, t), h, rfl⟩
  Prod.ext (spelled_inj this.1 h this.2).1 (spelled_inj this.1 h this.2).2

theorem dim_id {S : String → Bool} {l : List Event} (h : ∀ f a, .call f a ∈ l → S f = false) : l.map (dim S) = l := by
  rw [List.map_congr_left (g := id), List.map_id]
  intro e he; cases e <;> try rfl
  simp [dim, h _ _ he]

theorem dim_unmarked {S} {l : List Event} (h : l.countP mark = 0) : l.map (dim S) = l :=
  dim_id fun _ _ he => absurd rfl (List.countP_eq_zero.1 h _ he)

/-! ## Names -/

def stands (f : String) : Bool := (kinds.map (·.1)).contains f

theorem kinds_nodup : (kinds.map (·.1)).Nodup := .of_map code (by decide +kernel)

theorem helpers_free : stands "spoil" = false ∧ stands "verify_c" = false ∧ stands "memcmp" = false := by decide +kernel

theorem lookup_at {α : Type} : ∀ {l : List (String × α)} {i : Nat} {f x}, (l.map (·.1)).Nodup → l[i]? = some (f, x) → l.lookup f = some x
  | _ :: _, 0, _, _, _, e => by cases e; simp
  | (g, _) :: l, i + 1, f, x, n, e => by
    have := List.nodup_cons.1 n
    have : f ≠ g := fun k => this.1 (k ▸ List.mem_map_of_mem (f := (·.1)) (List.mem_of_getElem? (l := l) e))
    rw [List.lookup_cons, beq_false_of_ne this]; exact lookup_at ‹_ ∧ _›.2 e

theorem standins_names : standins.map (·.1) = kinds.map (·.1) := by
  rw [standins, List.map_map]; conv => rhs; rw [← List.zipIdx_map_fst 0 kinds, List.map_map]
  rfl

theorem linked_at {P : Program} {i : Nat} {f} {k : Kind} (h : kinds[i]? = some (f, k)) : (linked P).funcs.lookup f = some (k.func i) := by
  rw [linked, List.lookup_append, lookup_at (i := i) (standins_names ▸ kinds_nodup) (by simp [standins, List.getElem?_zipIdx, h]; rfl)]; rfl

theorem linked_else {P : Program} {f} (h : stands f = false) : (linked P).funcs.lookup f = P.funcs.lookup f := by
  rw [linked, List.lookup_append, List.lookup_eq_none_iff.2, Option.none_or]
  intro e he
  have : e.1 ∈ kinds.map (·.1) := standins_names ▸ List.mem_map_of_mem he
  exact bne_iff_ne.2 fun k => by simp [stands, -List.mem_map, k, this] at h

theorem kinds_one {i j : Nat} {f k k'} (h : kinds[i]? = some (f, k)) (h' : kinds[j]? = some (f, k')) : i = j ∧ k = k' := by
  have : i = j := (List.Nodup.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 h).1) kinds_nodup).1 (by simp [h, h'])
  subst this; cases h.symm.trans h'; exact ⟨rfl, rfl⟩

/-! ## A block with one more byte -/

def grow (m : Mem) (b : Nat) : Mem := m.modify b fun x => { x with cells := x.cells.push .unset }

theorem cell_grow (m : Mem) (b) : (grow m b).cell = m.cell := by
  funext c o
  simp only [Mem.cell, grow, Array.getElem?_modify]
  split
  · cases m[c]? with
    | none => rfl
    | some x => simp only [Option.map_some, Option.bind_some, Array.getElem?_push]; split <;> simp [*]
  · rfl

theorem read_grow (m : Mem) (b) : (grow m b).read = m.read := by funext p n; simp [Mem.read, cell_grow]

theorem ok_grow {m : Mem} {b p n al} (h : m.ok p n al = true) : (grow m b).ok p n al = true := by
  simp only [Mem.ok, grow, Array.getElem?_modify] at *
  cases e : m[p.blk]? <;> rw [e] at h
  · cases h
  · split
    · simp only [Option.map_some, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, Array.size_push] at *
      exact ⟨⟨h.1.1, by omega⟩, h.2⟩
    · exact h

theorem fits_grow {g : Sig} {m a b} (h : g.Fits m a) : g.Fits (grow m b) a := by
  obtain ⟨len, l, e, k, ap⟩ := h
  refine ⟨len, l, ?_, fun x hx => ⟨ok_grow (k x hx).1, fun w => ?_⟩, ap⟩
  · rw [← e]; congr 1; funext x
    obtain ⟨p, v⟩ := x
    cases p <;> cases v <;> simp [Param.areas, pointerAt, read_grow, show (grow m b).size = m.size by simp [grow]]
  · have := (k x hx).2 w
    simp only [Mem.room, Bool.and_eq_true, widen, Bool.false_eq_true, ite_false] at this ⊢
    refine ⟨ok_grow this.1, ?_⟩
    have := this.2
    simp only [grow, Array.getElem?_modify]
    cases e : m[x.at'.blk]? <;> rw [e] at this <;> split <;> exact this

theorem inCells_grow (g : Sig) (m a b) : g.inCells (grow m b) a = g.inCells m a := by
  unfold Sig.inCells; congr 1; funext x
  obtain ⟨p, v⟩ := x
  cases p <;> cases v <;> simp [spanCells, pointerAt, read_grow, show (grow m b).size = m.size by simp [grow]]

theorem loaded_grow {P : Program} {m} (h : P.Loaded m) : P.Loaded (grow m P.data.length) := fun g d e => by
  have := (List.getElem?_eq_some_iff.1 e).1
  rw [grow, Array.getElem?_modify, ite_eq_right (by omega), h g d e]

theorem extent_grow {m : Mem} {b} (h : b < m.size) : (grow m b).extent b = m.extent b + 1 := by
  simp [Mem.extent, grow, Array.getElem_modify, h]

theorem Keeps.extent {m m' : Mem} {b} (h : Keeps m m') (lt : b < m.size) : b < m'.size ∧ m'.extent b = m.extent b := by
  have := h b lt
  simp only [form, Array.getElem?_eq_getElem lt, Option.map_some, Option.map_eq_some_iff, Prod.mk.injEq] at this
  obtain ⟨x, e, k, -⟩ := this
  exact ⟨(Array.getElem?_eq_some_iff.1 e).1, by simp [Mem.extent, e, k, lt]⟩

/-- Cells with one filling only are initialised. -/
theorem Fill.only {c b} (h : Fill c b) (one : ∀ b', Fill c b' → b' = b) : c = cells b := by
  refine List.ext_getElem? fun i => ?_
  by_cases lt : i < b.length
  · rcases h.2 i lt with e | e
    · simp [e, cells, lt]
    · have := one (b.set i (b[i] + 1)) ⟨by simpa using h.1, fun j hj => by
        by_cases k : i = j
        · exact .inr (k ▸ e)
        · simpa [List.getElem_set_ne k] using h.2 j (by simpa using hj)⟩
      have := congrArg (·[i]?) this
      simp [lt] at this
  · rw [List.getElem?_eq_none (by have := h.1; omega), List.getElem?_eq_none (by simp [cells]; omega)]

end PQ.Join
