import NistP.Edge.QuietSound
/-! # Runs that end -/
namespace NistP.Edge.Time
open NistP.Edge.Q

/-- The constant data, then buffers of the sizes `l`, filled with the byte `b`. -/
def memory (P : Program) (b : UInt8) (l : List Nat) : Mem :=
  (P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Block)).toArray ++
    (l.map fun n => (⟨.replicate n (.byte b), true, 8, none⟩ : Block)).toArray

theorem memory_loaded (P : Program) (b : UInt8) (l : List Nat) : P.Loaded (memory P b l) := fun g d h => by
  have : g < P.data.length := (List.getElem?_eq_some_iff.1 h).1
  rw [memory, Array.getElem?_append_left (by simpa using this)]
  simp [h]

/-- Pointers to the buffers, with the numbers `x` at their places. -/
def arguments (P : Program) (l : List Nat) (x : List (Nat × Nat)) : List Val :=
  x.foldl (fun a e => a.insertIdx e.1 (.int e.2)) (l.zipIdx.map fun e => .ptr ⟨P.data.length + e.2, 0, e.1, 0⟩)

def Met (P : Program) (X : Outside) (f : String) : Prop :=
  ∃ args m v m' seen, P.Loaded m ∧ (∀ a ∈ args, a.before m.size) ∧ Runs P X f args m v m' seen

def ends (P : Program) (X : Outside) (f : String) (l : List Nat) (x : List (Nat × Nat)) : Bool :=
  (arguments P l x).all (·.before (memory P 7 l).size) &&
  match run P X 100000 f (arguments P l x) ⟨#[], memory P 7 l, []⟩ with
  | some (.ok _, s) => s.vars == #[]
  | _ => false

theorem met {P X f l x} (h : ends P X f l x = true) : Met P X f := by
  simp only [ends, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨a, h⟩ := h
  split at h
  · rename_i v s e
    obtain ⟨vars, m', seen⟩ := s
    cases (by simpa using h : vars = #[])
    exact ⟨_, _, v, m', seen, memory_loaded P 7 l, a, runs_iff.2 ⟨_, e⟩⟩
  · cases h

def nothing : Outside := fun _ _ _ => none

/-- Writes zeros over the object of its first argument. -/
def zeros : Outside := fun _ args m =>
  match args with
  | .ptr p :: _ =>
    if m.room { p with off := p.lo } (p.hi - p.lo) 1 then some (.int 0, m.write { p with off := p.lo } (.replicate (p.hi - p.lo) (.byte 0))) else none
  | _ => none

theorem zeros_tame (far : List String) : Tame zeros far [] := by
  intro f _ args m v m' h
  unfold zeros at h
  split at h
  · rename_i p r
    split at h
    · rename_i c
      simp only [Mem.room, Bool.and_eq_true] at c
      cases h
      refine ⟨size_write .., fun b hb => getElem?_write _ _ _ _ fun e => ?_, fun b o n => ?_, fun x => nomatch x⟩
      · subst e; rw [c.2] at hb; cases hb
      · rw [cell_write (al := 1) _ _ _ (by simpa using c.1)] at n
        split at n
        · rename_i k
          simp only [List.length_replicate] at k
          exact ⟨p, List.mem_cons_self, k.1.symm, k.2.1, by omega⟩
        · exact absurd rfl n
    · cases h
  · cases h

/-- Each entry has a run with pointers to buffers in all places but those that the list gives numbers for. -/
theorem met_all {P X} {l : List (String × List Nat × List (Nat × Nat))} (h : (l.all fun e => ends P X e.1 e.2.1 e.2.2) = true) :
    ∀ e ∈ l, Met P X e.1 := fun e he => met (List.all_eq_true.1 h e he)

/-- The runs are those of the entries, with numbers in their secret places only; and every function with such a name is an entry or for public data. -/
def complete (P : Program) (named : String → Bool) (forPublic : List String) (entries : List (String × List Nat))
    (runs : List (String × List Nat × List (Nat × Nat))) : Bool :=
  entries == runs.map (fun e => (e.1, e.2.2.map (·.1))) && P.funcs.all fun f => !named f.1 || forPublic.contains f.1 || entries.any (·.1 == f.1)

end NistP.Edge.Time
