import Lang.Rel
/-! Runs under an oracle function: all events (trace) and the events without leakage (marks). -/
namespace Threshold.Lang

abbrev Oracle := XQ → Chunk
abbrev Events := List (Ev Store)

/-- The oracle as a function. -/
def askO (O : Oracle) (q : XQ) : StateM Events Chunk := pure (O q)
/-- Keeps every event. -/
def keepAll (e : Ev Store) : StateM Events Unit := modify (· ++ [e])
/-- Keeps the events that are no leakage. -/
def keepMarks (e : Ev Store) : StateM Events Unit := if e.isLeak then pure () else modify (· ++ [e])

/-- A statement from state s after the events tr: final state (none if the call ended) and all events. -/
def full (O : Oracle) (c : Stmt) (s : St) (tr : Events) : Option St × Events := (exec (askO O) keepAll c s).run.run tr
/-- The same without leakage. -/
def den (O : Oracle) (c : Stmt) (s : St) (tr : Events) : Option St × Events := (exec (askO O) keepMarks c s).run.run tr

def noLeak (tr : Events) : Events := tr.filter fun e => !e.isLeak

/-- All events of one call of an entry. -/
def trace (O : Oracle) (p : Proc) (ins : List Bytes) : Events := ((p.run (askO O) keepAll ins).run []).2
/-- The events of one call without leakage. -/
def marks (O : Oracle) (p : Proc) (ins : List Bytes) : Events := noLeak (trace O p ins)

theorem noLeak_append (a b : Events) : noLeak (a ++ b) = noLeak a ++ noLeak b := List.filter_append ..

/-- Dropping leakage at the sink or afterwards is the same. -/
def relLeak : MRel (StateM Events) (StateM Events) where
  R x y := ∀ tr, y.run (noLeak tr) = ((x.run tr).1, noLeak (x.run tr).2)
  pure _ _ := rfl
  bind := fun {_ _ x y f g} hx hf tr => by
    show (g (y.run (noLeak tr)).1).run (y.run (noLeak tr)).2 = _
    rw [hx tr]; exact hf _ _

theorem relLeak_emit (e : Ev Store) : relLeak.R (keepAll e) (keepMarks e) := fun tr => by
  show (keepMarks e).run (noLeak tr) = ((), noLeak (tr ++ [e]))
  rw [noLeak_append]
  cases h : e.isLeak
  · simp only [keepMarks, h, noLeak, List.filter, Bool.not_false]; rfl
  · simp only [keepMarks, h, noLeak, List.filter, Bool.not_true, List.append_nil]; rfl

/-- Earlier events are kept and not read. -/
def relAppend : MRel (StateM Events) (StateM Events) where
  R x y := ∀ pre tr, x.run (pre ++ tr) = ((y.run tr).1, pre ++ (y.run tr).2)
  pure _ _ _ := rfl
  bind := fun {_ _ x y f g} hx hf pre tr => by
    show (f (x.run (pre ++ tr)).1).run (x.run (pre ++ tr)).2 = _
    rw [hx pre tr]; exact hf _ _ _

theorem relAppend_all (e : Ev Store) : relAppend.R (keepAll e) (keepAll e) := fun pre tr => by
  show ((), pre ++ tr ++ [e]) = ((), pre ++ (tr ++ [e]))
  rw [List.append_assoc]

theorem den_eq_full (O : Oracle) (c : Stmt) (s : St) (tr : Events) :
    den O c s (noLeak tr) = ((full O c s tr).1, noLeak (full O c s tr).2) :=
  relLeak.exec relLeak_emit (fun q => relLeak.pure (O q)) c s tr

theorem full_append (O : Oracle) (c : Stmt) (s : St) (tr : Events) :
    full O c s tr = ((full O c s []).1, tr ++ (full O c s []).2) := by
  have := relAppend.exec relAppend_all (fun q => relAppend.pure (O q)) c s tr []
  rw [List.append_nil] at this; exact this

theorem trace_of_fits (O : Oracle) (p : Proc) (ins : List Bytes) (h : p.head.fits 0 (ins.map (·.length)) = true) :
    trace O p ins = (full O p.body (p.head.frame [] (ins.map (·.toArray))) []).2 := by
  unfold trace Proc.run check; rw [h]; rfl

theorem trace_of_not_fits (O : Oracle) (p : Proc) (ins : List Bytes) (h : p.head.fits 0 (ins.map (·.length)) = false) :
    trace O p ins = [.fault] := by
  unfold trace Proc.run check; rw [h]; rfl

theorem marks_of_fits (O : Oracle) (p : Proc) (ins : List Bytes) (h : p.head.fits 0 (ins.map (·.length)) = true) :
    marks O p ins = (den O p.body (p.head.frame [] (ins.map (·.toArray))) []).2 := by
  unfold marks; rw [trace_of_fits O p ins h]
  exact (congrArg Prod.snd (den_eq_full O _ _ [])).symm

/-- The stream under an oracle function. -/
def stream (O : Oracle) (d : Dom) (x : Bytes) (n : Nat) : Bytes :=
  ((List.range ((n + 63) / 64)).flatMap fun j => (O (d, x, j)).bytes).take n

theorem mapM_pure_state {σ α β : Type} (f : α → β) (l : List α) (s : σ) :
    (l.mapM (fun a => (pure (f a) : StateM σ β))).run s = (l.map f, s) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; simp only [StateT.run_bind, StateT.run_pure]; show (_ : Id _) = _; simp [ih]; rfl

theorem xof_askO (O : Oracle) (d : Dom) (x : Bytes) (n : Nat) (tr : Events) :
    (xof (askO O) d x n).run tr = (stream O d x n, tr) := by
  have h := mapM_pure_state (fun j => O (d, x, j)) (List.range ((n + 63) / 64)) tr
  show (fun r : List Chunk × Events => ((r.1.flatMap Chunk.bytes).take n, r.2))
    ((List.mapM (fun j => (pure (O (d, x, j)) : StateM Events Chunk)) (List.range ((n + 63) / 64))).run tr) = _
  rw [h]; simp [stream, List.flatMap_map]

theorem length_bytes (y : Chunk) : y.bytes.length = 64 := by simp [Chunk.bytes]

theorem length_stream (O : Oracle) (d : Dom) (x : Bytes) (n : Nat) : (stream O d x n).length = n := by
  have : ∀ k, ((List.range k).flatMap fun j => (O (d, x, j)).bytes).length = 64 * k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [length_bytes]; omega
  rw [stream, List.length_take, this]; omega

theorem stream_lt (O : Oracle) (d : Dom) (x : Bytes) (n : Nat) : ∀ b ∈ stream O d x n, b < 256 := fun b hb => by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hb)
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hj
  exact (O (d, x, j) i).isLt

end Threshold.Lang
