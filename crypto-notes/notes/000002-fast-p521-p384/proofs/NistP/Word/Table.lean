import Isa.IR
/-!
# Tables of word functions that call one another
-/
namespace NistP.Word
open Isa

abbrev Table := List (Option Fn)

/-- `F` gives every function that the table defines its meaning; the others are left open. -/
def Implements (F : Calls) (t : Table) : Prop :=
  ∀ i f, t[i]? = some (some f) → ∀ x, F.fn i x = f.eval F x ∧ (F.pre i x ↔ f.Pre F x)

def callsBelow (k : Nat) (l : List Stmt) : Bool :=
  l.all fun s => match s with
    | .app g _ _ => g < k
    | _ => true

/-- Bodies are well formed and call earlier functions only. -/
def wfTable : Nat → Table → Bool
  | _, [] => true
  | k, none :: r => wfTable (k + 1) r
  | k, some f :: r => wfBody f.nIn f.body && callsBelow k f.body && wfTable (k + 1) r

/-- The meaning of a table, given the meaning `F` of the functions that it leaves open. -/
def close (F : Calls) : Nat → Table → Calls
  | _, [] => F
  | k, none :: r => close F (k + 1) r
  | k, some f :: r =>
      close ⟨fun i x => if i = k then f.eval F x else F.fn i x,
             fun i x => if i = k then f.Pre F x else F.pre i x⟩ (k + 1) r

theorem exec_congr {fn fn' : Nat → List W → List W} {k : Nat} (e : ∀ g, g < k → fn g = fn' g) :
    ∀ (l : List Stmt) (v : Array W), callsBelow k l = true → l.foldl (Stmt.exec fn) v = l.foldl (Stmt.exec fn') v
  | [], _, _ => rfl
  | s :: r, v, h => by
    simp only [callsBelow, List.all_cons, Bool.and_eq_true] at h
    have : Stmt.exec fn v s = Stmt.exec fn' v s := by
      cases s with
      | app g a n => simp only [Stmt.exec, e g (by simpa using h.1)]
      | _ => rfl
    simp only [List.foldl_cons, this]
    exact exec_congr e r _ h.2

/-- The meaning of a function depends on the meanings of the functions that it calls only. -/
theorem eval_congr {F G : Calls} {k : Nat} {f : Fn} (h : callsBelow k f.body = true)
    (e : ∀ g, g < k → F.fn g = G.fn g ∧ F.pre g = G.pre g) (x : List W) :
    f.eval F x = f.eval G x ∧ (f.Pre F x ↔ f.Pre G x) := by
  have n : f.nodes F.fn x = f.nodes G.fn x := by
    simp only [Fn.nodes, exec_congr (fun g hg => (e g hg).1) f.body _ h]
  refine ⟨by simp only [Fn.eval, n], ?_⟩
  simp only [Fn.Pre, Ok, n]
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  cases s with
  | app g a m => simp only [Stmt.Ok, (e g (by simpa using List.all_eq_true.1 h _ hs)).2]
  | _ => rfl

theorem close_keep (i : Nat) : ∀ (t : Table) (F : Calls) (k : Nat),
    (∀ j f, t[j]? = some (some f) → i ≠ k + j) → (close F k t).fn i = F.fn i ∧ (close F k t).pre i = F.pre i
  | [], _, _, _ => ⟨rfl, rfl⟩
  | none :: r, F, k, h => close_keep i r F (k + 1) fun j f e => by
      have := h (j + 1) f (by simpa using e); omega
  | some g :: r, F, k, h => by
    have h0 : i ≠ k := h 0 g rfl
    have := close_keep i r ⟨fun i x => if i = k then g.eval F x else F.fn i x,
      fun i x => if i = k then g.Pre F x else F.pre i x⟩ (k + 1) fun j f e => by
        have := h (j + 1) f (by simpa using e); omega
    simp only [h0, ite_false] at this
    exact this

theorem close_implements_aux : ∀ (t : Table) (F : Calls) (k : Nat), wfTable k t = true →
    ∀ j f, t[j]? = some (some f) → ∀ x,
      (close F k t).fn (k + j) x = f.eval (close F k t) x ∧ ((close F k t).pre (k + j) x ↔ f.Pre (close F k t) x)
  | [], _, _, _, _, _, e, _ => by simp at e
  | none :: _, _, _, _, 0, _, e, _ => by simp at e
  | none :: r, F, k, h, j + 1, f, e, x => by
    have := close_implements_aux r F (k + 1) h j f (by simpa using e) x
    rwa [show k + 1 + j = k + (j + 1) by omega] at this
  | some g :: r, F, k, h, j + 1, f, e, x => by
    simp only [wfTable, Bool.and_eq_true] at h
    have := close_implements_aux r ⟨fun i x => if i = k then g.eval F x else F.fn i x,
      fun i x => if i = k then g.Pre F x else F.pre i x⟩ (k + 1) h.2 j f (by simpa using e) x
    rwa [show k + 1 + j = k + (j + 1) by omega] at this
  | some g :: r, F, k, h, 0, f, e, x => by
    obtain rfl : g = f := by simpa using e
    simp only [wfTable, Bool.and_eq_true] at h
    have keep := fun i (hi : i ≤ k) => close_keep i r ⟨fun i x => if i = k then g.eval F x else F.fn i x,
      fun i x => if i = k then g.Pre F x else F.pre i x⟩ (k + 1) fun _ _ _ => by omega
    have c := eval_congr (F := close F k (some g :: r)) (G := F) h.1.2 (fun i hi => by
      have := keep i (by omega)
      simp only [show i ≠ k by omega, ite_false] at this
      exact this) x
    have k0 := keep k (Nat.le_refl k)
    simp only [ite_true] at k0
    rw [c.1, c.2]
    exact ⟨congrFun k0.1 x, Iff.of_eq (congrFun k0.2 x)⟩

/-- STATUS: a well-formed table of word functions has a meaning, whatever the functions that it leaves open mean. -/
theorem close_implements (F : Calls) (t : Table) (h : wfTable 0 t = true) : Implements (close F 0 t) t := by
  intro i f e x
  simpa using close_implements_aux t F 0 h i f e x

theorem close_open (F : Calls) (t : Table) (i : Nat) (h : ∀ f, t[i]? ≠ some (some f)) :
    (close F 0 t).fn i = F.fn i ∧ (close F 0 t).pre i = F.pre i :=
  close_keep i t F 0 fun j f e hi => h f (by rw [hi, Nat.zero_add]; exact e)

/-! ## Functions without assumptions -/

def noAssert (l : List Stmt) : Bool :=
  l.all fun s => match s with
    | .assert _ => false
    | _ => true

def Table.noAssert (t : Table) : Bool :=
  t.all fun e => match e with
    | some f => Word.noAssert f.body
    | none => true

/-- A body without assertions assumes what the functions that it calls assume, no more. -/
theorem pre_of_noAssert {F : Calls} {f : Fn} {k : Nat} (h : noAssert f.body = true)
    (c : callsBelow k f.body = true) (p : ∀ g, g < k → ∀ x, F.pre g x) (x : List W) : f.Pre F x := by
  intro s hs
  cases s with
  | app g a m => exact p g (by simpa using List.all_eq_true.1 c _ hs) _
  | assert a => simpa using List.all_eq_true.1 h _ hs
  | _ => trivial

theorem wfTable_get : ∀ (t : Table) (k : Nat), wfTable k t = true → ∀ j f, t[j]? = some (some f) →
    wfBody f.nIn f.body = true ∧ callsBelow (k + j) f.body = true
  | [], _, _, _, _, e => by simp at e
  | none :: _, _, _, 0, _, e => by simp at e
  | none :: r, k, h, j + 1, f, e => by
    have := wfTable_get r (k + 1) h j f (by simpa using e)
    rwa [show k + 1 + j = k + (j + 1) by omega] at this
  | some g :: r, k, h, j + 1, f, e => by
    simp only [wfTable, Bool.and_eq_true] at h
    have := wfTable_get r (k + 1) h.2 j f (by simpa using e)
    rwa [show k + 1 + j = k + (j + 1) by omega] at this
  | some g :: r, k, h, 0, f, e => by
    obtain rfl : g = f := by simpa using e
    simp only [wfTable, Bool.and_eq_true] at h
    exact h.1

/-- If a table has no assertions and the functions that it leaves open assume nothing, no function does. -/
theorem Implements.pre_all {F : Calls} {t : Table} (I : Implements F t) (w : wfTable 0 t = true)
    (n : t.noAssert = true) (o : ∀ i, (∀ f, t[i]? ≠ some (some f)) → ∀ x, F.pre i x) : ∀ i x, F.pre i x := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro x
    by_cases h : ∃ f, t[i]? = some (some f)
    · obtain ⟨f, e⟩ := h
      have c := (wfTable_get t 0 w i f e).2
      rw [Nat.zero_add] at c
      exact (I i f e x).2.2 (pre_of_noAssert (List.all_eq_true.1 n _ (List.mem_of_getElem? e)) c ih x)
    · exact o i (fun f e => h ⟨f, e⟩) x

end NistP.Word
