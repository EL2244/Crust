import Refine.Yedoma.Statement.Pool
import Refine.Yedoma.Proof.Basics
import Rust.Std.Spec
/-! # Tests of equality, swap_remove and searches -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Words64)
variable {α β : Type}

theorem wide_max (W : Words64) : Usize.max = 2 ^ 64 - 1 := by
  have h : System.Platform.numBits = 64 := W
  simp [Usize.max, Usize.numBits, h]
theorem name_of_inj {a b : items.Name} : Name.of a = Name.of b ↔ a = b := by
  cases a; cases b
  simp only [Name.of, Name.mk.injEq, items.Name.mk.injEq]
  exact and_congr_right fun _ => ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩
theorem name_eq (a b : items.Name) : items.Name.Insts.CoreCmpPartialEqName.eq a b = ok (decide (Name.of a = Name.of b)) := by
  cases a; cases b
  simp only [items.Name.Insts.CoreCmpPartialEqName.eq, array_eq, bind_tc_ok, name_of_inj, items.Name.mk.injEq]
  split <;> simp_all
theorem state_eq (a b : pool.State) : pool.State.Insts.CoreCmpPartialEqState.eq a b = ok (decide (Pool.State.of a = .of b)) := by
  cases a <;> cases b <;> simp [pool.State.Insts.CoreCmpPartialEqState.eq, read_discriminant, pool.State.read_discriminant, Pool.State.of, name_eq]
theorem state_ne (a b : pool.State) : core.cmp.PartialEq.ne.trait_default pool.State.Insts.CoreCmpPartialEqState a b =
    ok (!decide (Pool.State.of a = .of b)) := ne_of_eq _ (state_eq a b)
theorem kind_eq (a b : profile.Kind) : profile.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [profile.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, profile.Kind.read_discriminant]

@[simp] theorem of_free : Pool.State.of .Free = .free := rfl
@[simp] theorem of_locked : Pool.State.of .Locked = .locked := rfl
@[simp] theorem of_spent : Pool.State.of .Spent = .spent := rfl
@[simp] theorem of_bound (a : items.Name) : Pool.State.of (.Bound a) = .bound (.of a) := rfl
theorem of_parts (x : pool.Pool) : (Pool.of x).parts = x.parts.val.map (.of .of) := rfl
theorem of_gates (x : pool.Pool) : (Pool.of x).gates = x.gates.val.map (.of .of) := rfl
theorem of_attempts (x : pool.Pool) : (Pool.of x).attempts = x.attempts.val.map .of := rfl
theorem of_broken (x : pool.Pool) : (Pool.of x).broken = x.broken := rfl
theorem pool_ext {P Q : Pool} (a : P.parts = Q.parts) (b : P.gates = Q.gates) (c : P.attempts = Q.attempts) (d : P.broken = Q.broken) :
    P = Q := by cases P; cases Q; simp_all

theorem swapOut_map (f : α → β) (l : List α) (i : ℕ) : swapOut (l.map f) i = (swapOut l i).map f := by
  simp only [swapOut, List.getLast?_map]
  cases l.getLast? <;> simp [List.map_dropLast, List.map_set]
theorem swapOut_size {l : List α} {i : ℕ} (h : i < l.length) : (swapOut l i).length = l.length - 1 := by
  have hne : l ≠ [] := by rintro rfl; simp at h
  simp [swapOut, List.getLast?_eq_some_getLast hne]
theorem swap_remove_spec (A : Type) (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.swap_remove A v i ⦃ x w => x = v.val[i.val] ∧ w.val = swapOut v.val i.val ⦄ := by
  have hne : v.val ≠ [] := by rintro e; simp [e] at h
  simp [alloc.vec.Vec.swap_remove, h, swapOut, List.getLast?_eq_some_getLast hne]

/-- The places under k whose items meet p. -/
noncomputable def hits (p : α → Prop) (l : List α) (k : ℕ) : List ℕ := (List.range k).filter fun i => ∃ x ∈ l[i]?, p x
theorem hits_succ (p : α → Prop) {l : List α} {k : ℕ} (h : k < l.length) :
    hits p l (k + 1) = hits p l k ++ if p l[k] then [k] else [] := by
  simp only [hits, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, List.getElem?_eq_getElem h]
  congr 1
  by_cases c : p l[k] <;> simp [c]
theorem last_succ (p : α → Prop) {l : List α} {k : ℕ} (h : k < l.length) :
    (hits p l (k + 1)).getLast? = if p l[k] then some k else (hits p l k).getLast? := by
  rw [hits_succ p h]; split <;> simp
theorem first_succ (p : α → Prop) {l : List α} {k : ℕ} (h : k < l.length) :
    (hits p l (k + 1)).head? = ((hits p l k).head?).or (if p l[k] then some k else none) := by
  rw [hits_succ p h, List.head?_append]; split <;> simp
theorem lastWith_map (f : α → β) (p : β → Prop) (l : List α) : lastWith p (l.map f) = (hits (p ∘ f) l l.length).getLast? := by
  simp [lastWith, hits]
theorem firstWith_map (f : α → β) (p : β → Prop) (l : List α) : firstWith p (l.map f) = (hits (p ∘ f) l l.length).head? := by
  simp [firstWith, hits]
theorem lastWith_lt {p : α → Prop} {l : List α} {i : ℕ} (h : lastWith p l = some i) : i < l.length := by
  simpa using (List.mem_filter.1 (List.mem_of_getLast? h)).1
theorem place_some {o : Option Usize} {i : Usize} {j : Option ℕ} (h : Place o j) (e : o = some i) : j = some i.val := by
  subst e; exact h.symm
theorem place_none {j : Option ℕ} (h : Place none j) : j = none := h.symm
end Refine.Yedoma.Proof
