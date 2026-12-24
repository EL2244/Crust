import Small.TopDef
/-! Source.Ok from facts that the kernel evaluates. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

/-- Every n-th entry of a list. -/
def part {α : Type} (n k : Nat) (l : List α) : List α := (l.zipIdx.filter (·.2 % n == k)).map (·.1)
theorem all_parts {α : Type} {l : List α} {f : α → Bool} (n : Nat) (hn : 0 < n) (h : ∀ k < n, (part n k l).all f = true) :
    ∀ x ∈ l, f x = true := by
  intro x hx
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
  exact List.all_eq_true.1 (h (i % n) (Nat.mod_lt _ hn)) x
    (List.mem_map.2 ⟨(x, i), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 hi, beq_self_eq_true _⟩, rfl⟩)

variable (S : Source)
def Source.sites : List Proc := (S.E ++ S.L).flatMap (·.2.body.direct)
def Source.inners : List Proc := S.H.flatMap (·.2.body.direct)
def sizesOk (h : Head) : Bool :=
  decide (h.params.map (·.size.isSome) ∈ [[false, false, false, false, false, true], [false, false, false, false, false, false]])
theorem mem_of_lookup {α : Type} {l : List (Nat × α)} {k : Nat} {x : α} (h : l.lookup k = some x) : (k, x) ∈ l := by
  obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 h
  simp [e]
theorem Source.ok_of (keys : (S.E ++ S.L ++ S.H).all (fun x => x.1 == key x.2.head.name) = true)
    (own : S.E.map (fun x => S.E.lookup x.1) = S.E.map fun x => some x.2)
    (top : S.E.all (fun x => x.2.top && sizesOk x.2.head) = true) (fine : ∀ x ∈ S.L, x.2.fine = true)
    (calls : S.sites.map (fun q => (S.E.lookup (key q.head.name), S.L.lookup (key q.head.name))) = S.sites.map fun q => (none, some q))
    (inner : S.inners.map (fun q => S.H.lookup (key q.head.name)) = S.inners.map some)
    (quiet : S.H.all (fun x => x.2.body.hashes.isEmpty && (!x.2.body.speaks && x.2.fine)) = true) : S.Ok := by
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at quiet
  have c : ∀ x ∈ S.E ++ S.L, ∀ q ∈ x.2.body.direct, S.E.lookup (key q.head.name) = none ∧ S.L.lookup (key q.head.name) = some q :=
    fun x hx q hq => Prod.mk.inj (List.map_inj_left.1 calls q (List.mem_flatMap.2 ⟨x, hx, hq⟩))
  have m : ∀ x ∈ S.E ++ S.L, ∀ q ∈ x.2.body.direct, q ∈ S.L.map (·.2) := fun x hx q hq =>
    List.mem_map.2 ⟨_, mem_of_lookup (c x hx q hq).2, rfl⟩
  refine ⟨fun x hx => by simpa using List.all_eq_true.1 keys x hx, fun x hx => ?_, c, fun x hx =>
    ⟨(quiet x hx).1, fun q hq => List.map_inj_left.1 inner q (List.mem_flatMap.2 ⟨x, hx, hq⟩)⟩, fun x hx => (quiet x hx).2⟩
  have t := List.all_eq_true.1 top x hx
  simp only [Proc.top, Bool.and_eq_true, sizesOk, decide_eq_true_eq] at t
  refine ⟨List.map_inj_left.1 own x hx, t.1.1.2, ?_, t.2⟩
  rw [wf_here (L := S.L.map (·.2)) (fun p hp => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp; exact fine y hy)
    (fun p hp => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp; exact m y (List.mem_append_right _ hy)) _ (m x (List.mem_append_left _ hx))]
  have := t.1.2
  revert this
  cases x.2.body.wfHere x.2.head true [] [] with
  | error _ => nofun
  | ok sc => exact fun _ => ⟨sc, rfl⟩

end Small
