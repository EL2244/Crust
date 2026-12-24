import Proof.Routine.Statement
import Isa.Sym.Extract
import Isa.Sym.ValidLemmas
/-! # From a run of the executor to `Routine` -/
namespace PQ
open Isa Isa.Core Isa.X86 Isa.Sym

def noCalls : Calls := ⟨fun _ _ => [], fun _ _ => True⟩

def table : List (Place × Val) → Trie Place
  | [] => Trie.empty
  | e :: r => (table r).set e.1.key e.1

theorem table_mem : ∀ {l : List (Place × Val)} {k pl}, (table l).get k = some pl → ∃ e ∈ l, e.1 = pl
  | [], k, pl, h => by simp [table] at h
  | e :: r, k, pl, h => by
    rw [table, Trie.get_set] at h
    split at h
    · exact ⟨e, List.mem_cons_self .., Option.some.inj h⟩
    · obtain ⟨e', h1, h2⟩ := table_mem h; exact ⟨e', List.mem_cons_of_mem _ h1, h2⟩

/-- `Contract.coarser` for the entries after the results. -/
def looser (found wanted : List (Place × Val)) : Bool :=
  wanted.all (fun e => match e.2 with | .any => true | _ => found.contains e) &&
    let t := table wanted
    found.all fun e => decide (t.get e.1.key = some e.1)

kernelize looser

theorem coarser_of {c : Contract} {outs found wanted} (h : c.post = outs ++ found) (k : looser found wanted = true) :
    c.coarser (outs ++ wanted) = true := by
  simp only [looser, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at k
  simp only [Contract.coarser, h, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem, List.mem_append]
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · rcases he with he | he
    · exact .inr (.inl he)
    · have := k.1 e he
      split at this
      · exact .inl ‹_›
      · exact .inr (.inr (List.contains_iff_mem.1 this))
  · rcases he with he | he
    · exact ⟨e, .inl he, rfl⟩
    · obtain ⟨e', h1, h2⟩ := table_mem (k.2 e he); exact ⟨e', .inr h1, h2⟩

theorem Routine.intro {p name g P R} {F : Calls} {j : Job} {c : Contract} {fn : Fn} {found}
    (label : p.labels.lookup name = some c.entry)
    (ok : check p j = some (c, fn))
    (same : c = { g.contract p.data.length c.entry with
      post := (g.outs p.data.length).zipIdx.map (fun e => (e.1, .out e.2)) ++ found })
    (loose : looser.k found (g.rest p.data.length) = true)
    (hu : ∀ env, Loaded env p → ∀ u ∈ j.uses, u.Valid env p F)
    (h : ∀ x, P (g.words x) → fn.Pre F x ∧ R (g.words x) (fn.eval F x)) : Routine p name g P R := by
  refine ⟨c.entry, fn.eval F, label, fun x hx => (h x hx).2, fun env hl => ?_⟩
  have v := ((check_sound hl ok (hu env hl)).mono (P' := fun x => P (g.words x)) (fun x hx => (h x hx).1)
    fun _ _ => rfl).weaken (coarser_of (by rw [same]) (looser.k_eq ▸ loose))
  rw [same] at v
  exact v

theorem Routine.mono {p name g} {P P' : List W → Prop} {R R' : List W → List W → Prop} (h : Routine p name g P R)
    (hP : ∀ x, P' x → P x) (hR : ∀ x y, P' x → R x y → R' x y) : Routine p name g P' R' := by
  obtain ⟨e, f, h1, h3, h4⟩ := h
  exact ⟨e, f, h1, fun x hx => hR _ _ hx (h3 x (hP _ hx)), fun env hl => (h4 env hl).mono (fun x hx => hP _ hx) fun _ _ => rfl⟩

/-- The list after its first n elements, if these satisfy p. -/
def pastBlock {α : Type} (p : α → Bool) : Nat → List α → Option (List α)
  | n + 1, a :: l => bif p a then pastBlock p n l else none
  | _, l => some l

/-- `List.all` in blocks of 256 elements, so that no loop of a kernel runs over a whole long list. -/
def allInBlocks {α : Type} (p : α → Bool) : Nat → List α → Bool
  | 0, l => l.all p
  | k + 1, l => match pastBlock p 256 l with
    | none => false
    | some [] => true
    | some (a :: r) => allInBlocks p k (a :: r)

theorem all_of_pastBlock {α : Type} {p : α → Bool} : ∀ {n l r}, pastBlock p n l = some r → r.all p = true → l.all p = true
  | 0, _, _, h, a => by cases h; exact a
  | _ + 1, [], _, _, _ => rfl
  | n + 1, x :: l, r, h, a => by
    rw [pastBlock] at h
    cases e : p x <;> rw [e] at h
    · cases h
    · rw [List.all_cons, e, all_of_pastBlock h a]; rfl

theorem all_of_blocks {α : Type} {p : α → Bool} : ∀ {k l}, allInBlocks p k l = true → l.all p = true
  | 0, _, h => h
  | k + 1, l, h => by
    rw [allInBlocks] at h
    split at h
    · cases h
    · exact all_of_pastBlock ‹_› rfl
    · exact all_of_pastBlock ‹_› (all_of_blocks h)

/-- A function without assertions and calls assumes nothing. -/
def plain (l : List Stmt) : Bool := allInBlocks (fun | .assert _ | .app .. => false | _ => true) 4096 l

theorem pre_of_plain {fn : Fn} (h : plain fn.body = true) (F : Calls) (x : List W) : fn.Pre F x := fun s hs => by
  have := List.all_eq_true.1 (all_of_blocks h) s hs
  cases s <;> first | trivial | cases this

end PQ
