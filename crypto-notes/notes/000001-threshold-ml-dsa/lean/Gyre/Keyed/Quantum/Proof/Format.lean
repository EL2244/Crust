import Gyre.Keyed.Quantum.Proof.Defs
import Common.Tools.Prog
/-! # The format of the typed party meets the laws of the late game -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Late
variable {p : Setup} {π : Primitives} (mat : Rho → Vec 6 Fq → List Fq) (g : Node p π → Digest)

def names : Node p π → Finset Digest
  | .list task .. => {task} | .task _ _ k => k.toFinset | .name _ _ k => {k} | .next V _ => {V} | .parcel (some w) => {w.kappa}
  | .gamma sid _ d => insert sid (d.take (p.N + 1)).toFinset
  | .first sid _ h m => insert sid (m.toFinset ∪ univ.biUnion fun i => (h i).elim ∅ fun k => (k.digests.take (p.N + 1)).toFinset)
  | _ => ∅
def split : Late.Job (kinds p π) → Typed.Job × Digest | .keygen c => (.keygen, c) | .sign c a w B => (.sign a w B, c)
theorem split_inj {a b : Late.Job (kinds p π)} (h : split a = split b) : a = b := by
  cases a <;> cases b <;> simp_all [split]
/-- The inputs that the code reads, with the last one first. -/
def nodes : Datum (kinds p π) → Node p π × List (Node p π)
  | .list job M o key =>
    let t : Node p π := .task (split job).1 (split job).2 (key.map fun k => g (.key k.1 k.2))
    (.list (g t) M o, t :: (key.map fun k => .key k.1 k.2).toList)
  | .parcel w => (.parcel (some w), []) | .dealt sid i d => (.gamma sid i d, [])
  | .first sid D h u => (.first sid D (fun i => (h i).map fun k => ⟨k.digests, k.sums⟩) (u.map fun v => g (.matrix v)), (u.map .matrix).toList)
  | .next V e => (.next V e, []) | .group V G => (.group V G, []) | .body v => (.body v, [])
  | .name sid V rho t => (.name sid V (g (.key rho t)), [.key rho t])
theorem code_nodes (a : Datum (kinds p π)) : value g ((format mat).code a) = g (nodes g a).1 ∧
    reads g ((format mat).code a) = ((nodes g a).1 :: (nodes g a).2).reverse := by
  rcases a with ⟨_ | _, _, _, _ | _⟩ | _ | _ | ⟨_, _, _, _ | _⟩ | _ | _ | _ | _ <;> exact ⟨rfl, rfl⟩
theorem take_mem (M : Members p) (l : Party p) {d : List Digest} {a} (h : d[(roll M).idxOf l]? = some a) : a ∈ d.take (p.N + 1) := by
  have : (roll M).idxOf l < p.N + 1 := Nat.lt_succ_of_le (List.idxOf_le_length.trans (by
    simpa [roll] using List.length_filter_le _ (List.finRange p.N)))
  exact List.mem_of_getElem? (i := (roll M).idxOf l) (by rw [List.getElem?_take_of_lt this, h])
theorem formats : Formats := fun p π mat => by
  have take (d : List Digest) : #(d.take (p.N + 1)).toFinset ≤ p.N + 1 := (List.toFinset_card_le _).trans (List.length_take_le _ _)
  have opt (m : Option Digest) : #m.toFinset ≤ 1 := by cases m <;> simp
  refine ⟨names, fun a => ?_, fun x => ?_, fun g a b h => ?_, fun g a x hx => ?_, fun g a => ?_, fun g a d hd => ?_⟩
  · rcases a with ⟨_ | _, _, _, _ | _⟩ | _ | _ | ⟨_, _, _, _ | _⟩ | _ | _ | _ | _ <;>
      simp [format, call, Law.Plain, Prog.bind_eq, Prog.map_eq, Prog.bind, Prog.pure_eq]
  · unfold names
    split
    any_goals simp
    · exact (opt _).trans (by omega)
    · exact (card_insert_le _ _).trans (by have := take ‹_›; nlinarith)
    · rename_i h m
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans ?_))
      have := card_biUnion_le_card_mul univ (fun i => (h i).elim ∅ fun k => (k.digests.take (p.N + 1)).toFinset) (p.N + 1)
        fun i _ => by cases h i; exacts [by simp, take _]
      have := opt m
      simp only [card_univ, Fintype.card_fin] at *; nlinarith
  · rw [(code_nodes mat g a).1, (code_nodes mat g b).1] at h
    rw [(code_nodes mat g a).2, (code_nodes mat g b).2]
    by_contra! no
    have same x (hx : x ∈ (nodes g a).1 :: (nodes g a).2) y (hy : y ∈ (nodes g b).1 :: (nodes g b).2) (e : g x = g y) : x = y :=
      by_contra fun ne => no.2 x (List.mem_reverse.2 hx) y (List.mem_reverse.2 hy) ne e
    have e := same _ (.head _) _ (.head _) h
    refine no.1 ?_
    cases a <;> cases b <;> simp only [nodes, reduceCtorEq, Node.list.injEq, Node.parcel.injEq, Node.gamma.injEq, Node.first.injEq,
      Node.next.injEq, Node.group.injEq, Node.body.injEq, Node.name.injEq, Option.some.injEq] at e same
    · rename_i k _ _ _ k'
      obtain ⟨e, rfl, rfl⟩ := e
      have := same _ (.tail _ (.head _)) _ (.tail _ (.head _)) e
      simp only [Node.task.injEq] at this
      obtain rfl := split_inj (Prod.ext this.1 this.2.1)
      rcases k with _ | ⟨a, b⟩ <;> rcases k' with _ | ⟨a', b'⟩ <;> simp at this ⊢
      simpa using same (.key a b) (by simp) (.key a' b') (by simp) this
    · rw [e]
    · obtain ⟨rfl, rfl, rfl⟩ := e; rfl
    · clear h
      rename_i h u _ _ h' u'
      obtain ⟨rfl, rfl, e₁, e₂⟩ := e
      obtain rfl : h = h' := funext fun i => by
        have := congrFun e₁ i
        rcases e₃ : h i with _ | ⟨_, _⟩ <;> rcases e₄ : h' i with _ | ⟨_, _⟩ <;> simp_all
      rcases u with _ | a <;> rcases u' with _ | a' <;> simp at e₂ ⊢
      simpa using same (.matrix a) (by simp) (.matrix a') (by simp) e₂
    · obtain ⟨rfl, rfl⟩ := e; rfl
    · obtain ⟨rfl, rfl⟩ := e; rfl
    · rw [e]
    · obtain ⟨rfl, rfl, e⟩ := e
      have := same _ (.tail _ (.head _)) _ (.tail _ (.head _)) e
      simp only [Node.key.injEq] at this
      rw [this.1, this.2]
  · rw [(code_nodes mat g a).1]
    rw [(code_nodes mat g a).2] at hx ⊢
    refine ⟨_, by simp, rfl, ?_⟩
    rcases a with ⟨_, _, _, _ | _⟩ | _ | _ | ⟨_, _, _, _ | _⟩ | _ | _ | _ | _ <;> simp [nodes] at hx
    all_goals first | (subst hx; exact .refl) | skip
    · rcases hx with rfl | rfl; exacts [.single (by simp [nodes, names]), .refl]
    · rename_i job _ _ k
      rcases hx with rfl | rfl | rfl
      exacts [.tail (.single (b := .task (split job).1 (split job).2 (some (g (.key k.1 k.2)))) (by simp [nodes, names])) (by simp [nodes, names]), .single (by simp [nodes, names]), .refl]
    · rcases hx with rfl | rfl; exacts [.single (by simp [nodes, names]), .refl]
    · rcases hx with rfl | rfl; exacts [.single (by simp [nodes, names]), .refl]
  · rw [(code_nodes mat g a).1, (code_nodes mat g a).2]; exact ⟨_, by simp, rfl⟩
  · rw [(code_nodes mat g a).2]
    refine ⟨(nodes g a).1, by simp, ?_⟩
    cases a <;> simp only [Datum.refs, Set.mem_empty_iff_false, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_setOf_eq] at hd
    · simp [nodes, names, hd]
    · rcases hd with rfl | ⟨M, l, hd⟩
      exacts [by simp [nodes, names], by simp [nodes, names, take_mem M l hd]]
    · rcases hd with rfl | ⟨M, i, l, hd⟩
      · simp [nodes, names]
      · obtain ⟨k, hk, hd⟩ := Option.bind_eq_some_iff.1 hd
        simp only [nodes, names, mem_insert, mem_union, mem_biUnion]
        exact .inr (.inr ⟨i, mem_univ _, by simp [hk, take_mem M l hd]⟩)
    · simp [nodes, names, hd]
end Gyre.Keyed.Typed.Lifted
