import Gyre.Records.Quantum.Proof.Defs
import Gyre.Records.Quantum.Proof.FormatRead
import Common.Tools.Prog
/-! # The format of the typed party meets the laws of the late game -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Gyre.Records.Late
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
variable {p : Setup} {π : Primitives} (g : Node p π → Digest)

/-- The digests that an input names. A first view names each digest that a reading of its bytes can show. -/
def names : Node p π → Finset Digest
  | .list task .. => {task} | .task _ c k n => insert c (k.toFinset ∪ n.toFinset) | .record u _ => {u} | .name _ _ k => {k}
  | .next V _ => {V} | .parcel (some w) => {w.kappa} | .gamma sid _ d => insert sid (d.take p.T).toFinset
  | .first sid D b => insert sid (Reading.places p.T D.length b)
  | _ => ∅
def split : Late.Job (kinds p π) → Typed.Job × (kinds p π).Context
  | .keygen c => (.keygen c.2.2, c) | .sign c a w B => (.sign a w B, c) | .reshare c a => (.reshare a c.2.2, c)
theorem split_inj {a b : Late.Job (kinds p π)} (h : split a = split b) : a = b := by
  cases a <;> cases b <;> simp_all [split]
def purposeNode (c : Record p π) : Node p π := .purpose c.label c.origin c.parent c.f c.T c.ids
def recordNode (c : Record p π) : Node p π := .record (g (purposeNode c)) c.links
def taskNode (job : Late.Job (kinds p π)) (key : Option (Rho × Vec 6 Fq)) : Node p π :=
  .task (split job).1 (g (recordNode g (split job).2.1)) (key.map fun k => g (.key k.1 k.2)) ((split job).2.2.1.map fun x => g (recordNode g x))
/-- The inputs that the code reads, with the last one first. -/
def nodes : Datum (kinds p π) → Node p π × List (Node p π)
  | .list job M o key => let c := (split job).2
    (.list (g (taskNode g job key)) (hellos c.1.com M) (pairs c.1.com o), taskNode g job key :: recordNode g c.1 :: purposeNode c.1 ::
      (c.2.1.elim [] (fun x => [recordNode g x, purposeNode x]) ++ (key.map fun k => .key k.1 k.2).toList))
  | .parcel w => (.parcel (some w), []) | .dealt sid i d => (.gamma sid i d, [])
  | .first sid c _ D h u => (.first sid (numbers c D) (lines c (fun i => (h i).map fun k => ⟨k.digests, k.sums⟩) (u.map fun v => g (.matrix v))),
      (u.map .matrix).toList)
  | .next V e => (.next V e, []) | .group V G => (.group V (G.sort (· ≤ ·)), []) | .body v => (.body v, [])
  | .name sid V rho t => (.name sid V (g (.key rho t)), [.key rho t])
variable [Inhabited π.kem.EK] (mat : Rho → Vec 6 Fq → List Fq) (pub : Public p.N π)
theorem code_nodes (a : Datum (kinds p π)) : value g ((format mat pub).code a) = g (nodes g a).1 ∧
    reads g ((format mat pub).code a) = ((nodes g a).1 :: (nodes g a).2).reverse := by
  rcases a with ⟨⟨_, _ | _, _⟩ | ⟨⟨_, _ | _, _⟩, _⟩ | ⟨⟨_, _ | _, _⟩, _⟩, _, _, _ | _⟩ | _ | _ | ⟨_, _, _, _, _, _ | _⟩ | _ | _ | _ | _ <;> exact ⟨rfl, rfl⟩
theorem code_plain (a : Datum (kinds p π)) : Law.Plain (fun _ => true) ((format mat pub).code a) 7 := by
  rcases a with ⟨⟨_, _ | _, _⟩ | ⟨⟨_, _ | _, _⟩, _⟩ | ⟨⟨_, _ | _, _⟩, _⟩, _, _, _ | _⟩ | _ | _ | ⟨_, _, _, _, _, _ | _⟩ | _ | _ | _ | _ <;>
    simp [format, call, Law.Plain, Prog.bind_eq, Prog.map_eq, Prog.bind, Prog.pure_eq]
theorem good_split {job : Late.Job (kinds p π)} (h : (format mat pub).good job) :
    Seated pub (split job).2.1 ∧ (∀ x ∈ (split job).2.2.1, Seated pub x) ∧ job.com = (split job).2.1.com := by
  cases job
  · exact ⟨h.1, fun x hx => (nomatch h.2.symm.trans hx), rfl⟩
  · exact ⟨h.1, fun x hx => (nomatch (congrArg Prod.fst h.2).symm.trans hx), rfl⟩
  · obtain ⟨a, y, hy, b⟩ := h
    exact ⟨a, fun x hx => Option.mem_unique hy hx ▸ b, rfl⟩
/-- The task shows the counts, apart from a signing, where they are 0. -/
theorem good_counts {job job' : Late.Job (kinds p π)} (h : (format mat pub).good job) (h' : (format mat pub).good job')
    (e : (split job).1 = (split job').1) : (split job).2.2.2 = (split job').2.2.2 := by
  cases job <;> cases job' <;> simp only [split, reduceCtorEq, Typed.Job.keygen.injEq, Typed.Job.reshare.injEq] at e ⊢
  · exact e
  · exact (congrArg Prod.snd h.2).trans (congrArg Prod.snd h'.2).symm
  · exact e.2
theorem seated_same {c c' : Record p π} (h : Seated pub c) (h' : Seated pub c') (e : purposeNode c = purposeNode c') (e' : c.links = c'.links) : c = c' := by
  rw [h, h']
  congr 1
  obtain ⟨⟨⟩⟩ := c; obtain ⟨⟨⟩⟩ := c'
  simp_all [purposeNode]
omit [Inhabited π.kem.EK] in
theorem names_few (x : Node p π) : #(names x) ≤ 2 * p.T ^ 2 + p.T + 3 := by
  have opt (m : Option Digest) : #m.toFinset ≤ 1 := by cases m <;> simp
  unfold names
  split
  any_goals simp
  · rename_i k n
    exact (card_insert_le _ _).trans (by have := card_union_le k.toFinset n.toFinset; have := opt k; have := opt n; omega)
  · rename_i d
    exact (card_insert_le _ _).trans (by have := (List.toFinset_card_le (d.take p.T)).trans (List.length_take_le _ _); omega)
  · rename_i D b
    exact (card_insert_le _ _).trans (by have := Reading.places_card p.T D.length b; omega)
theorem code_binds (a b : Datum (kinds p π)) (wa : a.Wf (format mat pub)) (wb : b.Wf (format mat pub))
    (h : value g ((format mat pub).code a) = value g ((format mat pub).code b)) :
    a.Alike b ∨ ∃ x ∈ reads g ((format mat pub).code a), ∃ y ∈ reads g ((format mat pub).code b), x ≠ y ∧ g x = g y := by
  rw [(code_nodes g mat pub a).1, (code_nodes g mat pub b).1] at h
  rw [(code_nodes g mat pub a).2, (code_nodes g mat pub b).2]
  by_contra! no
  have same x (hx : x ∈ (nodes g a).1 :: (nodes g a).2) y (hy : y ∈ (nodes g b).1 :: (nodes g b).2) (e : g x = g y) : x = y :=
    by_contra fun ne => no.2 x (List.mem_reverse.2 hx) y (List.mem_reverse.2 hy) ne e
  have e := same _ (.head _) _ (.head _) h
  refine no.1 ?_
  clear h no
  cases a <;> cases b <;> simp only [nodes, reduceCtorEq, Node.list.injEq, Node.parcel.injEq, Node.gamma.injEq, Node.first.injEq,
    Node.next.injEq, Node.group.injEq, Node.body.injEq, Node.name.injEq, Option.some.injEq] at e same
  · rename_i job M o k job' M' o' k'
    obtain ⟨s₁, s₂, s₃⟩ := good_split mat pub wa.1
    obtain ⟨t₁, t₂, -⟩ := good_split mat pub wb.1
    have task := same _ (.tail _ (.head _)) _ (.tail _ (.head _)) e.1
    simp only [taskNode, Node.task.injEq] at task
    obtain ⟨a₁, a₂, a₃, a₄⟩ := task
    have r := same _ (by simp) _ (by simp) a₂
    simp only [recordNode, Node.record.injEq] at r
    have c₁ := seated_same pub s₁ t₁ (same _ (by simp) _ (by simp) r.1) r.2
    have c₂ : (split job).2.2.1 = (split job').2.2.1 := by
      rcases z : (split job).2.2.1 with _ | x <;> rcases z' : (split job').2.2.1 with _ | x' <;> simp only [z, z'] at a₄ same <;> try cases a₄
      · rfl
      · have r := same (recordNode g x) (by simp) (recordNode g x') (by simp) (Option.some.inj a₄)
        simp only [recordNode, Node.record.injEq] at r
        rw [seated_same pub (s₂ x z) (t₂ x' z') (same _ (by simp) _ (by simp) r.1) r.2]
    obtain rfl := split_inj (Prod.ext a₁ (Prod.ext c₁ (Prod.ext c₂ (good_counts mat pub wa.1 wb.1 a₁))))
    obtain ⟨-, ok, hM, ho, -⟩ := wa
    obtain ⟨-, -, hM', ho', -⟩ := wb
    rw [s₃] at ok hM hM'
    obtain rfl := Reading.hellos_inj ok hM hM' e.2.1
    obtain rfl := Reading.pairs_inj ok (fun y hy => ⟨hM _ (ho y hy).1, hM _ (ho y hy).2⟩) (fun y hy => ⟨hM _ (ho' y hy).1, hM _ (ho' y hy).2⟩) e.2.2
    refine .inl ?_
    rcases k with _ | ⟨a, b⟩ <;> rcases k' with _ | ⟨a', b'⟩ <;> simp at a₃ ⊢
    simpa using same (.key a b) (by simp) (.key a' b') (by simp) a₃
  · exact .inl (by rw [e])
  · obtain ⟨rfl, rfl, rfl⟩ := e; exact .inl rfl
  · rename_i sid c m D h u _ c' m' D' h' u'
    obtain ⟨rfl, e₁, e₂⟩ := e
    by_cases z : (c, m) = (c', m')
    swap; · exact .inr ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, z⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj z
    obtain ⟨ok, -, s, hD, k⟩ := wa
    obtain ⟨-, -, s', hD', k'⟩ := wb
    obtain rfl := Reading.numbers_inj ok s s' e₁
    obtain ⟨e₃, e₄⟩ := Reading.lines_inj (D := D) (n := m) (by simpa using hD) (by simpa using hD')
      (fun i y hy => by obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy; exact k i x hx)
      (fun i y hy => by obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy; exact k' i x hx) e₂
    obtain rfl : h = h' := funext fun i => by
      have := congrFun e₃ i
      rcases e₅ : h i with _ | ⟨_, _⟩ <;> rcases e₆ : h' i with _ | ⟨_, _⟩ <;> simp_all
    refine .inl ?_
    rcases u with _ | a <;> rcases u' with _ | a' <;> simp at e₄ ⊢
    simpa using same (.matrix a) (by simp) (.matrix a') (by simp) e₄
  · obtain ⟨rfl, rfl⟩ := e; exact .inl rfl
  · rename_i G _ G'
    obtain ⟨rfl, e⟩ := e
    exact .inl (by rw [← sort_toFinset G (· ≤ ·), e, sort_toFinset])
  · exact .inl (by rw [e])
  · obtain ⟨rfl, rfl, e⟩ := e
    have := same _ (.tail _ (.head _)) _ (.tail _ (.head _)) e
    simp only [Node.key.injEq] at this
    exact .inl (by rw [this.1, this.2])
theorem code_reached (a : Datum (kinds p π)) (x) (hx : x ∈ reads g ((format mat pub).code a)) :
    ∃ y ∈ reads g ((format mat pub).code a), g y = value g ((format mat pub).code a) ∧
      Relation.ReflTransGen (fun u v => v ∈ reads g ((format mat pub).code a) ∧ g v ∈ names u) y x := by
  rw [(code_nodes g mat pub a).1]
  rw [(code_nodes g mat pub a).2] at hx ⊢
  refine ⟨_, by simp, rfl, ?_⟩
  rw [List.mem_reverse, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact .refl
  cases a <;> simp only [nodes, List.not_mem_nil] at hx
  · rename_i job M o key
    have t : Relation.ReflTransGen (fun u v => v ∈ ((nodes g (.list job M o key)).1 :: (nodes g (.list job M o key)).2).reverse ∧ g v ∈ names u)
      (nodes g (.list job M o key)).1 (taskNode g job key) := .single (by simp [nodes, names])
    have r := t.tail (c := recordNode g (split job).2.1) (by simp [nodes, names, taskNode])
    simp only [List.mem_cons, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hx
    rcases hx with rfl | rfl | rfl | hx | ⟨k, rfl, rfl⟩
    · exact t
    · exact r
    · exact r.tail (by simp [nodes, names, recordNode])
    · rcases z : (split job).2.2.1 with _ | y <;> rw [z] at hx
      · cases hx
      have r' := t.tail (c := recordNode g y) (by simp [nodes, names, taskNode, z])
      simp only [Option.elim_some, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [r', r'.tail (by simp [nodes, names, recordNode, z])]
    · exact t.tail (by simp [nodes, names, taskNode])
  · simp only [Option.mem_toList, Option.map_eq_some_iff] at hx
    obtain ⟨v, rfl, rfl⟩ := hx
    exact .single ⟨by simp [nodes], mem_insert_of_mem (Reading.matrix_mem ..)⟩
  · obtain rfl := List.mem_singleton.1 hx
    exact .single (by simp [nodes, names])
theorem code_refs (a : Datum (kinds p π)) (wa : a.Wf (format mat pub)) (d) (hd : d ∈ a.refs) :
    ∃ y ∈ reads g ((format mat pub).code a), d ∈ names y := by
  rw [(code_nodes g mat pub a).2]
  refine ⟨(nodes g a).1, by simp, ?_⟩
  cases a <;> simp only [Datum.refs, Set.mem_empty_iff_false, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_ofPred_eq] at hd
  · simp [nodes, names, hd]
  · obtain ⟨m, hm, e⟩ := wa
    rcases hd with rfl | ⟨c, M, l, hd⟩
    · simp [nodes, names]
    · exact mem_insert_of_mem (List.mem_toFinset.2 (by rw [List.take_of_length_le (e.trans_le hm)]; exact List.mem_of_getElem? hd))
  · obtain ⟨ok, hm, s, hD, k⟩ := wa
    rcases hd with rfl | ⟨c, M, i, l, hd⟩
    · simp [nodes, names]
    · obtain ⟨x, hx, hd⟩ := Option.bind_eq_some_iff.1 hd
      exact mem_insert_of_mem (Reading.digest_mem (i := i) (k := ⟨x.digests, x.sums⟩) (by simpa using hD)
        (fun i y hy => by obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy; exact (k i x hx).1) hm ((card_le_card s).trans ok.1) _
        (by simp [hx]) (List.mem_of_getElem? hd))
  · simp [nodes, names, hd]
theorem format_ok : (format mat pub).Ok names 7 (2 * (p.f + 1) * (p.T + 1) ^ 2 + 4) :=
  ⟨code_plain mat pub, fun x => (names_few x).trans (by nlinarith [Nat.zero_le (p.f * (p.T + 1) ^ 2)]),
    fun g => code_binds g mat pub, fun g a _ => code_reached g mat pub a,
    fun g a => by rw [(code_nodes g mat pub a).1, (code_nodes g mat pub a).2]; exact ⟨_, by simp, rfl⟩, fun g => code_refs g mat pub⟩
theorem formats : Formats := fun _ _ _ mat pub _ => ⟨names, format_ok mat pub⟩
end Gyre.Records.Typed.Lifted
