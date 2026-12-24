import Selection.Proof.Mqom.Law
import Selection.Spec.MqomOne.Statements
/-! Trees of any shape, openings and paths. -/
namespace Selection.MqomOne
open Faest Selection.Mqom
variable {α β : Type} {P : Mqom.Params} {s : Shape}

theorem Shape.size_pos (s : Shape) : 0 < s.size := by induction s <;> simp [Shape.size]; omega

theorem size_shape : (shape P).size = leafCount P := by cases P <;> decide +kernel

namespace Heap
theorem length_toList (t : Heap α s) : t.toList.length = s.size := by induction t <;> simp [toList, Shape.size, *]
theorem toList_ofFn (f : Nat → α) (s st) : (ofFn f s st).toList = (List.range' st s.size).map f := by
  induction s generalizing st <;> simp [ofFn, toList, Shape.size, *, ← List.map_append]
theorem toList_map (f : α → β) (t : Heap α s) : (t.map f).toList = t.toList.map f := by
  induction t <;> simp [map, toList, *]
theorem toList_inj {t t' : Heap α s} (h : t.toList = t'.toList) : t = t' := by
  induction t with
  | leaf a => cases t'; simpa [toList] using h
  | node l r il ir =>
    cases t' with | node l' r' =>
    have := List.append_inj h (by simp [length_toList])
    rw [il this.1, ir this.2]
theorem map_some_inj {t t' : Heap α s} (h : t.map some = t'.map some) : t = t' :=
  toList_inj ((List.map_inj_right fun _ _ => Option.some.inj).1 (by rw [← toList_map, ← toList_map, h]))
theorem length_firsts (t : Heap K s) : t.firsts.length + 1 = s.size := by
  induction t <;> simp [firsts, Shape.size, *]; omega

def hide : {s : Shape} → Heap Bool s → Heap α s → Heap (Option α) s
  | _, leaf b, leaf u => leaf (if b then none else some u)
  | _, node ml mr, node l r => node (hide ml l) (hide mr r)

theorem toList_hide (m : Heap Bool s) (t : Heap α s) :
    (hide m t).toList = List.zipWith (fun b u => if b then none else some u) m.toList t.toList := by
  induction t with
  | leaf a => cases m; rfl
  | node l r il ir => cases m; simp [hide, toList, il, ir, List.zipWith_append, length_toList]
theorem hide_open {m : Heap Bool s} (h : m.hidden = false) (t : Heap α s) : hide m t = t.map some := by
  induction t with
  | leaf a => cases m; simp_all [hide, map, hidden]
  | node l r il ir => cases m; simp_all [hide, map, hidden]
theorem length_opened (m : Heap Bool s) (t : Heap K s) : (opened m t).length = m.cover := by
  induction t with
  | leaf a => cases m; simp only [opened, cover]; split <;> rfl
  | node l r il ir => cases m; simp only [opened, cover]; split <;> simp [*]

theorem summands_spec (entries : List K) (m : Heap Bool s) (t : Heap K s) (self next) (pre post)
    (h1 : entries = pre ++ t.firsts ++ post) (h2 : pre.length = next)
    (h3 : (self.map (entries.getD · 0)).sum = t.sum) :
    (m.summands self next).map (fun idx => (idx.map (entries.getD · 0)).sum) = opened m t := by
  induction t generalizing self next pre post with
  | leaf a => cases m; simp only [summands, opened]; split <;> simp_all [sum]
  | node l r il ir =>
    cases m with | node ml mr =>
    have hn : entries.getD next 0 = l.sum := by simp [h1, ← h2, firsts]
    simp only [summands, opened]
    split
    · rw [List.map_append, il ml [next] (next + 1) (pre ++ [l.sum]) (r.firsts ++ post) (by simp [h1, firsts])
        (by simp [h2]) (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hn]; grind),
        ir mr _ _ (pre ++ l.sum :: l.firsts) post (by simp [h1, firsts]) (by simp [h2, length_firsts])
        (by simp only [List.map_cons, List.sum_cons, hn, h3, sum]; grind)]
    · simp only [List.map_cons, List.map_nil, h3, sum]
end Heap

/-! Programs -/

theorem det_expand (salt s u) : Deterministic (expand (P := P) salt s u) := by
  induction s generalizing u with
  | leaf => trivial
  | node id l r il ir => exact det_bind (det_dm _ _) fun _ => det_bind (il _) fun _ => det_bind (ir _) fun _ => trivial
theorem det_expandOpen (salt) (m : Heap Bool s) (z) : Deterministic (expandOpen (P := P) salt m z) := by
  induction m generalizing z with
  | leaf => trivial
  | node l r il ir =>
    rw [expandOpen]; split
    · exact det_bind (il _) fun _ => det_bind (ir _) fun _ => trivial
    · exact det_bind (det_expand _ _ _) fun _ => trivial
theorem det_spread (salt s u n) : Deterministic (spread (P := P) salt s u n) := by
  induction s generalizing u n with
  | leaf => trivial
  | node id l r il ir =>
    cases n
    · trivial
    · exact det_bind (det_dm _ _) fun _ => det_bind (il _ _) fun _ => det_bind (ir _ _) fun _ => trivial
theorem det_path (salt) (m : Heap Bool s) (z n) : Deterministic (path (P := P) salt m z n) := by
  induction m generalizing z n with
  | leaf => trivial
  | node l r il ir =>
    rw [path]; split
    · exact det_bind (il _ _) fun _ => det_bind (ir _ _) fun _ => trivial
    · exact det_spread _ _ _ _
theorem det_gather (salt s p n) : Deterministic (gather (P := P) salt s p n) := by
  induction s generalizing p n with
  | leaf => trivial
  | node id l r il ir =>
    cases n
    · exact det_bind (det_expand _ _ _) fun _ => trivial
    · exact det_bind (il _ _) fun _ => det_bind (ir _ _) fun _ => trivial
theorem det_expandPath (salt) (m : Heap Bool s) (p n) : Deterministic (expandPath (P := P) salt m p n) := by
  induction m generalizing p n with
  | leaf => trivial
  | node l r il ir =>
    rw [expandPath]; split
    · exact det_bind (il _ _) fun _ => det_bind (ir _ _) fun _ => trivial
    · exact det_bind (det_gather _ _ _ _) fun _ => trivial

variable (f : Fns P) (salt : K)

def grown (s : Shape) (u : K) : Heap K s := ev f (expand salt s u)
def openSeeds (m : Heap Bool s) (z : List K) : Heap (Option K) s := ev f (expandOpen salt m z)

theorem grown_node (id l r u) : grown f salt (.node id l r) u =
    .node (grown f salt l (ev f (dm (tweak salt 2 id) u))) (grown f salt r (ev f (dm (tweak salt 2 id) u) + u)) := by
  simp [grown, expand]
theorem sum_grown (s u) : (grown f salt s u).sum = u := by
  induction s generalizing u with
  | leaf => rfl
  | node id l r il ir => rw [grown_node, Heap.sum, il, ir]; grind
theorem openSeeds_node {id l r} (ml : Heap Bool l) (mr : Heap Bool r) (z) :
    openSeeds f salt (.node (id := id) ml mr) z = if ml.hidden || mr.hidden then
      .node (openSeeds f salt ml (z.take ml.cover)) (openSeeds f salt mr (z.drop ml.cover))
    else (grown f salt (.node id l r) (z.headD 0)).map some := by
  rw [openSeeds, expandOpen]; split <;> simp [openSeeds, grown]

theorem openSeeds_opened (m : Heap Bool s) (u) :
    openSeeds f salt m (m.opened (grown f salt s u)) = m.hide (grown f salt s u) := by
  induction m generalizing u with
  | leaf b => cases b <;> rfl
  | node ml mr il ir =>
    rw [openSeeds_node]
    split
    · rw [grown_node, Heap.opened, ite_eq_left ‹_›, List.take_left' (Heap.length_opened ..),
        List.drop_left' (Heap.length_opened ..), il, ir, Heap.hide]
    · rw [Heap.hide_open (Bool.eq_false_iff.2 ‹_›)]
      rw [grown_node f salt _ _ _ u, Heap.opened, ite_eq_right ‹_›, List.headD_cons, sum_grown, sum_grown, ← grown_node]
      congr 2; grind

theorem opened_of_hide {m : Heap Bool s} {z : List K} (hz : z.length = m.cover) {t : Heap K s}
    (h : m.hide t = openSeeds f salt m z) : m.opened t = z := by
  induction m generalizing z with
  | leaf b =>
    cases t
    cases b
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hz
      cases h; rfl
    · exact (List.length_eq_zero_iff.1 hz).symm
  | node ml mr il ir =>
    cases t with | node l r =>
    rw [openSeeds_node] at h
    rw [Heap.cover] at hz
    rw [Heap.opened]
    split at h
    · rw [ite_eq_left ‹_›] at hz ⊢
      simp only [Heap.hide, Heap.node.injEq] at h
      rw [il (by simp; omega) h.1, ir (by simp; omega) h.2, List.take_append_drop]
    · rw [ite_eq_right ‹_›] at hz ⊢
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hz
      rw [Heap.hide_open (Bool.eq_false_iff.2 ‹_›)] at h
      have := congrArg Heap.sum (Heap.map_some_inj h)
      rw [sum_grown] at this; exact congrArg (fun a => [a]) this

theorem openSeeds_eq_hide (m : Heap Bool s) (z) : ∃ t, openSeeds f salt m z = m.hide t := by
  induction m generalizing z with
  | leaf b => exact ⟨.leaf (z.headD 0), rfl⟩
  | node ml mr il ir =>
    rw [openSeeds_node]; split
    · obtain ⟨l, hl⟩ := il (z.take ml.cover); obtain ⟨r, hr⟩ := ir (z.drop ml.cover)
      exact ⟨.node l r, by rw [hl, hr, Heap.hide]⟩
    · exact ⟨_, (Heap.hide_open (Bool.eq_false_iff.2 ‹_›) _).symm⟩

theorem gather_spread (s u n rest) : let r := ev f (spread salt s u n)
    ev f (gather salt s (r.1 ++ rest) n) = (grown f salt s u, rest, r.2) ∧ r.1.length + r.2 = 1 + n ∧ r.2 ≤ n ∧
      (r.2 = 0 ∨ r.1.length = s.size) := by
  induction s generalizing u n rest with
  | leaf => simp [spread, gather, grown, Shape.size]
  | node id l r il ir =>
    cases n with
    | zero => simp [spread, gather, grown]
    | succ n =>
      simp only [spread, gather, ev_bind, ev_pure, List.append_assoc, (il ..).1, (ir ..).1, grown_node,
        List.length_append, Shape.size, true_and]
      have h1 := (il (ev f (dm (tweak salt 2 id) u)) n []).2
      have h2 := (ir (ev f (dm (tweak salt 2 id) u) + u) (ev f (spread salt l (ev f (dm (tweak salt 2 id) u)) n)).2 []).2
      omega

/-- The number of open leaves. -/
def Heap.openCount (m : Heap Bool s) : Nat := m.toList.count false

theorem Heap.openCount_open {m : Heap Bool s} (h : m.hidden = false) : m.openCount = s.size := by
  induction m with
  | leaf b => cases b <;> simp_all [Heap.hidden, Heap.openCount, Heap.toList, Shape.size]
  | node l r il ir => simp_all [Heap.hidden, Heap.openCount, Heap.toList, Shape.size]

theorem expandPath_path (m : Heap Bool s) (z n rest) : let r := ev f (path salt m z n)
    ev f (expandPath salt m (r.1 ++ rest) n) = (openSeeds f salt m z, rest, r.2) ∧ r.1.length + r.2 = m.cover + n ∧
      r.2 ≤ n ∧ (r.2 = 0 ∨ r.1.length = m.openCount) := by
  induction m generalizing z n rest with
  | leaf b => cases b <;> simp [path, expandPath, openSeeds, expandOpen, Heap.cover, Heap.openCount, Heap.toList]
  | node ml mr il ir =>
    simp only [path, expandPath, openSeeds_node, Heap.cover]
    split
    · simp only [ev_bind, ev_pure, List.append_assoc, (il ..).1, (ir ..).1, List.length_append, true_and]
      have h1 := (il (z.take ml.cover) n []).2
      have h2 := (ir (z.drop ml.cover) (ev f (path salt ml (z.take ml.cover) n)).2 []).2
      simp only [Heap.openCount, Heap.toList, List.count_append] at h1 h2 ⊢
      omega
    · rw [Heap.openCount_open (Bool.eq_false_iff.2 ‹_›)]
      simp only [ev_bind, ev_pure, (gather_spread ..).1, true_and]
      exact (gather_spread f salt _ _ n []).2

end Selection.MqomOne
