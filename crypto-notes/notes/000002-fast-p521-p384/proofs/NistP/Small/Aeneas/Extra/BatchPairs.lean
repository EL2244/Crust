import NistP.Small.Aeneas.Extra.BatchBase
/-! # Pairs of elements as items of a run -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase Batch
variable {C : Curve} {K : Kit C} {L : Usize}

def pairItems (c x y n h : ℕ) : List Dump.Item := (List.range n).flatMap fun j => [.element (x + j) c (h + 2 * j), .element (y + j) 1 (h + 2 * j + 1)]
/-- Els with the classes c and d -/
def ElsIn (K : Kit C) (m : machine.Memory) (c d x y : ℕ) (l : List (C.F × C.F)) : Prop := ∀ j (h : j < l.length), El K m c (x + j) l[j].1 ∧ El K m d (y + j) l[j].2

theorem in_pairs {m ι c x y h} {l : List (C.F × C.F)} (e : Els K m c x y l) (p : Pairs ι h l) : ∀ a ∈ pairItems c x y l.length h, In K m ι a := by
  simp only [pairItems, List.forall_mem_flatMap, List.mem_range, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, In]
  intro j hj
  rw [(p j hj).1, (p j hj).2]
  simpa using e j hj

theorem out_append {m} : ∀ {a b : List Dump.Item} {v}, Out K m (a ++ b) v → ∃ s t, v = s ++ t ∧ Out K m a s ∧ Out K m b t
  | [], _, _, h => ⟨[], _, rfl, rfl, h⟩
  | .number _ :: _, _, _, ⟨_, e, h⟩ | .point _ :: _, _, _, ⟨_, e, h⟩ | .work _ :: _, _, _, ⟨_, e, h⟩ => let ⟨s, t, q, x, y⟩ := out_append h; ⟨_ :: s, t, by rw [e, q]; rfl, ⟨_, rfl, x⟩, y⟩
  | .element .. :: _, _, _, ⟨u, _, e, k, h⟩ | .fixed .. :: _, _, _, ⟨u, _, e, k, h⟩ => let ⟨s, t, q, x, y⟩ := out_append h; ⟨_ :: s, t, by rw [e, q]; rfl, ⟨u, _, rfl, k, x⟩, y⟩
  | .digits _ :: _, _, _, ⟨_, e, h⟩ => let ⟨s, t, q, x, y⟩ := out_append h; ⟨_ ++ s, t, by rw [e, q, List.append_assoc], ⟨_, rfl, x⟩, y⟩

theorem out_both {m x y c d} {α β : ℕ → ℕ} : ∀ {n v}, Out K m ((List.range n).flatMap fun j => [.element (x + j) c (α j), .element (y + j) d (β j)]) v → ∃ l : List (C.F × C.F), l.length = n ∧ v = Batch.listed l ∧ ElsIn K m c d x y l
  | 0, _, o => ⟨[], rfl, o, nofun⟩
  | n + 1, _, o => by
    rw [List.range_succ, List.flatMap_append] at o
    obtain ⟨s, t, rfl, a, u, _, rfl, b, w, _, rfl, c, rfl⟩ := out_append o
    obtain ⟨l, rfl, rfl, e⟩ := out_both a
    refine ⟨l ++ [(u, w)], by simp, by rw [listed_append]; rfl, fun j hj => ?_⟩
    rw [List.getElem_append]
    split <;> rename_i z
    · exact e j z
    · obtain rfl : j = l.length := by simp at hj; omega
      simpa using ⟨b, c⟩

omit [Routines] in
theorem listed_inj : ∀ {a b : List (C.F × C.F)}, Batch.listed a = Batch.listed b → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    simp only [Batch.listed, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
    rw [listed_inj (a := a) (b := b) h.2.2, Prod.ext (ZMod.val_injective _ h.1) (ZMod.val_injective _ h.2.1)]

theorem Same.elem {kp : List Dump.Item} {m m' e c h c' v} (s : Same (kp.flatMap K.D.cells) m m') (i : .element e c h ∈ kp) (x : El K m c' e v) : El K m' c' e v :=
  s.el (fun _ hc => List.mem_flatMap.2 ⟨_, i, hc⟩) x
theorem Same.fixed {kp : List Dump.Item} {m m' e n c' v} (s : Same (kp.flatMap K.D.cells) m m') (i : .fixed e n ∈ kp) (x : El K m c' e v) : El K m' c' e v :=
  s.el (fun _ hc => List.mem_flatMap.2 ⟨_, i, hc⟩) x
theorem Same.els {kp : List Dump.Item} {m m' c x y h} {l : List (C.F × C.F)} (s : Same (kp.flatMap K.D.cells) m m') (i : pairItems c x y l.length h ⊆ kp) (e : Els K m c x y l) : Els K m' c x y l := fun j hj =>
  ⟨s.elem (i (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, .head _⟩)) (e j hj).1, s.elem (i (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, .tail _ (.head _)⟩)) (e j hj).2⟩

theorem plan_step {p words j m} {Q : machine.Memory → Prop}
    (h : ∀ (t : Slice U64) (a b out : Slice U8), out.val = [] → curve.public.Plan.run p words j m t (a, b) out ⦃ y => Q y.2.1 ⦄) : curve.public.Plan.step p words j m ⦃ Q ⦄ := by
  unfold curve.public.Plan.step
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  exact spec_bind (h _ _ _ _ rfl) fun ⟨_, _, _⟩ hy => by simpa using hy

end NistP.Small.Aeneas
