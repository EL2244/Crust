import Gyre.Async.Quantum.Proof.Hashed.LocalRead
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Loc
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {h : In (V L) → Ans L} {U : In (V L) → Prop}
  {x : Proc ℕ (V L)} {way : Way (V L)} {b : Async.Local ℕ (V L)} {c : Ctx Fq (V L) ℕ}
theorem link_le (v : List (V L)) (y k) : (linkPts h y k (v.take 58)).length ≤ 29 := by
  have := link_length (h := h) (v.take 58) y k
  rw [List.length_take] at this
  omega
theorem ptsD_le (s i Hd) : (ptsD h s i Hd).length ≤ 31 := Nat.add_le_add_right (link_le ..) 2
theorem ptsK_le (s st j pf) : (ptsK h s st j pf).length ≤ 31 := by
  unfold ptsK
  cases pf.dg with
  | none => exact Nat.zero_le _
  | some dg => exact Nat.add_le_add_right (link_le ..) 2
theorem ptsM_le (s ds st j pf) : (ptsM h s ds st j pf).length ≤ 31 := Nat.add_le_add_right (link_le ..) 2
theorem getD_le {α β : Type} {o : Option α} {f : α → Option (List β)} {n} (k : ∀ a l, o = some a → f a = some l → l.length ≤ n) :
    ((o.bind f).getD []).length ≤ n := by
  rcases o with _ | a
  · simp
  rcases e : f a with _ | l
  · simp [e]
  · simpa [e] using k a l rfl e
theorem map_le {α β : Type} {o : Option α} {f : α → List β} {n} (k : ∀ a, o = some a → (f a).length ≤ n) :
    ((o.map f).getD []).length ≤ n := by
  cases o with
  | none => simp
  | some a => exact k a rfl
theorem toList_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by cases o <;> simp
theorem chain_le : (chainPts p h c x b).length ≤ 31 := by
  unfold chainPts
  split
  · exact getD_le fun _ _ _ e => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ptsD_le ..
  · exact ptsD_le ..
  iterate 4 exact map_le fun _ _ => ptsD_le ..
  · refine getD_le fun _ _ _ e => ?_
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ptsK_le ..
  · exact (toList_le _).trans (by omega)
  · exact map_le fun _ _ => ptsK_le ..
  · exact (congrArg List.length chain_send).trans_le (getD_le fun _ _ _ e => by
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ptsM_le ..)
  · exact getD_le fun _ _ _ e => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ptsM_le ..
  · simp
theorem flat_le {α β : Type} {l : List α} {f : α → List β} {n m} (k : ∀ a ∈ l, (f a).length ≤ n) (hl : l.length ≤ m) :
    (l.flatMap f).length ≤ m * n := by
  refine le_trans ?_ (Nat.mul_le_mul_right n hl)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih =>
    have := k a List.mem_cons_self
    have := ih fun b hb => k b (List.mem_cons_of_mem _ hb)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]
    omega
variable (k : Inv p c h U x)
include k
theorem tested_le : (tested c x b).length ≤ 64 := by
  cases e : tested c x b with
  | nil => simp
  | cons z l =>
    have j := (k.ranges (k.tested z (e ▸ List.mem_cons_self))).1.f_le
    have : ∀ w ∈ tested c x b, (tested c x b).length ≤ w.1.f + 1 := fun w hw => by
      unfold tested at hw ⊢
      split at hw
      · exact (toList_le _).trans (by omega)
      · next s n i hs =>
        rcases e : c.live x s with _ | y <;> rcases e' : countedHere .none x s n i with _ | H <;> simp [e, e'] at hw ⊢
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hw)
        exact .inl le_rfl
      · next s n i l hs =>
        rcases e' : countedHere .none x s n i with _ | H
        · simp
        simp only [e', Option.map_some, Option.getD_some] at hw ⊢
        obtain ⟨_, -, hw⟩ := List.mem_filterMap.1 hw
        obtain ⟨y, -, hw⟩ := Option.bind_eq_some_iff.1 hw
        split at hw <;> cases hw
        exact (List.length_filterMap_le ..).trans (List.length_take_le ..)
      · cases hw
    exact e ▸ (this z (e ▸ List.mem_cons_self)).trans (by omega)
theorem stubs_le : (stubs x b).length ≤ 64 := by
  unfold stubs
  split
  · refine getD_le fun H _ e e' => ?_
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e'
    have := (k.ranges (k.counted e)).1.f_le
    rw [List.length_map, List.length_take]
    omega
  · simp
theorem summed_le : (summed c x b).length ≤ 129 := by
  have := tested_le (b := b) k
  have := stubs_le (b := b) k
  unfold summed
  rw [List.length_append, List.length_map, List.length_append]
  refine Nat.add_le_add (by omega : _ ≤ 128) (?_ : _ ≤ 1)
  split
  · exact toList_le _
  · simp
theorem keyed_le : (keyed c x b).length ≤ 64 := by
  unfold keyed
  split
  iterate 2 exact (toList_le _).trans (by omega)
  · refine map_le fun H e => (List.length_filterMap_le ..).trans ?_
    have := (k.ranges (k.counted e)).1.f_le
    rw [List.length_take]
    omega
  · simp
theorem trees_le : (∀ z ∈ trees c x b, J x z.1 ∧ z.2.2.2.2.length = z.1.m + 1) ∧ (trees c x b).length ≤ 127 := by
  unfold trees
  split
  · next s n keys N =>
    rcases e : (c.live x s).filter _ with _ | y
    · simp
    rcases c.prevFor .none x s n with _ | prev
    · simp
    simp only [Option.bind_some, Option.map_some, Option.getD_some, List.length_map]
    obtain ⟨j, -, hm⟩ := k.live (Basic.filter_some e)
    have h1 := (k.ranges j).1.m
    have h2 := List.length_filter_lt_length_iff_exists (l := s.members) (p := fun l => decide (l ≠ y.1)) |>.2 ⟨_, hm, by simp⟩
    refine ⟨fun z hz => ?_, by unfold Sid.m at h1; omega⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz
    exact ⟨j, by simp [mkRoot, Sid.m]⟩
  · next s i H =>
    refine ⟨fun z hz => ?_, (toList_le _).trans (by omega)⟩
    obtain ⟨y, hy, hz⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hz)
    obtain ⟨pay, -, hz⟩ := Option.bind_eq_some_iff.1 hz
    split at hz <;> cases hz
    exact ⟨(k.live hy).1, by simp [mkRoot, Sid.m]⟩
  · simp
theorem nodes_le {s ds} (j : J x s) : (nodePts p h (Plan.lg s.m) ds).length ≤ 127 ∧ s.m ≤ 128 := by
  have r := (k.ranges j).1
  have h1 := node_length (p := p) (h := h) (Plan.lg s.m) ds
  have h2 : 2 ^ Plan.lg s.m ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (lg_seven r)
  exact ⟨by omega, r.m⟩
theorem tot_le : (totPts p h c x b).length ≤ 255 := by
  refine (flat_le (n := 255) (m := 1) (fun z hz => ?_) ?_).trans (by omega)
  · unfold sums at hz
    split at hz
    swap
    · cases hz
    obtain ⟨y, hy, hz⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hz)
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨h1, h2⟩ := nodes_le k (k.live (Basic.filter_some hy)).1
    rw [sumPts, List.length_append, List.length_map]
    exact Nat.add_le_add ((List.length_filter_le ..).trans (by rw [totals, List.length_map]; exact h2)) h1
  · unfold sums
    split
    · exact toList_le _
    · simp
theorem vecs_le : (vecs c x b).length ≤ 128 := by
  unfold vecs
  split
  · refine getD_le fun y _ e e' => ?_
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e'
    simpa [Sid.positions] using (k.ranges (k.live (Basic.filter_some e)).1).2
  · refine map_le fun y e => (List.length_filterMap_le ..).trans ?_
    have := (k.ranges (k.live e).1).1.f_le
    rw [List.length_take]
    omega
  · simp
theorem way_le : (wayPts p h c x way b).length ≤ 64 * 10 + 64 * 9 + 129 * 8 := by
  rw [wayPts, List.length_append, List.length_append]
  refine Nat.add_le_add (Nat.add_le_add (flat_le (fun z _ => ?_) (tested_le k)) (flat_le (fun z _ => ?_) (stubs_le k)))
    (flat_le (fun z _ => ?_) (summed_le k)) <;> dsimp only <;> (try split_ifs) <;>
    simp only [leafPts, List.length_append, List.length_cons, List.length_nil, (path_size _ _ _).1, List.length_take] <;> omega
theorem wood_le : (woodPts p h c x way b).length ≤ 64 + 127 * 385 := by
  unfold woodPts
  split_ifs
  swap
  · simp
  rw [List.length_append, List.length_map]
  refine Nat.add_le_add (keyed_le k) (flat_le (fun z hz => ?_) (trees_le k).2)
  obtain ⟨j, e⟩ := (trees_le k).1 z hz
  obtain ⟨h1, h2⟩ := nodes_le (ds := z.2.2.2.2.dropLast.map (leafDig (digs p h h))) k j
  have h3 := flat_le (l := z.2.2.2.2.dropLast) (f := leafPts p h) (n := 2) (m := 128) (fun _ _ => le_rfl)
    (by rw [List.length_dropLast]; omega)
  simp only [rootPts, List.length_append]
  exact Nat.add_le_add (Nat.add_le_add h3 h1) (flat_le (n := 2) (m := 1) (fun _ _ => le_rfl) (toList_le _))
omit k in
theorem rest_part : (∀ y ∈ wayPts p h c x way b, part y = none) ∧ (∀ y ∈ woodPts p h c x way b, part y = none) ∧
    (∀ y ∈ vecPts c x b, part y = none) ∧ ∀ y ∈ totPts p h c x b, part y = none := by
  refine ⟨fun y hy => ?_, fun y hy => ?_, List.forall_mem_map.2 fun _ _ => rfl, fun y hy => ?_⟩
  · simp only [wayPts, List.mem_append, List.mem_flatMap] at hy
    rcases hy with (⟨z, -, hy⟩ | ⟨z, -, hy⟩) | ⟨z, -, hy⟩ <;> (try split_ifs at hy) <;>
      simp only [leafPts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    · rcases hy with (rfl | rfl) | hy
      exacts [rfl, rfl, (path_size _ _ _).2 y hy]
    all_goals exact hy.elim (· ▸ rfl) ((path_size _ _ _).2 y)
  · unfold woodPts at hy
    split_ifs at hy
    swap
    · cases hy
    simp only [rootPts, leafPts, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with ⟨z, -, rfl⟩ | ⟨z, -, (⟨_, -, rfl | rfl⟩ | hy) | ⟨_, -, rfl | rfl⟩⟩ <;> first | rfl | exact node_part _ _ y hy
  · simp only [totPts, sumPts, List.mem_append, List.mem_flatMap, List.mem_map] at hy
    obtain ⟨z, -, ⟨_, -, rfl⟩ | hy⟩ := hy
    exacts [rfl, node_part _ _ y hy]
theorem act_size : (actPts p h c x way b).length ≤ 2 ^ 16 ∧ ((actPts p h c x way b).filter fun y => (part y).isSome).length ≤ 31 := by
  have ch := chain_le (p := p) (h := h) (c := c) (x := x) (b := b)
  refine ⟨?_, ?_⟩
  · have := vecs_le (b := b) k
    have := way_le (way := way) (b := b) k
    have := wood_le (way := way) (b := b) k
    have := tot_le (b := b) k
    simp only [actPts, List.length_append, vecPts, List.length_map]
    split_ifs <;> simp only [List.length_append, List.length_take, List.length_drop, List.length_nil] <;> omega
  obtain ⟨h1, h2, h3, h4⟩ := rest_part (p := p) (h := h) (c := c) (x := x) (way := way) (b := b)
  have no {l : List (In (V L))} (e : ∀ y ∈ l, part y = none) : l.filter (fun y => (part y).isSome) = [] :=
    List.filter_eq_nil_iff.2 fun y hy => by simp [e y hy]
  refine le_trans ?_ ((List.length_filter_le (fun y => (part y).isSome) _).trans ch)
  simp only [actPts, List.filter_append, no h1, no h2, no h3, List.append_nil]
  split_ifs
  · simp
  · rw [List.filter_append, List.filter_append, no h4, List.append_nil, ← List.filter_append, List.take_append_drop]
    simp
end Gyre.Async.Hashed.Loc
