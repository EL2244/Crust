import Gyre.Async.Quantum.Proof.Hashed.Plan
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Loc
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
section General
variable {X Y Z : Type} {f g : (X → Y) → List X} {h : X → Y} {A B : (X → Y) → Prop}
def On (h : X → Y) (l : List X) (h' : X → Y) : Prop := ∀ y ∈ l, h' y = h y
def Adapt (f : (X → Y) → List X) (h : X → Y) (A : (X → Y) → Prop) : Prop :=
  ∀ h' j, A h' → On h ((f h).take j) h' → (f h').take (j + 1) = (f h).take (j + 1)
theorem Adapt.eq (a : Adapt f h A) {h'} (hA : A h') (e : On h (f h) h') : f h' = f h := by
  have k := a h' (f h).length hA (by rwa [List.take_length])
  rw [List.take_of_length_le (l := f h) (by omega)] at k
  have n := congrArg List.length k
  rw [List.length_take] at n
  rw [← k, List.take_of_length_le (by omega)]
theorem Adapt.mono (a : Adapt f h A) (k : ∀ h', B h' → A h') : Adapt f h B := fun h' j hB => a h' j (k h' hB)
theorem Adapt.congr (a : Adapt g h A) (e : f h = g h) (k : ∀ h', A h' → f h' = g h') : Adapt f h A := fun h' j hA => by
  rw [e, k h' hA]
  exact a h' j hA
theorem adapt_const (l : List X) : Adapt (fun _ => l) h A := fun _ _ _ _ => rfl
theorem Adapt.append (a : Adapt f h A) (b : Adapt g h fun h' => A h' ∧ On h (f h) h') :
    Adapt (fun h => f h ++ g h) h A := fun h' j hA e => by
  by_cases hj : j < (f h).length
  · have k := a h' j hA fun y hy => e y (by rwa [List.take_append_of_le_length hj.le])
    have n := congrArg List.length k
    simp only [List.length_take] at n
    rw [List.take_append_of_le_length (l₁ := f h) hj, List.take_append_of_le_length (by omega), k]
  · have e1 : On h (f h) h' := fun y hy => e y (by
      rw [List.take_append, List.take_of_length_le (by omega)]; exact List.mem_append_left _ hy)
    have k := b h' (j - (f h).length) ⟨hA, e1⟩ fun y hy => e y (by rw [List.take_append]; exact List.mem_append_right _ hy)
    simp only [a.eq hA e1, List.take_append, show j + 1 - (f h).length = j - (f h).length + 1 by omega, k]
theorem Adapt.cons {x : (X → Y) → X} (a : ∀ h', A h' → x h' = x h) (b : Adapt g h fun h' => A h' ∧ h' (x h) = h (x h)) :
    Adapt (fun h => x h :: g h) h A :=
  Adapt.append (f := fun h => [x h]) ((adapt_const [x h]).congr rfl fun h' k => by rw [a h' k])
    (b.mono fun _ k => ⟨k.1, k.2 _ List.mem_cons_self⟩)
theorem adapt_flatMap (l : List Z) {F : Z → (X → Y) → List X} (a : ∀ z ∈ l, Adapt (F z) h A) :
    Adapt (fun h => l.flatMap (F · h)) h A := by
  induction l with
  | nil => exact adapt_const []
  | cons z l ih => exact (a z List.mem_cons_self).append ((ih fun w hw => a w (List.mem_cons_of_mem _ hw)).mono fun _ k => k.1)
end General

variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {h h' : In (V L) → Ans L} {A : (In (V L) → Ans L) → Prop}
theorem link_on : ∀ (v : List (V L)) y k, On h (linkPts h y k v) h' → link h' y k v = link h y k v
  | a :: b :: v, y, k, e => by
    rw [link, link, e _ List.mem_cons_self]
    exact link_on v _ _ fun z hz => e z (List.mem_cons_of_mem _ hz)
  | [], _, _, _ | [_], _, _, _ => rfl
theorem link_adapt : ∀ (v : List (V L)) y k, Adapt (linkPts · y k v) h fun _ => True
  | a :: b :: v, y, k => Adapt.cons (fun _ _ => rfl) (((link_adapt v _ (k + 1)).mono fun _ _ => trivial).congr rfl
      fun h' e => by rw [e.2])
  | [], _, _ | [_], _, _ => adapt_const []
theorem link_take : ∀ (j : ℕ) (v : List (V L)) y k, (linkPts h y k v).take j = linkPts h y k (v.take (2 * j))
  | 0, _, _, _ => rfl
  | j + 1, a :: b :: v, y, k => by
    rw [linkPts, List.take_succ_cons, link_take j, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, List.take_succ_cons,
      List.take_succ_cons, linkPts]
  | j + 1, [], _, _ => rfl
  | j + 1, [_], _, _ => by rw [List.take_of_length_le (l := [_]) (by simp; omega)]; rfl
theorem link_length : ∀ (v : List (V L)) y k, 2 * (linkPts h y k v).length ≤ v.length
  | a :: b :: v, y, k => by have := link_length v (h (.next y.1 k [a, b])) (k + 1); simp only [linkPts, List.length_cons]; omega
  | [], _, _ | [_], _, _ => by simp [linkPts]
theorem link_round {v : List (V L)} {y k j b} (e : On h ((linkPts h y k (v.take 58)).take j) h') (h1 : b < j) (h2 : b < 29) :
    link h' y k (v.take (2 * b + 2)) = link h y k (v.take (2 * b + 2)) := link_on _ _ _ fun z hz => e z (by
  have : linkPts h y k (v.take (2 * b + 2)) = ((linkPts h y k (v.take 58)).take j).take (b + 1) := by
    rw [List.take_take, link_take, List.take_take]
    congr 2
    omega
  exact List.mem_of_mem_take (this ▸ hz))
def Turned (h : In (V L) → Ans L) (y : Ans L) (k : ℕ) (v v' : List (V L)) (h' : In (V L) → Ans L) : Prop :=
  v'.length = v.length ∧ ∀ n, (∀ b, 2 * b + 2 < n → 2 * b + 2 < v.length →
    link h' y k (v.take (2 * b + 2)) = link h y k (v.take (2 * b + 2))) → v'.take n = v.take n
theorem chain_adapt {y : (In (V L) → Ans L) → Ans L} {v : (In (V L) → Ans L) → List (V L)} {k}
    (a : ∀ h', A h' → y h' = y h ∧ Turned h (y h) k (v h) (v h') h') :
    Adapt (fun h => linkPts h (y h) k ((v h).take 58)) h A := fun h' j hA e => by
  obtain ⟨e1, -, e2⟩ := a h' hA
  have := e2 (min (2 * (j + 1)) 58) fun b hb _ => link_round e (by omega) (by omega)
  simp only [e1]
  rw [link_take (h := h'), List.take_take, this, ← List.take_take, ← link_take]
  exact link_adapt _ _ _ h' j trivial e
theorem Turned.eq {y k} {v v' : List (V L)} (t : Turned h y k v v' h') (hv : v.length ≤ 58)
    (e : On h (linkPts h y k (v.take 58)) h') : v' = v := by
  have := t.2 v.length fun b hb _ => link_round (j := b + 1) (fun z hz => e z (List.mem_of_mem_take hz)) (by omega) (by omega)
  rwa [List.take_length, ← t.1, List.take_length] at this

theorem node_on {a b} (e : h' (.node a b) = h (.node a b)) : (digs p h' h').node a b = (digs p h h).node a b :=
  congrArg (fun y : Ans L => (y.1 : ℕ)) e
theorem leaf_on {z d} (e : h' (.leaf z d) = h (.leaf z d)) : (digs p h' h').leaf z d = (digs p h h).leaf z d := by
  simp only [digs, ite_self, e]
theorem leaf_eq (z d) : (digs p h h).leaf z d = (h (.leaf z d)).1 := by simp only [digs, ite_self]
theorem list_on {z} (e : h' (.list z) = h (.list z)) : (digs p h' h').list z = (digs p h h).list z :=
  congrArg (fun y : Ans L => (y.1 : ℕ)) e
theorem stub_on {lf : Leaf ℕ (V L)} (e : h' (.list { lf with part := 0 }) = h (.list { lf with part := 0 })) :
    stub (digs p h' h') lf = stub (digs p h h) lf := by rw [stub, stub, list_on e]
theorem stubDig_eq (z) : stubDig (digs p h h) z = (h (stubIn z)).1 := leaf_eq ..
theorem stubDig_on {z} (e : h' (stubIn z) = h (stubIn z)) : stubDig (digs p h' h') z = stubDig (digs p h h) z := leaf_on e
theorem leafDig_on {lf} (e : On h (leafPts p h lf) h') : leafDig (digs p h' h') lf = leafDig (digs p h h) lf := by
  rw [leafDig, leafDig, stub_on (e _ List.mem_cons_self), stubDig_on (e _ (List.mem_cons_of_mem _ List.mem_cons_self))]
theorem leafPts_adapt (lf) : Adapt (leafPts p · lf) h fun _ => True :=
  Adapt.cons (fun _ _ => rfl) ((adapt_const _).congr rfl fun h' e => by rw [stub_on e.2])
theorem vec_on {s st j k y} (e : h' (.vec (s, st, j, k) y) = h (.vec (s, st, j, k) y)) :
    (digs p h' h').vec s st j k y = (digs p h h).vec s st j k y := by simp only [digs, ite_self, e]
theorem tree_on : ∀ d ds, On h (nodePts p h d ds) h' → tree (digs p h' h') d ds = tree (digs p h h) d ds
  | 0, _, _ => rfl
  | d + 1, ds, e => by
    simp only [nodePts, On, List.forall_mem_append, List.forall_mem_singleton] at e
    rw [tree, tree, tree_on d _ e.1.1, tree_on d _ e.1.2, node_on e.2]
theorem node_adapt : ∀ d ds, Adapt (nodePts p · d ds) h fun _ => True
  | 0, _ => adapt_const []
  | d + 1, ds => ((node_adapt d _).append ((node_adapt d _).mono fun _ _ => trivial)).append
      ((adapt_const _).congr rfl fun h' e => by
        rw [tree_on d _ fun y hy => e.2 y (List.mem_append_left _ hy), tree_on d _ fun y hy => e.2 y (List.mem_append_right _ hy)])
theorem node_length : ∀ d ds, (nodePts p h d ds).length + 1 = 2 ^ d
  | 0, _ => rfl
  | d + 1, ds => by
    have := node_length d (ds.take (2 ^ d)); have := node_length d (ds.drop (2 ^ d))
    simp only [nodePts, List.length_append, List.length_singleton]; omega
theorem node_part : ∀ d ds, ∀ y ∈ nodePts p h d ds, part y = none
  | 0, _ => by simp [nodePts]
  | d + 1, ds => by
    simp only [nodePts, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨⟨node_part d _, node_part d _⟩, rfl⟩
theorem leaves_on {lvs : List (Leaf ℕ (V L))} (e : On h (lvs.flatMap (leafPts p h)) h') :
    lvs.map (leafDig (digs p h' h')) = lvs.map (leafDig (digs p h h)) :=
  List.map_congr_left fun _ hl => leafDig_on fun y hy => e y (List.mem_flatMap.2 ⟨_, hl, hy⟩)
theorem root_adapt (s lvs) : Adapt (rootPts p · s lvs) h fun _ => True := by
  refine ((adapt_flatMap _ fun _ _ => leafPts_adapt _).append
    (((node_adapt _ _).mono fun _ _ => trivial).congr rfl fun h' e => by rw [leaves_on e.2])).append (adapt_flatMap _ fun z _ => ?_)
  refine Adapt.cons (fun _ _ => rfl) ((adapt_const _).congr rfl fun h' e => ?_)
  rw [leaves_on fun y hy => e.1.2 y (List.mem_append_left _ hy), tree_on _ _ fun y hy => e.1.2 y (List.mem_append_right _ hy),
    leaf_on e.2]
theorem root_parts {s lvs} (e : On h (rootPts p h s lvs) h') :
    lvs.dropLast.map (leafDig (digs p h' h')) = lvs.dropLast.map (leafDig (digs p h h)) ∧
      On h (nodePts p h (Plan.lg s.m) (lvs.dropLast.map (leafDig (digs p h h)))) h' ∧
      ∀ z ∈ lvs.getLast?, (digs p h' h').leaf z 0 = (digs p h h).leaf z 0 ∧
        let t := tree (digs p h h) (Plan.lg s.m) (lvs.dropLast.map (leafDig (digs p h h)))
        h' (.node t ((digs p h h).leaf z 0)) = h (.node t ((digs p h h).leaf z 0)) :=
  ⟨leaves_on fun y hy => e y (List.mem_append_left _ (List.mem_append_left _ hy)),
    fun y hy => e y (List.mem_append_left _ (List.mem_append_right _ hy)), fun z hz =>
    have k y (hy) := e y (List.mem_append_right _ (List.mem_flatMap.2 ⟨z, Option.mem_toList.2 hz, hy⟩))
    ⟨leaf_on (k _ List.mem_cons_self), k _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩
theorem root_on {s b i l lvs} (hne : lvs ≠ []) (e : On h (rootPts p h s lvs) h') :
    rootOn (digs p h' h') s b i l lvs = rootOn (digs p h h) s b i l lvs := by
  obtain ⟨e1, e2, e3⟩ := root_parts e
  have hz := List.getLast?_eq_some_getLast hne
  obtain ⟨e4, e5⟩ := e3 _ hz
  rw [rootOn, rootOn, e1, tree_on _ _ e2, hz, Option.elim_some, Option.elim_some, e4, node_on e5]
theorem mkRoot_ne {c : Ctx Fq (V L) ℕ} {s i prev N l key item} : c.mkRoot s i prev N l key item ≠ [] := by simp [Ctx.mkRoot]
theorem totalDigs_on {zs : List (Leaf ℕ (V L))} (e : On h ((zs.filter (·.l ≠ 0)).map .list) h') :
    totalDigs (digs p h' h') zs = totalDigs (digs p h h) zs := List.map_congr_left fun z hz =>
  if_ctx_congr Iff.rfl (fun _ => rfl) fun n => list_on (e _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hz, by simpa using n⟩)))
theorem sum_adapt (s zs) : Adapt (sumPts p · s zs) h fun _ => True :=
  (adapt_const _).append (((node_adapt _ _).mono fun _ _ => trivial).congr rfl fun h' e => by rw [totalDigs_on e.2])
theorem sum_on {s zs} (e : On h (sumPts p h s zs) h') : tree (digs p h' h') (Plan.lg s.m) (totalDigs (digs p h' h') zs) =
    tree (digs p h h) (Plan.lg s.m) (totalDigs (digs p h h) zs) := by
  rw [totalDigs_on fun y hy => e y (List.mem_append_left _ hy), tree_on _ _ fun y hy => e y (List.mem_append_right _ hy)]
theorem climb_on : ∀ ws v n, On h (pathPts h v n ws) h' → climb (digs p h' h') v n ws = climb (digs p h h) v n ws
  | [], _, _, _ => rfl
  | w :: ws, v, n, e => by
    have e0 := e _ List.mem_cons_self
    have e1 := climb_on ws _ _ fun z hz => e z (List.mem_cons_of_mem _ hz)
    rw [climb, climb]
    split_ifs at e0 e1 ⊢ <;> rw [node_on e0] <;> exact e1
theorem path_adapt : ∀ ws v n, Adapt (pathPts · v n ws) h fun _ => True
  | [], _, _ => adapt_const []
  | w :: ws, v, n => Adapt.cons (fun _ _ => rfl) (((path_adapt ws _ (n / 2)).mono fun _ _ => trivial).congr rfl
      fun h' e => by rw [e.2])
theorem path_size : ∀ ws v n, (pathPts h v n ws).length = ws.length ∧ ∀ y ∈ pathPts h v n ws, part y = none
  | [], _, _ => by simp [pathPts]
  | w :: ws, v, n => by
    simp only [pathPts, List.length_cons, List.forall_mem_cons, (path_size ws _ _).1, true_and]
    exact ⟨by split_ifs <;> rfl, (path_size ws _ _).2⟩
theorem ptsD_adapt (s i Hd) : Adapt (ptsD · s i Hd) h fun _ => True :=
  Adapt.cons (fun _ _ => rfl) (Adapt.cons (fun h' e => by rw [e.2])
    (((link_adapt _ _ _).mono fun _ _ => trivial).congr rfl fun h' e => by rw [e.1.2, e.2]))
theorem ptsK_adapt (s st j pf) : Adapt (ptsK · s st j pf) h fun _ => True := by
  unfold ptsK
  cases pf.dg with
  | none => exact adapt_const []
  | some dg =>
    exact Adapt.cons (fun _ _ => rfl) (Adapt.cons (fun h' e => by rw [e.2])
      (((link_adapt _ _ _).mono fun _ _ => trivial).congr rfl fun h' e => by rw [e.1.2, e.2]))
theorem ptsM_adapt (s ds st j pf) : Adapt (ptsM · s ds st j pf) h fun _ => True :=
  Adapt.cons (fun _ _ => rfl) (Adapt.cons (fun h' e => by rw [e.2])
    (((link_adapt _ _ _).mono fun _ _ => trivial).congr rfl fun h' e => by rw [e.1.2, e.2]))
end Gyre.Async.Hashed.Loc
