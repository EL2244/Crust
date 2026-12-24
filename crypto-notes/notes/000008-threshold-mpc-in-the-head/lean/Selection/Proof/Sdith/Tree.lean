import Selection.Proof.Sdith.Heap
import Faest.Proof.GF
import Faest.Proof.BitsLin
/-! The hidden paths of a challenge, and the signer in terms of the opening. -/
namespace Selection.Sdith
open Faest Seeds
open Faest.Prog hiding pure bind
open Eval (ev det_bind ev_bind ev_pure)
variable {P : Params} (i : Indices P)

def hiddenIn (i : Indices P) (v : Nat) : Bool := i.leaves.any fun u => u >>> (u.log2 - v.log2) == v

theorem paths_eq : i.paths = hiddenBelow P.leaves (hiddenIn i) 1 := rfl

theorem one_lt_leaves (P : Params) : 1 < P.leaves := by cases P <;> decide

theorem marks : Marks P.leaves (hiddenIn i) i.leaves where
  range u hu := by
    obtain ⟨e, he, rfl⟩ := mem_leaves.1 hu
    have := place_lt he (get_lt i e); omega
  iff v hv := by simp only [hiddenIn, List.any_eq_true, beq_iff_eq, desc_iff hv]

theorem mem_paths_leaves {v : Nat} : v ∈ i.paths.leaves ↔ v ∈ i.leaves := by
  rw [paths_eq, (marks i).mem_leaves 1 (by decide)]
  exact and_iff_left_of_imp fun h => .root (by have := ((marks i).range v h).1; have := one_lt_leaves P; omega)

theorem nodup_names : (names i.paths).Nodup := names_nodup 1 (by have := one_lt_leaves P; omega)
theorem nodup_cover : i.cover.Nodup := (nodup_names i).sublist (cover_sublist _)
theorem nodup_inner : i.paths.inner.Nodup := (nodup_names i).sublist (inner_sublist _)
theorem nodup_paths_leaves : i.paths.leaves.Nodup := (nodup_names i).sublist (leaves_sublist _)

theorem leaves_perm : i.paths.leaves.Perm i.leaves :=
  (List.perm_ext_iff_of_nodup (nodup_paths_leaves i) (nodup_leaves i)).2 fun _ => mem_paths_leaves i

theorem length_paths_leaves : i.paths.leaves.length = P.tau := (leaves_perm i).length_eq.trans (length_leaves i)

theorem inner_range {v : Nat} (h : v ∈ i.paths.inner) : 0 < v ∧ v < P.leaves := inner_lt 1 v h

theorem leaves_range {v : Nat} (h : v ∈ i.paths.leaves) : P.leaves ≤ v ∧ v < 2 * P.leaves :=
  (marks i).range v ((mem_paths_leaves i).1 h)

theorem hidden_root : hiddenIn i 1 = true := by
  have h := mem_leaves (i := i).2 ⟨0, tau_pos P, rfl⟩
  exact ((marks i).iff 1 (by decide)).2 ⟨_, h, .root (by have := one_lt_leaves P; omega)⟩

theorem cover_range {v : Nat} (h : v ∈ i.cover) : 1 < v ∧ v < 2 * P.leaves := by
  have ⟨a, b⟩ := names_desc (hid := hiddenIn i) 1 (by have := one_lt_leaves P; omega) v ((cover_sublist _).subset h)
  have h1 := a.le
  have h2 : hiddenIn i v = false := cover_open 1 v h
  have : v ≠ 1 := by rintro rfl; rw [hidden_root] at h2; cases h2
  omega

theorem shape (P : Params) : (tree P).Shape P.tau P.depth := fun i => by
  refine ⟨depth_le 1 _ (by cases P <;> decide), fun j => ?_, Nat.le_of_eq (length_paths_leaves i), ?_⟩
  · exact Nat.le_trans ((marks i).level_le 1 (by decide) j) (Nat.le_of_eq (length_paths_leaves i))
  · refine List.nodup_append.2 ⟨nodup_inner i, nodup_paths_leaves i, ?_⟩
    rintro x hx _ hy rfl
    have := inner_range i hx; have := leaves_range i hy; omega

/-! The values of all nodes. -/

variable (f : Fns P) (salt root : Block)

def value (u : Nat) : Block :=
  if 2 ≤ u then (ev (S := O P) f (children (value (u / 2)) salt (u / 2)))[u % 2]'(Nat.mod_lt _ (by decide)) else root

theorem value_one : value f salt root 1 = root := by rw [value]; rfl
theorem value_left {v : Nat} (h : 0 < v) :
    (ev (S := O P) f (children (value f salt root v) salt v))[0] = value f salt root (2 * v) := by
  rw [value.eq_1 f salt root (2 * v), ite_eq_left (by omega)]; simp
theorem value_right {v : Nat} (h : 0 < v) :
    (ev (S := O P) f (children (value f salt root v) salt v))[1] = value f salt root (2 * v + 1) := by
  rw [value.eq_1 f salt root (2 * v + 1), ite_eq_left (by omega)]
  simp [show (2 * v + 1) / 2 = v by omega]

theorem below_value (v : Nat) (h0 : 0 < v) :
    (∀ x ∈ ev (S := O P) f (below salt v (value f salt root v)), x.2 = value f salt root x.1) ∧
    ∀ u < 2 * P.leaves, Desc v u → (u, value f salt root u) ∈ ev (S := O P) f (below salt v (value f salt root v)) := by
  induction hn : P.leaves - v using Nat.strongRecOn generalizing v with
  | _ n ih =>
  rw [below]
  split
  · have l := ih _ (by omega) (2 * v) (by omega) rfl
    have r := ih _ (by omega) (2 * v + 1) (by omega) rfl
    simp only [ev_bind, ev_pure, value_left f salt root h0, value_right f salt root h0, List.mem_cons, List.mem_append]
    refine ⟨?_, fun u hu hd => ?_⟩
    · rintro x (rfl | hx | hx)
      · rfl
      · exact l.1 x hx
      · exact r.1 x hx
    · rcases hd.cases with rfl | e | e
      · exact .inl rfl
      · exact .inr (.inl (l.2 u hu e))
      · exact .inr (.inr (r.2 u hu e))
  · simp only [ev_pure, List.mem_singleton]
    exact ⟨by rintro _ rfl; rfl, fun u hu hd => by rw [hd.eq_of_leaf (L := P.leaves) (by omega) hu]⟩

theorem foldl_set {V : Nat → Block} {l : List (Nat × Block)} (hl : ∀ x ∈ l, x.2 = V x.1) {u : Nat} (a : Array Block)
    (hu : u < a.size) (h : (u, V u) ∈ l ∨ a.getD u 0 = V u) :
    (l.foldl (fun a (x : Nat × Block) => a.setIfInBounds x.1 x.2) a).getD u 0 = V u := by
  induction l generalizing a with
  | nil => simpa using h
  | cons x l ih =>
    refine ih (fun y hy => hl y (by simp [hy])) _ (by simpa using hu) ?_
    by_cases e : x.1 = u
    · right; subst e; simp [hu, hl x (by simp)]
    · rcases h with h | h
      · exact .inl ((List.mem_cons.1 h).resolve_left (by rintro rfl; exact e rfl))
      · right; simpa [Array.getElem?_setIfInBounds, e] using h

def nodesOf (z : List (Nat × Block)) : Array Block :=
  (z.map fun x => ev (S := O P) f (below salt x.1 x.2)).flatten.foldl (fun a x => a.setIfInBounds x.1 x.2)
    (Array.replicate (2 * P.leaves) 0)

theorem ev_expand (o : Opening 128 11) : ev (S := O P) f (expand salt o) = (nodesOf f salt o.z, .ofFn fun j =>
    (o.outs.lookup (P.leaves + j)).getD
      (ev (S := O P) f (leafValues ((nodesOf f salt o.z).getD (P.leaves + j) 0) salt (P.leaves + j)))) := by
  simp only [expand, nodesBelow, ev_bind, ev_pure, ev_each, nodesOf]
  congr 2
  funext j
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range' j.isLt,
    Option.map_some, Option.getD_some, Nat.one_mul]
  cases o.outs.lookup (P.leaves + j) <;> rfl

theorem nodesOf_value {names : List Nat} (h0 : ∀ c ∈ names, 0 < c) {u : Nat} (hu : u < 2 * P.leaves)
    (h : ∃ c ∈ names, Desc c u) :
    (nodesOf f salt (names.map fun v => (v, value f salt root v))).getD u 0 = value f salt root u := by
  obtain ⟨c, hc, hd⟩ := h
  refine foldl_set ?_ _ (by simpa using hu) (.inl ?_)
  · simp only [List.map_map, List.mem_flatten, List.mem_map]
    rintro x ⟨_, ⟨v, hv, rfl⟩, hx⟩
    exact (below_value f salt root v (h0 v hv)).1 x hx
  · simp only [List.map_map, List.mem_flatten, List.mem_map]
    exact ⟨_, ⟨c, hc, rfl⟩, (below_value f salt root c (h0 c hc)).2 u hu hd⟩

def leafValue (v : Nat) : Blocks 128 11 := ev (S := O P) f (leafValues (value f salt root v) salt v)

def openingAt (t : Paths) : Opening 128 11 :=
  ⟨t.cover.map fun v => (v, value f salt root v), t.leaves.map fun v => (v, leafValue f salt root v)⟩

theorem det_walk (t : Paths) (h : ∃ hid v, t = hiddenBelow P.leaves hid v) (k) :
    Deterministic (walk (children (P := P)) leafValues salt t k) := by
  obtain ⟨hid, v, rfl⟩ := h
  fun_induction hiddenBelow P.leaves hid v generalizing k with
  | case1 => trivial
  | case2 v _ _ il ir =>
    exact det_bind (det_children _ _ _) fun _ => det_bind (il _) fun _ => det_bind (ir _) fun _ => trivial
  | case3 => exact det_bind (det_leafValues _ _ _) fun _ => trivial

theorem det_walk_paths (k) : Deterministic (walk (children (P := P)) leafValues salt i.paths k) :=
  det_walk salt _ ⟨_, _, rfl⟩ k

theorem ev_walk_below (hid v) : ev (S := O P) f
    (walk children leafValues salt (hiddenBelow P.leaves hid v) (value f salt root v)) =
    openingAt f salt root (hiddenBelow P.leaves hid v) := by
  fun_induction hiddenBelow P.leaves hid v with
  | case1 => rfl
  | case2 v _ h il ir =>
    simp only [walk, ev_bind, ev_pure, value_left f salt root h.1, value_right f salt root h.1, il, ir]
    simp only [openingAt, Paths.cover, Paths.leaves, List.map_append]; rfl
  | case3 => simp only [walk, ev_bind, ev_pure]; rfl

theorem ev_walk : ev (S := O P) f (walk children leafValues salt i.paths root) = openingAt f salt root i.paths := by
  have := ev_walk_below f salt root (hiddenIn i) 1
  rwa [value_one] at this

theorem lookup_map {β : Type} (l : List Nat) (g : Nat → β) (u : Nat) :
    (l.map fun v => (v, g v)).lookup u = if u ∈ l then some (g u) else none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases e : u = a
    · subst e; simp
    · simp [List.lookup_cons, e, ih, beq_eq_false_iff_ne.2 e]

theorem nodes_root {u : Nat} (h0 : 0 < u) (hu : u < 2 * P.leaves) :
    (nodesOf f salt [(1, root)]).getD u 0 = value f salt root u := by
  have := nodesOf_value f salt root (names := [1]) (by simp) hu ⟨1, by simp, .root h0⟩
  rwa [List.map_singleton, value_one] at this

theorem leaves_root : (ev (S := O P) f (expand salt ⟨[(1, root)], []⟩)).2 =
    .ofFn fun j => leafValue f salt root (P.leaves + j) := by
  rw [ev_expand]
  refine congrArg Vector.ofFn (funext fun j => ?_)
  have := j.isLt
  rw [nodes_root f salt root (by omega) (by omega)]; rfl

/-- The leaves from the opened nodes and any list of the values of the hidden leaves. -/
theorem leaves_opening {ls : List Nat} (h : ∀ v, v ∈ ls ↔ v ∈ i.leaves) :
    (ev (S := O P) f (expand salt ⟨i.cover.map fun v => (v, value f salt root v),
      ls.map fun v => (v, leafValue f salt root v)⟩)).2 = .ofFn fun j => leafValue f salt root (P.leaves + j) := by
  rw [ev_expand]
  refine congrArg Vector.ofFn (funext fun j => ?_)
  have := j.isLt
  rw [lookup_map]
  split
  · rfl
  · next hm =>
    dsimp only
    rw [nodesOf_value f salt root (names := i.cover) (fun c hc => by have := cover_range i hc; omega) (by omega)
      ((marks i).covered 1 (by decide) (by omega) (by omega) (fun e => hm ((h _).2 e)) (.root (by omega)))]
    rfl

variable (pk : PK) (w : Vector K 5)

theorem ev_preFrom : ev (S := O P) f (preFrom pk w salt root) =
    let p := ev (S := O P) f (prove pk w salt (.ofFn fun j => leafValue f salt root (P.leaves + j)))
    (p.1, p.2, .ofFn fun j => ⟨(nodesOf f salt [(1, root)]).getD (j + 2) 0⟩) := by
  simp only [preFrom, ev_bind, ev_pure, ← leaves_root]
  rw [ev_expand]

theorem foldr_unit {n : Nat} (x : Fin n → K) (p : Fin n → Prop) [DecidablePred p] (l : List (Fin n)) (hl : l.Nodup)
    {j : Fin n} (hp : ∀ k, p k ↔ k = j) :
    l.foldr (fun k acc => (if p k then 1 else 0) * x k + acc) 0 = if j ∈ l then x j else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ⟨ha, hl⟩ := List.nodup_cons.1 hl
    rw [List.foldr_cons, ih hl]
    by_cases e : a = j
    · subst e; simp [hp, ha]; grind
    · have : j ≠ a := Ne.symm e
      simp [hp, e, this]; grind

theorem phi_table (n) (x : Vector K P.entries) :
    (scheme P).phi (some (n, i)) x = i.cover.map fun v => x.getD (v - 2) 0 := by
  simp only [Scheme.phi, Option.elim_some, rows, List.map_map]
  refine List.map_congr_left fun v hv => ?_
  have := cover_range i hv
  have hj : v - 2 < P.entries := by unfold Params.entries; omega
  have h := foldr_unit (fun k => x[k]) (fun k => k.val + 2 = v) _ (List.nodup_finRange _) (j := ⟨v - 2, hj⟩)
    fun k => by rw [Fin.ext_iff]; simp; omega
  simpa [vec_getD_eq _ _ hj] using h

theorem phi_preFrom (n) : (scheme P).phi (some (n, i)) (ev (S := O P) f (preFrom pk w salt root)).2.2 =
    i.cover.map fun v => ⟨value f salt root v⟩ := by
  rw [phi_table, ev_preFrom]
  refine List.map_congr_left fun v hv => ?_
  have := cover_range i hv
  have hj : v - 2 < P.entries := by unfold Params.entries; omega
  rw [← nodes_root f salt root (by omega) this.2]
  simp [vec_getD_eq _ _ hj, show v - 2 + 2 = v by omega]

theorem preWith_walk : ev (S := O P) f (preWith pk w salt (ev (S := O P) f (walk children leafValues salt i.paths root))) =
    ((ev (S := O P) f (preFrom pk w salt root)).1, (ev (S := O P) f (preFrom pk w salt root)).2.1) := by
  rw [ev_walk, ev_preFrom, preWith, ev_bind]
  exact congrArg (fun l => ev (S := O P) f (prove pk w salt l)) (leaves_opening i f salt root fun _ => mem_paths_leaves i)

theorem phi_walk (n) : (scheme P).phi (some (n, i)) (ev (S := O P) f (preFrom pk w salt root)).2.2 =
    (ev (S := O P) f (walk children leafValues salt i.paths root)).z.map (⟨·.2⟩) := by
  rw [phi_preFrom, ev_walk, openingAt, List.map_map]; rfl

theorem preIsPreWith : PreIsPreWith := by
  intro P f pk w salt root ch o pub a x ho hp
  rw [yields_iff (det_walk_paths ..)] at ho
  rw [yields_iff (det_preFrom ..)] at hp
  rw [yields_iff (det_preWith ..), ← ho]
  have h1 := preWith_walk ch.2 f salt root pk w
  have h2 := phi_walk ch.2 f salt root pk w ch.1
  rw [hp] at h1 h2
  exact ⟨h1, h2⟩

end Selection.Sdith
