import Sylvanite.Spec.Merkle
import VCVio.CryptoFoundations.MerkleTree.Addressed.Basic
import VCVio.CryptoFoundations.MerkleTree.Inductive.Batch.Uniqueness
/-! Spec/Merkle.lean against VCVio's Merkle trees with addresses and its batch openings, for a hash that is a function.
Batch openings of VCVio have no addresses, so in `batch_numbered` the values carry the numbers of the nodes. -/
open BinaryTree InductiveMerkleTree AddressedMerkleTree Sylvanite.Merkle
namespace References.Merkle
variable {D : Type}

/-- The perfect tree of depth `n`. -/
def skel : ℕ → Skeleton
  | 0 => .leaf
  | n + 1 => .internal (skel n) (skel n)

/-- The leaves `n` levels below node `j`; the leaf that is node `i` holds `f i`. -/
def leavesAt {α : Type} (f : ℕ → α) : (n j : ℕ) → LeafData α (skel n)
  | 0, j => .leaf (f j)
  | n + 1, j => .internal (leavesAt f n (2 * j)) (leavesAt f n (2 * j + 1))

/-- The leaves of a tree of depth `n`, with `f x` at position `x`. -/
abbrev leaves {α : Type} (n : ℕ) (f : ℕ → α) : LeafData α (skel n) := leavesAt (fun i => f (i - 2 ^ n)) n 1

/-- The number of an inner node in a tree whose root is node `j`. -/
def nodeNumber : {s : Skeleton} → SkeletonInternalIndex s → ℕ → ℕ
  | _, .ofInternal, j => j
  | _, .ofLeft a, j => nodeNumber a (2 * j)
  | _, .ofRight a, j => nodeNumber a (2 * j + 1)

/-- The number of a leaf in a tree whose root is node `j`. -/
def leafNumber : {s : Skeleton} → SkeletonLeafIndex s → ℕ → ℕ
  | _, .ofLeaf, j => j
  | _, .ofLeft a, j => leafNumber a (2 * j)
  | _, .ofRight a, j => leafNumber a (2 * j + 1)

/-- The hashes that a batch opening stores for subtrees of depth `k`, from left to right. -/
def stored : {s : Skeleton} → {l : LeafData Bool s} → BatchProof D l → ℕ → List D
  | _, _, .leaf, _ => []
  | _, _, .internalBoth a b, k => stored a k ++ stored b k
  | .internal _ s, _, .pruneRight _ r a, k => stored a k ++ if k = s.depth then [r] else []
  | .internal s _, _, .pruneLeft _ r b, k => (if k = s.depth then [r] else []) ++ stored b k

/-- All stored hashes, from the leaves up. -/
def allStored {n : ℕ} {l : LeafData Bool (skel n)} (π : BatchProof D l) : List D := (List.range n).flatMap (stored π)

/-! ## The tree -/

theorem build_spec (node : ℕ → D → D → D) (n : ℕ) (leaf : ℕ → D) (t : ℕ → D) (ht : t = build (m := Id) node n leaf) :
    (∀ i, 2 ^ n ≤ i → t i = leaf (i - 2 ^ n)) ∧ ∀ i, 1 ≤ i → i < 2 ^ n → t i = node i (t (2 * i)) (t (2 * i + 1)) := by
  have key : ∀ k, k ≤ 2 ^ n - 1 → ∀ t : ℕ → D, t = (List.range k).foldl
      (fun t k => Function.update t (2 ^ n - 1 - k)
        (node (2 ^ n - 1 - k) (t (2 * (2 ^ n - 1 - k))) (t (2 * (2 ^ n - 1 - k) + 1))))
      (fun i => leaf (i - 2 ^ n)) →
      (∀ i, 2 ^ n ≤ i → t i = leaf (i - 2 ^ n)) ∧
      ∀ i, 2 ^ n - k ≤ i → i < 2 ^ n → t i = node i (t (2 * i)) (t (2 * i + 1)) := by
    intro k
    induction k with
    | zero => rintro _ t rfl; exact ⟨fun x _ => rfl, fun i h1 h2 => by omega⟩
    | succ k ih =>
      rintro hn t rfl
      rw [List.range_succ, List.foldl_append]
      obtain ⟨h1, h2⟩ := ih (by omega) _ rfl
      generalize List.foldl _ _ (List.range k) = t at h1 h2 ⊢
      simp only [List.foldl_cons, List.foldl_nil]
      refine ⟨fun x hx => by rw [Function.update_of_ne (by omega), h1 x hx], fun i h3 h4 => ?_⟩
      rw [Function.update_of_ne (a := 2 * i) (by omega), Function.update_of_ne (a := 2 * i + 1) (by omega)]
      by_cases e : i = 2 ^ n - 1 - k
      · subst e; simp
      · rw [Function.update_of_ne e]; exact h2 i (by omega) h4
  have hp : 0 < 2 ^ n := by positivity
  obtain ⟨h1, h2⟩ := key _ le_rfl t (ht.trans (by unfold build; exact List.foldlM_pure (m := Id) ..))
  exact ⟨h1, fun i h3 h4 => h2 i (by omega) h4⟩

/-- A tree with `T k i` at node `i` of height `k`. -/
def full (T : ℕ → ℕ → D) : (k j : ℕ) → FullData D (skel k)
  | 0, j => .leaf (T 0 j)
  | k + 1, j => .internal (T (k + 1) j) (full T k (2 * j)) (full T k (2 * j + 1))

theorem full_root (T : ℕ → ℕ → D) (k j : ℕ) : (full T k j).getRootValue = T k j := by cases k <;> rfl

theorem build_full (node : ℕ → D → D → D) (n : ℕ) (leaf : ℕ → D) (k j : ℕ) (h1 : 2 ^ n ≤ j * 2 ^ k) (h2 : (j + 1) * 2 ^ k ≤ 2 * 2 ^ n) :
    populateUpAddressed (fun a => node (nodeNumber a j)) (leavesAt (fun i => leaf (i - 2 ^ n)) k j) =
      full (fun _ => build (m := Id) node n leaf) k j := by
  obtain ⟨a, b⟩ := build_spec node n leaf _ rfl
  induction k generalizing j with
  | zero => exact congrArg FullData.leaf (a j (by simpa using h1)).symm
  | succ k ih =>
    have hp : 0 < 2 ^ k := by positivity
    have hn : 0 < 2 ^ n := by positivity
    rw [pow_succ] at h1 h2
    have l := ih (2 * j) (by nlinarith) (by nlinarith)
    have r := ih (2 * j + 1) (by nlinarith) (by nlinarith)
    have e := b j (Nat.pos_of_ne_zero (by rintro rfl; omega)) (by nlinarith)
    change FullData.internal (node j (FullData.getRootValue (populateUpAddressed (fun a => node (nodeNumber a (2 * j))) _))
      (FullData.getRootValue (populateUpAddressed (fun a => node (nodeNumber a (2 * j + 1))) _)))
      (populateUpAddressed (fun a => node (nodeNumber a (2 * j))) _) (populateUpAddressed (fun a => node (nodeNumber a (2 * j + 1))) _) = _
    rw [l, r, full_root, full_root, ← e]; rfl

/-- Node 1 of `build` is the root of VCVio's tree, when the address of a node is its number. -/
theorem build_eq (node : ℕ → D → D → D) (n : ℕ) (leaf : ℕ → D) :
    build (m := Id) node n leaf 1 =
      (buildMerkleTreeAddressedWithHash (leaves n leaf) fun a => node (nodeNumber a 1)).getRootValue := by
  rw [buildMerkleTreeAddressedWithHash, build_full node n leaf n 1 (by omega) (by omega), full_root]

/-! ## One opened position -/

/-- From value `a` at node `i`, some siblings give `d` at `k` levels up. -/
def Steps (node : ℕ → D → D → D) : ℕ → ℕ → D → D → Prop
  | 0, _, a, d => a = d
  | k + 1, i, a, d => ∃ c, Steps node k (i / 2) (parent (m := Id) node i a c) d

theorem Steps.last {node : ℕ → D → D → D} {k i : ℕ} {a d : D} (h : Steps node (k + 1) i a d) :
    ∃ e c, Steps node k i a e ∧ parent (m := Id) node (i / 2 ^ k) e c = d := by
  induction k generalizing i a with
  | zero => obtain ⟨c, h⟩ := h; exact ⟨a, c, rfl, by rw [pow_zero, Nat.div_one]; exact h⟩
  | succ k ih =>
    obtain ⟨c, h⟩ := h
    obtain ⟨e, c', h1, h2⟩ := ih h
    exact ⟨e, c', ⟨c, h1⟩, by rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at h2⟩

theorem Steps.path {node : ℕ → D → D → D} {k i : ℕ} {a d : D} (h : Steps node k i a d) :
    ∃ x : SkeletonLeafIndex (skel k), leafNumber x (i / 2 ^ k) = i ∧
      ∃ π, getPutativeRootAddressedWithHash (fun b => node (nodeNumber b (i / 2 ^ k))) x a π = d := by
  induction k generalizing d with
  | zero => exact ⟨.ofLeaf, by simp [leafNumber], .nil, h⟩
  | succ k ih =>
    obtain ⟨e, c, h1, h2⟩ := h.last
    obtain ⟨x, hx, π, hπ⟩ := ih h1
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    generalize i / 2 ^ k = j at *
    unfold parent at h2
    split at h2
    · obtain ⟨j, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
      rw [show 2 * j / 2 = j by omega] at *
      exact ⟨.ofLeft x, hx, c ::ᵥ π, (congrArg (node j · c) hπ).trans h2⟩
    · obtain ⟨j, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
      rw [show (2 * j + 1) / 2 = j by omega] at *
      exact ⟨.ofRight x, hx, c ::ᵥ π, (congrArg (node j c) hπ).trans h2⟩

theorem rootLevel_step {node : ℕ → D → D → D} {cur next : List (ℕ × D)} {s s' : List D}
    (h : rootLevel (m := Id) node cur s = some (next, s')) :
    (∀ p ∈ cur, ∃ c, (p.1 / 2, parent (m := Id) node p.1 p.2 c) ∈ next) ∧
      next.map Prod.fst = (openLevel (cur.map Prod.fst)).2 ∧ s.length = (openLevel (cur.map Prod.fst)).1.length + s'.length := by
  fun_induction rootLevel (m := Id) node cur s generalizing next s' with
  | case1 => cases h; simp [openLevel]
  | case2 => cases h
  | case3 x c s => cases h; exact ⟨fun p hp => ⟨c, by simp [List.mem_singleton.1 hp]⟩, rfl, by simp [openLevel]; omega⟩
  | case4 x y r s hc ih =>
    obtain ⟨⟨n1, s1⟩, ho, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨h1, h2, h3⟩ := ih ho
    refine ⟨?_, by simp [openLevel, hc, h2], by simp [openLevel, hc, h3]⟩
    simp only [List.forall_mem_cons]
    refine ⟨⟨y.2, by simp [parent, hc.1]⟩, ⟨x.2, ?_⟩, fun p hp => (h1 p hp).imp fun c => List.mem_cons_of_mem _⟩
    rw [parent, if_neg (by omega), show y.1 / 2 = x.1 / 2 by omega]; simp
  | case5 => cases h
  | case6 x y r hc c s ih =>
    obtain ⟨⟨n1, s1⟩, ho, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨h1, h2, h3⟩ := ih ho
    simp only [List.map_cons] at h2 h3 ⊢
    refine ⟨fun p hp => ?_, by rw [openLevel, if_neg hc, h2], by rw [openLevel, if_neg hc]; simp [h3]; omega⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨c, by simp⟩
    · exact (h1 p hp).imp fun c => List.mem_cons_of_mem _

theorem climb_steps {node : ℕ → D → D → D} {k : ℕ} {cur fin : List (ℕ × D)} {s s' : List D}
    (h : climb (m := Id) node k cur s = some (fin, s')) :
    (∀ p ∈ cur, ∃ q ∈ fin, Steps node k p.1 p.2 q.2) ∧ s.length = (openFrom k (cur.map Prod.fst)).length + s'.length := by
  induction k generalizing cur s with
  | zero => cases h; exact ⟨fun p hp => ⟨p, hp, rfl⟩, by simp [openFrom]⟩
  | succ k ih =>
    cases ho : rootLevel (m := Id) node cur s with
    | none => simp [climb, ho, bind, pure] at h
    | some o =>
      obtain ⟨h1, h2, h3⟩ := rootLevel_step (next := o.1) (s' := o.2) ho
      obtain ⟨h4, h5⟩ := ih (cur := o.1) (s := o.2) (by simpa [climb, ho, bind] using h)
      refine ⟨fun p hp => ?_, by rw [openFrom, List.length_append, ← h2]; omega⟩
      obtain ⟨c, hc⟩ := h1 p hp
      obtain ⟨q, hq, h6⟩ := h4 _ hc
      exact ⟨q, hq, c, h6⟩

theorem root_inv {node : ℕ → D → D → D} {n : ℕ} {opened : List (ℕ × D)} {sibs : List D} {r : D}
    (h : root (m := Id) node n opened sibs = some r) :
    ∃ fin s, climb (m := Id) node n (opened.map fun p => (2 ^ n + p.1, p.2)) sibs = some (fin, s) ∧ s = [] ∧ ∀ q ∈ fin, q.2 = r := by
  simp only [root, bind, pure] at h
  split at h
  · rename_i x hx
    cases h
    exact ⟨_, _, hx, rfl, by simp⟩
  · cases h

/-- After an accepted opening, each opened position has a path of VCVio's tree to the root. -/
theorem opened_path (node : ℕ → D → D → D) (n : ℕ) (opened : List (ℕ × D)) (sibs : List D) (r : D)
    (h : root (m := Id) node n opened sibs = some r) (p : ℕ × D) (hp : p ∈ opened) (hb : p.1 < 2 ^ n) :
    ∃ x : SkeletonLeafIndex (skel n), leafNumber x 1 = 2 ^ n + p.1 ∧
      ∃ π, getPutativeRootAddressedWithHash (fun a => node (nodeNumber a 1)) x p.2 π = r := by
  obtain ⟨fin, s, h, -, hr⟩ := root_inv h
  obtain ⟨q, hq, hs⟩ := (climb_steps h).1 _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  have := hs.path
  rwa [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt hb, hr q hq] at this

/-! ## Batch openings -/

section
variable (a : ℕ → Bool)

/-- Some leaf `k` levels below node `j` is selected. -/
def any (k j : ℕ) : Bool := (leavesAt a k j).anySelected

theorem any_succ (k j : ℕ) : any a (k + 1) j = (any a k (2 * j) || any a k (2 * j + 1)) := rfl

/-- The nodes of height `m` with a selected leaf, under node `j` of height `k`. -/
def nodes : (k j m : ℕ) → List ℕ
  | 0, j, m => if m = 0 ∧ any a 0 j then [j] else []
  | k + 1, j, m => if m = k + 1 then (if any a (k + 1) j then [j] else []) else nodes k (2 * j) m ++ nodes k (2 * j + 1) m

/-- Their siblings without a selected leaf. -/
def lack : (k j m : ℕ) → List ℕ
  | 0, _, _ => []
  | k + 1, j, m =>
    if m = k then
      match any a k (2 * j), any a k (2 * j + 1) with
      | true, false => [2 * j + 1]
      | false, true => [2 * j]
      | _, _ => []
    else lack k (2 * j) m ++ lack k (2 * j + 1) m

theorem nodes_top (k j : ℕ) : nodes a k j k = if any a k j then [j] else [] := by cases k <;> simp [nodes]

theorem div_succ {x k m j : ℕ} (h : m ≤ k) : x / 2 ^ (k + 1 - m) = j ↔ x / 2 ^ (k - m) = 2 * j ∨ x / 2 ^ (k - m) = 2 * j + 1 := by
  rw [show k + 1 - m = k - m + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]; omega

theorem mem_nodes {k j m x : ℕ} : x ∈ nodes a k j m ↔ m ≤ k ∧ x / 2 ^ (k - m) = j ∧ any a m x := by
  induction k generalizing j with
  | zero =>
    rcases m with _ | m
    · rw [nodes_top]; split <;> simp <;> grind
    · simp [nodes]
  | succ k ih =>
    by_cases e : m = k + 1
    · subst e; rw [nodes_top]; split <;> simp <;> grind
    · rw [nodes, if_neg e, List.mem_append, ih, ih]
      by_cases h : m ≤ k
      · rw [div_succ h]; grind
      · grind

theorem nodes_sorted (k j m : ℕ) : (nodes a k j m).Pairwise (· < ·) := by
  induction k generalizing j with
  | zero => rw [nodes]; split <;> simp
  | succ k ih =>
    rw [nodes]
    split
    · split <;> simp
    · refine List.pairwise_append.2 ⟨ih _, ih _, fun x hx y hy => ?_⟩
      have h1 := (mem_nodes a).1 hx
      have h2 := (mem_nodes a).1 hy
      exact Nat.lt_of_div_lt_div (c := 2 ^ (k - m)) (by omega)

theorem mem_lack {k j m x : ℕ} (h : x ∈ lack a k j m) : m < k ∧ x / 2 ^ (k - m) = j ∧ any a m x = false ∧ any a k j := by
  induction k generalizing j with
  | zero => cases h
  | succ k ih =>
    rw [lack] at h
    rw [any_succ]
    split at h
    · subst m
      split at h <;> simp_all
      omega
    · rcases List.mem_append.1 h with h | h <;> obtain ⟨h1, h2, h3, h4⟩ := ih h <;>
        exact ⟨by omega, (div_succ h1.le).2 (by omega), h3, by simp [h4]⟩

theorem lack_nil {k j m : ℕ} (h : k ≤ m ∨ any a k j = false) : lack a k j m = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun x hx => by have := mem_lack a hx; grind

theorem lack_nodup (k j m : ℕ) : (lack a k j m).Nodup := by
  induction k generalizing j with
  | zero => exact .nil
  | succ k ih =>
    rw [lack]
    split
    · split <;> simp
    · refine List.nodup_append.2 ⟨ih _, ih _, fun x hx y hy e => ?_⟩
      have h1 := mem_lack a hx
      have h2 := mem_lack a hy
      subst e; omega

theorem openLevel_append {c d : List ℕ} (h : ∀ x ∈ c, ∀ y ∈ d, x / 2 ≠ y / 2) :
    openLevel (c ++ d) = ((openLevel c).1 ++ (openLevel d).1, (openLevel c).2 ++ (openLevel d).2) := by
  fun_induction openLevel c with
  | case1 => rfl
  | case2 i =>
    rcases d with _ | ⟨j, d⟩
    · rfl
    · have := h i (by simp) j (by simp)
      rw [List.singleton_append, openLevel, if_neg (by omega)]; rfl
  | case3 i j r hc ih =>
    rw [List.cons_append, List.cons_append, openLevel, if_pos hc, ih fun x hx => h x (by simp [hx])]; rfl
  | case4 i j r hc ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.cons_append] at this
    rw [List.cons_append, List.cons_append, openLevel, if_neg hc, this]; rfl

theorem openLevel_nodes {k m : ℕ} (j : ℕ) (h : m < k) : openLevel (nodes a k j m) = (lack a k j m, nodes a k j (m + 1)) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [nodes, if_neg (by omega), lack]
    by_cases e : m = k
    · subst e
      rw [if_pos rfl, nodes_top, nodes_top, nodes_top, any_succ]
      cases any a m (2 * j) <;> cases any a m (2 * j + 1) <;> simp [openLevel, sibling]
      omega
    · rw [if_neg e, nodes, if_neg (by omega), openLevel_append, ih _ (by omega), ih _ (by omega)]
      intro x hx y hy e
      have h1 := ((mem_nodes a).1 hx).2.1
      have h2 := ((mem_nodes a).1 hy).2.1
      rw [show k - m = k - m - 1 + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul] at h1 h2
      rw [e] at h1; omega

theorem openFrom_nodes (k j c m : ℕ) (h : m + c = k) : openFrom c (nodes a k j m) = (List.range' m c).flatMap (lack a k j) := by
  induction c generalizing m with
  | zero => rfl
  | succ c ih => rw [openFrom, openLevel_nodes a j (by omega), ih _ (by omega)]; rfl

theorem generate_cases {s t} (c : FullData D (.internal s t)) (l : LeafData Bool s) (r : LeafData Bool t) (h) :
    (∃ hl hr, generateBatchProof c (.internal l r) h =
      .internalBoth (generateBatchProof c.leftSubtree l hl) (generateBatchProof c.rightSubtree r hr)) ∨
    (∃ hl hr, generateBatchProof c (.internal l r) h = .pruneRight hr c.rightSubtree.getRootValue (generateBatchProof c.leftSubtree l hl)) ∨
    (∃ hl hr, generateBatchProof c (.internal l r) h = .pruneLeft hl c.leftSubtree.getRootValue (generateBatchProof c.rightSubtree r hr)) := by
  rw [generateBatchProof]
  split <;> rename_i hl hr
  · exact .inl ⟨hl, hr, rfl⟩
  · exact .inr (.inl ⟨hl, hr, rfl⟩)
  · exact .inr (.inr ⟨hl, hr, rfl⟩)
  · simp [LeafData.anySelected, hl, hr] at h

theorem stored_generate (T : ℕ → ℕ → D) (k j : ℕ) (h) (m : ℕ) :
    stored (generateBatchProof (full T k j) (leavesAt a k j) h) m = (lack a k j m).map (T m) := by
  have depth : ∀ k, (skel k).depth = k := fun k => by induction k <;> simp [skel, Skeleton.depth, *]
  induction k generalizing j with
  | zero =>
    have : ∀ (b : Bool) (h), stored (generateBatchProof (.leaf (T 0 j)) (.leaf b) h) m = [] := by
      rintro (_ | _) h
      · cases h
      · rfl
    exact this _ h
  | succ k ih =>
    rw [lack]
    rcases generate_cases (full T (k + 1) j) (leavesAt a k (2 * j)) (leavesAt a k (2 * j + 1)) h with ⟨hl, hr, e⟩ | ⟨hl, hr, e⟩ | ⟨hl, hr, e⟩ <;>
      refine (congrArg (stored · m) e).trans ?_
    · change stored (generateBatchProof (full T k _) _ _) m ++ stored (generateBatchProof (full T k _) _ _) m = _
      rw [ih, ih]
      split
      · subst m; simp [lack_nil, any, hl, hr]
      · simp
    · change stored (generateBatchProof (full T k _) _ _) m ++ (if m = (skel k).depth then [(full T k _).getRootValue] else []) = _
      rw [ih, depth, full_root]
      split
      · subst m; simp [lack_nil, any, hl, hr]
      · simp [lack_nil a (.inr hr)]
    · change (if m = (skel k).depth then [(full T k _).getRootValue] else []) ++ stored (generateBatchProof (full T k _) _ _) m = _
      rw [ih, depth, full_root]
      split
      · subst m; simp [lack_nil, any, hl, hr]
      · simp [lack_nil a (.inr hl)]

variable (h : D → D → D) (f : ℕ → D) (g : ℕ → ℕ → D)

/-- The value of a node: computed if a leaf under it is selected, else given by `g`. -/
def val : (m i : ℕ) → D
  | 0, i => if any a 0 i then f i else g 0 i
  | m + 1, i => if any a (m + 1) i then h (val m (2 * i)) (val m (2 * i + 1)) else g (m + 1) i

theorem val_lack {m i : ℕ} (e : any a m i = false) : val a h f g m i = g m i := by cases m <;> simp [val, e]

theorem root_generate (k j : ℕ) (s) : getPutativeBatchRootWithHash h (selectedValues (leavesAt f k j) (leavesAt a k j))
    (generateBatchProof (full (val a h f g) k j) (leavesAt a k j) s) = val a h f g k j := by
  induction k generalizing j with
  | zero =>
    have : ∀ (b : Bool) (s) (d), getPutativeBatchRootWithHash h (selectedValues (.leaf (f j)) (.leaf b))
        (generateBatchProof (.leaf d) (.leaf b) s) = f j := by
      rintro (_ | _) s d
      · cases s
      · rfl
    exact (this _ s _).trans (if_pos s).symm
  | succ k ih =>
    rw [val, if_pos (show any a (k + 1) j = true from s)]
    rcases generate_cases (full (val a h f g) (k + 1) j) (leavesAt a k (2 * j)) (leavesAt a k (2 * j + 1)) s with ⟨hl, hr, e⟩ | ⟨hl, hr, e⟩ | ⟨hl, hr, e⟩ <;>
      refine (congrArg (getPutativeBatchRootWithHash h _) e).trans ?_
    · exact congrArg₂ h (ih _ hl) (ih _ hr)
    · exact congrArg₂ h (ih _ hl) (full_root ..)
    · exact congrArg₂ h (full_root ..) (ih _ hr)

theorem rootLevel_val (T T' : ℕ → D) (cur : List ℕ) (hb : ∀ i ∈ cur, T' (i / 2) = h (T (2 * (i / 2))) (T (2 * (i / 2) + 1))) (s : List D) :
    rootLevel (m := Id) (fun _ => h) (cur.map fun i => (i, T i)) ((openLevel cur).1.map T ++ s) =
      some ((openLevel cur).2.map fun i => (i, T' i), s) := by
  have up : ∀ i ∈ cur, parent (m := Id) (fun _ => h) i (T i) (T (sibling i)) = T' (i / 2) := fun i hi => by
    rw [hb i hi]; unfold parent sibling
    split <;> congr 2 <;> omega
  clear hb
  fun_induction openLevel cur with
  | case1 => rfl
  | case2 i =>
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, rootLevel, up i (by simp)]
    rfl
  | case3 i j r hc ih =>
    have := up i (by simp)
    obtain ⟨h3, rfl⟩ := hc
    simp only [List.map_cons, rootLevel]
    rw [if_pos ⟨h3, trivial⟩, ih fun k hk => up k (by simp [hk])]
    simp only [parent, sibling, if_pos h3] at this
    rw [this]; rfl
  | case4 i j r hc ih =>
    have := ih fun k hk => up k (List.mem_cons_of_mem _ hk)
    simp only [List.map_cons, List.cons_append] at this ⊢
    simp only [rootLevel]
    rw [if_neg hc, this, up i (by simp)]; rfl

theorem climb_val (k j c m : ℕ) (e : m + c = k) :
    climb (m := Id) (fun _ => h) c ((nodes a k j m).map fun i => (i, val a h f g m i))
      ((List.range' m c).flatMap fun l => (lack a k j l).map (val a h f g l)) =
      some ((nodes a k j k).map fun i => (i, val a h f g k i), []) := by
  induction c generalizing m with
  | zero => subst e; rfl
  | succ c ih =>
    have o := openLevel_nodes a j (show m < k by omega)
    have := rootLevel_val h (val a h f g m) (val a h f g (m + 1)) (nodes a k j m) (fun i hi => by
      have := ((mem_nodes a).1 hi).2.2
      rw [val, if_pos]
      rw [any_succ]
      rcases Nat.mod_two_eq_zero_or_one i with p | p
      · rw [show 2 * (i / 2) = i by omega, this]; rfl
      · rw [show 2 * (i / 2) + 1 = i by omega, this]; simp)
      ((List.range' (m + 1) c).flatMap fun l => (lack a k j l).map (val a h f g l))
    rw [o] at this
    rw [List.range'_succ, List.flatMap_cons, climb, this]
    exact ih _ (by omega)
end

theorem exists_values (F : ℕ → List ℕ) (hF : ∀ m, (F m).Nodup) (d : D) (n : ℕ) (s : List D)
    (hs : s.length = ((List.range n).flatMap F).length) : ∃ g : ℕ → ℕ → D, s = (List.range n).flatMap fun m => (F m).map (g m) := by
  induction n generalizing s with
  | zero => exact ⟨fun _ _ => d, List.eq_nil_of_length_eq_zero hs⟩
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append] at hs ⊢
    generalize hl : ((List.range n).flatMap F).length = l at *
    obtain ⟨g, hg⟩ := ih (s.take l) (by simp; omega)
    refine ⟨Function.update g n fun i => (s.drop l).getD ((F n).idxOf i) d, ?_⟩
    rw [Function.update_self, List.flatMap_congr (g := fun m => (F m).map (g m)) fun m hm => by
      rw [Function.update_of_ne (List.mem_range.1 hm).ne], ← hg]
    refine (List.take_append_drop l s).symm.trans (congrArg _ (List.ext_getElem (by simp; omega) fun i h1 h2 => ?_))
    rw [List.getElem_map, (hF n).idxOf_getElem, List.getD_eq_getElem _ _ h1]

theorem stored_length {s} {l : LeafData Bool s} (π π' : BatchProof D l) (m : ℕ) : (stored π m).length = (stored π' m).length := by
  induction π with
  | leaf => cases π'; rfl
  | internalBoth p q ih ih' =>
    have := p.anySelected_of_batchProof; have := q.anySelected_of_batchProof
    cases π' with
    | internalBoth p' q' => simp only [stored, List.length_append, ih p', ih' q']
    | _ => simp_all
  | pruneRight e r p ih =>
    have := p.anySelected_of_batchProof
    cases π' with
    | internalBoth p' q' => have := q'.anySelected_of_batchProof; simp_all
    | pruneRight _ _ p' => simp only [stored, List.length_append, ih p']; split <;> rfl
    | pruneLeft => simp_all
  | pruneLeft e r p ih =>
    have := p.anySelected_of_batchProof
    cases π' with
    | internalBoth p' q' => have := p'.anySelected_of_batchProof; simp_all
    | pruneRight => simp_all
    | pruneLeft _ _ p' => simp only [stored, List.length_append, ih p']; split <;> rfl

theorem stored_inj {s} {l : LeafData Bool s} (π π' : BatchProof D l) (h : ∀ m < s.depth, stored π m = stored π' m) : π = π' := by
  induction π with
  | leaf => cases π'; rfl
  | internalBoth p q ih ih' =>
    have := p.anySelected_of_batchProof; have := q.anySelected_of_batchProof
    cases π' with
    | internalBoth p' q' =>
      have e := fun m hm => List.append_inj (h m hm) (stored_length p p' m)
      rw [ih p' fun m hm => (e m (by rw [Skeleton.depth]; omega)).1, ih' q' fun m hm => (e m (by rw [Skeleton.depth]; omega)).2]
    | _ => simp_all
  | pruneRight e r p ih =>
    have := p.anySelected_of_batchProof
    cases π' with
    | internalBoth p' q' => have := q'.anySelected_of_batchProof; simp_all
    | pruneRight _ r' p' =>
      have e := fun m hm => List.append_inj (h m hm) (stored_length p p' m)
      have := (e _ (by rw [Skeleton.depth]; exact Nat.lt_succ_of_le (le_max_right ..))).2
      rw [ih p' fun m hm => (e m (by rw [Skeleton.depth]; omega)).1, show r = r' by simpa using this]
    | pruneLeft => simp_all
  | pruneLeft e r p ih =>
    have := p.anySelected_of_batchProof
    cases π' with
    | internalBoth p' q' => have := p'.anySelected_of_batchProof; simp_all
    | pruneRight => simp_all
    | pruneLeft _ r' p' =>
      have e := fun m hm => List.append_inj (h m hm) (by split <;> rfl)
      have := (e _ (by rw [Skeleton.depth]; exact Nat.lt_succ_of_le (le_max_left ..))).1
      rw [ih p' fun m hm => (e m (by rw [Skeleton.depth]; omega)).2, show r = r' by simpa using this]

theorem flatMap_inj {F G : ℕ → List D} (hl : ∀ m, (F m).length = (G m).length) {n : ℕ}
    (h : (List.range n).flatMap F = (List.range n).flatMap G) : ∀ m < n, F m = G m := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h (hl n)
    exact fun m hm => (Nat.lt_succ_iff_lt_or_eq.1 hm).elim (ih h1 m) (· ▸ h2)

theorem nodes_pos {n : ℕ} {pos : List ℕ} (hs : pos.Pairwise (· < ·)) (hb : ∀ x ∈ pos, x < 2 ^ n) :
    pos.map (2 ^ n + ·) = nodes (fun i => decide (i - 2 ^ n ∈ pos)) n 1 0 := by
  refine List.Pairwise.eq_of_mem_iff (List.pairwise_map.2 (hs.imp fun h => by omega)) (nodes_sorted ..) fun x => ?_
  have hp : 0 < 2 ^ n := by positivity
  simp only [mem_nodes, List.mem_map, Nat.zero_le, Nat.sub_zero, true_and, any, leavesAt, LeafData.anySelected, decide_eq_true_eq,
    Nat.div_eq_iff hp]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := hb y hy
    exact ⟨by omega, by simpa using hy⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, by omega⟩

/-- The siblings that open ascending positions of `build` are the hashes of VCVio's batch opening of its tree. -/
theorem siblings_eq (node : ℕ → D → D → D) (n : ℕ) (leaf : ℕ → D) (pos : List ℕ) (hs : pos.Pairwise (· < ·)) (hb : ∀ x ∈ pos, x < 2 ^ n) (h) :
    siblings n (build (m := Id) node n leaf) pos = allStored (generateBatchProof
      (buildMerkleTreeAddressedWithHash (leaves n leaf) fun a => node (nodeNumber a 1)) (leaves n fun x => decide (x ∈ pos)) h) := by
  rw [buildMerkleTreeAddressedWithHash, build_full node n leaf n 1 (by omega) (by omega), siblings, nodes_pos hs hb,
    openFrom_nodes _ _ _ _ _ (Nat.zero_add _), allStored, List.range_eq_range', List.map_flatMap]
  exact List.flatMap_congr fun m _ => (stored_generate _ (fun _ => build (m := Id) node n leaf) n 1 h m).symm

/-- For a hash that does not read the number of the node, `root` accepts ascending positions with the siblings `sibs` and the root `r`
exactly if `sibs` are the hashes of a VCVio batch opening of these positions whose root is `r`. -/
theorem batch_iff (h : D → D → D) (n : ℕ) (leaf : ℕ → D) (pos : List ℕ) (hs : pos.Pairwise (· < ·)) (hb : ∀ x ∈ pos, x < 2 ^ n)
    (sibs : List D) (r : D) :
    root (m := Id) (fun _ => h) n (pos.map fun x => (x, leaf x)) sibs = some r ↔
      ∃ π : BatchProof D (leaves n fun x => decide (x ∈ pos)), allStored π = sibs ∧
        getPutativeBatchRootWithHash h (selectedValues (leaves n leaf) _) π = r := by
  let a i := decide (i - 2 ^ n ∈ pos)
  let f i := leaf (i - 2 ^ n)
  have start (g) : (pos.map fun x => (x, leaf x)).map (fun p => (2 ^ n + p.1, p.2)) = (nodes a n 1 0).map fun i => (i, val a h f g 0 i) := by
    rw [← nodes_pos hs hb, List.map_map, List.map_map]
    exact List.map_congr_left fun x hx => by simp [val, any, leavesAt, LeafData.anySelected, a, f, hx]
  -- Siblings of the right number give the same root on both sides.
  have both (hl : sibs.length = ((List.range n).flatMap (lack a n 1)).length) :
      ∃ g, sibs = (List.range n).flatMap (fun l => (lack a n 1 l).map (val a h f g l)) ∧
        root (m := Id) (fun _ => h) n (pos.map fun x => (x, leaf x)) sibs = if any a n 1 then some (val a h f g n 1) else none := by
    obtain ⟨g, hg⟩ := exists_values _ (lack_nodup a n 1) r n sibs hl
    have e : sibs = (List.range n).flatMap fun l => (lack a n 1 l).map (val a h f g l) :=
      hg.trans (List.flatMap_congr fun l _ => List.map_congr_left fun x hx => (val_lack a h f g (mem_lack a hx).2.2.1).symm)
    refine ⟨g, e, ?_⟩
    rw [root, start g, e, List.range_eq_range', climb_val a h f g n 1 n 0 (Nat.zero_add _), nodes_top]
    split <;> rfl
  have gen (g s) : allStored (generateBatchProof (full (val a h f g) n 1) (leavesAt a n 1) s) =
      (List.range n).flatMap fun l => (lack a n 1 l).map (val a h f g l) := List.flatMap_congr fun m _ => stored_generate ..
  constructor
  · intro hr
    obtain ⟨fin, s, hc, rfl, -⟩ := root_inv hr
    have hl := (climb_steps hc).2
    rw [start fun _ _ => r, List.map_map, show (Prod.fst ∘ fun i => (i, val a h f (fun _ _ => r) 0 i)) = id from rfl, List.map_id,
      openFrom_nodes _ _ _ _ _ (Nat.zero_add _), ← List.range_eq_range'] at hl
    obtain ⟨g, e, hg⟩ := both hl
    rw [hr] at hg
    split at hg
    · rename_i s
      exact ⟨_, (gen g s).trans e.symm, (root_generate a h f g n 1 s).trans (Option.some.inj hg).symm⟩
    · cases hg
  · rintro ⟨π, rfl, rfl⟩
    have s := π.anySelected_of_batchProof
    have depth : ∀ k, (skel k).depth = k := fun k => by induction k <;> simp [skel, Skeleton.depth, *]
    obtain ⟨g, e, hg⟩ := both (by
      simp only [allStored, List.length_flatMap]
      congr 1
      exact List.map_congr_left fun m _ => by
        rw [stored_length π (generateBatchProof (full (fun _ _ => leaf 0) n 1) _ s), stored_generate, List.length_map])
    rw [hg, if_pos (show any a n 1 = true from s), ← root_generate a h f g n 1 s,
      stored_inj π _ fun m hm => flatMap_inj (stored_length π _) (e.trans (gen g s).symm) m (depth n ▸ hm)]

/-- The hash on values that carry the number of their node, or 0: the number of the parent is half the larger number. -/
def numbered (node : ℕ → D → D → D) (x y : ℕ × D) : ℕ × D := (max x.1 y.1 / 2, node (max x.1 y.1 / 2) x.2 y.2)

theorem rootLevel_numbered (node : ℕ → D → D → D) (cur : List (ℕ × D)) (s : List D) :
    rootLevel (m := Id) (fun _ => numbered node) (cur.map fun p => (p.1, p)) (s.map (0, ·)) =
      (rootLevel (m := Id) node cur s).map fun o => (o.1.map fun p => (p.1, p), o.2.map (0, ·)) := by
  have up (x : ℕ × D) (c : D) : parent (m := Id) (fun _ => numbered node) x.1 x (0, c) = (x.1 / 2, parent (m := Id) node x.1 x.2 c) := by
    unfold parent numbered; split <;> simp
  fun_induction rootLevel (m := Id) node cur s with
  | case1 => rfl
  | case2 => rfl
  | case3 x c s => simp only [List.map_cons, List.map_nil, rootLevel, up]; rfl
  | case4 x y r s hc ih =>
    simp only [List.map_cons, rootLevel, if_pos hc, bind, pure, ih, Option.map_map, numbered, show max x.1 y.1 / 2 = x.1 / 2 by omega]
    rfl
  | case5 x y r hc => simp only [List.map_cons, List.map_nil, rootLevel, if_neg hc]; rfl
  | case6 x y r hc c s ih =>
    simp only [List.map_cons] at ih
    simp only [List.map_cons, rootLevel, if_neg hc, bind, pure, ih, Option.map_map, up]
    rfl

theorem climb_numbered (node : ℕ → D → D → D) (k : ℕ) (cur : List (ℕ × D)) (s : List D) :
    climb (m := Id) (fun _ => numbered node) k (cur.map fun p => (p.1, p)) (s.map (0, ·)) =
      (climb (m := Id) node k cur s).map fun o => (o.1.map fun p => (p.1, p), o.2.map (0, ·)) := by
  induction k generalizing cur s with
  | zero => rfl
  | succ k ih =>
    simp only [climb, bind, rootLevel_numbered]
    cases rootLevel (m := Id) node cur s with
    | none => rfl
    | some o => exact ih ..

theorem root_numbered (node : ℕ → D → D → D) (n : ℕ) (opened : List (ℕ × D)) (sibs : List D) :
    (root (m := Id) (fun _ => numbered node) n (opened.map fun p => (p.1, 2 ^ n + p.1, p.2)) (sibs.map (0, ·))).map Prod.snd =
      root (m := Id) node n opened sibs := by
  have := climb_numbered node n (opened.map fun p => (2 ^ n + p.1, p.2)) sibs
  simp only [List.map_map, Function.comp_def] at this
  simp only [root, bind, List.map_map, Function.comp_def, this]
  rcases climb (m := Id) node n _ sibs with _ | ⟨_ | ⟨x, _ | _⟩, _ | _⟩ <;> rfl

/-- For a hash that reads the number of the node, the same holds of VCVio's batch openings over values with numbers: a leaf carries
the number of its node and a stored hash carries 0. -/
theorem batch_numbered (node : ℕ → D → D → D) (n : ℕ) (leaf : ℕ → D) (pos : List ℕ) (hs : pos.Pairwise (· < ·)) (hb : ∀ x ∈ pos, x < 2 ^ n)
    (sibs : List D) (r : D) :
    root (m := Id) node n (pos.map fun x => (x, leaf x)) sibs = some r ↔
      ∃ π : BatchProof (ℕ × D) (leaves n fun x => decide (x ∈ pos)), allStored π = sibs.map (0, ·) ∧
        (getPutativeBatchRootWithHash (numbered node) (selectedValues (leaves n fun x => (2 ^ n + x, leaf x)) _) π).2 = r := by
  have b := batch_iff (numbered node) n (fun x => (2 ^ n + x, leaf x)) pos hs hb (sibs.map (0, ·))
  rw [← root_numbered, List.map_map, Option.map_eq_some_iff]
  refine ⟨fun ⟨q, h, e⟩ => ?_, fun ⟨π, h, e⟩ => ⟨_, (b _).2 ⟨π, h, rfl⟩, e⟩⟩
  obtain ⟨π, h1, h2⟩ := (b q).1 h
  exact ⟨π, h1, (congrArg Prod.snd h2).trans e⟩

end References.Merkle
