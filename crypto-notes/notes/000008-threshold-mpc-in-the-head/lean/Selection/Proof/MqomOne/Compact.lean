import Faest.Proof.GFIrred
import Potluck.Threshold.Lagrange
import Faest.Proof.UPolyGF
import Selection.Proof.MqomOne.Hidden
import Selection.Spec.MqomOne.Compact
/-! The compact table for one tree. -/
namespace Selection.MqomOne
open Faest Selection.Mqom UPoly
variable {P : Mqom.Params} {s : Shape} {α β : Type}

def S (l : List α) (g : α → K) : K := (l.map g).sum
@[simp] theorem S_nil (g : α → K) : S [] g = 0 := rfl
@[simp] theorem S_cons (a l) (g : α → K) : S (a :: l) g = g a + S l g := rfl
theorem S_append (l l') (g : α → K) : S (l ++ l') g = S l g + S l' g := by simp [S]
theorem S_congr {l} {g g' : α → K} (h : ∀ a ∈ l, g a = g' a) : S l g = S l g' := congrArg List.sum (List.map_congr_left h)
theorem S_zero (l : List α) : S l (fun _ => 0) = 0 := by induction l <;> simp [*, GF.add_zero]
theorem S_add (l) (g g' : α → K) : S l (fun a => g a + g' a) = S l g + S l g' := by
  induction l with
  | nil => exact (GF.add_zero _).symm
  | cons a l ih => simp only [S_cons, ih]; grind
theorem S_mul (l) (c : K) (g : α → K) : c * S l g = S l fun a => c * g a := by
  induction l with
  | nil => exact GF.mul_zero _
  | cons a l ih => simp only [S_cons, ← ih]; grind
theorem S_comm (l : List α) (l' : List β) (g : α → β → K) : S l (fun a => S l' (g a)) = S l' fun b => S l (g · b) := by
  induction l with
  | nil => exact (S_zero _).symm
  | cons a l ih => simp only [S_cons, ih, S_add]
theorem S_flatMap (l : List α) (h : α → List β) (g : β → K) : S (l.flatMap h) g = S l fun a => S (h a) g := by
  induction l <;> simp [S_append, *]
theorem S_filter (l : List α) (p : α → Bool) (g) : S (l.filter p) g = S l fun a => if p a then g a else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.filter_cons]; split <;> simp [*, GF.zero_add]
theorem S_map (l : List α) (h : α → β) (g : β → K) : S (l.map h) g = S l fun a => g (h a) := by simp [S]; rfl
theorem S_single [DecidableEq α] {l : List α} (hl : l.Nodup) {a} (ha : a ∈ l) (g : α → K) :
    S l (fun b => if a = b then g b else 0) = g a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.1 ha with rfl | h
    · rw [S_cons, ite_eq_left rfl, S_congr (g' := fun _ => 0) fun c hc => ite_eq_right fun (e : a = c) => hl.1 (e ▸ hc), S_zero, GF.add_zero]
    · rw [S_cons, ite_eq_right fun (e : a = b) => hl.1 (e ▸ h), ih hl.2 h, GF.zero_add]

theorem S_coeffs (x : K) (p : List K) (n : Nat) (h : p.length ≤ n) :
    S (List.range n) (fun j => p.getD j 0 * x ^ j) = evalLow p x := by
  induction p generalizing n with
  | nil => exact (S_congr fun _ _ => GF.zero_mul _).trans (S_zero _)
  | cons a p ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
    rw [List.range_succ_eq_map, S_cons, S_map, evalLow_cons, ← ih n (by simpa using h), S_mul]
    congr 1
    · exact GF.mul_one _
    · exact S_congr fun j _ => by simp only [List.getD_cons_succ, GF.pow_succ]; grind

/-! Weights -/

theorem mul_inverse {a : K} (h : a ≠ 0) : a * inverse a = 1 := GF.mul_inverse h

def build (P : Mqom.Params) (c : K) (l : List Node) : List K := l.foldr (fun o x => mulCoeffs [o.point P, 1] x) [c]

theorem length_build (c l) : (build P c l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    have := length_mulCoeffs (p := [o.point P, 1]) (q := build P c l) nofun (List.length_pos_iff.1 (by omega))
    simp only [build, List.foldr_cons, List.length_cons, List.length_nil] at this ih ⊢; omega

theorem eval_build (c l x) : evalLow (build P c l) x = c * l.foldr (fun o y => y * (o.point P + x)) 1 := by
  induction l with
  | nil => simp [build]; grind
  | cons o l ih =>
    rw [build, List.foldr_cons, evalLow_mulCoeffs, ← build, ih]; simp only [evalLow_cons, evalLow_nil, List.foldr_cons]; grind

theorem build_root (c) {l : List Node} {v} (h : v ∈ l) : evalLow (build P c l) (v.point P) = 0 := by
  have : l.foldr (fun o y => y * (o.point P + v.point P)) 1 = 0 := by
    induction l with
    | nil => cases h
    | cons o l ih => rw [List.foldr_cons]; rcases List.mem_cons.1 h with rfl | h <;> grind
  rw [eval_build, this, GF.mul_zero]

theorem build_self (p : Node) {l : List Node} (h : ∀ o ∈ l, o.point P ≠ p.point P) :
    evalLow (build P (inverse (l.foldr (fun o y => y * (o.point P + p.point P)) 1)) l) (p.point P) = 1 := by
  rw [eval_build, GF.mul_comm]
  refine mul_inverse ?_
  induction l with
  | nil => exact fun e => by cases e
  | cons o l ih =>
    intro e
    have h1 := mul_inverse (ih fun o ho => h o (.tail _ ho))
    have h2 := mul_inverse (a := o.point P + p.point P) fun e => h o (.head _) (GF.add_eq_zero_iff.1 e)
    rw [List.foldr_cons] at e
    grind

/-! Nodes -/

theorem eq_of_map {l : List α} {g : α → β} (hn : (l.map g).Nodup) {x y} (hx : x ∈ l) (hy : y ∈ l) (h : g x = g y) :
    x = y := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact (hn.1 (h ▸ List.mem_map_of_mem hy')).elim
    · exact (hn.1 (h ▸ List.mem_map_of_mem hx')).elim
    · exact ih hn.2 hx' hy'
theorem nodup_of_map {l : List α} {g : α → β} (hn : (l.map g).Nodup) : l.Nodup :=
  (List.pairwise_map.1 hn).imp fun h e => h (congrArg g e)

theorem ids_inner (s : Shape) : s.inner.map (·.id) = s.ids := by induction s <;> simp [Shape.inner, Shape.ids, *]
theorem height_eq (s : Shape) : s.height = s.depth := by induction s <;> simp [Shape.height, Shape.depth, *]
theorem height_inner {v} (h : v ∈ s.inner) : 1 ≤ v.height ∧ v.height ≤ s.height := by
  induction s with
  | leaf => cases h
  | node id l r il ir =>
    simp only [Shape.inner, List.mem_cons, List.mem_append, Shape.height] at h ⊢
    rcases h with rfl | h | h
    · simp
    · have := il h; omega
    · have := ir h; omega
theorem hiddenInner_sublist (m : Heap Bool s) : m.hiddenInner.Sublist s.inner := by
  induction m with
  | leaf => exact .slnil
  | node l r il ir => rw [Heap.hiddenInner]; split; exact (il.append ir).cons_cons _; exact List.nil_sublist _
theorem count_hidden (m : Heap Bool s) (off h) :
    m.hiddenInner.countP (·.height == h) ≤ (positions m off).length := by
  induction m generalizing off with
  | leaf => exact Nat.zero_le _
  | @node id sl sr l r il ir =>
    rw [Heap.hiddenInner]; split
    · have h0 := List.length_pos_iff.2 (show positions (.node (id := id) l r) off ≠ [] from fun h => by
        simp_all [positions_nil, Heap.hidden])
      have := il off; have := ir (off + sl.size)
      simp only [List.countP_cons, List.countP_append, positions, List.length_append, beq_iff_eq] at h0 ⊢
      split
      · rename_i e
        have z {t} (m : Heap Bool t) (ht : t.height < h) : m.hiddenInner.countP (·.height == h) = 0 :=
          List.countP_eq_zero.2 fun v hv => by
            have := height_inner ((hiddenInner_sublist m).subset hv); simp; omega
        rw [z l (by simp only [Shape.height] at e; omega), z r (by simp only [Shape.height] at e; omega)]; omega
      · omega
    · exact Nat.zero_le _

def addLists : List Nat → List Nat → List Nat
  | a :: l, b :: l' => (a + b) :: addLists l l'
  | [], l' => l'
  | l, [] => l

/-- The number of inner nodes of each height. -/
def profile : Shape → List Nat
  | .leaf => []
  | .node _ l r => addLists (profile l) (profile r) ++ [1]

theorem addLists_spec (l l' : List Nat) : (addLists l l').length = max l.length l'.length ∧
    ∀ h, (addLists l l').getD h 0 = l.getD h 0 + l'.getD h 0 := by
  fun_induction addLists l l' with
  | case1 a l b l' ih => exact ⟨by simp [ih.1], fun h => by cases h; rfl; exact ih.2 _⟩
  | case2 => simp
  | case3 => simp

theorem profile_spec (s : Shape) : (profile s).length = s.height ∧
    ∀ h, s.inner.countP (·.height == h + 1) = (profile s).getD h 0 := by
  induction s with
  | leaf => exact ⟨rfl, fun _ => rfl⟩
  | node id l r il ir =>
    have ⟨h1, h2⟩ := addLists_spec (profile l) (profile r)
    refine ⟨by simp [profile, Shape.height, h1, il.1, ir.1], fun h => ?_⟩
    have := h2 h
    simp only [Shape.inner, List.countP_cons, List.countP_append, il.2, ir.2, profile, Shape.height, beq_iff_eq,
      List.getD_eq_getElem?_getD, List.getElem?_append, h1, il.1, ir.1] at this ⊢
    by_cases c : h < max l.height r.height
    · rw [ite_eq_right (by omega), ite_eq_left c, this]; rfl
    · rw [ite_eq_right c, List.getElem?_eq_none (by rw [il.1]; omega), List.getElem?_eq_none (by rw [ir.1]; omega)]
      split
      · simp [show h - max l.height r.height = 0 by omega]
      · rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem compactSize : CompactSize := by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

def perfect : Nat → List Nat
  | 0 => []
  | d + 1 => (perfect d).map (2 * ·) ++ [1]

/-- `profile`, with a closed form for perfect subtrees. -/
def heapProfile (n : Nat) : (d v : Nat) → List Nat
  | 0, _ => []
  | d + 1, v =>
    if (v + 1) * 2 ^ d ≤ n then perfect (d + 1) else if n ≤ v * 2 ^ d then heapProfile n d v
    else addLists (heapProfile n d (2 * v)) (heapProfile n d (2 * v + 1)) ++ [1]

theorem heap_succ {n d v} (h : n ≤ v * 2 ^ d) : heap n (d + 1) v = heap n d v := by
  induction d generalizing v with
  | zero => simp only [heap]; exact ite_eq_right (by omega)
  | succ d ih =>
    have e : v * 2 ^ (d + 1) = 2 * v * 2 ^ d := by grind
    rw [heap, ih (e ▸ h), ih (by rw [Nat.add_mul]; omega)]; rfl

theorem profile_perfect {n d v} (h : (v + 1) * 2 ^ d ≤ 2 * n) : profile (heap n d v) = perfect d := by
  have twice (l : List Nat) : addLists l l = l.map (2 * ·) := by induction l <;> simp [addLists, Nat.two_mul, *]
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    have : v + 1 ≤ (v + 1) * 2 ^ d := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos d)
    have e : (v + 1) * 2 ^ (d + 1) = 2 * ((v + 1) * 2 ^ d) := by grind
    have e' : (2 * v + 1 + 1) * 2 ^ d = 2 * ((v + 1) * 2 ^ d) := by grind
    rw [heap, ite_eq_left (by omega), profile, ih (v := 2 * v) (by rw [Nat.add_mul (2 * v + 1)] at e'; omega), ih (by omega),
      twice, perfect]

theorem heapProfile_eq (n d v) : heapProfile n d v = profile (heap n d v) := by
  fun_induction heapProfile n d v with
  | case1 => rfl
  | case2 d v h => exact (profile_perfect (by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega)).symm
  | case3 d v _ h ih => rw [heap_succ h, ih]
  | case4 d v _ h il ir =>
    have : v ≤ v * 2 ^ d := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos d)
    rw [heap, ite_eq_left (by omega), profile, il, ir]

theorem count_layer {h} (h1 : 1 ≤ h) (h2 : h ≤ depth P) :
    (shape P).inner.countP (·.height == h) = edge P (h - 1) - edge P h := by
  have : ∀ k < depth P, (profile (shape P)).getD k 0 = edge P k - edge P (k + 1) := by
    rw [shape, ← heapProfile_eq]; cases P <;> decide +kernel
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  exact ((profile_spec _).2 k).trans (this k h2)

theorem le_height {n d v} (h : n ≤ v * 2 ^ d) : n ≤ v * 2 ^ (heap n d v).height ∧
    ∀ x ∈ (heap n d v).inner, n ≤ x.id * 2 ^ x.height := by
  induction d generalizing v with
  | zero => exact ⟨h, nofun⟩
  | succ d ih =>
    have hl := ih (v := 2 * v) (by rw [Nat.pow_succ] at h; grind)
    have hr := ih (v := 2 * v + 1) (by rw [Nat.pow_succ] at h; grind)
    rw [heap]; split
    · have h0 : n ≤ v * 2 ^ (Shape.node v (heap n d (2 * v)) (heap n d (2 * v + 1))).height := by
        refine Nat.le_trans hl.1 ?_
        rw [Nat.mul_comm 2, Nat.mul_assoc, ← Nat.pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by simp only [Shape.height]; omega))
      refine ⟨h0, fun x hx => ?_⟩
      simp only [Shape.inner, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · exact h0
      · exact hl.2 x hx
      · exact hr.2 x hx
    · exact ⟨by simp only [Shape.height]; omega, nofun⟩

theorem point_inj {v o : Node} (hv : v ∈ (shape P).inner) (ho : o ∈ (shape P).inner) (hh : v.height = o.height)
    (h : v.point P = o.point P) : v = o := by
  have hl : leafCount P < 2 ^ 128 := by cases P <;> decide
  have b {x : Node} (hx : x ∈ (shape P).inner) : x.id < leafCount P ∧ edge P x.height ≤ x.id :=
    ⟨(mem_ids_heap (ids_inner (shape P) ▸ List.mem_map_of_mem hx)).1, by
      have := (le_height (n := leafCount P) (d := depth P) (v := 1) (by cases P <;> decide)).2 x hx
      have h0 := Nat.two_pow_pos x.height
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h0).2 (by rw [Nat.succ_mul]; omega))⟩
  have e : v.id = o.id := by
    have := congrArg (·.val.toNat) h
    have h1 := b hv; have h2 := b ho
    simp only [Node.point, BitVec.toNat_ofNat, hh] at this h1
    omega
  have hn : ((shape P).inner.map (·.id)).Nodup := ids_inner _ ▸ nodup_ids_heap (by decide)
  exact eq_of_map hn hv ho e

theorem nodup_inner : (shape P).inner.Nodup := by
  have hn : ((shape P).inner.map (·.id)).Nodup := ids_inner _ ▸ nodup_ids_heap (by decide)
  exact nodup_of_map hn

/-- Inner nodes with their first children: all, the hidden ones and the open ones. -/
def allPairs (t : Heap K s) : List (Node × K) := s.inner.zip t.firsts
def hiddenPairs : {s : Shape} → Heap Bool s → Heap K s → List (Node × K)
  | _, .leaf _, .leaf _ => []
  | .node id l r, .node ml mr, .node tl tr => if ml.hidden || mr.hidden then
    (⟨id, (Shape.node id l r).height⟩, tl.sum) :: (hiddenPairs ml tl ++ hiddenPairs mr tr) else []
def openPairs : {s : Shape} → Heap Bool s → Heap K s → List (Node × K)
  | _, .leaf _, .leaf _ => []
  | .node id _ _, .node ml mr, .node tl tr =>
    if ml.hidden || mr.hidden then openPairs ml tl ++ openPairs mr tr else allPairs (.node (id := id) tl tr)

theorem length_inner' (s : Shape) : s.inner.length + 1 = s.size := by
  induction s <;> simp [Shape.inner, Shape.size, *]; omega
theorem allPairs_node {id l r} (tl : Heap K l) (tr : Heap K r) : allPairs (.node (id := id) tl tr) =
    (⟨id, (Shape.node id l r).height⟩, tl.sum) :: (allPairs tl ++ allPairs tr) := by
  have := tl.length_firsts; have := length_inner' l
  simp only [allPairs, Shape.inner, Heap.firsts, List.zip_cons_cons]
  rw [List.zip_append (by omega)]

theorem S_allPairs (m : Heap Bool s) (t : Heap K s) (g) :
    S (allPairs t) g = S (hiddenPairs m t) g + S (openPairs m t) g := by
  induction t with
  | leaf => cases m; exact (GF.add_zero _).symm
  | node l r il ir =>
    cases m with | node ml mr =>
    rw [hiddenPairs, openPairs]; split
    · simp only [allPairs_node, S_cons, S_append, il ml, ir mr]; grind
    · exact (GF.zero_add _).symm
theorem fst_hiddenPairs (m : Heap Bool s) (t : Heap K s) : (hiddenPairs m t).map (·.1) = m.hiddenInner := by
  induction t with
  | leaf => cases m; rfl
  | node l r il ir => cases m; rw [hiddenPairs, Heap.hiddenInner]; split <;> simp [*]

theorem terms_spec (F : Node → K) (root : K) (m : Heap Bool s) (t : Heap K s) (self)
    (h1 : ∀ x ∈ hiddenPairs m t, F x.1 = x.2) (h2 : (if self.1 then root else 0) + S self.2 F = t.sum) :
    (m.terms self).map (fun T => (if T.1 then root else 0) + S T.2 F) = m.opened t := by
  induction t generalizing self with
  | leaf => cases m; simp only [Heap.terms, Heap.opened]; split <;> simp_all [Heap.sum]
  | node l r il ir =>
    cases m with | node ml mr =>
    rw [hiddenPairs] at h1
    simp only [Heap.terms, Heap.opened]
    split
    · rw [ite_eq_left ‹_›] at h1
      have h0 := h1 _ (.head _)
      rw [List.map_append, il ml _ (fun x hx => h1 x (by simp [hx])) (by simp only [S_cons, S_nil, h0]; grind),
        ir mr _ (fun x hx => h1 x (by simp [hx])) (by simp only [S_cons, h0, Heap.sum] at h2 ⊢; grind)]
    · simp only [List.map_cons, List.map_nil, h2, Heap.sum]

theorem mem_terms (m : Heap Bool s) (self) {T p} (hT : T ∈ m.terms self) (hp : p ∈ T.2) :
    p ∈ self.2 ∨ p ∈ m.hiddenInner := by
  induction m generalizing self with
  | leaf b => cases b <;> simp_all [Heap.terms]
  | node l r il ir =>
    simp only [Heap.terms, Heap.hiddenInner] at hT ⊢
    split at hT
    · rw [ite_eq_left ‹_›]
      rcases List.mem_append.1 hT with h | h
      · have := il _ h; simp at this ⊢; grind
      · have := ir _ h; simp at this ⊢; grind
    · simp_all

/-! The released values -/

variable (i : Indices P)

def weigh (p : Node) (x : Node × K) : K :=
  if x.1.height == p.height then evalLow (weights P (mask i).hiddenInner p) (x.1.point P) * x.2 else 0

theorem S_powers (t : Heap K (shape P)) {p} (hp : p ∈ (mask i).hiddenInner) :
    S (powers P) (fun x => (if p.height == x.1 then (weights P (mask i).hiddenInner p).getD x.2 0 else 0) *
      S ((allPairs t).filter (·.1.height == x.1)) fun y => y.1.point P ^ x.2 * y.2) = S (allPairs t) (weigh i p) := by
  have hh := height_inner ((hiddenInner_sublist _).subset hp)
  have hd : (shape P).height ≤ depth P := height_eq _ ▸ depth_heap ..
  have hl : (weights P (mask i).hiddenInner p).length ≤ min (edge P (p.height - 1) - edge P p.height) P.tau := by
    rw [← count_layer hh.1 (by omega)]
    have h1 : (weights P (mask i).hiddenInner p).length ≤ (mask i).hiddenInner.countP (·.height == p.height) := by
      rw [show weights P _ p = build P _ _ from rfl, length_build, ← List.countP_eq_length_filter]
      clear hh
      generalize (mask i).hiddenInner = l at hp
      induction l with
      | nil => cases hp
      | cons a l ih =>
        have := List.countP_mono_left (l := l) (p := fun o => o.height == p.height && o != p)
          (q := (·.height == p.height)) (by simp; grind)
        rcases List.mem_cons.1 hp with rfl | h
        · simp at this ⊢; omega
        · have := ih h; simp only [List.countP_cons] at this ⊢; grind
    exact Nat.le_min.2 ⟨Nat.le_trans h1 ((hiddenInner_sublist _).countP_le),
      Nat.le_trans h1 (Nat.le_trans (count_hidden _ 0 _) (length_positions i))⟩
  rw [powers, S_flatMap, layers]
  simp only [S_map, beq_iff_eq]
  rw [S_congr (g' := fun h => if p.height = h then S (allPairs t) (weigh i p) else 0) fun h _ => ?_]
  · exact S_single ((List.reverse_perm _).nodup_iff.2 (List.nodup_range' ..)) (List.mem_reverse.2 (List.mem_range'_1.2 (by omega))) fun _ => _
  · split
    · subst h
      simp only [S_mul]
      rw [S_comm, S_filter]
      refine S_congr fun y _ => ?_
      rw [weigh]; split
      · rw [← S_coeffs _ _ _ hl, GF.mul_comm, S_mul]; exact S_congr fun j _ => by grind
      · rfl
    · exact (S_congr fun _ _ => GF.zero_mul _).trans (S_zero _)

theorem weigh_hidden (t : Heap K (shape P)) {x} (hx : x ∈ hiddenPairs (mask i) t) :
    S (hiddenPairs (mask i) t) (weigh i x.1) = x.2 := by
  have hm {y} (hy : y ∈ hiddenPairs (mask i) t) : y.1 ∈ (mask i).hiddenInner :=
    fst_hiddenPairs _ t ▸ List.mem_map_of_mem hy
  have hn : ((hiddenPairs (mask i) t).map (·.1)).Nodup := fst_hiddenPairs _ t ▸ nodup_inner.sublist (hiddenInner_sublist _)
  rw [S_congr (g' := fun y => if x = y then y.2 else 0) fun y hy => ?_]
  · exact S_single (nodup_of_map hn) hx _
  · rw [weigh]
    by_cases e : x = y
    · subst e
      rw [ite_eq_left (beq_self_eq_true _), ite_eq_left rfl, show weights P _ _ = build P _ _ from rfl, build_self, GF.one_mul]
      intro o ho e
      have := List.mem_filter.1 ho
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at this
      exact this.2.2 (point_inj ((hiddenInner_sublist _).subset this.1) ((hiddenInner_sublist _).subset (hm hx)) this.2.1 e)
    · have ne : x.1 ≠ y.1 := fun h => e (eq_of_map hn hx hy h)
      rw [ite_eq_right e]; split
      · rw [show weights P _ _ = build P _ _ from rfl, build_root, GF.zero_mul]
        exact List.mem_filter.2 ⟨hm hy, by simp_all [Ne.symm ne]⟩
      · rfl

/-- The part of a released value that comes from open nodes. -/
def correction (t : Heap K (shape P)) (T : Bool × List Node) : K := S T.2 fun p => S (openPairs (mask i) t) (weigh i p)

theorem zipWith_sum (l : List α) (g g' : α → K) :
    (List.zipWith (· * ·) (l.map g) (l.map g')).sum = S l fun a => g a * g' a := by
  rw [List.zipWith_map, List.zipWith_self]; rfl

theorem powerSums_eq (n l) : powerSums n l = (List.range n).map fun j => S l fun x => x.1 ^ j * x.2 := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [powerSums, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · exact S_congr fun _ _ => (GF.one_mul _).symm
    · refine List.map_congr_left fun j _ => (S_map ..).trans (S_congr fun x _ => ?_)
      simp only [GF.pow_succ]; grind

theorem inner_vectorOf {n} {l l' : List K} (h : l.length = n) (h' : l'.length = n) :
    (List.finRange n).foldr (fun j acc => (vectorOf n l)[j] * (vectorOf n l')[j] + acc) 0 =
      (List.zipWith (· * ·) l l').sum := by
  subst h
  simp only [vectorOf, Fin.getElem_fin, Vector.getElem_ofFn, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  induction l generalizing l' with
  | nil => rfl
  | cons a l ih =>
    match l', h' with
    | b :: l', h' =>
      simp only [List.length_cons, List.finRange_succ, List.foldr_cons, List.foldr_map, List.zipWith_cons_cons,
        List.sum_cons, ← ih (Nat.succ.inj h')]
      rfl

theorem sketch_eq (t : Heap K (shape P)) : sketch t = vectorOf _ (t.sum :: (powers P).map fun x =>
    S ((allPairs t).filter (·.1.height == x.1)) fun y => y.1.point P ^ x.2 * y.2) := by
  simp only [sketch, powers, List.map_flatMap, List.map_map, powerSums_eq, S_map, allPairs]; rfl

theorem release_eq (t : Heap K (shape P)) : release i (sketch t) = ((mask i).terms (true, [])).map fun T =>
    ((if T.1 then t.sum else 0) + S T.2 fun p => S (hiddenPairs (mask i) t) (weigh i p)) + correction i t T := by
  rw [release, compactRows, List.map_map, sketch_eq]
  refine List.map_congr_left fun (root, ps) hT => (inner_vectorOf (by simp [entries, Nat.add_comm]) (by simp [entries, Nat.add_comm])).trans ?_
  simp only [List.zipWith_cons_cons, List.sum_cons, zipWith_sum, correction, GF.add_assoc, ← S_add, ← S_allPairs]
  congr 1
  · split <;> grind
  · rw [← S_congr fun p hp => S_powers i t ((mem_terms _ _ hT hp).resolve_left nofun), S_comm]
    refine S_congr fun x _ => ?_
    show S _ _ * S _ _ = _
    rw [S_filter, S_map, GF.mul_comm, S_mul]
    exact S_congr fun p _ => GF.mul_comm _ _

/-! The released values determine the opened nodes, from the top down -/

variable {f : Fns P} {salt : K}

def Expanded (f : Fns P) (salt : K) : {s : Shape} → Heap Bool s → Heap K s → Prop
  | _, .leaf _, .leaf _ => True
  | .node id l r, .node ml mr, .node tl tr => if ml.hidden || mr.hidden then Expanded f salt ml tl ∧ Expanded f salt mr tr
    else .node tl tr = grown f salt (.node id l r) (tl.sum + tr.sum)

theorem expanded_of_hide {m : Heap Bool s} {z t} (h : m.hide t = openSeeds f salt m z) : Expanded f salt m t := by
  induction m generalizing z with
  | leaf => cases t; trivial
  | node ml mr il ir =>
    cases t with | node l r =>
    rw [openSeeds_node] at h
    rw [Expanded]
    split at h
    · simp only [Heap.hide, Heap.node.injEq] at h
      rw [ite_eq_left ‹_›]; exact ⟨il h.1, ir h.2⟩
    · rw [Heap.hide_open (Bool.eq_false_iff.2 ‹_›)] at h
      have := Heap.map_some_inj h
      rw [ite_eq_right ‹_›, show l.sum + r.sum = z.headD 0 from (congrArg Heap.sum this).trans (sum_grown ..)]
      exact this

/-- The opened nodes whose parent has height at least `H` agree; `ph` is the height of the parent of the root. -/
def Agree (H : Nat) : {s : Shape} → Heap Bool s → Heap K s → Heap K s → Nat → Prop
  | _, .leaf b, .leaf u, .leaf u', ph => b = false → H ≤ ph → u = u'
  | .node id l r, .node ml mr, .node tl tr, .node tl' tr', ph => if ml.hidden || mr.hidden then
      Agree H ml tl tl' (Shape.node id l r).height ∧ Agree H mr tr tr' (Shape.node id l r).height
    else H ≤ ph → tl.sum + tr.sum = tl'.sum + tr'.sum

theorem agree_top {H} (m : Heap Bool s) (t t') {ph} (h1 : s.height ≤ ph) (h2 : ph < H) : Agree H m t t' ph := by
  induction m generalizing ph with
  | leaf => cases t; cases t'; intro _ _; omega
  | node ml mr il ir =>
    cases t; cases t'
    rw [Agree]; split
    · exact ⟨il _ _ (by simp [Shape.height]; omega) (by omega), ir _ _ (by simp [Shape.height]; omega) (by omega)⟩
    · omega

theorem agree_mono {H H'} (m : Heap Bool s) {t t' ph} (hH : H ≤ H') (h : Agree H m t t' ph) : Agree H' m t t' ph := by
  induction m generalizing ph with
  | leaf => cases t; cases t'; exact fun a b => h a (by omega)
  | node ml mr il ir =>
    cases t; cases t'
    rw [Agree] at h ⊢; split
    · rw [ite_eq_left ‹_›] at h; exact ⟨il h.1, ir h.2⟩
    · rw [ite_eq_right ‹_›] at h; exact fun b => h (by omega)

theorem opened_of_agree {H} (m : Heap Bool s) {t t' ph} (hH : H ≤ 1) (hp : H ≤ ph) (h : Agree H m t t' ph) : m.opened t = m.opened t' := by
  induction m generalizing ph with
  | leaf b => cases t; cases t'; cases b; exact congrArg (fun a => [a]) (h rfl hp); rfl
  | node ml mr il ir =>
    cases t; cases t'
    rw [Agree] at h; rw [Heap.opened, Heap.opened]
    split at h
    · rw [ite_eq_left ‹_›, ite_eq_left ‹_›, il (by simp only [Shape.height]; omega) h.1, ir (by simp only [Shape.height]; omega) h.2]
    · rw [ite_eq_right ‹_›, ite_eq_right ‹_›, h hp]

theorem openPairs_agree {H} (m : Heap Bool s) {t t' ph} (hp : s.height < ph) (h : Agree (H + 1) m t t' ph)
    (e : Expanded f salt m t) (e' : Expanded f salt m t') {g : Node × K → K} (hg : ∀ x, x.1.height < H → g x = 0) :
    S (openPairs m t) g = S (openPairs m t') g := by
  induction m generalizing ph with
  | leaf => cases t; cases t'; rfl
  | @node id l r ml mr il ir =>
    cases t; cases t'
    rw [Agree] at h; rw [Expanded] at e e'; rw [openPairs, openPairs]
    split at h
    · rw [ite_eq_left ‹_›] at e e' ⊢
      rw [ite_eq_left ‹_›, S_append, S_append, il (by simp [Shape.height]; omega) h.1 e.1 e'.1,
        ir (by simp [Shape.height]; omega) h.2 e.2 e'.2]
    · rw [ite_eq_right ‹_›] at e e' ⊢
      rw [ite_eq_right ‹_›]
      by_cases c : H + 1 ≤ ph
      · rw [e, e', h c]
      · have z (t : Heap K (.node id l r)) := (S_congr (l := allPairs t) fun x hx => hg x (by
          have := (height_inner (List.of_mem_zip hx).1).2; omega)).trans (S_zero _)
        rw [z, z]

theorem length_terms (m : Heap Bool s) (self) : (m.terms self).length = m.cover := by
  induction m generalizing self with
  | leaf b => cases b <;> rfl
  | node l r il ir => simp only [Heap.terms, Heap.cover]; split <;> simp [*]

theorem agree_step {H} {c c' : Bool × List Node → K} (hc : ∀ T, (∀ p ∈ T.2, H ≤ p.height) → c T = c' T)
    (m : Heap Bool s) {t t' ph self} (h1 : ∀ p ∈ self.2, ph ≤ p.height) (h2 : s.height ≤ ph)
    (h : List.zipWith (fun u T => u + c T) (m.opened t) (m.terms self) =
      List.zipWith (fun u T => u + c' T) (m.opened t') (m.terms self)) : Agree H m t t' ph := by
  induction m generalizing ph self with
  | leaf b =>
    cases t; cases t'
    rintro rfl hp
    have := hc self fun p hp' => Nat.le_trans hp (h1 p hp')
    simp [Heap.opened, Heap.terms] at h; grind
  | node ml mr il ir =>
    cases t; cases t'
    simp only [Heap.opened, Heap.terms] at h
    rw [Agree]
    split at h
    · rw [List.zipWith_append (by rw [length_terms, Heap.length_opened]),
        List.zipWith_append (by rw [length_terms, Heap.length_opened])] at h
      have := List.append_inj h (by simp [Heap.length_opened])
      rw [ite_eq_left ‹_›]
      exact ⟨il (by simp) (by simp [Shape.height]; omega) this.1,
        ir (by simpa using fun p hp => Nat.le_trans h2 (h1 p hp)) (by simp [Shape.height]; omega) this.2⟩
    · rw [ite_eq_right ‹_›]
      intro hp
      have := hc self fun p hp' => Nat.le_trans hp (h1 p hp')
      simp at h; grind

theorem release_eq' (t : Heap K (shape P)) : release i (sketch t) =
    List.zipWith (fun u T => u + correction i t T) ((mask i).opened t) ((mask i).terms (true, [])) := by
  rw [release_eq, ← terms_spec (fun p => S (hiddenPairs (mask i) t) (weigh i p)) t.sum (mask i) t (true, [])
    (fun x hx => weigh_hidden i t hx) (GF.add_zero _), List.zipWith_map_left, List.zipWith_self]

theorem openPairs_hide {m : Heap Bool s} {t t' : Heap K s} (h : m.hide t = m.hide t') :
    openPairs m t = openPairs m t' := by
  induction m with
  | leaf => cases t; cases t'; rfl
  | node ml mr il ir =>
    cases t; cases t'
    rw [openPairs, openPairs]; split
    · simp only [Heap.hide, Heap.node.injEq] at h; rw [il h.1, ir h.2]
    · rw [Heap.hide_open (Bool.eq_false_iff.2 ‹_›), Heap.hide_open (Bool.eq_false_iff.2 ‹_›)] at h
      rw [Heap.map_some_inj h]

theorem compactDetermines : CompactDetermines := by
  intro P (f : Fns P) salt ⟨_, i⟩ z z' seeds seeds' β β' hz hz' h h'
  rw [yields_iff (det_expandOpen ..)] at h h'
  subst h h'
  have hh (z β) : (mask i).hide (fill (openSeeds f salt (mask i) z) β) = openSeeds f salt (mask i) z := by
    rw [openSeeds, ev_expandOpen, hide_fill]
  show release i (sketch (fill (openSeeds f salt (mask i) z) β)) =
    release i (sketch (fill (openSeeds f salt (mask i) z') β')) ↔ _
  rw [release_eq', release_eq']
  constructor
  · intro h
    have H (n : Nat) : Agree ((shape P).height + 2 - n) (mask i) (fill (openSeeds f salt (mask i) z) β)
        (fill (openSeeds f salt (mask i) z') β') ((shape P).height + 1) := by
      induction n with
      | zero => exact agree_top _ _ _ (by omega) (by omega)
      | succ n ih =>
        by_cases c : n < (shape P).height + 2
        · refine agree_step (fun T hT => S_congr fun p hp => ?_) _ (fun _ hp => (List.not_mem_nil hp).elim) (by omega) h
          rw [show (shape P).height + 2 - n = (shape P).height + 2 - (n + 1) + 1 by omega] at ih
          refine openPairs_agree _ (by omega) ih (expanded_of_hide (hh ..)) (expanded_of_hide (hh ..)) fun x hx => ?_
          have := hT p hp
          exact ite_eq_right (by simp; omega)
        · rwa [show (shape P).height + 2 - (n + 1) = (shape P).height + 2 - n by omega]
    have := H ((shape P).height + 2)
    rw [Nat.sub_self] at this
    rw [← opened_fill f salt i z hz β, opened_of_agree _ (by decide) (Nat.zero_le _) this, opened_fill f salt i z' hz']
  · rintro rfl
    rw [opened_fill f salt i z hz, opened_fill f salt i z hz]
    simp only [correction, openPairs_hide ((hh z β).trans (hh z β').symm)]

/-! Recovery -/

theorem det_released (salt i z) : Deterministic (released (P := P) salt i z) :=
  det_bind (det_expandOpen _ _ _) fun _ => trivial
theorem det_settle (salt i y n) : Deterministic (settle (P := P) salt i y n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact det_bind ih fun _ => det_bind (det_released _ _ _) fun _ => trivial

theorem hide_filled (z β) : (mask i).hide (fill (openSeeds f salt (mask i) z) β) = openSeeds f salt (mask i) z := by
  rw [openSeeds, ev_expandOpen, hide_fill]

theorem ev_released {z} (hz : z.length = (mask i).cover) (β) : ev f (released salt i z) = List.zipWith
    (fun u T => u + correction i (fill (openSeeds f salt (mask i) z) β) T) z ((mask i).terms (true, [])) := by
  show ev f (_ >>= _) = _
  rw [ev_bind, ev_pure, release_eq']
  show List.zipWith (fun u T => u + correction i (fill (openSeeds f salt (mask i) z) _) T)
    ((mask i).opened (fill (openSeeds f salt (mask i) z) _)) _ = _
  rw [opened_fill f salt i z hz]
  simp only [correction, openPairs_hide ((hide_filled i z (.replicate _ 0)).trans (hide_filled i z β).symm)]

theorem settle_spec {z} (hz : z.length = (mask i).cover) (β) (n) :
    let z' := ev f (settle salt i (ev f (released salt i z)) n)
    z'.length = (mask i).cover ∧ Agree (depth P + 2 - n) (mask i) (fill (openSeeds f salt (mask i) z') β)
      (fill (openSeeds f salt (mask i) z) β) (depth P + 1) := by
  have hd : (shape P).height ≤ depth P := height_eq _ ▸ depth_heap ..
  have hy : (ev f (released salt i z)).length = (mask i).cover := by
    rw [ev_released i hz β, List.length_zipWith, hz, length_terms, Nat.min_self]
  induction n with
  | zero => exact ⟨hy, agree_top _ _ _ (by omega) (by omega)⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [settle, ev_bind, ev_pure]
    generalize ev f (settle salt i (ev f (released salt i z)) n) = u at h1 h2
    have hl := length_terms (mask i) (true, [])
    have h3 : (List.zipWith (· + ·) (ev f (released salt i z))
        (List.zipWith (· + ·) u (ev f (released salt i u)))).length = (mask i).cover := by
      rw [ev_released i h1 β]; simp only [List.length_zipWith]; omega
    refine ⟨h3, agree_step (c := correction i (fill (openSeeds f salt (mask i) u) β))
      (c' := correction i (fill (openSeeds f salt (mask i) z) β)) (fun T hT => S_congr fun p hp => ?_) _
      (self := (true, [])) (fun _ hp => (List.not_mem_nil hp).elim) (by omega) ?_⟩
    · refine openPairs_agree (H := depth P + 2 - (n + 1)) _ (by omega) (agree_mono _ (by omega) h2)
        (expanded_of_hide (hide_filled ..)) (expanded_of_hide (hide_filled ..)) fun x hx => ?_
      have := hT p hp
      exact ite_eq_right (by simp; omega)
    · rw [opened_fill f salt i _ h3, opened_fill f salt i z hz, ← ev_released i hz β, ev_released i h1 β]
      apply List.ext_getElem (by simp only [List.length_zipWith]; omega)
      intro k _ _
      simp only [List.getElem_zipWith]; grind

theorem openedNodes_released {z} (hz : z.length = (mask i).cover) :
    ev f (openedNodes salt i (ev f (released salt i z))) = z := by
  obtain ⟨h1, h2⟩ := settle_spec (f := f) (salt := salt) i hz (.replicate _ 0) (depth P + 1)
  have := opened_of_agree _ (by omega) (by omega) h2
  rwa [opened_fill f salt i _ h1, opened_fill f salt i z hz] at this

theorem compactRecovers : CompactRecovers := fun _ _ _ i _ hz =>
  (yields_iff (det_bind (det_released ..) fun _ => det_settle ..)).2 ((ev_bind ..).trans (openedNodes_released i hz))

end Selection.MqomOne
