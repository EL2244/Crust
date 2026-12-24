import Selection.Proof.Mqom.Fit
import Selection.Proof.MqomOne.Correct
import Selection.Spec.MqomOne.Ideal
/-! The hidden calls of a session with one tree. -/
namespace Selection.MqomOne
open Faest Faest.Enum Selection.Mqom
variable {P : Mqom.Params} {s : Shape}

/-- A hidden call as a function of the seeds of the hidden leaves. -/
structure Slot (P : Mqom.Params) where
  key : K
  inp : Blocks P → K
  out : Blocks P → K

def Slot.call (β : Blocks P) (x : Slot P) : Selection.Call 128 128 := ⟨x.key.val, (x.inp β).val, (x.out β).val⟩

/-- The value of the root, if the first leaf has number `off`. -/
def val : {s : Shape} → Heap Bool s → List K → (off : Nat) → Blocks P → K
  | _, .leaf b, z, off, β => if b then β.getD (off % P.tau) 0 else z.headD 0
  | .node _ l _, .node ml mr, z, off, β =>
    if ml.hidden || mr.hidden then val ml (z.take ml.cover) off β + val mr (z.drop ml.cover) (off + l.size) β
    else z.headD 0

def inner (salt : K) : {s : Shape} → Heap Bool s → List K → (off : Nat) → List (Slot P)
  | _, .leaf _, _, _ => []
  | .node id l r, .node ml mr, z, off =>
    if ml.hidden || mr.hidden then
      ⟨tweak salt 2 id, val (s := .node id l r) (.node ml mr) z off, fun β =>
        psi (val (s := .node id l r) (.node ml mr) z off β) + val ml (z.take ml.cover) off β⟩ ::
      (inner salt ml (z.take ml.cover) off ++ inner salt mr (z.drop ml.cover) (off + l.size))
    else []

def leafSlots (salt : K) (c θw : Vector (K × K) P.tau) (θv : Blocks P) : List (Slot P) :=
  (List.finRange P.tau).flatMap fun e =>
    [(0, 0, c[e].1), (1, 0, c[e].2), (3, 0, θw[e].1), (3, 64, θw[e].2), (3, 128, θv[e])].map fun (a, b, y) =>
      ⟨tweak salt a (e + b), (·[e]), fun β => psi β[e] + y⟩

/-- The numbers of the hidden leaves. -/
def positions : {s : Shape} → Heap Bool s → Nat → List Nat
  | _, .leaf b, off => if b then [off] else []
  | .node _ l _, .node ml mr, off => positions ml off ++ positions mr (off + l.size)

theorem positions_eq (m : Heap Bool s) (off) :
    positions m off = ((List.range' off s.size).zip m.toList).filterMap fun x => if x.2 then some x.1 else none := by
  induction m generalizing off with
  | leaf b => cases b <;> rfl
  | node l r il ir =>
    rw [positions, il, ir, Shape.size, ← List.range'_append_1, Heap.toList,
      List.zip_append (by simp [Heap.length_toList]), List.filterMap_append]

theorem positions_mask (i : Indices P) : positions (mask i) 0 =
    (List.range' 0 (shape P).size).filter fun j => (i.getD (j % P.tau) 0).toNat == j / P.tau := by
  rw [positions_eq, mask, Heap.toList_ofFn, List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self,
    List.map_map, List.filterMap_map, ← List.filterMap_eq_filter]
  rfl

theorem nodup_positions (i : Indices P) : ((positions (mask i) 0).map (· % P.tau)).Nodup := by
  rw [positions_mask, List.Nodup, List.pairwise_map]
  refine ((List.nodup_range' ..).sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hn e => hn ?_
  have h1 := beq_iff_eq.1 (List.mem_filter.1 ha).2
  have h2 := beq_iff_eq.1 (List.mem_filter.1 hb).2
  rw [← Nat.div_add_mod a P.tau, ← Nat.div_add_mod b P.tau, ← h1, ← h2, e]

theorem tau_pos : 0 < P.tau := by have := two_le_tau (P := P); omega

theorem length_positions (i : Indices P) : (positions (mask i) 0).length ≤ P.tau := by
  simpa using (nodup_positions i).length_le_of_subset (l₂ := List.range P.tau) fun a ha => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha; exact List.mem_range.2 (Nat.mod_lt _ tau_pos)

theorem positions_nil {m : Heap Bool s} {off} : positions m off = [] ↔ m.hidden = false := by
  induction m generalizing off with
  | leaf b => cases b <;> simp [positions, Heap.hidden]
  | node l r il ir => simp [positions, Heap.hidden, il, ir]

theorem length_inner (salt) (m : Heap Bool s) (z off) :
    (inner (P := P) salt m z off).length + 1 = m.cover + (positions m off).length := by
  induction m generalizing z off with
  | leaf b => cases b <;> rfl
  | node l r il ir =>
    rw [inner, Heap.cover]
    split
    · simp only [List.length_cons, List.length_append, positions]
      have := il (z.take l.cover) off; have := ir (z.drop l.cover); grind
    · rw [positions_nil.2 (Bool.eq_false_iff.2 ‹_›)]; rfl

def Shape.depth : Shape → Nat
  | .leaf => 0
  | .node _ l r => max l.depth r.depth + 1

theorem depth_heap (n d v) : (heap n d v).depth ≤ d := by
  induction d generalizing v with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [heap]; split
    · have := ih (2 * v); have := ih (2 * v + 1); simp only [Shape.depth]; omega
    · exact Nat.zero_le _

theorem length_inner_le (salt) (m : Heap Bool s) (z off) :
    (inner (P := P) salt m z off).length ≤ (positions m off).length * s.depth := by
  induction m generalizing z off with
  | leaf b => exact Nat.zero_le _
  | @node id sl sr l r il ir =>
    rw [inner]
    split
    · have h0 : positions (.node (id := id) l r) off ≠ [] := fun h => by
        simp_all [positions_nil, Heap.hidden]
      have h0 := List.length_pos_iff.2 h0
      have h1 := Nat.le_trans (il (z.take l.cover) off) (Nat.mul_le_mul_left _ (Nat.le_max_left _ sr.depth))
      have h2 := Nat.le_trans (ir (z.drop l.cover) (off + sl.size)) (Nat.mul_le_mul_left _ (Nat.le_max_right sl.depth _))
      simp only [List.length_cons, List.length_append, positions, Shape.depth, Nat.mul_succ, Nat.add_mul] at h0 ⊢
      omega
    · exact Nat.zero_le _

theorem length_leafSlots (salt c θw θv) : (leafSlots (P := P) salt c θw θv).length = P.tau * 5 := by
  rw [leafSlots, length_flatMap_const _ _ 5 (by simp)]; simp

/-! Keys -/

def Shape.ids : Shape → List Nat
  | .leaf => []
  | .node id l r => id :: (l.ids ++ r.ids)

theorem mem_ids_heap {n d v x} (h : x ∈ (heap n d v).ids) : x < n ∧ ∃ k, x / 2 ^ k = v := by
  induction d generalizing v with
  | zero => cases h
  | succ d ih =>
    rw [heap] at h; split at h
    · simp only [Shape.ids, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact ⟨‹_›, 0, by simp⟩
      all_goals
        obtain ⟨h1, k, hk⟩ := ih h
        exact ⟨h1, k + 1, by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hk]; omega⟩
    · cases h

theorem div_pow_le {x k k' : Nat} (h : k < k') : x / 2 ^ k' ≤ x / 2 ^ k / 2 := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h) (Nat.two_pow_pos _)

theorem nodup_ids_heap {n d v} (hv : 0 < v) : (heap n d v).ids.Nodup := by
  induction d generalizing v with
  | zero => exact List.nodup_nil
  | succ d ih =>
    rw [heap]; split
    · rw [Shape.ids, List.nodup_cons, List.nodup_append]
      refine ⟨fun h => ?_, ih (by omega), ih (by omega), fun a ha b hb e => ?_⟩
      · rcases List.mem_append.1 h with h | h <;> obtain ⟨-, k, hk⟩ := mem_ids_heap h <;>
          have := Nat.div_le_self v (2 ^ k) <;> omega
      · subst e
        obtain ⟨-, k, hk⟩ := mem_ids_heap ha
        obtain ⟨-, k', hk'⟩ := mem_ids_heap hb
        rcases Nat.lt_trichotomy k k' with h | rfl | h
        · have := div_pow_le (x := a) h; omega
        · omega
        · have := div_pow_le (x := a) h; omega
    · exact List.nodup_nil

theorem keys_inner (salt) (m : Heap Bool s) (z off) :
    ((inner (P := P) salt m z off).map (·.key)).Sublist (s.ids.map (tweak salt 2)) := by
  induction m generalizing z off with
  | leaf b => exact .slnil
  | node l r il ir =>
    rw [inner]; split
    · simp only [List.map_cons, List.map_append, Shape.ids]
      exact ((il ..).append (ir ..)).cons_cons _
    · exact List.nil_sublist _

def code (salt : K) (t : Nat) : K := ⟨BitVec.ofNat 24 t ++ salt.val.extractLsb' 0 104⟩
def label (k : BitVec 128) : BitVec 104 := k.extractLsb' 0 104

theorem code_inj (salt : K) {a b : Nat} (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) (h : code salt a = code salt b) : a = b := by
  have := congrArg (fun x : K => (x.val.extractLsb' 104 24).toNat) h
  simp only [code] at this
  rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_left] at this
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
theorem label_code (salt t) : label (code salt t).val = label salt.val := BitVec.extractLsb'_append_eq_right
theorem msb_code (salt) {t} (h : t < 2 ^ 23) : (code salt t).val.msb = false := by
  rw [code, BitVec.msb_append]
  simp [BitVec.msb_eq_decide, Nat.mod_eq_of_lt (show t < 2 ^ 24 by omega)]; omega

def codes (P : Mqom.Params) : List Nat := (shape P).ids.map (2 + 4 * ·) ++
  (List.finRange P.tau).flatMap fun e => [(0, 0), (1, 0), (3, 0), (3, 64), (3, 128)].map fun (a, b) => a + 4 * (e.val + b)

theorem codes_lt : ∀ t ∈ codes P, t < 2 ^ 23 := by
  have h1 : leafCount P < 2 ^ 20 := by cases P <;> decide
  have h2 : P.tau < 64 := by cases P <;> decide
  simp only [codes, List.mem_append, List.mem_map, List.mem_flatMap]
  rintro t (⟨x, hx, rfl⟩ | ⟨e, -, x, hx, rfl⟩)
  · have := (mem_ids_heap hx).1; omega
  · have := e.isLt; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

theorem nodup_codes : (codes P).Nodup := by
  rw [codes, List.nodup_append]
  refine ⟨nodup_map_of_inj (nodup_ids_heap (by decide)) (by omega), by cases P <;> decide, fun a ha b hb e => ?_⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
  simp only [List.mem_flatMap, List.mem_map] at hb
  obtain ⟨e', -, y, hy, rfl⟩ := hb
  simp at hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> dsimp only at e <;> omega

/-- Salt, opened nodes, commitments and streams. -/
abbrev Draw (i : Indices P) :=
  K × Vector K (mask i).cover × Vector (K × K) P.tau × Vector (K × K) P.tau × Blocks P
abbrev Seen (P : Mqom.Params) := (i : Indices P) × Draw i

def slots (v : Seen P) : List (Slot P) :=
  inner v.2.1 (mask v.1) v.2.2.1.toList 0 ++ leafSlots v.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2

theorem keys_slots (v : Seen P) : ((slots v).map (·.key)).Sublist ((codes P).map (code v.2.1)) := by
  rw [slots, codes, List.map_append, List.map_append, List.map_map]
  refine (keys_inner ..).append ?_
  simp only [leafSlots, List.map_flatMap]; exact .refl _

theorem nodup_keys (v : Seen P) : ((slots v).map (·.key)).Nodup := by
  refine List.Nodup.sublist (keys_slots v) ?_
  rw [List.Nodup, List.pairwise_map]
  exact nodup_codes.imp_of_mem fun {a b} ha hb hn e => hn (code_inj _ (by have := codes_lt a ha; omega)
    (by have := codes_lt b hb; omega) e)

theorem key_slot {v : Seen P} {x} (hx : x ∈ slots v) : label x.key.val = label v.2.1.val ∧ x.key.val.msb = false := by
  obtain ⟨t, ht, e⟩ := List.mem_map.1 ((keys_slots v).subset (List.mem_map_of_mem hx))
  exact e ▸ ⟨label_code .., msb_code _ (codes_lt t ht)⟩

theorem length_slots_le (v : Seen P) : (slots v).length ≤ P.tau * (depth P + 5) := by
  have := Nat.le_trans (length_inner_le (P := P) v.2.1 (mask v.1) v.2.2.1.toList 0)
    (Nat.mul_le_mul (length_positions _) (depth_heap ..))
  rw [slots, List.length_append, length_leafSlots, Nat.mul_add]; omega

/-! Inputs and outputs are uniform -/

def Unif (X : Blocks P → K) : Prop := ∀ y, avg (fun β => ind (X β = y)) = 1 / 2 ^ 128

theorem unif_of_shift {X : Blocks P → K} (e : Nat) (φ : K → K)
    (h : ∀ d β, X (onEntry e (· + φ d) β) = X β + d) : Unif X :=
  avg_ind_shift X (fun d => onEntry e (· + φ d)) (fun _ => onEntry_inj fun _ _ _ => by grind) h

theorem val_shift (m : Heap Bool s) (z off e d) (β : Blocks P) : val m z off (onEntry e (· + d) β) =
    val m z off β + ((positions m off).map fun p => if p % P.tau = e then d else 0).sum := by
  induction m generalizing z off with
  | leaf b =>
    cases b
    · simp [val, positions, GF.add_zero]
    · simp only [val, positions, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      simp [onEntry, Vector.getD, Nat.mod_lt off tau_pos]; split <;> grind
  | node l r il ir =>
    simp only [val]; split
    · rw [il, ir, positions, List.map_append, List.sum_append]; grind
    · rw [positions_nil.2 (Bool.eq_false_iff.2 ‹_›)]; exact (GF.add_zero _).symm

theorem sum_ite_nodup {l : List Nat} (h : (l.map (· % P.tau)).Nodup) (e) (d : K) :
    (l.map fun p => if p % P.tau = e then d else 0).sum = if e ∈ l.map (· % P.tau) then d else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    simp only [List.map_cons, List.sum_cons, ih h.2, List.mem_cons]; grind

theorem unif_inner (salt) (m : Heap Bool s) (z off) (h : ((positions m off).map (· % P.tau)).Nodup) :
    ∀ x ∈ inner (P := P) salt m z off, Unif x.inp ∧ Unif x.out := by
  induction m generalizing z off with
  | leaf b => simp [inner]
  | @node id sl sr l r il ir =>
    rw [inner]; split
    · have h' := h
      rw [positions, List.map_append, List.nodup_append] at h'
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil (positions (.node (id := id) l r) off) fun h => by
          simp_all [positions_nil, Heap.hidden]
        have hp := List.mem_map_of_mem (f := (· % P.tau)) hp
        refine ⟨unif_of_shift (p % P.tau) (fun d => d) fun d β => by simp only [val_shift, sum_ite_nodup h, ite_eq_left hp], ?_⟩
        refine unif_of_shift (p % P.tau)
          (fun d => if p % P.tau ∈ (positions l off).map (· % P.tau) then psi d else psi d + d) fun d β => ?_
        simp only [val_shift, sum_ite_nodup h, sum_ite_nodup h'.1, ite_eq_left hp]
        split <;> simp only [psi_add, psi_psi] <;> grind
      · exact (List.mem_append.1 hx).elim (il _ _ h'.1 x) (ir _ _ h'.2.1 x)
    · simp

theorem unif_slot {v : Seen P} {x} (hx : x ∈ slots v) : Unif x.inp ∧ Unif x.out := by
  refine (List.mem_append.1 hx).elim (unif_inner _ _ _ _ (nodup_positions _) x) fun hx => ?_
  simp only [leafSlots, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨e, -, y, -, rfl⟩ := hx
  exact ⟨unif_of_shift e (fun d => d) fun d β => onEntry_self ..,
    unif_of_shift e (fun d => psi d + d) fun d β => by simp only [onEntry_self, psi_add, psi_psi]; grind⟩

/-! The calls determine the tree -/

variable {f : Fns P}

def merge : {s : Shape} → Heap (Option K) s → Nat → Blocks P → Heap K s
  | _, .leaf o, off, β => .leaf (o.getD (β.getD (off % P.tau) 0))
  | .node _ sl _, .node l r, off, β => .node (merge l off β) (merge r (off + sl.size) β)

theorem merge_some (t : Heap K s) (off) (β : Blocks P) : merge (t.map some) off β = t := by
  induction t generalizing off <;> simp [merge, Heap.map, *]

theorem toList_merge (o : Heap (Option K) s) (off) (β : Blocks P) : (merge o off β).toList =
    List.zipWith (fun j u => u.getD (β.getD (j % P.tau) 0)) (List.range' off s.size) o.toList := by
  induction o generalizing off with
  | leaf a => rfl
  | node l r il ir =>
    rw [merge, Heap.toList, il, ir, Shape.size, ← List.range'_append_1, Heap.toList,
      List.zipWith_append (by simp [Heap.length_toList])]

theorem merge_eq_fill (o : Heap (Option K) (shape P)) (β) : merge o 0 β = fill o β := by
  apply Heap.toList_inj
  rw [toList_merge, fill, Heap.toList_ofFn]
  apply List.ext_getElem (by simp [Heap.length_toList]); intro j h1 h2
  have : j < o.toList.length := by simpa [Heap.length_toList] using h2
  simp [this]

theorem holds_slot {l : List (Slot P)} {β} (H : Holds f (l.map (Slot.call β))) {x} (hx : x ∈ l) :
    cipher f x.key (x.inp β) = x.out β := H _ (List.mem_map_of_mem hx)

theorem grown_val {salt} {β : Blocks P} (m : Heap Bool s) (z off) (H : Holds f ((inner salt m z off).map (Slot.call β))) :
    grown f salt s (val m z off β) = merge (openSeeds f salt m z) off β := by
  induction m generalizing z off with
  | leaf b => cases b <;> rfl
  | node l r il ir =>
    rw [inner] at H
    rw [openSeeds_node]
    split
    · rename_i hh
      rw [ite_eq_left hh] at H
      have h0 := holds_slot H (.head _)
      rw [List.map_cons, List.map_append] at H
      dsimp only at h0
      rw [grown_node, ev_dm, h0, merge, ← il _ _ fun t ht => H t (.tail _ (List.mem_append_left _ ht)),
        ← ir _ _ fun t ht => H t (.tail _ (List.mem_append_right _ ht))]
      simp only [val, ite_eq_left hh]
      congr 2 <;> grind
    · rw [merge_some, val, ite_eq_right ‹_›]

theorem seed_fill (salt) (i : Indices P) (z β) (e : Fin P.tau) :
    (fill (openSeeds f salt (mask i) z) β).toList.getD (P.tau * i[e].toNat + e) 0 = β[e] := by
  have h := pos_lt e (BitVec.isLt i[e])
  have := seed_hide i (someTree f salt i z) e (BitVec.isLt i[e])
  rw [ite_eq_left rfl, ← ev_expandOpen] at this
  rw [fill, Heap.toList_ofFn, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range' (by rwa [size_shape])]
  simp only [openSeeds, Nat.zero_add, Nat.one_mul, Option.map_some, Option.getD_some, this, Option.getD_none,
    Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
  simp [Vector.getD]

def calls (v : Seen P) (β : Blocks P) : Log := (slots v).map (Slot.call β)
def root (v : Seen P) (β : Blocks P) : K := val (mask v.1) v.2.2.1.toList 0 β

theorem tree_hidden {v : Seen P} {β} (H : Holds f (calls v β)) :
    grown f v.2.1 (shape P) (root v β) = fill (openSeeds f v.2.1 (mask v.1) v.2.2.1.toList) β :=
  (grown_val _ _ _ fun t ht => H t (by rw [calls, slots, List.map_append]; exact List.mem_append_left _ ht)).trans
    (merge_eq_fill ..)

theorem leaf_hidden {v : Seen P} {β} (H : Holds f (calls v β)) (e : Fin P.tau) :
    ev f (leaf v.2.1 e β[e]) = ⟨v.2.2.2.1[e], v.2.2.2.2.1[e], v.2.2.2.2.2[e]⟩ := by
  have h (a b y) (hm : (a, b, y) ∈ [(0, 0, v.2.2.2.1[e].1), (1, 0, v.2.2.2.1[e].2), (3, 0, v.2.2.2.2.1[e].1),
      (3, 64, v.2.2.2.2.1[e].2), (3, 128, v.2.2.2.2.2[e])]) : ev f (dm (tweak v.2.1 a (e + b)) β[e]) = y := by
    have := holds_slot H (x := ⟨tweak v.2.1 a (e + b), (·[e]), fun β => psi β[e] + y⟩)
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, List.mem_finRange e, List.mem_map.2 ⟨_, hm, rfl⟩⟩))
    dsimp only at this
    rw [ev_dm, this]; grind
  have h0 := h 0 0 _ (.head _)
  have h1 := h 1 0 _ (.tail _ (.head _))
  have h2 := h 3 0 _ (.tail _ (.tail _ (.head _)))
  simp only [leaf, ev_bind, ev_pure, h 3 64 _ (.tail _ (.tail _ (.tail _ (.head _)))),
    h 3 128 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))]
  exact congr (congr (congrArg _ (Prod.ext h0 h1)) (Prod.ext h2 rfl)) rfl

theorem preFrom_hidden (pk w) {v : Seen P} {β} (H : Holds f (calls v β)) :
    ev f (preFrom pk w v.2.1 (root v β)) =
      ev f (preWith pk w v.2.1 v.1 v.2.2.1.toList β v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) := by
  rw [preFrom_eq f pk w _ v.1]
  simp only [tree_hidden H, seed_fill, leaf_hidden H, opened_fill f _ _ _ (Vector.length_toList)]
  congr 2 <;> ext e he : 1 <;> simp

theorem hidden_unique {i : Indices P} {d d' : Draw i} {β β'} (hs : d.1 = d'.1) (H : Holds f (calls ⟨i, d⟩ β))
    (H' : Holds f (calls ⟨i, d'⟩ β')) (hr : root ⟨i, d⟩ β = root ⟨i, d'⟩ β') : d = d' ∧ β = β' := by
  obtain ⟨salt, z, c, θw, θv⟩ := d
  obtain ⟨_, z', c', θw', θv'⟩ := d'
  cases hs
  have ht := (tree_hidden H).symm.trans (hr ▸ tree_hidden H')
  have hz : z = z' := Vector.toList_inj.1 ((opened_fill f salt i _ Vector.length_toList β).symm.trans
    ((congrArg _ ht).trans (opened_fill f salt i _ Vector.length_toList β')))
  have hβ : β = β' := Vector.ext fun e he => (seed_fill (f := f) salt i z.toList β ⟨e, he⟩).symm.trans
    ((congrArg (fun t : Heap K _ => t.toList.getD _ 0) ht).trans (seed_fill salt i z'.toList β' ⟨e, he⟩))
  subst hz hβ
  have h e he := Leaf.mk.inj ((leaf_hidden H ⟨e, he⟩).symm.trans (leaf_hidden H' ⟨e, he⟩))
  rw [show c = c' from Vector.ext fun e he => (h e he).1, show θw = θw' from Vector.ext fun e he => (h e he).2.1,
    show θv = θv' from Vector.ext fun e he => (h e he).2.2]
  exact ⟨rfl, rfl⟩

end Selection.MqomOne
