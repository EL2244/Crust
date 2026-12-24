import Refine.Seed.Proof.Session.Inv
import Refine.Seed.Proof.OpenMath
import Refine.Seed.Proof.Tree
import Seed.Proof.Hankel
import Seed.Proof.Dealing.All

/-! # What the machine's parameters mean: the code's plan meets the game's premises -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open _root_.Seed (through hankel)
open _root_.Seed.Session (Types Plan Env Member Body Ctx Step Inbox Post Part Point Joins Dealing Pairs File Entries
  Shown Table dom members dealers missing nodes runOf)

namespace Params
variable {st : setup.Setup}

/-! ## Orders -/

theorem cast_val {a : ℕ} (h : a < 3329) : (a : F).val = a := ZMod.val_cast_of_lt h

theorem cast_nodup {l : List ℕ} (hn : l.Nodup) (h : ∀ a ∈ l, a < 3329) : (l.map (Nat.cast : ℕ → F)).Nodup :=
  hn.map_on fun a ha b hb e => by rw [← cast_val (h a ha), e, cast_val (h b hb)]

theorem mem_rising {M : Finset F} {j : F} : j ∈ rising M ↔ j ∈ M := by
  unfold rising
  rw [List.mem_filter, decide_eq_true_eq, List.mem_map]
  exact ⟨fun h => h.2, fun h => ⟨⟨j.val, List.mem_range.2 (ZMod.val_lt j), ZMod.natCast_zmod_val j⟩, h⟩⟩

theorem rising_nodup (M : Finset F) : (rising M).Nodup :=
  (cast_nodup List.nodup_range fun _ h => List.mem_range.1 h).filter _

theorem rising_toFinset (M : Finset F) : (rising M).toFinset = M := by
  ext j; rw [List.mem_toFinset, mem_rising]

theorem rising_length (M : Finset F) : (rising M).length = M.card := by
  rw [← List.toFinset_card_of_nodup (rising_nodup M), rising_toFinset]

theorem mem_committee (hs : SetupOk st) {j : F} : j ∈ (model st).committee () ↔ 1 ≤ j.val ∧ j.val ≤ st.n.val := by
  have hn := hs.2.1
  show j ∈ (Finset.range st.n.val).image _ ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [cast_val (by omega)]; omega
  · rintro ⟨h1, h2⟩
    exact ⟨j.val - 1, Finset.mem_range.2 (by omega), by rw [Nat.sub_add_cancel h1, ZMod.natCast_zmod_val]⟩

theorem mem_parties (hs : SetupOk st) {j : F} : j ∈ parties st ↔ 1 ≤ j.val ∧ j.val ≤ st.n.val := by
  have hn := hs.2.1
  unfold parties
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range'_1] at hi
    rw [cast_val (by omega)]; omega
  · rintro ⟨h1, h2⟩
    exact ⟨j.val, List.mem_range'_1.2 (by omega), ZMod.natCast_zmod_val j⟩

theorem parties_nodup (hs : SetupOk st) : (parties st).Nodup :=
  cast_nodup List.nodup_range' fun a h => by have := hs.2.1; rw [List.mem_range'_1] at h; omega

theorem parties_length : (parties st).length = st.n.val := by simp [parties]

theorem parties_getElem? (hs : SetupOk st) {j : F} (hj : j ∈ parties st) : (parties st)[j.val - 1]? = some j := by
  obtain ⟨h1, h2⟩ := (mem_parties hs).1 hj
  unfold parties
  rw [List.getElem?_map, List.getElem?_range' (by omega), Option.map_some, Nat.one_mul, Nat.add_sub_cancel' h1,
    ZMod.natCast_zmod_val]

theorem committee_card (hs : SetupOk st) : ((model st).committee ()).card = st.n.val := by
  rw [← parties_length, ← List.toFinset_card_of_nodup (parties_nodup hs)]
  congr 1
  ext j; rw [List.mem_toFinset, mem_parties hs, mem_committee hs]

theorem mem_present {α : Type} {l : List F} {x : F → Option α} {y : F × α} : y ∈ present l x ↔ y.1 ∈ l ∧ x y.1 = some y.2 := by
  unfold present
  simp only [List.mem_filterMap, Option.map_eq_some_iff]
  exact ⟨fun ⟨j, hj, a, ha, e⟩ => e ▸ ⟨hj, ha⟩, fun h => ⟨y.1, h.1, y.2, h.2, rfl⟩⟩

theorem eq_of_present {α : Type} {l : List F} {x y : F → Option α} (h : present l x = present l y) :
    ∀ j ∈ l, x j = y j := fun j hj => Option.ext fun a =>
  ⟨fun e => (mem_present.1 (h ▸ (mem_present (y := (j, a))).2 ⟨hj, e⟩)).2,
    fun e => (mem_present.1 (h ▸ (mem_present (y := (j, a))).2 ⟨hj, e⟩ : (j, a) ∈ present l x)).2⟩

theorem present_fst {α : Type} (l : List F) (x : F → Option α) :
    (present l x).map (·.1) = l.filter fun j => (x j).isSome := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold present at ih ⊢
    rw [List.filterMap_cons, List.filter_cons]
    cases h : x a <;> simp [ih]

/-- Rising lists of points: the values rise. -/
theorem rising_sorted (M : Finset F) : (rising M).Pairwise (·.val < ·.val) := by
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_map]
  exact (List.pairwise_lt_range (n := 3329)).imp_of_mem fun {a b} ha hb h => by
    rw [cast_val (List.mem_range.1 ha), cast_val (List.mem_range.1 hb)]; exact h

theorem parties_sorted (hs : SetupOk st) : (parties st).Pairwise (·.val < ·.val) := by
  have hn := hs.2.1
  unfold parties
  rw [List.pairwise_map]
  exact (List.pairwise_lt_range' (s := 1) (n := st.n.val)).imp_of_mem fun {a b} ha hb h => by
    rw [List.mem_range'_1] at ha hb
    rw [cast_val (by omega), cast_val (by omega)]; exact h

theorem sorted_ext {l m : List F} (hl : l.Pairwise (·.val < ·.val)) (hm : m.Pairwise (·.val < ·.val))
    (h : ∀ j, j ∈ l ↔ j ∈ m) : l = m := by
  have nd {l : List F} (hl : l.Pairwise (·.val < ·.val)) : l.Nodup := hl.imp fun h e => by rw [e] at h; omega
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) hl hm
    ((List.perm_ext_iff_of_nodup (nd hl) (nd hm)).2 h)

/-- The parties at which x has a value are those of dom, rising. -/
theorem present_parties {α : Type} (hs : SetupOk st) (x : F → Option α) :
    (present (parties st) x).map (·.1) = rising (dom (p := model st) () x) := by
  rw [present_fst]
  refine sorted_ext ((parties_sorted hs).filter _) (rising_sorted _) fun j => ?_
  rw [List.mem_filter, mem_rising, dom, Finset.mem_filter, mem_parties hs, mem_committee hs]

attribute [local irreducible] rising

/-! ## Packed values and lists of chunks -/

theorem residues_length (l : List F) : (residues l).length = l.length := by simp [residues]

theorem packF_length (l : List F) : (packF l).length = packedLen l.length := by
  rw [packF, Refine.Seed.Proof.pack12_length, residues_length]

theorem unpackF_packF (l : List F) {n : ℕ} (h : l.length = n) : unpackF (packF l) n = some l := by
  subst h
  have := Refine.Seed.Proof.unpack12_pack12 (residues l) fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact ZMod.val_lt y
  rw [residues_length] at this
  rw [unpackF, packF, this, Option.map_some, residues, List.map_map]
  congr 1
  exact (List.map_congr_left fun y _ => ZMod.natCast_zmod_val y).trans (List.map_id l)

theorem packF_inj {l m : List F} (h : packF l = packF m) : l = m := by
  have hl := congrArg List.length h
  rw [packF_length, packF_length, packedLen, packedLen] at hl
  have e := unpackF_packF l rfl
  rw [h, unpackF_packF m (by omega)] at e
  exact (Option.some.inj e).symm

theorem packF_eq_nil {l : List F} (h : packF l = []) : l = [] := packF_inj (m := []) h

theorem unpackF_nil {n : ℕ} (h : 0 < n) : unpackF [] n = none := by
  rw [unpackF, unpack12, if_neg (fun e => by have := e.1; simp [packedLen] at this; omega)]; rfl

section Chunks
variable {α β : Type}

theorem ofFn_len {n : ℕ} (f : Fin n → β) : (List.ofFn f).length = n := List.length_ofFn

theorem ofFn_at {n : ℕ} (f : Fin n → β) (rest : List β) (i : Fin n) : (List.ofFn f ++ rest)[i.val]? = some (f i) := by
  rw [List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos i.isLt]

theorem ofFn_at' {n : ℕ} (f : Fin n → β) (i : Fin n) : (List.ofFn f)[i.val]? = some (f i) := by
  rw [List.getElem?_ofFn, dif_pos i.isLt]

theorem after {l : List β} {n : ℕ} (h : l.length = n) (rest : List β) (i : ℕ) : (l ++ rest)[n + i]? = rest[i]? := by
  rw [List.getElem?_append_right (by omega), h, Nat.add_sub_cancel_left]

theorem getD_of {l : List F} {i : ℕ} {x : F} (h : l[i]? = some x) : l.getD i 0 = x := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

theorem flat_at (l : List α) (g : α → List β) (rest : List β) {k i : ℕ} (hk : k < l.length) (hi : i < (g l[k]).length) :
    (l.flatMap g ++ rest)[((l.take k).flatMap g).length + i]? = (g l[k])[i]? := by
  have e : l.flatMap g = (l.take k).flatMap g ++ (g l[k] ++ (l.drop (k + 1)).flatMap g) := by
    conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
    rw [List.flatMap_append, List.flatMap_cons]
  rw [e, List.append_assoc, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
    List.append_assoc, List.getElem?_append_left hi]

theorem flat_drop (l : List α) (g : α → List β) (rest : List β) {k : ℕ} (hk : k < l.length) :
    (l.flatMap g ++ rest).drop ((l.take k).flatMap g).length = g l[k] ++ ((l.drop (k + 1)).flatMap g ++ rest) := by
  have e : l.flatMap g = (l.take k).flatMap g ++ (g l[k] ++ (l.drop (k + 1)).flatMap g) := by
    conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
    rw [List.flatMap_append, List.flatMap_cons]
  rw [e, List.append_assoc, List.drop_left, List.append_assoc]

theorem flat_len {l : List α} {g : α → List β} {c : ℕ} (h : ∀ a ∈ l, (g a).length = c) :
    (l.flatMap g).length = c * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb),
      List.length_cons]
    ring

theorem flat_len_take {l : List α} {g : α → List β} {c k : ℕ} (h : ∀ a ∈ l, (g a).length = c) (hk : k ≤ l.length) :
    ((l.take k).flatMap g).length = c * k := by
  rw [flat_len fun a ha => h a (List.mem_of_mem_take ha), List.length_take_of_le hk]

/-- Chunks of one length: the chunk at place k. -/
theorem chunk_at {l : List α} {g : α → List β} {c : ℕ} (h : ∀ a ∈ l, (g a).length = c) (rest : List β) {k i : ℕ}
    (hk : k < l.length) (hi : i < c) : (l.flatMap g ++ rest)[c * k + i]? = (g l[k])[i]? := by
  rw [← flat_len_take h hk.le]
  exact flat_at l g rest hk (by rw [h _ (List.getElem_mem hk)]; exact hi)

theorem chunk_drop {l : List α} {g : α → List β} {c : ℕ} (h : ∀ a ∈ l, (g a).length = c) (rest : List β) {k : ℕ}
    (hk : k < l.length) : (l.flatMap g ++ rest).drop (c * k) = g l[k] ++ ((l.drop (k + 1)).flatMap g ++ rest) := by
  rw [← flat_len_take h hk.le]
  exact flat_drop l g rest hk

/-- Chunks of equal lengths in turn are equal one by one. -/
theorem flat_inj {l : List α} {g h : α → List β} {r s : List β} (hl : ∀ a ∈ l, (g a).length = (h a).length)
    (e : l.flatMap g ++ r = l.flatMap h ++ s) : (∀ a ∈ l, g a = h a) ∧ r = s := by
  induction l with
  | nil => exact ⟨nofun, e⟩
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (hl a List.mem_cons_self)
    obtain ⟨h1, h2⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) e2
    exact ⟨List.forall_mem_cons.2 ⟨e1, h1⟩, h2⟩

/-- Two lists whose chunks have one positive length, and are read one to one. -/
theorem flat_inj₂ {γ : Type} {g : γ → List β} {c : ℕ} (hc : 0 < c) : ∀ {l m : List γ}, (∀ a ∈ l, (g a).length = c) →
    (∀ a ∈ m, (g a).length = c) → (∀ a ∈ l, ∀ b ∈ m, g a = g b → a = b) → l.flatMap g = m.flatMap g → l = m
  | [], [], _, _, _, _ => rfl
  | [], b :: m, _, hm, _, e => by
    have := congrArg List.length e
    rw [List.flatMap_cons, List.length_append, hm b List.mem_cons_self] at this
    simp at this; omega
  | a :: l, [], hl, _, _, e => by
    have := congrArg List.length e
    rw [List.flatMap_cons, List.length_append, hl a List.mem_cons_self] at this
    simp at this; omega
  | a :: l, b :: m, hl, hm, hi, e => by
    rw [List.flatMap_cons, List.flatMap_cons] at e
    obtain ⟨e1, e2⟩ := List.append_inj e ((hl a List.mem_cons_self).trans (hm b List.mem_cons_self).symm)
    rw [hi a List.mem_cons_self b List.mem_cons_self e1, flat_inj₂ hc (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy => hi x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) e2]
end Chunks

/-! ## Layouts -/

theorem rows_length (hs : SetupOk st) : (rows st).length = rowsOf st.plan := by
  have := hs.2.2.2.2.1
  rw [rows, List.length_finRange, rowsOf]; omega

theorem rows_at (v : Rows st) : ∃ h : v.val < (rows st).length, (rows st)[v.val] = v :=
  ⟨by rw [rows, List.length_finRange]; exact v.isLt, by simp [rows]⟩

theorem padLen_ge (u : ℕ) : 21 ≤ padLen st.plan u := by
  rcases Refine.Seed.Proof.Trees.padLen_cases st.plan u with h | h <;> omega

/-- Chunks of a + b times the pad's length, row by row. -/
theorem rows_prefix (hs : SetupOk st) {β : Type} {g : Rows st → List β} {a b : ℕ}
    (h : ∀ v, (g v).length = a + b * padLen st.plan (v.val + 1)) :
    ∀ k ≤ (rows st).length, (((rows st).take k).flatMap g).length = a * k + b * padAt st.plan (k + 1)
  | 0, _ => by simp [(Refine.Seed.Proof.layout st.plan hs.2.2.2.2).2.2.2.2.1]
  | k + 1, hk => by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.flatMap_append, List.length_append,
      rows_prefix hs h k (by omega), (Refine.Seed.Proof.layout st.plan hs.2.2.2.2).2.2.2.2.2.1 (k + 1) (by omega)]
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, h, rows, List.getElem_finRange,
      Fin.val_cast]
    ring

theorem rows_total (hs : SetupOk st) {β : Type} {g : Rows st → List β} {a b : ℕ}
    (h : ∀ v, (g v).length = a + b * padLen st.plan (v.val + 1)) :
    ((rows st).flatMap g).length = a * rowsOf st.plan + b * padAt st.plan (rowsOf st.plan + 1) := by
  rw [← rows_length hs, ← rows_prefix hs h _ le_rfl, List.take_length]

theorem rows_chunk (hs : SetupOk st) {β : Type} {g : Rows st → List β} {a b : ℕ}
    (h : ∀ v, (g v).length = a + b * padLen st.plan (v.val + 1)) (rest : List β) (v : Rows st) {i : ℕ}
    (hi : i < (g v).length) :
    ((rows st).flatMap g ++ rest)[a * v.val + b * padAt st.plan (v.val + 1) + i]? = (g v)[i]? := by
  obtain ⟨hv, ev⟩ := rows_at v
  rw [← rows_prefix hs h _ hv.le, flat_at _ _ _ hv (by rw [ev]; exact hi), ev]

theorem vals_pad (v : Rows st) (y : (model st).Pair v) :
    vals (padAxes st v) y = List.ofFn (n := 21) y.1.1 ++ List.ofFn y.1.2 := by
  unfold vals padAxes
  exact List.map_append.trans (congrArg₂ (· ++ ·) List.map_ofFn List.map_ofFn)

theorem vals_mask (v : Rows st) (y : (model st).Pair v) : vals (maskAxes st v) y = List.ofFn (n := 21) y.2 := by
  unfold vals maskAxes
  rw [List.map_ofFn]; rfl

theorem pad_length (v : Rows st) (y : (model st).Pair v) : (vals (padAxes st v) y).length = padLen st.plan (v.val + 1) := by
  rw [vals_pad, List.length_append]
  have := padLen_ge (st := st) (v.val + 1)
  refine (congrArg₂ (· + ·) (ofFn_len (n := 21) _) (ofFn_len _)).trans ?_
  show 21 + (padLen st.plan (v.val + 1) - 21) = _
  omega

theorem mask_length (v : Rows st) (y : (model st).Pair v) : (vals (maskAxes st v) y).length = 21 := by
  rw [vals_mask]; exact ofFn_len (n := 21) _

theorem pad_head (v : Rows st) (y : (model st).Pair v) (i : Fin 21) : (vals (padAxes st v) y)[i.val]? = some (y.1.1 i) := by
  rw [vals_pad]; exact ofFn_at (n := 21) _ _ i

theorem pad_tail (v : Rows st) (y : (model st).Pair v) (i : Fin ((model st).t v)) :
    (vals (padAxes st v) y)[21 + i.val]? = some (y.1.2 i) := by
  rw [vals_pad, after (ofFn_len (n := 21) y.1.1)]; exact ofFn_at' _ i

theorem mask_at (v : Rows st) (y : (model st).Pair v) (i : Fin 21) : (vals (maskAxes st v) y)[i.val]? = some (y.2 i) := by
  rw [vals_mask]; exact ofFn_at' (n := 21) _ i

theorem tail_lt (v : Rows st) (i : Fin ((model st).t v)) : 21 + i.val < padLen st.plan (v.val + 1) := by
  have : i.val < padLen st.plan (v.val + 1) - 21 := i.isLt
  omega

theorem pad_inj {v : Rows st} {x y : (model st).Pair v} (h : vals (padAxes st v) x = vals (padAxes st v) y) : x.1 = y.1 :=
  Prod.ext (funext fun i => Option.some.inj ((pad_head v x i).symm.trans (h ▸ pad_head v y i)))
    (funext fun i => Option.some.inj ((pad_tail v x i).symm.trans (h ▸ pad_tail v y i)))

theorem mask_inj {v : Rows st} {x y : (model st).Pair v} (h : vals (maskAxes st v) x = vals (maskAxes st v) y) : x.2 = y.2 :=
  funext fun i => Option.some.inj ((mask_at v x i).symm.trans (h ▸ mask_at v y i))

theorem pairsList_eq (y : Pairs (model st)) : pairsList y =
    (rows st).flatMap (fun v => vals (padAxes st v) (y v)) ++ (rows st).flatMap fun v => vals (maskAxes st v) (y v) := by
  unfold pairsList pairsAxes vals
  rw [List.map_append, List.map_flatMap, List.map_flatMap]
  simp only [List.map_map]; rfl

theorem pairsList_length (hs : SetupOk st) (y : Pairs (model st)) : (pairsList y).length = pairsLen st.plan := by
  rw [pairsList_eq, List.length_append, rows_total hs (a := 0) (b := 1) fun v => by rw [pad_length]; omega,
    rows_total hs (a := 21) (b := 0) fun v => by rw [mask_length]; omega, pairsLen, maskAt]
  simp

theorem pairsOf_pairsList (hs : SetupOk st) (y : Pairs (model st)) (rest : List F) : pairsOf st (pairsList y ++ rest) = y := by
  have hp (v : Rows st) : (vals (padAxes st v) (y v)).length = 0 + 1 * padLen st.plan (v.val + 1) := by
    rw [pad_length]; omega
  have hm (v : Rows st) : (vals (maskAxes st v) (y v)).length = 21 + 0 * padLen st.plan (v.val + 1) := by
    rw [mask_length]; omega
  funext v
  have := padLen_ge (st := st) (v.val + 1)
  rw [pairsList_eq, List.append_assoc]
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (funext fun i => ?_)
  · have hi : i.val < 21 := i.isLt
    have := rows_chunk hs hp (((rows st).flatMap fun v => vals (maskAxes st v) (y v)) ++ rest) v (i := i.val)
      (by rw [pad_length]; omega)
    rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul, pad_head v (y v) i] at this
    show List.getD _ _ _ = _
    rw [List.getD_eq_getElem?_getD, this]; rfl
  · have := rows_chunk hs hp (((rows st).flatMap fun v => vals (maskAxes st v) (y v)) ++ rest) v (i := 21 + i.val)
      (by rw [pad_length]; exact tail_lt v i)
    rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul, pad_tail v (y v) i, ← Nat.add_assoc] at this
    show List.getD _ _ _ = _
    rw [List.getD_eq_getElem?_getD, this]; rfl
  · have hi : i.val < 21 := i.isLt
    have := rows_chunk hs hm rest v (i := i.val) (by rw [mask_length]; omega)
    rw [Nat.zero_mul, Nat.add_zero, mask_at v (y v) i] at this
    show List.getD _ (maskAt st.plan (v.val + 1) + i.val) _ = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [rows_total hs hp, maskAt]; omega),
      rows_total hs hp, maskAt, show padAt st.plan (rowsOf st.plan + 1) + 21 * (v.val + 1 - 1) + i.val -
        (0 * rowsOf st.plan + 1 * padAt st.plan (rowsOf st.plan + 1)) = 21 * v.val + i.val by simp; omega, this]
    rfl

theorem rowList_eq (y : (model st).Row) : rowList y = pairsList y.1 ++ List.ofFn (n := 246) y.2 := by
  unfold rowList rowAxes pairsList vals
  exact List.map_append.trans (congrArg₂ (· ++ ·) List.map_map List.map_ofFn)

theorem rowList_length (hs : SetupOk st) (y : (model st).Row) : (rowList y).length = dealtLen st := by
  rw [rowList_eq, List.length_append, pairsList_length hs, ofFn_len (n := 246) y.2, dealtLen]

theorem rowOf_rowList (hs : SetupOk st) (y : (model st).Row) (rest : List F) : rowOf st (rowList y ++ rest) = y := by
  rw [rowList_eq, List.append_assoc]
  refine Prod.ext (pairsOf_pairsList hs _ _) (funext fun i => ?_)
  exact getD_of ((after (pairsList_length hs _) _ _).trans (ofFn_at (n := 246) y.2 rest i))

theorem pointList_length (hs : SetupOk st) (y : Point (model st) (types st)) : (pointList y).length = dealtLen st + 36 := by
  rw [pointList, List.length_append, rowList_length hs, List.length_ofFn]

theorem pointOf_pointList (hs : SetupOk st) (y : Point (model st) (types st)) : pointOf st (pointList y) = y := by
  refine Prod.ext (rowOf_rowList hs _ _) (funext fun i => ?_)
  exact getD_of ((after (rowList_length hs _) _ _).trans (ofFn_at' (n := 36) y.2 i))

/-! ## The game's premises -/

theorem model_ok (hs : SetupOk st) : (model st).Ok st.n.val (1 / 3329 ^ 21) := by
  refine ⟨by positivity, fun s => ⟨fun h => ?_, (committee_card hs).le, ?_⟩, fun v d y hd => ?_⟩
  · exact absurd ((mem_committee hs).1 h).1 (by rw [ZMod.val_zero]; omega)
  · obtain ⟨h4, hn, hf, ht, -⟩ := hs
    show st.f.val < st.t.val
    omega
  · have hp : padLen st.plan (v.val + 1) ≤ 226 := by
      rcases Refine.Seed.Proof.Trees.padLen_cases st.plan (v.val + 1) with h | h <;> omega
    have hj : join (padLen st.plan (v.val + 1) - 21) d ≠ 0 := fun e => hd (Prod.ext
      (funext fun i => (Fin.append_left d.1 d.2 i).symm.trans (congrFun e (Fin.castAdd _ i)))
      (funext fun i => (Fin.append_right d.1 d.2 i).symm.trans (congrFun e (Fin.natAdd _ i))))
    have := _root_.Seed.hankelUniversal F 21 246 (21 + (padLen st.plan (v.val + 1) - 21)) (by omega) _ y hj
    rw [ZMod.card] at this
    exact le_of_eq (by exact_mod_cast this)

theorem getD_vals {M : Type} [AddCommGroup M] [Module F M] (fs : List (M →ₗ[F] F)) (y : M) (i : ℕ) :
    fs.getD i 0 y = (vals fs y).getD i 0 := by
  rw [vals, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases fs[i]? <;> rfl

theorem check_universal (hs : SetupOk st) : _root_.Seed.Universal (check st) (1 / 3329 ^ 36) := by
  intro d y hd
  have hj : (LinearMap.pi fun i : Fin (dealtLen st) => (rowAxes st).getD i.val 0) d ≠ 0 := fun e => hd (by
    have z : rowList d = rowList (0 : (model st).Row) := List.ext_getElem (by rw [rowList_length hs, rowList_length hs])
      fun i h1 h2 => by
        have a := congrFun e ⟨i, by rwa [rowList_length hs] at h1⟩
        have b := getD_vals (rowAxes st) 0 i
        rw [LinearMap.pi_apply, getD_vals] at a
        rw [map_zero] at b
        rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
        exact a.trans b
    rw [← rowOf_rowList hs d [], z, rowOf_rowList hs])
  have := _root_.Seed.hankelUniversal F 36 (dealtLen st + 35) (dealtLen st) (by omega) _ y hj
  rw [ZMod.card] at this
  exact le_of_eq (by exact_mod_cast this)

theorem following_spec {f : ℕ} {M : Finset F} {i : F} (hi : i ∈ M) (hf : f < M.card) :
    (following f M i).Nodup ∧ ∀ j ∈ following f M i, j ∈ M.erase i := by
  have nd := rising_nodup M
  have hl := rising_length M
  have hx := List.idxOf_lt_length_of_mem (mem_rising.2 hi)
  have ei := List.getElem_idxOf hx
  have mem : ∀ x ∈ rising M, x ∈ M := fun _ => mem_rising.1
  unfold following
  generalize rising M = L, List.idxOf i (rising M) = a at nd hl hx ei mem ⊢
  have hm (k : ℕ) : (a + k + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
  have md {k : ℕ} (hk : k < f) : (a + k + 1) % L.length = if a + k + 1 < L.length then a + k + 1 else a + k + 1 - L.length := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨List.nodup_range.map_on fun k hk l hl e => ?_, fun j hj => ?_⟩
  · rw [List.getD_eq_getElem _ _ (hm k), List.getD_eq_getElem _ _ (hm l), nd.getElem_inj_iff,
      md (List.mem_range.1 hk), md (List.mem_range.1 hl)] at e
    rw [List.mem_range] at hk hl
    split_ifs at e <;> omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hj
    rw [List.getD_eq_getElem _ _ (hm k)]
    refine Finset.mem_erase.2 ⟨fun e => ?_, mem _ (List.getElem_mem _)⟩
    rw [← ei, nd.getElem_inj_iff, md (List.mem_range.1 hk)] at e
    rw [List.mem_range] at hk
    split_ifs at e <;> omega

theorem low_spec {n : ℕ} {M : Finset F} (h : n ≤ M.card) : low n M ⊆ M ∧ (low n M).card = n :=
  ⟨fun _ hj => mem_rising.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj)), by
    rw [low, List.toFinset_card_of_nodup ((rising_nodup M).sublist (List.take_sublist ..)),
      List.length_take_of_le (by rwa [rising_length])]⟩

open Polynomial in
/-- The code's decoder is sound: 2f + 1 senders, and in each column one polynomial of degree at most f through their
values, which the result reads. -/
theorem decode_sound {len : ℕ} {posts : F → Option (List F)} {W : F → List F} (h : decode st len posts = some W) :
    (∀ x, (W x).length = len) ∧ ∃ J : Finset F, J.card = 2 * st.f.val + 1 ∧ (∀ j ∈ J, (posts j).isSome) ∧
      ∀ c < len, (∃ k, ∀ x, (W x).getD c 0 = _root_.Seed.Session.at' st.f.val k x) ∧
        ∀ j ∈ J, ∀ y ∈ posts j, y.getD c 0 = (W j).getD c 0 := by
  unfold decode at h
  obtain ⟨act, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  have nd : ((present (rising Finset.univ) posts).map (·.1)).Nodup := by
    rw [present_fst]; exact (rising_nodup _).filter _
  generalize hl : present (rising Finset.univ) posts = l at ha nd ⊢
  have ml (y : F × List F) : y ∈ l ↔ posts y.1 = some y.2 := by
    rw [← hl, mem_present, mem_rising]; simp
  obtain ⟨hsub, hcard, hcol⟩ := Refine.Seed.Proof.agreed_sound _ _ _ _ (l.map (·.2)) nd (by omega) act ha
  obtain ⟨J, hJ, hc⟩ := Finset.exists_subset_card_eq hcard
  have inl : ∀ j ∈ J, ∃ y, (j, y) ∈ l ∧ ∀ c, sent (l.map (·.1)) (l.map (·.2)) c j = y.getD c 0 := fun j hj => by
    obtain ⟨i, hi, e⟩ := Refine.Seed.Proof.Dec.mem_points.1 (hJ hj)
    have hi' : i < l.length := by simpa using hsub.subset hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map] at e
    refine ⟨l[i].2, by rw [← e]; exact List.getElem_mem hi', fun c => ?_⟩
    have := Refine.Seed.Proof.Dec.sent_at nd (l.map (·.2)) c i (by simpa using hi')
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, e] at this
    rw [this, cell, List.getD_eq_getElem (l.map _) _ (by simpa using hi'), List.getElem_map]
  refine ⟨fun x => by simp [valueAt], J, hc, fun j hj => ?_, fun c hc => ?_⟩
  · obtain ⟨y, hy, -⟩ := inl j hj
    rw [(ml _).1 hy]; rfl
  · obtain ⟨⟨Q, hQ, hon⟩, hval⟩ := hcol c hc
    refine ⟨⟨Q.coeff, fun x => ?_⟩, fun j hj y hy => ?_⟩
    · rw [hval Q hQ hon, eval_eq_sum_range' (Nat.lt_succ_of_le hQ), _root_.Seed.Session.at']
      exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_comm]
    · obtain ⟨y', hy', e⟩ := inl j hj
      obtain rfl : y = y' := Option.some.inj (hy.symm.trans ((ml _).1 hy'))
      rw [hval Q hQ hon, hon j (hJ hj), e]

theorem zero_at' (f : ℕ) : ∃ k : ℕ → F, ∀ x : F, (0 : F) = _root_.Seed.Session.at' f k x :=
  ⟨0, fun x => by simp [_root_.Seed.Session.at']⟩

theorem coin_sound : _root_.Seed.Session.Sound st.f.val (decCoin st) := by
  intro posts W h i
  obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, J, hJ, hs, hc⟩ := decode_sound hV
  refine ⟨(hc i i.isLt).1, J, hJ, fun j hj => ?_⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ hs j hj)
  exact ⟨y, hy, (getD_of (ofFn_at' y i)).symm.trans ((hc i i.isLt).2 j hj _ (by rw [hy]; rfl))⟩

theorem col_sound (M : Finset F) : _root_.Seed.Session.Sound st.f.val (decCol st M) := by
  intro posts W h c
  obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hl, J, hJ, hs, hc⟩ := decode_sound hV
  have ex : ∀ j ∈ J, ∃ y, posts j = some y ∧ ∀ c, width st M.card ≤ c.val → y c = 0 := fun j hj => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ hs j hj)
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hy
    exact ⟨y, h1, of_decide_eq_true h2⟩
  by_cases hw : c.val < width st M.card
  · refine ⟨(hc c hw).1, J, hJ, fun j hj => ?_⟩
    obtain ⟨y, hy, hz⟩ := ex j hj
    refine ⟨y, hy, (getD_of ?_).symm.trans ((hc c hw).2 j hj ((List.ofFn y).take (width st M.card)) ?_)⟩
    · rw [List.getElem?_take_of_lt hw, ofFn_at']
    · rw [hy, Option.filter_some, if_pos (decide_eq_true hz)]; rfl
  · have z (x : F) : (V x).getD c.val 0 = 0 := List.getD_eq_default _ _ (by rw [hl]; omega)
    obtain ⟨k, hk⟩ := zero_at' st.f.val
    refine ⟨⟨k, fun x => (z x).trans (hk x)⟩, J, hJ, fun j hj => ?_⟩
    obtain ⟨y, hy, hz⟩ := ex j hj
    exact ⟨y, hy, (hz c (by omega)).trans (z j).symm⟩

theorem shown_chunk (hs : SetupOk st) (y : Shown (model st)) (j : F) :
    ((rows st).flatMap fun v => List.ofFn fun i : Fin 21 => y (v, j, i)).length = 21 * rowsOf st.plan := by
  rw [flat_len (c := 21) fun v _ => ofFn_len _, rows_length hs]

theorem shownList_length (hs : SetupOk st) (M : Finset F) (y : Shown (model st)) :
    (shownList M y).length = 21 * rowsOf st.plan * M.card := by
  rw [shownList, flat_len fun j _ => shown_chunk hs y j, rising_length]

theorem shownList_at (hs : SetupOk st) {M : Finset F} (y : Shown (model st)) (i : Rows st × F × Fin 21) (hi : i.2.1 ∈ M) :
    (shownList M y)[21 * ((rising M).idxOf i.2.1 * rowsOf st.plan + i.1.val) + i.2.2.val]? = some (y i) := by
  obtain ⟨v, j, l⟩ := i
  have hx := List.idxOf_lt_length_of_mem (mem_rising.2 hi)
  obtain ⟨hv, ev⟩ := rows_at v
  have hR := rows_length hs
  have a := chunk_at (fun j (_ : j ∈ rising M) => shown_chunk hs y j) [] hx (i := 21 * v.val + l.val) (by omega)
  have b := chunk_at (l := rows st) (g := fun v => List.ofFn fun i : Fin 21 => y (v, j, i)) (c := 21)
    (fun v _ => ofFn_len _) [] hv l.isLt
  rw [List.append_nil, List.getElem_idxOf] at a
  rw [List.append_nil, ev, ofFn_at'] at b
  rw [shownList, show 21 * (List.idxOf j (rising M) * rowsOf st.plan + v.val) + l.val =
    21 * rowsOf st.plan * List.idxOf j (rising M) + (21 * v.val + l.val) by ring, a, b]
  rfl

theorem shownFrom_shownList (hs : SetupOk st) {M : Finset F} {y : Shown (model st)} (hy : ∀ i, i.2.1 ∉ M → y i = 0) :
    shownFrom st M (shownList M y) = y := funext fun i => by
  unfold shownFrom
  split
  · exact getD_of (shownList_at hs y i ‹_›)
  · exact (hy i ‹_›).symm

theorem shown_sound (hs : SetupOk st) (M : Finset F) : _root_.Seed.Session.Sound st.f.val (decShown st M) := by
  intro posts W h i
  obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hl, J, hJ, hp, hc⟩ := decode_sound hV
  have ex : ∀ j ∈ J, ∃ y, posts j = some y ∧ ∀ i, i.2.1 ∉ M → y i = 0 := fun j hj => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ hp j hj)
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hy
    exact ⟨y, h1, of_decide_eq_true h2⟩
  unfold shownFrom
  by_cases hi : i.2.1 ∈ M
  · have lt := (List.getElem?_eq_some_iff.1 (shownList_at hs 0 i hi)).1
    rw [shownList_length hs] at lt
    simp only [if_pos hi]
    refine ⟨(hc _ lt).1, J, hJ, fun j hj => ?_⟩
    obtain ⟨y, hy, hz⟩ := ex j hj
    refine ⟨y, hy, (getD_of (shownList_at hs y i hi)).symm.trans ((hc _ lt).2 j hj _ ?_)⟩
    rw [hy, Option.filter_some, if_pos (decide_eq_true hz)]; rfl
  · simp only [if_neg hi]
    refine ⟨zero_at' _, J, hJ, fun j hj => ?_⟩
    obtain ⟨y, hy, hz⟩ := ex j hj
    exact ⟨y, hy, hz i hi⟩

/-- The entries of the dealers M, row by row. -/
theorem vals_entries (M : Finset F) (y : Entries (model st)) : vals (entryAxes st M) y = (rows st).flatMap fun v =>
    (rising M).flatMap (fun j => vals (maskAxes st v) (y v j)) ++
      ((rising M).drop st.t.val).flatMap fun j => vals (padAxes st v) (y v j) := by
  unfold entryAxes vals
  rw [List.map_flatMap]
  refine List.flatMap_congr fun v _ => ?_
  rw [List.map_append, List.map_flatMap, List.map_flatMap]
  simp only [List.map_map]; rfl

theorem entries_chunk (M : Finset F) (y : Entries (model st)) (v : Rows st) :
    ((rising M).flatMap (fun j => vals (maskAxes st v) (y v j)) ++
      ((rising M).drop st.t.val).flatMap fun j => vals (padAxes st v) (y v j)).length =
      21 * M.card + (M.card - st.t.val) * padLen st.plan (v.val + 1) := by
  rw [List.length_append, flat_len fun j _ => mask_length v _, flat_len fun j _ => pad_length v _, List.length_drop,
    rising_length, Nat.mul_comm (padLen _ _)]

theorem entries_length (hs : SetupOk st) (M : Finset F) (y : Entries (model st)) :
    (vals (entryAxes st M) y).length = entriesLen st M.card := by
  rw [vals_entries, rows_total hs (entries_chunk M y), entriesLen, Nat.mul_comm (M.card - _)]

theorem entriesOf_vals (hs : SetupOk st) {M : Finset F} {y : Entries (model st)} (h0 : ∀ v, ∀ j ∉ M, y v j = 0)
    (h1 : ∀ v, ∀ j ∈ low st.t.val M, (y v j).1 = 0) {l : ℕ → F}
    (hl : ∀ a x, (vals (entryAxes st M) y)[a]? = some x → l a = x) : entriesOf st M l = y := by
  funext v j
  unfold entriesOf
  dsimp only
  split
  swap
  · exact (h0 v j ‹_›).symm
  rename_i hj
  have hx := List.idxOf_lt_length_of_mem (mem_rising.2 hj)
  have ej := List.getElem_idxOf hx
  have hc := rising_length M
  generalize List.idxOf j (rising M) = k at hx ej ⊢
  have inrow {i : ℕ} {x : F} (h : ((rising M).flatMap (fun j => vals (maskAxes st v) (y v j)) ++
      ((rising M).drop st.t.val).flatMap fun j => vals (padAxes st v) (y v j))[i]? = some x) :
      l (21 * M.card * v.val + padAt st.plan (v.val + 1) * (M.card - st.t.val) + i) = x := by
    apply hl
    have := rows_chunk hs (entries_chunk M y) [] v (List.getElem?_eq_some_iff.1 h).1
    rw [List.append_nil, h, Nat.mul_comm (M.card - _)] at this
    rw [vals_entries, this]
  refine Prod.ext ?_ (funext fun i => ?_)
  · show ite _ _ _ = _
    split
    · refine (h1 v j (List.mem_toFinset.2 ?_)).symm
      rw [← ej]
      exact List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩
    · have hk : k - st.t.val < ((rising M).drop st.t.val).length := by rw [List.length_drop]; omega
      have e : ((rising M).drop st.t.val)[k - st.t.val] = j := by
        rw [List.getElem_drop]
        exact (getElem_congr_idx (by omega)).trans ej
      have pad {i : ℕ} (hi : i < padLen st.plan (v.val + 1)) {x : F} (h : (vals (padAxes st v) (y v j))[i]? = some x) :
          l (21 * M.card * v.val + padAt st.plan (v.val + 1) * (M.card - st.t.val) +
            (21 * M.card + (padLen st.plan (v.val + 1) * (k - st.t.val) + i))) = x := by
        apply inrow
        have := chunk_at (fun j (_ : j ∈ (rising M).drop st.t.val) => pad_length v (y v j)) [] hk hi
        rw [List.append_nil, e, h] at this
        rw [after (by rw [flat_len fun j _ => mask_length v _, hc]), this]
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · have hi : i.val < 21 := i.isLt
        have := padLen_ge (st := st) (v.val + 1)
        refine Eq.trans (congrArg l ?_) (pad (lt_of_lt_of_le hi this) (pad_head v (y v j) i))
        simp only [Nat.add_assoc]
      · refine Eq.trans (congrArg l ?_) (pad (tail_lt v i) (pad_tail v (y v j) i))
        simp only [Nat.add_assoc]
  · have := chunk_at (fun j (_ : j ∈ rising M) => mask_length v (y v j))
      (((rising M).drop st.t.val).flatMap fun j => vals (padAxes st v) (y v j)) hx (show i.val < 21 from i.isLt)
    rw [ej] at this
    refine Eq.trans (congrArg l ?_) (inrow (this.trans (mask_at v (y v j) i)))
    simp only [Nat.add_assoc]

theorem width_mono {a b : ℕ} (h : a ≤ b) : width st a ≤ width st b := by
  unfold width columnsOf entriesLen
  gcongr

theorem unflat_flat (hs : SetupOk st) {M : Finset F} (hM : M.card ≤ 3329) {y : Entries (model st)}
    (h0 : ∀ v, ∀ j ∉ M, y v j = 0) (h1 : ∀ v, ∀ j ∈ low st.t.val M, (y v j).1 = 0) : unflat st M (flat st M y) = y := by
  refine entriesOf_vals hs h0 h1 fun a x hx => ?_
  have ha := (List.getElem?_eq_some_iff.1 hx).1
  rw [entries_length hs] at ha
  have hw := width_mono (st := st) hM
  have hf : entriesLen st M.card ≤ width st M.card * (st.f.val + 1) := by
    have := Nat.lt_mul_div_succ (entriesLen st M.card + st.f.val) (Nat.succ_pos st.f.val)
    unfold width columnsOf
    nlinarith
  generalize hW : width st M.card = w at hw hf
  have w0 : 0 < w := Nat.pos_of_ne_zero fun e => by rw [e] at hf; omega
  have q : a / w < st.f.val + 1 := Nat.div_lt_of_lt_mul (by omega)
  have r := Nat.mod_lt a w0
  refine getD_of ((ofFn_at' _ ⟨a % w, by omega⟩).trans (congrArg some ?_))
  show (if a % w < width st M.card then (entryAxes st M).getD (a / w % (st.f.val + 1) * width st M.card + a % w) 0
    else 0) y = x
  rw [hW, if_pos r, Nat.mod_eq_of_lt q, Nat.div_add_mod', getD_vals]
  exact getD_of hx

theorem plan_fits : PlanFits := by
  intro st hs Pr _ A w hc hst hlow hex hd hp
  have ⟨h4, hn, hf, ht, _⟩ := hs
  refine ⟨model_ok hs, fun s => ?_, fun π => hp π, hex, ⟨by positivity, hc ▸ check_universal hs⟩, fun s M i hi h => ?_,
    fun n M h => hlow ▸ low_spec h, fun s M => ?_, fun s l l' e => ?_, fun s M hM y h0 h1 => ?_⟩
  · rw [committee_card hs]
    show 2 * st.f.val + 1 ≤ st.t.val ∧ st.n.val + st.f.val < 2 * st.t.val ∧ st.n.val.choose (st.f.val + 2) ≤ _
    exact ⟨by omega, by omega, le_rfl⟩
  · obtain ⟨h1, h2⟩ := following_spec hi h
    rw [hst]
    exact ⟨fun j hj => by convert h2 j (List.mem_toFinset.1 hj), (List.toFinset_card_of_nodup h1).trans
      (by rw [following, List.length_map, List.length_range])⟩
  · obtain ⟨e1, e2, e3, -⟩ := hd s
    rw [e1, e2, e3]
    exact ⟨coin_sound, shown_sound hs M, col_sound M⟩
  · have a : l.val < st.f.val + 1 := l.isLt
    have b : l'.val < st.f.val + 1 := l'.isLt
    exact Fin.ext (by rw [← cast_val (a := l.val) (by omega), e, cast_val (by omega)])
  · obtain ⟨-, -, -, e1, e2⟩ := hd s
    rw [hlow] at h1
    rw [e1, e2]
    exact unflat_flat hs (((Finset.card_le_card hM).trans (committee_card hs).le).trans (by omega)) h0 h1

/-! ## One plan for a run -/

theorem round_slice {S U V P : Type} {p : _root_.Seed.Setup F S U V P} {τ : Types} (q : Plan p τ) (e : Env p τ)
    (m : Member p τ) (x : Inbox p τ) (s) (h : number m.last ≤ 6) :
    _root_.Seed.Session.round { q with slice := s } e m x = _root_.Seed.Session.round q e m x := by
  unfold _root_.Seed.Session.round
  rcases hl : m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rw [hl] at h <;>
    first | rfl | exact absurd h (by decide)

theorem one_plan : OnePlan := by
  intro H st π m x _
  refine ⟨fun nd h => (round_slice (plan H st nd) _ m _ (planOf H st π m).slice h), fun m' y h e => ?_⟩
  unfold next _root_.Seed.Session.round at e
  rcases hl : m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rw [hl] at h e <;>
    try exact absurd h (by decide)
  · unfold _root_.Seed.Session.echo at e
    dsimp only at e
    split_ifs at e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); rfl
  · unfold _root_.Seed.Session.coin at e
    split_ifs at e <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e) <;> rfl
  · obtain ⟨W, -, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, -⟩ := Prod.mk.inj e; rfl
  · obtain ⟨W, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); rfl
  · obtain ⟨W, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨g, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); rfl
  · cases e

/-! ## Bytes name their values -/

theorem pointList_inj (hs : SetupOk st) {x y : Point (model st) (types st)} (h : pointList x = pointList y) : x = y := by
  rw [← pointOf_pointList hs x, h, pointOf_pointList hs]

theorem pairsList_inj (hs : SetupOk st) {x y : Pairs (model st)} (h : pairsList x = pairsList y) : x = y := by
  rw [← pairsOf_pairsList hs x [], h, pairsOf_pairsList hs]

theorem restBytes_inj (hs : SetupOk st) : ∀ {x y : Option (Point (model st) (types st))}, restBytes x = restBytes y → x = y
  | none, none, _ => rfl
  | none, some y, h => absurd (congrArg List.length (packF_eq_nil h.symm)) (by rw [pointList_length hs]; nofun)
  | some x, none, h => absurd (congrArg List.length (packF_eq_nil h)) (by rw [pointList_length hs]; nofun)
  | some _, some _, h => congrArg some (pointList_inj hs (packF_inj h))

theorem present_flat {α β : Type} (l : List F) (x : F → Option α) (g : F × α → List β) :
    (present l x).flatMap g = l.flatMap fun j => ((x j).map fun a => g (j, a)).getD [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold present at ih ⊢
    rw [List.filterMap_cons, List.flatMap_cons, ← ih]
    cases x a <;> rfl

theorem one_to_one : OneToOne := by
  intro st hs
  refine ⟨fun x y hx hy e => ?_, fun x y hd hx hy e j hj => ?_, fun nd x y e c hc => ?_, fun t u v hd hl e => ?_⟩
  · rcases x with _ | ⟨c, r⟩ <;> rcases y with _ | ⟨c', r'⟩
    · rfl
    · have h := hy _ rfl
      rw [partBytes, partBytes, if_pos h] at e
      have := congrArg List.length e
      rw [List.length_append, h] at this
      exact absurd this (by simp)
    · have h := hx _ rfl
      rw [partBytes, partBytes, if_pos h] at e
      have := congrArg List.length e
      rw [List.length_append, h] at this
      exact absurd this (by simp)
    · have h := hx _ rfl
      have h' := hy _ rfl
      rw [partBytes, partBytes, if_pos h, if_pos h'] at e
      obtain ⟨e1, e2⟩ := List.append_inj e (h.trans h'.symm)
      exact congrArg some (Prod.ext e1 (restBytes_inj hs e2))
  · rw [fileBytes, fileBytes, present_flat, present_flat] at e
    have key := (flat_inj (r := []) (s := []) (fun j _ => ?_) (congrArg (· ++ []) e)).1 j hj
    · have a := hx j
      have b := hy j
      have c := hd j
      rcases hx : x j with _ | ⟨c1, p1⟩ <;> rcases hy : y j with _ | ⟨c2, p2⟩ <;> rw [hx, hy] at c key <;>
        try first | rfl | cases c
      rw [hx] at a; rw [hy] at b
      obtain ⟨e1, e2⟩ := List.append_inj key ((a _ rfl).trans (b _ rfl).symm)
      exact congrArg some (Prod.ext e1 (pairsList_inj hs (packF_inj e2)))
    · have a := hx j
      have b := hy j
      have c := hd j
      rcases hx : x j with _ | ⟨c1, p1⟩ <;> rcases hy : y j with _ | ⟨c2, p2⟩ <;> rw [hx, hy] at c <;>
        try first | rfl | cases c
      rw [hx] at a; rw [hy] at b
      show (c1 ++ packF (pairsList p1)).length = (c2 ++ packF (pairsList p2)).length
      rw [List.length_append, List.length_append, packF_length, packF_length, pairsList_length hs, pairsList_length hs,
        a _ rfl, b _ rfl]
  · have := congrArg (·[c.val]?) (packF_inj e)
    simp only [List.getElem?_take_of_lt hc, ofFn_at'] at this
    exact Option.some.inj this
  · have e := packF_inj e
    unfold leafList others at e
    rw [← hd, ← hl, List.append_assoc, List.append_assoc] at e
    obtain ⟨e1, e⟩ := flat_inj (fun j _ => by rw [mask_length, mask_length]) e
    obtain ⟨e2, e⟩ := flat_inj (fun j _ => by rw [pad_length, pad_length]) e
    have len (w : Table (model st) (Dig × Finset F) (List ℕ)) (j h : F) :
        (vals (padAxes st v ++ maskAxes st v) (w.entry v j h)).length = padLen st.plan (v.val + 1) + 21 := by
      rw [vals, List.map_append, List.length_append]
      exact congrArg₂ (· + ·) (pad_length v _) (mask_length v _)
    have e3 := (flat_inj (r := []) (s := []) (fun j _ => by
      rw [flat_len fun h _ => len t j h, flat_len fun h _ => len u j h]) (congrArg (· ++ []) e)).1
    refine ⟨fun j hj => ⟨mask_inj (e1 j (mem_rising.2 hj)), fun hn => pad_inj (e2 j ?_)⟩, fun j hj h hh => ?_⟩
    · have := mem_rising.2 hj
      rw [← List.take_append_drop st.t.val (rising t.dealers), List.mem_append] at this
      exact this.resolve_left fun k => hn (List.mem_toFinset.2 k)
    · have := (flat_inj (r := []) (s := []) (fun h _ => by rw [len t j h, len u j h])
        (congrArg (· ++ []) (e3 j (mem_rising.2 hj)))).1 h (mem_rising.2 hh)
      rw [vals, vals, List.map_append, List.map_append] at this
      obtain ⟨a, b⟩ := List.append_inj this ((pad_length v _).trans (pad_length v _).symm)
      exact Prod.ext (pad_inj a) (mask_inj b)

theorem bytesOf_length (d : Dig) : (Log.bytesOf d).length = 48 := ofFn_len _

theorem bytesOf_inj {d e : Dig} (h : Log.bytesOf d = Log.bytesOf e) : d = e :=
  funext fun i => Fin.ext (Option.some.inj ((ofFn_at' _ i).symm.trans ((congrArg (·[i.val]?) h).trans (ofFn_at' _ i))))

theorem val_inj {a b : F} (h : a.val = b.val) : a = b := ZMod.val_injective _ h

/-- The bytes of a set within 1 to 128 name its members. -/
theorem setBytes_inj {l m : List ℕ} (hl : ∀ j ∈ l, 1 ≤ j ∧ j ≤ 128) (hm : ∀ j ∈ m, 1 ≤ j ∧ j ≤ 128)
    (h : setBytes l = setBytes m) (j : ℕ) : j ∈ l ↔ j ∈ m := by
  by_cases hj : 1 ≤ j ∧ j ≤ 128
  · have a := (Refine.Seed.Proof.Trees.setBytes_getD l (i := (j - 1) / 8) (by omega)).2 ((j - 1) % 8)
    rw [h, (Refine.Seed.Proof.Trees.setBytes_getD m (i := (j - 1) / 8) (by omega)).2, decide_eq_decide,
      show 8 * ((j - 1) / 8) + (j - 1) % 8 + 1 = j by omega] at a
    exact ⟨fun k => (a.2 ⟨by omega, k⟩).2, fun k => (a.1 ⟨by omega, k⟩).2⟩
  · exact ⟨fun k => absurd (hl j k) hj, fun k => absurd (hm j k) hj⟩

theorem encodings : Encodings := by
  intro st hs
  have hn := hs.2.1
  refine ⟨fun x y L hx hy e => ?_, fun M i d d' _ e => ?_, fun x y e => ?_, fun x y e => ?_,
    fun t u hd hl hc e j hj h hh => ?_, fun H t u h1 h2 h3 h4 e => ?_⟩
  · refine eq_of_present (flat_inj₂ (c := 1 + 1568 + L) (by omega) (fun a ha => ?_) (fun a ha => ?_)
      (fun a ha b hb k => ?_) e)
    · obtain ⟨k1, k2⟩ := hx _ _ (mem_present.1 ha).2
      rw [List.length_cons, List.length_append, k1, k2]; omega
    · obtain ⟨k1, k2⟩ := hy _ _ (mem_present.1 ha).2
      rw [List.length_cons, List.length_append, k1, k2]; omega
    · obtain ⟨k1, k2⟩ := List.cons.inj k
      obtain ⟨k2, k3⟩ := List.append_inj k2 ((hx _ _ (mem_present.1 ha).2).1.trans (hy _ _ (mem_present.1 hb).2).1.symm)
      exact Prod.ext (val_inj k1) (Prod.ext k2 k3)
  · obtain ⟨e1, e2⟩ := flat_inj (fun j _ => by rw [bytesOf_length, bytesOf_length]) e
    have e2 := packF_inj e2
    rw [responses, responses, ← List.flatMap_def, ← List.flatMap_def] at e2
    refine ⟨fun j hj => bytesOf_inj (e1 j hj), fun x hx => ?_⟩
    exact List.ofFn_injective ((flat_inj (r := []) (s := []) (fun j _ => (ofFn_len (n := 36) _).trans
      (ofFn_len (n := 36) _).symm) (congrArg (· ++ []) e2)).1 x hx)
  · refine eq_of_present (flat_inj₂ (c := 49) (by omega) (fun a _ => ?_) (fun a _ => ?_) (fun a _ b _ k => ?_) e)
    · rw [List.length_cons, bytesOf_length]
    · rw [List.length_cons, bytesOf_length]
    · obtain ⟨k1, k2⟩ := List.cons.inj k
      exact Prod.ext (val_inj k1) (bytesOf_inj k2)
  · obtain ⟨e1, e2⟩ := List.append_inj' e (by rw [Refine.Seed.Proof.Trees.setBytes_length,
      Refine.Seed.Proof.Trees.setBytes_length])
    have rng (x : F → Option Dig) : ∀ j ∈ (present (parties st) x).map (·.1.val), 1 ≤ j ∧ j ≤ 128 := fun j hj => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
      have := (mem_parties hs).1 (mem_present.1 ha).1
      omega
    have same (j : F) : (x j).isSome ∧ j ∈ parties st ↔ (y j).isSome ∧ j ∈ parties st := by
      have mem (x : F → Option Dig) : j.val ∈ (present (parties st) x).map (·.1.val) ↔ (x j).isSome ∧ j ∈ parties st := by
        rw [List.mem_map]
        constructor
        · rintro ⟨a, ha, k⟩
          obtain ⟨k1, k2⟩ := mem_present.1 ha
          rw [val_inj k] at k1 k2
          exact ⟨by rw [k2]; rfl, k1⟩
        · rintro ⟨k1, k2⟩
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 k1
          exact ⟨(j, a), mem_present.2 ⟨k2, ha⟩, rfl⟩
      rw [← mem x, ← mem y, setBytes_inj (rng x) (rng y) e2]
    rw [present_flat, present_flat] at e1
    have some_eq : ∀ j ∈ parties st, (x j).isSome = (y j).isSome := fun j hj => Bool.eq_iff_iff.2
      ⟨fun k => ((same j).1 ⟨k, hj⟩).1, fun k => ((same j).2 ⟨k, hj⟩).1⟩
    intro j hj
    have key := (flat_inj (r := []) (s := []) (fun j hj => ?_) (congrArg (· ++ []) e1)).1 j hj
    · have c := some_eq j hj
      rcases hx : x j with _ | a <;> rcases hy : y j with _ | b <;> rw [hx, hy] at c key <;> try first | rfl | cases c
      exact congrArg some (bytesOf_inj key)
    · have c := some_eq j hj
      rcases hx : x j with _ | a <;> rcases hy : y j with _ | b <;> rw [hx, hy] at c <;>
        first | rfl | exact (bytesOf_length _).trans (bytesOf_length _).symm | cases c
  · have ho : others u = others t := by rw [others, others, hd]
    unfold capsuleBytes at e
    rw [ho, ← hl] at e
    have len (j) (hj : j ∈ rising (others t)) (h) (hh : h ∈ rising t.listed) :
        ((t.capsule j h).getD []).length = 1568 ∧ ((u.capsule j h).getD []).length = 1568 := by
      obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hc j (mem_rising.1 hj) h (mem_rising.1 hh)
      rw [ha, hb]; exact ⟨ha', hb'⟩
    have e1 := (flat_inj (r := []) (s := []) (fun j hj => by
      rw [flat_len fun h hh => (len j hj h hh).1, flat_len fun h hh => (len j hj h hh).2]) (congrArg (· ++ []) e)).1 j
      (mem_rising.2 hj)
    have e2 := (flat_inj (r := []) (s := []) (fun h hh => ((len j (mem_rising.2 hj) h hh).1).trans
      (len j (mem_rising.2 hj) h hh).2.symm) (congrArg (· ++ []) e1)).1 h (mem_rising.2 hh)
    obtain ⟨⟨a, ha, -⟩, b, hb, -⟩ := hc j hj h hh
    rw [ha, hb] at e2 ⊢
    exact congrArg some e2
  · have sets {M N : Finset F} (hM : M ⊆ (model st).committee ()) (hN : N ⊆ (model st).committee ())
        (e : setOfPoints M = setOfPoints N) : M = N := by
      have rng {M : Finset F} (hM : M ⊆ (model st).committee ()) : ∀ j ∈ (rising M).map ZMod.val, 1 ≤ j ∧ j ≤ 128 :=
        fun j hj => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
          have := (mem_committee hs).1 (hM (mem_rising.1 ha))
          omega
      ext j
      have := setBytes_inj (rng hM) (rng hN) e j.val
      rwa [List.mem_map_of_injective (ZMod.val_injective _), List.mem_map_of_injective (ZMod.val_injective _),
        mem_rising, mem_rising] at this
    have sl (M : Finset F) : (setOfPoints M).length = 16 := Refine.Seed.Proof.Trees.setBytes_length _
    unfold headBytes at e
    obtain ⟨e, e6⟩ := List.append_inj' e (by rw [bytesOf_length, bytesOf_length])
    obtain ⟨e, e5⟩ := List.append_inj' e (by
      rw [packF_length, packF_length, ofFn_len (n := 246) t.coin, ofFn_len (n := 246) u.coin])
    obtain ⟨e, e4⟩ := List.append_inj' e (by rw [sl, sl])
    obtain ⟨e, e3⟩ := List.append_inj' e (by rw [sl, sl])
    exact ⟨bytesOf_inj (List.append_cancel_left e), sets h1 h2 e3, sets h3 h4 e4, List.ofFn_injective (packF_inj e5),
      bytesOf_inj e6⟩

/-! ## An honest post reads back -/

theorem getD_nat {l : List ℕ} {i x : ℕ} (h : l[i]? = some x) : l.getD i 0 = x := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

theorem digIn_of {b : List ℕ} {a : ℕ} {d : Dig} (h : ∀ i : Fin 48, b[a + i.val]? = some (d i).val) : digIn b a = d :=
  funext fun i => Fin.ext (by
    show (b.getD (a + i.val) 0) % 256 = _
    rw [getD_nat (h i), Nat.mod_eq_of_lt (d i).isLt])

theorem keyIn_of {b : List ℕ} {a : ℕ} {d : Key} (h : ∀ i : Fin 32, b[a + i.val]? = some (d i).val) : keyIn b a = d :=
  funext fun i => Fin.ext (by
    show (b.getD (a + i.val) 0) % 256 = _
    rw [getD_nat (h i), Nat.mod_eq_of_lt (d i).isLt])

theorem restOf_restBytes (hs : SetupOk st) : ∀ r : Option (Point (model st) (types st)), restOf st (restBytes r) = some r
  | none => if_pos rfl
  | some y => by
    have e : restBytes (some y) = packF (pointList y) := rfl
    rw [restOf, e, if_neg fun k => absurd (congrArg List.length (packF_eq_nil k)) (by rw [pointList_length hs]; nofun),
      unpackF_packF _ (pointList_length hs y), Option.map_some, pointOf_pointList hs]

theorem partOf_partBytes (hs : SetupOk st) (P : Prop) {c : List ℕ} (hc : c.length = 1568) (r) :
    partOf st P (partBytes (some (c, r))) = (c, r) := by
  rw [partBytes, if_pos hc, partOf, if_pos (by rw [List.length_append]; omega), List.drop_left' hc, restOf_restBytes hs,
    List.take_left' hc]

theorem rest_short (hs : SetupOk st) (r : Option (Point (model st) (types st))) : (restBytes r).length < 2 ^ 32 := by
  rcases r with _ | y
  · exact Nat.two_pow_pos 32
  · show (packF (pointList y)).length < _
    have := Refine.Seed.Proof.Trees.padAt_le st.plan hs.2.2.2.2 _ le_rfl
    obtain ⟨-, -, -, -, -, h1, h2, -⟩ := id hs
    rw [packF_length, pointList_length hs, packedLen, dealtLen, pairsLen, maskAt]
    unfold rowsOf at this ⊢
    omega

/-- The answers in turn are read back. -/
theorem answerTo_flat (j : F) : ∀ (l : List (F × Key × List ℕ)) (pre : List ℕ), (∀ y ∈ l, y.2.2.length < 2 ^ 32) →
    answerTo (pre ++ l.flatMap fun y => y.1.val :: (keyBytes y.2.1 ++ Log.frame y.2.2)) j.val pre.length =
      (l.find? (·.1 = j)).map (·.2)
  | [], pre, _ => by
    rw [answerTo, if_neg (by simp)]; rfl
  | (i, k, x) :: l, pre, h => by
    have hx : x.length < 2 ^ 32 := h _ List.mem_cons_self
    have ih := answerTo_flat j l (pre ++ i.val :: (keyBytes k ++ Log.frame x)) fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.flatMap_cons]
    rw [List.append_assoc] at ih
    generalize (l.flatMap fun y => y.1.val :: (keyBytes y.2.1 ++ Log.frame y.2.2)) = R at ih ⊢
    have kl : (keyBytes k).length = 32 := ofFn_len _
    have fl : (Log.frame x).length = 4 + x.length := by rw [Log.frame, List.length_append]; rfl
    generalize hb : pre ++ (i.val :: (keyBytes k ++ Log.frame x) ++ R) = b at ih ⊢
    have at0 (n : ℕ) : b[pre.length + n]? = (i.val :: (keyBytes k ++ (Log.frame x ++ R)))[n]? := by
      rw [← hb, after rfl, List.cons_append, List.append_assoc]
    have at33 (n : ℕ) : b[pre.length + 33 + n]? = (Log.frame x ++ R)[n]? := by
      rw [Nat.add_assoc, at0, show 33 + n = 32 + n + 1 by omega, List.getElem?_cons_succ, after kl]
    have len : Log.lengthAt b (pre.length + 33) = x.length := by
      rw [Log.lengthAt, getD_nat (at33 0), getD_nat (at33 1), getD_nat (at33 2), getD_nat (at33 3)]
      omega
    have bl : b.length = pre.length + 37 + x.length + R.length := by
      rw [← hb]; simp only [List.length_append, List.length_cons, kl, fl]; omega
    have pl : (pre ++ i.val :: (keyBytes k ++ Log.frame x)).length = pre.length + 37 + x.length := by
      simp only [List.length_append, List.length_cons, kl, fl]; omega
    rw [answerTo, len, if_pos (by omega), show b.getD pre.length 0 = i.val from getD_nat (at0 0), List.find?_cons]
    by_cases e : i = j
    · rw [if_pos (congrArg ZMod.val e), decide_eq_true e, keyIn_of (d := k) fun n => by
        rw [Nat.add_assoc, at0, Nat.add_comm 1, List.getElem?_cons_succ]; exact ofFn_at _ _ n]
      have : b.drop (pre.length + 37) = x ++ R := by
        rw [← hb, show pre ++ (i.val :: (keyBytes k ++ Log.frame x) ++ R) =
          (pre ++ i.val :: (keyBytes k ++ (Log.frame x).take 4)) ++ (x ++ R) by simp [Log.frame]]
        exact List.drop_left' (by simp only [List.length_append, List.length_cons, kl, List.length_take, fl]; omega)
      rw [this, List.take_left]; rfl
    · rw [if_neg fun k => e (val_inj k), decide_eq_false e, ← pl, ih]

theorem find_present {α : Type} (x : F → Option α) (j : F) : ∀ l : List F,
    (present l x).find? (·.1 = j) = if j ∈ l then (x j).map (j, ·) else none
  | [] => rfl
  | a :: l => by
    have ih := find_present x j l
    unfold present at ih ⊢
    rw [List.filterMap_cons]
    by_cases e : a = j
    · subst e
      cases h : x a <;> simp [h] at ih ⊢
      exact ih
    · cases h : x a <;> simp [ih, e, Ne.symm e]

theorem present_rising {α : Type} (hs : SetupOk st) (x : F → Option α) :
    present (parties st) x = present (rising (dom (p := model st) () x)) x := by
  rw [← present_parties hs, present_fst]
  unfold present
  rw [List.filterMap_filter]
  exact List.filterMap_congr fun j _ => by cases x j <;> rfl

theorem digestsOf_map (hs : SetupOk st) (H : Calls) (g : F → List ℕ) (h : ∀ j ∉ (model st).committee (), g j = []) :
    digestsOf H st (((parties st).map g).map H.part) = fun j => H.part (g j) := funext fun j => by
  unfold digestsOf
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, parties_getElem? hs ‹_›]; rfl
  · rw [h j fun k => ‹j ∉ _› ((mem_parties hs).2 ((mem_committee hs).1 k))]

theorem width_pos (hs : SetupOk st) {nd : ℕ} (h : st.t.val ≤ nd) : 0 < width st nd := by
  obtain ⟨h4, hn, hf, ht, h1, -⟩ := hs
  refine Nat.div_pos ?_ (Nat.succ_pos _)
  have : 1 ≤ 21 * nd * rowsOf st.plan := Nat.mul_pos (by omega) (by unfold rowsOf; omega)
  unfold entriesLen
  omega

/-- A slice that is zero beyond the columns in use reads back. -/
theorem slice_back (hs : SetupOk st) {nd : ℕ} (h : st.t.val ≤ nd) (hn : nd ≤ 3329) : ∀ z : Option (Columns st → F),
    (∀ y ∈ z, ∀ c, width st nd ≤ c.val → y c = 0) → (unpackF (sliceBytes nd z) (width st nd)).map (columns st) = z
  | none, _ => congrArg _ (unpackF_nil (width_pos hs h))
  | some y, hy => by
    have e : sliceBytes nd (some y) = packF ((List.ofFn y).take (width st nd)) := rfl
    have hl : ((List.ofFn y).take (width st nd)).length = width st nd :=
      List.length_take_of_le (by rw [ofFn_len]; exact width_mono hn)
    rw [e, unpackF_packF _ hl, Option.map_some]
    refine congrArg some (funext fun c => ?_)
    by_cases hc : c.val < width st nd
    · exact getD_of (by rw [List.getElem?_take_of_lt hc, ofFn_at'])
    · exact (List.getD_eq_default _ _ (by omega)).trans (hy y rfl c (by omega)).symm

theorem parts_none {S U V P : Type} {p : _root_.Seed.Setup F S U V P} {τ : Types} (q : Plan p τ) {e : Env p τ}
    {m : Member p τ} {j : F} (h : j ∉ members e m) : _root_.Seed.Session.parts q e m j = none :=
  if_neg fun k => h ((@Finset.mem_erase _ (_) ..).1 k).2

theorem parts_some {S U V P : Type} {p : _root_.Seed.Setup F S U V P} {τ : Types} (q : Plan p τ) {e : Env p τ}
    {m : Member p τ} {j : F} (h : j ∈ members e m) (hn : j ≠ e.me) {z} (hz : m.joins j = some z) :
    ∃ w, _root_.Seed.Session.parts q e m j = some ((q.kem.encaps z.1 (e.dealCoins (runOf q e m) j)).1, w) := by
  rw [_root_.Seed.Session.parts, if_pos ((@Finset.mem_erase _ (_) ..).2 ⟨hn, h⟩), _root_.Seed.Session.capsule, hz]
  exact ⟨_, rfl⟩

variable {H : Calls} {π : Process} {r : Member (model st) (types st)} {i : F} {a : Dig} {s : List ℕ}
  {pt : Option (List ℕ)} {ps : List Dig}

theorem read_deal (hl : r.last = some .deal) (hp : ps.length = st.n.val) {M} (hM : members (env H st π) r = M)
    (d : Dealing (F := F) (types st)) (h1 : digestsOf H st ps = d.1) (h2 : ∀ x ∉ 0 :: following st.f.val M i, d.2 x = 0) :
    bodyOf H st π r i ⟨a, ps, packF (responses M i d).flatten, s, pt, false⟩ =
      some (.deal d, pt.map (partOf st ((π.me : F) ∈ 0 :: following st.f.val M i)), none) := by
  have e : (responses M i d).flatten = (0 :: following st.f.val M i).flatMap fun x => List.ofFn (n := 36) (d.2 x) := by
    rw [responses, List.flatMap_def]
  have c : ∀ x ∈ 0 :: following st.f.val M i, (List.ofFn (n := 36) (d.2 x)).length = 36 := fun _ _ => ofFn_len _
  unfold bodyOf
  rw [hl]
  dsimp only
  rw [if_pos hp, hM, unpackF_packF _ (by rw [e, flat_len c, List.length_cons, following, List.length_map, List.length_range,
    Nat.mul_comm]), Option.map_some, h1]
  refine congrArg (fun y => some (Body.deal (d.1, y), _, _)) (funext fun x => funext fun k => ?_)
  split
  · have hx := List.idxOf_lt_length_of_mem ‹x ∈ _›
    have := chunk_at c [] hx (show k.val < 36 from k.isLt)
    rw [List.append_nil, List.getElem_idxOf] at this
    exact getD_of (e ▸ this.trans (ofFn_at' (n := 36) _ k))
  · exact (congrFun (h2 x ‹_›) k).symm

theorem read_join (hl : r.last = some .join) {ek vk : List ℕ} (h1 : ek.length = 1568) (h2 : H.kemValid ek)
    (h3 : vk.length = if st.plan.count.val = 0 then 2592 else 5184) :
    bodyOf H st π r i ⟨a, ps, ek ++ vk, s, pt, false⟩ = some (.join ek vk, none, none) := by
  unfold bodyOf
  rw [hl]
  dsimp only
  rw [List.take_left' h1, List.drop_left' h1, if_pos ⟨by rw [List.length_append, h1, h3], h2⟩]

theorem read_state (hl : r.last = some .state) {π₀ m} (hM : members (env H st π) r = members (env H st π₀) m)
    (x : F → Option (Bool × Dig)) (hx : ∀ j ∉ members (env H st π₀) m, x j = none) :
    bodyOf H st π r i ⟨a, ps, bodyBytes H st π₀ m (.state x), s, pt, false⟩ = some (.state x, none, none) := by
  obtain ⟨g, eb, hg⟩ : ∃ g, bodyBytes H st π₀ m (.state x) = (rising (members (env H st π₀) m)).flatMap g ∧
      ∀ j, g j = match x j with
        | some (b, id) => (if b then 1 else 2) :: Log.bytesOf id
        | none => 0 :: List.replicate 48 0 := ⟨_, rfl, fun j => by dsimp only; rcases x j with _ | ⟨b, d⟩ <;> rfl⟩
  rw [eb]
  generalize members (env H st π₀) m = M at hM hx
  have c : ∀ j ∈ rising M, (g j).length = 49 := fun j _ => by
    rw [hg]; split
    · rw [List.length_cons, bytesOf_length]
    · rfl
  unfold bodyOf
  rw [hl]
  dsimp only
  rw [hM]
  refine congrArg (fun y => some (Body.state y, _, _)) (funext fun j => ?_)
  by_cases hj : j ∈ M
  · have hk := List.idxOf_lt_length_of_mem (mem_rising.2 hj)
    have at' {n : ℕ} (hn : n < 49) : ((rising M).flatMap g)[49 * (rising M).idxOf j + n]? = (g j)[n]? := by
      have := chunk_at c [] hk hn
      rwa [List.append_nil, List.getElem_idxOf] at this
    have g0 : ((rising M).flatMap g)[49 * (rising M).idxOf j]? = (g j)[0]? := by
      have := at' (n := 0) (by omega)
      rwa [Nat.add_zero] at this
    have := hg j
    rcases e : x j with _ | ⟨b, d⟩ <;> rw [e] at this
    · rw [getD_nat (g0.trans (congrArg (·[0]?) this)), if_neg (by simp)]
    · dsimp only at this
      rw [this] at g0 at'
      rw [getD_nat g0, if_pos ⟨by rw [flat_len c, rising_length], hj, by cases b <;> simp⟩,
        digIn_of (d := d) fun n => by
          rw [Nat.add_assoc, at' (by omega), Nat.add_comm 1, List.getElem?_cons_succ]; exact ofFn_at' _ n]
      cases b <;> rfl
  · rw [if_neg fun k => hj k.2.1, hx j hj]

theorem read_answer (hs : SetupOk st) (hl : r.last = some .answer)
    (x : F → Option (Key × Option (Point (model st) (types st)))) (hx : ∀ j ∉ (model st).committee (), x j = none) :
    bodyOf H st π r i ⟨a, ps, (present (parties st) x).flatMap fun y =>
      y.1.val :: (keyBytes y.2.1 ++ Log.frame (restBytes y.2.2)), s, pt, false⟩ = some (.answer x, none, none) := by
  unfold bodyOf
  rw [hl]
  dsimp only
  refine congrArg (fun y => some (Body.answer y, _, _)) (funext fun j => ?_)
  have := answerTo_flat j ((present (parties st) x).map fun y => (y.1, y.2.1, restBytes y.2.2)) [] fun y hy => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    exact rest_short hs _
  rw [List.nil_append, List.flatMap_map, List.find?_map] at this
  refine (congrArg (Option.bind · _) this).trans ?_
  refine (congrArg (fun y => ((Option.map _ y).map _).bind _) (find_present x j _)).trans ?_
  split
  · rcases x j with _ | ⟨k, y⟩
    · rfl
    · show (restOf st (restBytes y)).map _ = _
      rw [restOf_restBytes hs]; rfl
  · exact (hx j fun k => ‹j ∉ _› ((mem_parties hs).2 ((mem_committee hs).1 k))).symm

theorem read_coin (hl : r.last = some .coin) (x : Option (Fin 246 → F)) :
    bodyOf H st π r i ⟨a, ps, (x.map fun y => packF (List.ofFn y)).getD [], s, pt, false⟩ = some (.coin x, none, none) := by
  unfold bodyOf
  rw [hl]
  dsimp only
  refine congrArg (fun y => some (Body.coin y, _, _)) ?_
  rcases x with _ | y
  · exact congrArg _ (unpackF_nil (n := 246) (by omega))
  · rw [Option.map_some, Option.getD_some, unpackF_packF _ (ofFn_len y), Option.map_some]
    exact congrArg some (funext fun c => getD_of (ofFn_at' y c))

theorem read_show (hl : r.last = some .show) (d : Dig) :
    bodyOf H st π r i ⟨a, ps, Log.bytesOf d, s, pt, false⟩ = some (.show d, none, none) := by
  unfold bodyOf
  rw [hl]
  exact congrArg (fun y => some (Body.show y, _, _)) (digIn_of fun n => by
    rw [Nat.zero_add]; exact ofFn_at' (fun i => (d i).val) n)

theorem missing_sub {j : F} (h : j ∈ missing (env H st π) r) : j ∈ (model st).committee () := by
  unfold missing at h
  exact (@Finset.mem_sdiff _ (_) ..).1 h |>.1

theorem read_file (hs : SetupOk st) (hl : r.last = some .file) (x : File (model st) (types st))
    (hx : (∀ j, x j = none) ∨ missing (env H st π) r ≠ ∅ ∧ (∀ j, (x j).isSome ↔ j ∈ missing (env H st π) r) ∧
      ∀ j, ∀ y ∈ x j, y.1.length = 1568) :
    bodyOf H st π r i ⟨a, [], fileBytes x, s, pt, false⟩ = some (.file x, none, none) := by
  unfold bodyOf
  rw [hl]
  dsimp only
  rcases hx with hx | ⟨h0, h1, h2⟩
  · obtain rfl : x = fun _ => none := funext hx
    rw [if_pos ⟨rfl, by rw [fileBytes, present_flat]; simp⟩]
  have hd : dom (p := model st) () x = missing (env H st π) r := by
    ext j
    rw [dom, Finset.mem_filter, h1]
    exact ⟨And.right, fun k => ⟨missing_sub k, k⟩⟩
  rw [fileBytes, present_rising hs, hd, present_flat]
  generalize missing (env H st π) r = M at h0 h1 ⊢
  generalize hg : (fun j => ((x j).map fun a => (j, a).2.1 ++ packF (pairsList (j, a).2.2)).getD []) = g
  have gj : ∀ j ∈ M, ∃ y, x j = some y ∧ y.1.length = 1568 ∧ g j = y.1 ++ packF (pairsList y.2) := fun j hj => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((h1 j).2 hj)
    exact ⟨y, hy, h2 j y hy, by rw [← hg]; dsimp only; rw [hy]; rfl⟩
  have c : ∀ j ∈ rising M, (g j).length = 1568 + packedLen (pairsLen st.plan) := fun j hj => by
    obtain ⟨y, -, hy, e⟩ := gj j (mem_rising.1 hj)
    rw [e, List.length_append, hy, packF_length, pairsList_length hs]
  have bl := flat_len c
  rw [rising_length] at bl
  have chunk {k : ℕ} (hk : k < (rising M).length) : ∃ y, x (rising M)[k] = some y ∧
      (((rising M).flatMap g).drop ((1568 + packedLen (pairsLen st.plan)) * k)).take 1568 = y.1 ∧
      unpackF ((((rising M).flatMap g).drop ((1568 + packedLen (pairsLen st.plan)) * k + 1568)).take
        (1568 + packedLen (pairsLen st.plan) - 1568)) (pairsLen st.plan) = some (pairsList y.2) := by
    obtain ⟨y, hy, hc, e⟩ := gj _ (mem_rising.1 (List.getElem_mem hk))
    have := chunk_drop c [] hk
    rw [List.append_nil, e, List.append_assoc] at this
    refine ⟨y, hy, by rw [this, List.take_left' hc], ?_⟩
    rw [← List.drop_drop, this, List.drop_left' hc, List.take_left' (by rw [packF_length, pairsList_length hs]; omega),
      unpackF_packF _ (pairsList_length hs _)]
  have pos := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
  rw [if_neg fun k => by
      rw [k.2] at bl
      exact absurd bl.symm (Nat.mul_pos (by omega) pos).ne',
    if_pos ⟨rfl, bl, fun k hk => by
      obtain ⟨y, -, -, e⟩ := chunk (k := k) (by rwa [rising_length])
      rw [e]; rfl⟩]
  refine congrArg (fun y => some (Body.file y, _, _)) (funext fun j => ?_)
  split
  · obtain ⟨y, hy, e1, e2⟩ := chunk (List.idxOf_lt_length_of_mem (mem_rising.2 ‹j ∈ M›))
    rw [List.getElem_idxOf] at hy
    rw [e1, e2, hy, Option.getD_some, ← List.append_nil (pairsList _), pairsOf_pairsList hs]
  · exact (Option.not_isSome_iff_eq_none.1 fun k => ‹j ∉ M› ((h1 j).1 k)).symm

theorem read_spread (hs : SetupOk st) (hl : r.last = some .spread) (h : st.t.val ≤ (dealers (env H st π) r).card)
    {sl : F → Option (Columns st → F)} (h0 : ∀ j ∉ (model st).committee (), sl j = none)
    (h1 : ∀ j, ∀ y ∈ sl j, ∀ c, width st (dealers (env H st π) r).card ≤ c.val → y c = 0) {y : Shown (model st)}
    (hy : ∀ i, i.2.1 ∉ missing (env H st π) r → y i = 0) (hm : (π.me : F) ∈ parties st) (hv : (π.me : F).val = π.me)
    {parts} (hp : parts = (parties st).map fun j => sliceBytes (dealers (env H st π) r).card (sl j)) :
    bodyOf H st π r i ⟨a, parts.map H.part, packF (shownList (missing (env H st π) r) y), s, parts[π.me - 1]?, false⟩ =
      some (.spread (some (fun j => H.part (sliceBytes (dealers (env H st π) r).card (sl j)), y)), none, sl π.me) := by
  have hn := hs.2.1
  have le : (dealers (env H st π) r).card ≤ 3329 :=
    ((Finset.card_le_card (Finset.filter_subset ..)).trans (committee_card hs).le).trans (by omega)
  unfold bodyOf
  rw [hl]
  dsimp only
  rw [if_neg fun k => by
      have := congrArg List.length k.1
      rw [hp, List.length_map, List.length_map, parties_length] at this
      exact absurd this (by have := hs.1; simp; omega),
    unpackF_packF _ (shownList_length hs _ _), Option.map_some, Option.getD_some, shownFrom_shownList hs hy, hp,
    digestsOf_map hs H _ fun j hj => by rw [h0 j hj]; rfl, List.getElem?_map, ← hv, parties_getElem? hs hm,
    Option.map_some, Option.bind_some, slice_back hs h le _ (h1 _), hv]

open _root_.Seed.Session (settle plain fileOf Whole) in
/-- The post of the step that fixes the dealers reads back. -/
theorem settle_back (hs : SetupOk st) (L : Laws H) {π' id} (hr : Ready H st π id) {q m m' y}
    (hq : q.kem = (plan H st 0).kem) (hk : q.longKey = (plan H st 0).longKey)
    (e : settle q (env H st π) m = some (m', y)) (h1 : r.last = m'.last) (h3 : r.counted = m'.counted) :
    partsBytes H st π m' y = [] ∧ (∀ j, y.2.2.1 j = none ∧ y.2.2.2 j = none) ∧
    bodyOf H st π' r i ⟨a, [], bodyBytes H st π m' y.2.1, s, pt, false⟩ = some (y.2.1, none, none) := by
  unfold settle plain at e
  dsimp only at e
  split_ifs at e with k1 k2 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e) <;>
    refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
  · unfold bodyOf
    rw [h1]
    exact if_pos ⟨rfl, rfl⟩
  refine read_file hs h1 _ ?_
  replace h3 : r.counted = ({ m with counted := _ } : Member (model st) (types st)).counted := h3
  generalize ({ m with counted := _ } : Member (model st) (types st)) = m at k2 h3 ⊢
  have hM : missing (env H st π') r = missing (env H st π) m := by
    unfold missing dealers
    rw [h3]
  rw [hM]
  unfold fileOf
  by_cases w : Whole (env H st π) m
  · refine .inr ⟨k2, fun j => ?_, fun j y hy => ?_⟩
    · split
      · exact ⟨fun _ => ‹_ ∧ _›.1, fun _ => rfl⟩
      · exact ⟨nofun, fun k => absurd (And.intro k w) ‹_›⟩
    · obtain ⟨k, hy⟩ := Option.ite_none_right_eq_some.1 hy
      obtain rfl := Option.some.inj hy
      obtain ⟨a1, a2⟩ := (mem_committee hs).1 (missing_sub k.1)
      obtain ⟨-, -, -, b1, b2, -⟩ := hr
      have hn := hs.2.1
      dsimp only
      rw [hq, hk]
      refine L.2.1 _ _ ?_
      show H.kemValid ((st.encapsulation.val.map fun k => Rust.nats k.val).getD (j.val % 256 - 1) [])
      have : j.val % 256 - 1 < st.encapsulation.val.length := by
        rw [show st.encapsulation.val.length = st.n.val from b1]; omega
      rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
      exact b2 _ (List.getElem_mem this)
  · exact .inl fun j => if_neg fun k => w k.2

open _root_.Seed.Session (answer echo coin receive parts dealing slices shownOf Whole) in
theorem reads_back : ReadsBack := by
  intro H st π π' ι ι' m x m' y r a s L hr hr' hk hm e hrr h1 h2 h3
  have hs := hr.2.1
  have hn := hs.2.1
  have I' := Reached.inv (Reached.step x hm e)
  have hM : members (env H st π') r = members (env H st π) m' := congrArg (dom (p := model st) ()) h2
  have hD : dealers (env H st π') r = dealers (env H st π) m' := congrArg (dom (p := model st) ()) h3
  have hX : missing (env H st π') r = missing (env H st π) m' := by unfold missing; rw [hD]
  obtain ⟨-, -, -, -, -, p1, p2, -⟩ := id hr
  obtain ⟨-, -, -, -, -, q1, q2, -⟩ := id hr'
  have hv : (π'.me : F).val = π'.me := cast_val (by omega)
  have hp : (π'.me : F) ∈ parties st := (mem_parties hs).2 (by rw [hv]; omega)
  have out {j : F} (hj : j ∉ (model st).committee ()) : j ∉ members (env H st π) m' := fun k => hj (Finset.mem_filter.1 k).1
  have plain {y : Post (model st) (types st)} (k : partsBytes H st π m' y = [] ∧ (∀ j, y.2.2.1 j = none ∧ y.2.2.2 j = none) ∧
      bodyOf H st π' r π.me ⟨a, [], bodyBytes H st π m' y.2.1, s, none, false⟩ = some (y.2.1, none, none)) :
      let parts := partsBytes H st π m' y
      ∃ z ∈ bodyOf H st π' r π.me ⟨a, parts.map H.part, bodyBytes H st π m' y.2.1, s, parts[π'.me - 1]?, false⟩,
        z.1 = y.2.1 ∧ z.2.2 = y.2.2.2 π'.me ∧
        (π'.me ≠ π.me → (π'.me : F) ∈ members (env H st π) m' → z.2.1 = y.2.2.1 π'.me) := by
    rw [k.1]
    exact ⟨_, k.2.2, rfl, (k.2.1 _).2.symm, fun _ _ => (k.2.1 _).1.symm⟩
  unfold next _root_.Seed.Session.round at e
  rcases hl : m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rw [hl] at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine plain ⟨rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
    have c := L.1 (env H st π).seed
    have v : (env H st π).vk.length = if st.plan.count.val = 0 then 2592 else 5184 := by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hk
      show (((phaseKeys H st π).map (·.2)).getD []).length = _
      rw [hz]
      obtain ⟨b, hb, hz⟩ := Option.bind_eq_some_iff.1 hz
      split_ifs at hz ⊢
      · exact Option.some.inj hz ▸ L.2.2.1 _ _ hb
      · obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hz
        exact List.length_append.trans (congrArg₂ (· + ·) (L.2.2.1 _ _ hb) (L.2.2.1 _ _ hb'))
    exact read_join h1 c.1 c.2 v
  · obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e)
    rw [e1] at e2
    subst e2
    have l : m'.last = some .deal := by rw [← e1]
    refine ⟨_, read_deal (h1.trans l) (by rw [List.length_map]; exact (List.length_map _).trans parties_length) hM _
      (digestsOf_map hs H _ fun j hj => ?_) fun j hj => if_neg fun k => hj ?_, rfl, rfl, fun k1 k2 => ?_⟩
    · show partBytes (parts _ _ _ j) = []
      rw [parts_none _ (out hj)]; rfl
    · rcases (@Finset.mem_insert _ (_) ..).1 k with k | k
      · exact k ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_toFinset.1 k)
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 k2).2
      have ne : (π'.me : F) ≠ π.me := fun k => k1 (by rw [← hv, k, cast_val (by omega)])
      obtain ⟨w, ep⟩ := parts_some (planOf H st π m) k2 ne hz
      show (((parties st).map fun j => partBytes (parts _ _ _ j))[π'.me - 1]?).map _ = parts _ _ _ _
      rw [List.getElem?_map, ← hv, parties_getElem? hs hp, hv, Option.map_some, Option.map_some, ep]
      exact congrArg some (partOf_partBytes hs _ (L.2.1 _ _ (I'.joined _ _ hz).2.2.1) w)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine plain ⟨rfl, fun _ => ⟨rfl, rfl⟩, read_state h1 hM _ fun j hj => ?_⟩
    have : receive (planOf H st π m) (env H st π) m (inboxOf H st π m x) j = none := by
      unfold receive
      split
      · exact if_pos hj
      · rfl
    rw [this]; rfl
  · unfold answer at e
    dsimp only at e
    split_ifs at e
    · exact plain (settle_back hs L hr rfl rfl e h1 h3)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine plain ⟨rfl, fun _ => ⟨rfl, rfl⟩, read_answer hs h1 _ fun j hj => ?_⟩
    exact (@ite_eq_right_iff _ _ (_) ..).2 fun _ => congrArg (Option.map _) (parts_none _ (out hj))
  · exact plain (settle_back hs L hr rfl rfl e h1 h3)
  · unfold echo at e
    dsimp only at e
    split_ifs at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine plain ⟨rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
    unfold bodyOf
    rw [h1]
    exact if_pos ⟨rfl, rfl⟩
  · obtain ⟨-, e⟩ := Option.ite_none_left_eq_some.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact plain ⟨rfl, fun _ => ⟨rfl, rfl⟩, read_coin h1 _⟩
  · obtain ⟨W, -, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    by_cases w : Whole (env H st π) m
    · simp only [if_pos w]
      have hD' : dealers (env H st π') r = dealers (env H st π) m := hD
      have hX' : missing (env H st π') r = missing (env H st π) m := hX
      have := read_spread (i := π.me) (a := a) (s := s) (π := π') hs h1 (hD ▸ I'.dealt (show 5 ≤ 8 by omega))
        (sl := slices (planOf H st π m) (env H st π) m (W 0)) (fun j hj => if_neg (out hj)) (fun j z hz c hc => ?_)
        (y := shownOf (planOf H st π m) (env H st π) m (W 0)) (fun i hi => if_neg (hX' ▸ hi)) hp hv rfl
      · rw [hD', hX'] at this
        exact ⟨_, this, rfl, rfl, fun _ _ => rfl⟩
      · obtain ⟨-, hz⟩ := Option.ite_none_right_eq_some.1 hz
        obtain rfl := Option.some.inj hz
        rw [hD'] at hc
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        show _ * (ite (c.val < width st (dealers (env H st π) m).card) _ (0 : Entries (model st) →ₗ[F] F)) _ = 0
        rw [if_neg (by omega), LinearMap.zero_apply, mul_zero]
    · simp only [if_neg w]
      refine plain ⟨rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
      unfold bodyOf
      rw [h1]
      exact if_pos ⟨rfl, rfl⟩
  · obtain ⟨W, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine plain ⟨rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
    unfold bodyOf
    rw [h1]
    dsimp only
    rw [hD]
    refine congrArg (fun y => some (Body.gather y, _, _)) (slice_back hs (I'.dealt (show 5 ≤ 9 by omega))
      (((Finset.card_le_card (Finset.filter_subset ..)).trans (committee_card hs).le).trans (by omega)) _ fun z hz c hc => ?_)
    obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.1 hV
    exact List.getD_eq_default _ _ (by rw [(decode_sound hU).1]; exact hc)
  · obtain ⟨W, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨g, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact plain ⟨rfl, fun _ => ⟨rfl, rfl⟩, read_show h1 _⟩
  · cases e

end Params

theorem plan_fits : PlanFits := Params.plan_fits

theorem one_plan : OnePlan := Params.one_plan

theorem one_to_one : OneToOne := Params.one_to_one

theorem encodings : Encodings := Params.encodings

theorem reads_back : ReadsBack := Params.reads_back

end Refine.Seed.Session.Proof
