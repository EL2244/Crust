import Refine.Seed.Proof.Batch.Inv
import Refine.Seed.Proof.Session.Params

/-! # Reading back the bytes of parts, bodies and slices -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

open _root_.Seed.Phase (Point Part)

theorem unpackF_packF' {l : List F} {n : ℕ} (h : l.length = n) : unpackF (packF l) n = some l := by
  subst h; exact unpackF_packF l
variable {st : setup.Setup}

/-! ## Lengths -/

theorem yield_pos (a : ℕ) : 1 ≤ yield st a := le_max_left _ _

theorem len_le (κ : Bool) (a : ℕ) : len st κ a ≤ keys st * 8268 := by
  unfold len
  have hy := yield_pos (st := st) a
  generalize yield st a = y at hy
  have hc : keys st * (if κ then 8224 else 8268) ≤ keys st * 8268 := Nat.mul_le_mul_left _ (by split <;> omega)
  generalize keys st * (if κ then 8224 else 8268) = K at hc
  have : (K + y - 1) / y < K + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : K ≤ K * y := Nat.le_mul_of_pos_right _ hy
    rw [Nat.add_mul, Nat.one_mul]; omega
  omega

/-! ## Points -/

theorem pointList_pointOf {n : ℕ} (hn : n ≤ keys st * 8268 + 1) {l : List F} (hl : l.length = n + 36) :
    pointList n (pointOf st n l) = l := by
  unfold pointList pointOf
  conv_rhs => rw [← List.take_append_drop n l]
  congr 1
  · apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.length_take, List.length_ofFn] at h1
    simp only [List.getElem_take, List.getElem_ofFn]
    rw [if_pos (by omega), List.getD_eq_getElem _ _ (by omega)]
  · apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, List.getElem_drop]
    rw [List.getD_eq_getElem _ _ (by omega)]

theorem pointOf_pointList {n : ℕ} (hn : n ≤ keys st * 8268 + 1) (y : Point F (types st)) (hy : ∀ c, n ≤ c.val → y.1 c = 0) :
    pointOf st n (pointList n y) = y := by
  have hl : (List.ofFn y.1).length = keys st * 8268 + 1 := List.length_ofFn
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · show (if c.val < n then (pointList n y).getD c.val 0 else 0) = y.1 c
    split
    · rename_i h
      rw [pointList, List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_take, List.getElem_ofFn]
    · exact (hy c (by omega)).symm
  · show (pointList n y).getD (n + c.val) 0 = y.2 c
    rw [pointList, List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_take, hl, min_eq_left hn, Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem pointList_length {n : ℕ} (hn : n ≤ keys st * 8268 + 1) (y : Point F (types st)) :
    (pointList n y).length = n + 36 := by
  simp [pointList]; omega

/-! ## Parts -/

theorem partBytes_partOf (a : ℕ) (node : Bool → Prop) {b : List ℕ} (hb : ∀ x ∈ b, x < 256) :
    partBytes a (partOf st a node b) = b := by
  unfold partOf
  dsimp only
  by_cases h1 : b = []
  · subst h1; rfl
  rw [if_neg h1]
  by_cases h2 : b.length = 1568 + (if node false then 0 else packedLen (len st false a + 36)) +
      (if node true then 0 else packedLen (len st true a + 36)) ∧ ∀ κ, node κ ∨ (unpackF ((b.drop (1568 + if κ then
        (if node false then 0 else packedLen (len st false a + 36)) else 0)).take
        (if node κ then 0 else packedLen (len st κ a + 36))) (len st κ a + 36)).isSome
  · rw [if_pos h2]
    obtain ⟨hlen, hr⟩ := h2
    rw [partBytes, if_pos (by simp; omega)]
    have piece : ∀ κ, ((if node κ then none else (unpackF ((b.drop (1568 + if κ then
        (if node false then 0 else packedLen (len st false a + 36)) else 0)).take
        (if node κ then 0 else packedLen (len st κ a + 36))) (len st κ a + 36)).map (pointOf st (len st κ a))).map
        fun y => packF (pointList (len st κ a) y)).getD [] =
        (b.drop (1568 + if κ then (if node false then 0 else packedLen (len st false a + 36)) else 0)).take
          (if node κ then 0 else packedLen (len st κ a + 36)) := fun κ => by
      by_cases hn : node κ
      · simp [hn]
      · have hl := (hr κ).resolve_left hn
        rw [if_neg hn] at hl ⊢
        rw [if_neg hn]
        obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hl
        rw [hl, Option.map_some, Option.map_some, Option.getD_some]
        obtain ⟨e1, e2, e3⟩ := unpackF_some hl
        rw [pointList_pointOf (Nat.le_succ_of_le (len_le κ a)) e2]
        exact e3 fun x hx => hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, piece]
    simp only [Bool.false_eq_true, if_false, Nat.add_zero, if_true]
    generalize hs0 : (if node false then 0 else packedLen (len st false a + 36)) = s0 at hlen ⊢
    generalize hs1 : (if node true then 0 else packedLen (len st true a + 36)) = s1 at hlen ⊢
    conv_rhs => rw [← List.take_append_drop 1568 b, ← List.take_append_drop s0 (b.drop 1568)]
    rw [List.drop_drop, List.take_of_length_le (l := b.drop (1568 + s0)) (by simp; omega)]
  · rw [if_neg h2, partBytes]
    by_cases h3 : b.length = 1568
    · rw [if_pos h3]; simp [h3]
    · rw [if_neg h3]

theorem piece_length (a : ℕ) (r : Bool → Option (Point F (types st))) (κ : Bool) :
    (((r κ).map fun y => packF (pointList (len st κ a) y)).getD []).length =
      if r κ = none then 0 else packedLen (len st κ a + 36) := by
  cases h : r κ with
  | none => simp
  | some y => simp [packF_length, pointList_length (Nat.le_succ_of_le (len_le κ a))]

/-- A part whose ciphertext has 1,568 bytes and whose points are zero past their length reads back. -/
theorem partOf_partBytes (a : ℕ) (node : Bool → Prop) {c : List ℕ} (hc : c.length = 1568)
    {r : Bool → Option (Point F (types st))} (hr : ∀ κ, r κ = none ↔ node κ)
    (hz : ∀ κ, ∀ y ∈ r κ, ∀ i, len st κ a ≤ i.val → y.1 i = 0) :
    partOf st a node (partBytes a (some (c, r))) = some (c, r) := by
  obtain ⟨G, hG⟩ : ∃ G : Bool → List ℕ, G = fun κ => ((r κ).map fun y => packF (pointList (len st κ a) y)).getD [] := ⟨_, rfl⟩
  have size : ∀ κ, (if node κ then 0 else packedLen (len st κ a + 36)) = (G κ).length := fun κ => by
    rw [hG, piece_length a]
    by_cases h : node κ
    · rw [if_pos h, if_pos ((hr κ).2 h)]
    · rw [if_neg h, if_neg (mt (hr κ).1 h)]
  have eb : partBytes a (some (c, r)) = c ++ (G false ++ G true) := by
    rw [partBytes, if_pos hc, hG]; simp
  have cut : ∀ κ, ((c ++ (G false ++ G true)).drop (1568 + if κ then (G false).length else 0)).take (G κ).length = G κ := by
    intro κ
    rw [← List.drop_drop, List.drop_left' hc]
    cases κ <;> simp
  have back : ∀ κ, ¬ node κ → ∃ y, r κ = some y ∧ unpackF (G κ) (len st κ a + 36) = some (pointList (len st κ a) y) := by
    intro κ hn
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mt (hr κ).1 hn)
    refine ⟨y, hy, ?_⟩
    rw [hG]; dsimp only; rw [hy]
    exact unpackF_packF' (pointList_length (Nat.le_succ_of_le (len_le κ a)) y)
  rw [eb]
  unfold partOf
  dsimp only
  rw [if_neg (by intro e; have := congrArg List.length e; rw [List.length_append, hc] at this; simp at this), if_pos]
  · refine congrArg some (Prod.ext (List.take_left' hc) (funext fun κ => ?_))
    by_cases hn : node κ
    · exact (if_pos hn).trans ((hr κ).2 hn).symm
    · obtain ⟨y, hy, e⟩ := back κ hn
      refine (if_neg hn).trans ?_
      rw [size, size, cut, e, Option.map_some, pointOf_pointList (Nat.le_succ_of_le (len_le κ a)) y (hz κ y hy)]
      exact hy.symm
  · refine ⟨by rw [size, size]; simp [hc, Nat.add_assoc], fun κ => ?_⟩
    by_cases hn : node κ
    · exact .inl hn
    · obtain ⟨y, -, e⟩ := back κ hn
      exact .inr (by rw [size, size, cut, e]; rfl)

/-! ## Slices -/

theorem sliceBytes_columns {w : ℕ} (hw : w ≤ width st) {b : List ℕ} {l : List F} (hb : ∀ x ∈ b, x < 256)
    (h : unpackF b w = some l) : sliceBytes w (some (columns st l)) = b := by
  obtain ⟨e1, e2, e3⟩ := unpackF_some h
  rw [sliceBytes, Option.map_some, Option.getD_some, ← e3 hb]
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_take, List.getElem_ofFn, columns]
  rw [List.getD_eq_getElem _ _ (by omega)]

theorem unpack_sliceBytes {w : ℕ} (hw : w ≤ width st) (z : Columns st → F) :
    unpackF (sliceBytes w (some z)) w = some ((List.ofFn z).take w) := by
  rw [sliceBytes, Option.map_some, Option.getD_some]
  exact unpackF_packF' (by simp; omega)

theorem columns_take {w : ℕ} (z : Columns st → F) (hz : ∀ c, w ≤ c.val → z c = 0) :
    columns st ((List.ofFn z).take w) = z := funext fun c => by
  rw [columns]
  by_cases h : c.val < w
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by simp; omega), hz c (by omega)]

/-! ## Nodes -/

variable {H : Calls} {γ : Ground} {π : Process} {A : Finset F} {i : F}

theorem shownAt_length (M : Finset F) (i : F) (κ : Bool) :
    (shownAt st M i κ).length = if κ then 2 * st.f.val else st.f.val + 1 := by
  cases κ <;> simp [shownAt, following_length]

theorem Many.ne_zero (hs : SetupOk st) (hA : Many st A) {j : F} (hj : j ∈ A) : j ≠ 0 := fun e => by
  have := (mem_committee' hs.2.1).1 (hA.1 hj); rw [e] at this; simp at this

theorem shownAt_spec (hs : SetupOk st) (hA : Many st A) (hi : i ∈ A) (κ : Bool) :
    (shownAt st A i κ).Nodup ∧ (∀ j ∈ shownAt st A i κ, j = 0 ∧ κ = false ∨ j ∈ A ∧ j ≠ i) ∧
      (0 ∈ shownAt st A i κ ↔ κ = false) := by
  obtain ⟨a1, -⟩ := hA.sizes hs
  cases κ
  · obtain ⟨b1, b2⟩ := following_spec hi (f := st.f.val) (by omega)
    refine ⟨List.nodup_cons.2 ⟨fun c => hA.ne_zero hs (b2 _ c).1 rfl, b1⟩, fun j hj => ?_, by simp [shownAt]⟩
    rcases List.mem_cons.1 hj with e | e
    · exact .inl ⟨e, rfl⟩
    · exact .inr (b2 j e)
  · obtain ⟨b1, b2⟩ := following_spec hi (f := 2 * st.f.val) (by omega)
    exact ⟨b1, fun j hj => .inr (b2 j hj), ⟨fun c => absurd rfl (hA.ne_zero hs (b2 _ c).1), nofun⟩⟩

theorem mem_nodes (a w : ℕ) (fr : _root_.Seed.Phase.Frame F (types st)) (κ : Bool) (i j : F) :
    j ∈ _root_.Seed.Phase.nodes (plan H st γ a w) fr κ i ↔ j = 0 ∨ j ∈ shownAt st fr.active i κ := by
  unfold _root_.Seed.Phase.nodes
  simp only [mem_insert]
  cases κ <;> simp [plan, shownAt, _root_.Seed.Phase.degree]

theorem run_members (hA : Many st A) {J} (hJ : Joined H A J) (a w : ℕ) (n : Dig) : ((plan H st γ a w).run n J).2 = A := by
  ext j
  simp only [plan, mem_filter, hJ.1]
  exact ⟨fun h => h.2, fun h => ⟨hA.1 h, h⟩⟩

/-! ## Digests of parts, and responses -/

theorem map_digestsOf (hs : SetupOk st) {l : List Dig} (hl : l.length = st.n.val) :
    (parties st).map (digestsOf H st l) = l := by
  apply List.ext_getElem (by simp [parties_length, hl])
  intro k h1 h2
  have hk : k < (parties st).length := by simpa using h1
  have e : (parties st)[k].val = k + 1 := by
    simp only [parties, List.getElem_map, List.getElem_range']
    rw [val_cast (by have := hs.2.1; omega)]; omega
  rw [List.getElem_map, digestsOf, Session.digestsOf, if_pos (List.getElem_mem _), e, Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ h2]

theorem flat_digestsOf (hs : SetupOk st) {l : List Dig} (hl : l.length = st.n.val) :
    (parties st).flatMap (fun j => Log.bytesOf (digestsOf H st l j)) = l.flatMap Log.bytesOf := by
  rw [← List.flatMap_map, map_digestsOf hs hl]

theorem digestsOf_map (hs : SetupOk st) {d : F → Dig} (h : ∀ j ∉ parties st, d j = H.S.part []) :
    digestsOf H st ((parties st).map d) = d := funext fun j => by
  rw [digestsOf, Session.digestsOf]
  split
  · exact parties_getD hs.2.1 d _ ((mem_parties hs.2.1).1 ‹_›)
  · exact (h j ‹_›).symm

theorem responses_flatten (M : Finset F) (i : F) (d : _root_.Seed.Phase.Dealing F (types st)) :
    (responses M i d).flatten = (shownAt st M i false).flatMap (fun x => List.ofFn (n := 36) (d.2 false x)) ++
      (shownAt st M i true).flatMap fun x => List.ofFn (n := 36) (d.2 true x) := by
  simp [responses, List.flatMap_def]

theorem responses_length (M : Finset F) (i : F) (d : _root_.Seed.Phase.Dealing F (types st)) :
    (responses M i d).flatten.length = (3 * st.f.val + 1) * 36 := by
  rw [responses_flatten, List.length_append, Params.flat_len (c := 36) fun _ _ => List.length_ofFn,
    Params.flat_len (c := 36) fun _ _ => List.length_ofFn, shownAt_length, shownAt_length]
  simp; omega

theorem responses_at (M : Finset F) (i : F) (d : _root_.Seed.Phase.Dealing F (types st)) (κ : Bool) {k : ℕ}
    (hk : k < (shownAt st M i κ).length) (c : Fin 36) :
    (responses M i d).flatten.getD (36 * ((if κ then st.f.val + 1 else 0) + k) + c.val) 0 =
      d.2 κ (shownAt st M i κ)[k] c := by
  rw [responses_flatten]
  refine Params.getD_of ?_
  cases κ
  · simp only [Bool.false_eq_true, if_false, Nat.zero_add]
    exact (Params.chunk_at (c := 36) (fun _ _ => List.length_ofFn) _ hk c.isLt).trans (Params.ofFn_at' _ c)
  · simp only [if_true]
    rw [Nat.mul_add, Nat.add_assoc, Params.after (by
      rw [Params.flat_len (c := 36) fun _ _ => List.length_ofFn, shownAt_length]; rfl), ← List.append_nil (List.flatMap _ _)]
    exact (Params.chunk_at (c := 36) (fun _ _ => List.length_ofFn) _ hk c.isLt).trans (Params.ofFn_at' _ c)

/-- The responses that a body of 3f + 1 rows gives pack to the body. -/
theorem responses_of (hs : SetupOk st) (hA : Many st A) (hi : i ∈ A) (d : F → Dig) {l : List F}
    (hl : l.length = (3 * st.f.val + 1) * 36) :
    (responses (st := st) A i (d, fun κ y c => if y ∈ shownAt st A i κ then
      l.getD (36 * ((if κ then st.f.val + 1 else 0) + (shownAt st A i κ).idxOf y) + c.val) 0 else 0)).flatten = l := by
  apply List.ext_getElem (by rw [responses_length, hl])
  intro p h1 h2
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
  obtain ⟨κ, k, hk, e⟩ : ∃ (κ : Bool) (k : ℕ), k < (shownAt st A i κ).length ∧
      p / 36 = (if κ then st.f.val + 1 else 0) + k := by
    by_cases c : p / 36 < st.f.val + 1
    · exact ⟨false, p / 36, by rw [shownAt_length]; simpa using c, by simp⟩
    · exact ⟨true, p / 36 - (st.f.val + 1), by rw [shownAt_length]; simp; omega, by simp; omega⟩
  have ep : p = 36 * ((if κ then st.f.val + 1 else 0) + k) + (⟨p % 36, Nat.mod_lt _ (by norm_num)⟩ : Fin 36).val := by
    rw [← e]; exact (Nat.div_add_mod p 36).symm
  rw [ep, responses_at _ _ _ κ hk]
  dsimp only
  rw [if_pos (List.getElem_mem _), (shownAt_spec hs hA hi κ).1.idxOf_getElem]

variable {m : Member F (types st)}

/-- A dealing whose digests are those of empty parts off the committee, and whose responses are zero off its nodes,
reads back. -/
theorem read_deal (hs : SetupOk st) (d : _root_.Seed.Phase.Dealing F (types st)) (h1 : ∀ j ∉ parties st, d.1 j = H.S.part [])
    (h2 : ∀ κ y, y ∉ shownAt st (activeOf st m) i κ → d.2 κ y = 0) (x : Log.Message) (hp : x.parts = (parties st).map d.1)
    (hb : x.body = packF (responses (activeOf st m) i d).flatten) :
    bodyOf H st π m .deal i x = (.deal d, x.part.elim (if d.1 π.me = H.S.part [] then some ([0], fun _ => none) else none)
      (partOf st #(activeOf st m) fun κ => (π.me : F) ∈ shownAt st (activeOf st m) i κ), none) := by
  unfold bodyOf
  dsimp only
  rw [if_pos (by rw [hp, List.length_map, parties_length]), hb, unpackF_packF' (responses_length ..), hp, digestsOf_map hs h1]
  dsimp only
  congr 2
  refine Prod.ext rfl (funext fun κ => funext fun y => funext fun c => ?_)
  dsimp only
  split
  · rename_i h
    rw [responses_at _ _ _ κ (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]
  · rw [h2 κ y ‹_›]; rfl

/-! ## True dealings -/

section True
open _root_.Seed.Phase (dealing sharing streamTo capsule Frame)
variable {a w : ℕ} {fr : Frame F (types st)} (s : Key)

theorem dealing_fst (hA : Many st fr.active) (i : F) :
    ∀ j ∉ parties st, (dealing (plan H st γ a w) (tables H st) fr i s).1 j = H.S.part [] := fun j hj => by
  show H.S.part (partBytes a (_root_.Seed.Phase.parts _ _ _ _ _ j)) = _
  rw [_root_.Seed.Phase.parts, if_neg fun h => hj (List.mem_toFinset.1 (hA.1 (by simp only [mem_erase] at h; exact h.2)))]
  rfl

theorem dealing_snd (i : F) : ∀ κ y, y ∉ shownAt st fr.active i κ →
    (dealing (plan H st γ a w) (tables H st) fr i s).2 κ y = 0 := fun κ y hy => by
  unfold dealing
  dsimp only
  split
  · rename_i h
    obtain rfl : y = 0 := ((mem_nodes ..).1 h).resolve_right hy
    obtain rfl : κ = true := by cases κ; exact absurd (by simp [shownAt]) hy; rfl
    have e : sharing (plan H st γ a w) (tables H st) fr i s true 0 = 0 := by
      rw [sharing, through_at_node _ h]; simp
    rw [e]; simp
  · rfl

theorem stream_zero (h : (fr.run (plan H st γ a w)).2.card = a) (i : F) (κ : Bool) (j : F) (c : Places st)
    (hc : len st κ a ≤ c.val) : (streamTo (plan H st γ a w) (tables H st) fr i s κ j).1 c = 0 := by
  unfold streamTo
  cases capsule (plan H st γ a w) (tables H st) fr i s j with
  | none => rfl
  | some y => exact if_neg (by rw [h]; omega)

theorem sharing_zero (h : (fr.run (plan H st γ a w)).2.card = a) (i : F) (κ : Bool) (x : F) (c : Places st)
    (hc : len st κ a ≤ c.val) : (sharing (plan H st γ a w) (tables H st) fr i s κ x).1 c = 0 := by
  rw [sharing, through, Prod.fst_sum, Finset.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [Prod.smul_fst, Pi.smul_apply]
  refine smul_eq_zero_of_right _ ?_
  split
  · cases κ
    · exact if_neg (by rw [h]; omega)
    · rfl
  · exact stream_zero s h i κ j c hc

/-- The part that a true dealing gives another active party has a ciphertext of 1,568 bytes, and reads back. -/
theorem parts_back (hL : Session.Laws H.S) (hs : SetupOk st) (hA : Many st fr.active) (hJ : Joined H fr.active fr.joins)
    {i j : F} (hj : j ∈ fr.active) (hn : j ≠ i) :
    let y := _root_.Seed.Phase.parts (plan H st γ #fr.active w) (tables H st) fr i s j
    (∃ c r, y = some (c, r) ∧ c.length = 1568) ∧
      partOf st #fr.active (fun κ => j ∈ shownAt st fr.active i κ) (partBytes #fr.active y) = y := by
  have hc : (fr.run (plan H st γ #fr.active w)).2.card = #fr.active := congrArg _ (run_members hA hJ _ _ _)
  obtain ⟨ek, he⟩ := Option.isSome_iff_exists.1 ((hJ.1 j).2 hj)
  have l := hL.2.1 ek ((tables H st).coins (fr.run (plan H st γ #fr.active w)) i s j) (hJ.2 j ek he).2
  unfold _root_.Seed.Phase.parts
  rw [if_pos (by simp only [mem_erase]; exact ⟨hn, hj⟩), capsule, he, Option.map_some, Option.map_some]
  refine ⟨⟨_, _, rfl, l⟩, partOf_partBytes _ _ l (fun κ => ?_) fun κ z hz c hc' => ?_⟩
  · simp only [ite_eq_left_iff, mem_nodes]
    simp [hA.ne_zero hs hj]
  · split_ifs at hz
    · cases hz
    · obtain rfl := Option.some.inj hz
      rw [Prod.fst_sub, Pi.sub_apply, sharing_zero s hc i κ j c hc', stream_zero s hc i κ j c hc', sub_self]
end True

/-! ## Heads -/

theorem head_eq {n : ℕ} {h : List ℕ} (hb : ∀ y ∈ h, y < 256) (hf : Formed n h) :
    h = [h.getD 0 0, h.getD 1 0] ++ (Log.digestsIn h (h.getD 1 0)).flatMap Log.bytesOf ++ h.drop (2 + 48 * h.getD 1 0) := by
  obtain ⟨h2, -, h3⟩ := hf
  generalize hc : h.getD 1 0 = c at h3
  have e : (Log.digestsIn h c).flatMap Log.bytesOf = (h.drop 2).take (48 * c) := by
    rw [Log.digestsIn, List.flatMap_map]
    have := (flatMap_slices h (fun k => 2 + 48 * k) (fun _ => 48) c fun k _ => by omega).1
    simp only [Nat.mul_zero, Nat.add_zero, Nat.add_sub_cancel_left] at this
    rw [← this]
    refine List.flatMap_congr fun k hk => ?_
    have hk := List.mem_range.1 hk
    have : 48 * (k + 1) ≤ 48 * c := Nat.mul_le_mul_left _ hk
    apply List.ext_getElem (by simp [Log.bytesOf]; omega)
    intro p p1 p2
    have p3 : p < 48 := by simpa [Log.bytesOf] using p1
    have p4 : 2 + 48 * k + p < h.length := by omega
    simp only [Log.bytesOf, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem _ _ p4]
    exact Nat.mod_eq_of_lt (hb _ (List.getElem_mem _))
  rw [e, ← List.drop_drop, List.append_assoc, List.take_append_drop, ← hc]
  match h, h2 with
  | x :: y :: l, _ => rfl

theorem noted_bytes {bs s k j x} (h : Noted H st bs s k j x) : ∀ y ∈ x.body, y < 256 := by
  obtain ⟨hd, -, hb, -, -, -, e⟩ := h
  rw [e]
  split
  · exact fun y hy => hb y (List.mem_of_mem_drop hy)
  · nofun

theorem digestsIn_length (h : List ℕ) (c : ℕ) : (Log.digestsIn h c).length = c := by simp [Log.digestsIn]

/-- A noted post that names no part, or n parts at a step with parts, has the digest of its head. -/
theorem noted_id (hs : SetupOk st) {bs s k j x} (h : Noted H st bs s k j x)
    (hp : x.parts = [] ∨ x.parts.length = st.n.val ∧ number s ∈ [18, 20, 25]) :
    x.id = H.S.post (contextOf st k) j.val ([number s, x.parts.length] ++ x.parts.flatMap Log.bytesOf ++ x.body) := by
  obtain ⟨hd, -, hb, h0, e1, e2, e3⟩ := h
  have n4 := hs.1
  have hf : Formed st.n.val hd := by
    by_contra c
    rw [if_neg c] at e2
    rw [e2] at hp
    simp at hp; omega
  rw [if_pos hf] at e2
  have hl : x.parts.length = hd.getD 1 0 := by rw [e2, digestsIn_length]
  rw [if_pos ⟨hf, hp.symm.imp (·.2) fun c => by rw [← hl, c]; rfl⟩] at e3
  have h00 : hd.getD 0 0 = number s := by
    cases hd with
    | nil => cases h0
    | cons y l => exact Option.some.inj h0
  rw [e1, hl, e2, e3, ← h00, ← head_eq hb hf]

/-- A noted post that reads as a dealing has the digest that the plan gives it. -/
theorem noted_deal (hs : SetupOk st) (hA : Many st (activeOf st m)) {bs j x d} {r : Dig × Finset F} (hj : j ∈ activeOf st m)
    (h : Noted H st bs .deal (.run r) j x) (hr : r.2 = activeOf st m) (hd : (bodyOf H st π m .deal j x).1 = .deal d)
    (a w : ℕ) : x.id = (plan H st γ a w).id r j d := by
  unfold bodyOf at hd
  dsimp only at hd
  split at hd
  · rename_i l hl
    obtain ⟨hp, hu⟩ := Option.ite_none_right_eq_some.1 hl
    obtain ⟨-, u2, u3⟩ := unpackF_some hu
    obtain rfl := Body.deal.inj hd
    rw [noted_id hs h (.inr ⟨hp, by decide⟩), hp]
    show _ = H.S.post r.1 j.val _
    rw [hr, responses_of hs hA hj _ u2, u3 (noted_bytes h), ← flat_digestsOf (H := H) hs hp]
    rfl
  · cases hd

/-- A noted post that reads as slices has the digest that the plan reads from them. -/
theorem noted_spread (hs : SetupOk st) {bs j x y c} (h : Noted H st bs .spread (.counted c) j x)
    (hd : (bodyOf H st π m .spread j x).1 = .spread y) : x.id = spreadId H st c j y := by
  unfold bodyOf at hd
  dsimp only at hd
  by_cases hp : x.parts.length = st.n.val
  · rw [if_neg (not_not.2 hp)] at hd
    have e : y = fun j => if j = 0 ∧ x.body ≠ [] then .inr x.id else .inl (digestsOf H st x.parts j) := by
      split at hd <;> exact (Body.spread.inj hd).symm
    subst e
    unfold spreadId
    by_cases hb : x.body = []
    · simp only [hb, ne_eq, not_true, and_false, if_false, Sum.elim_inl, id]
      rw [noted_id hs h (.inr ⟨hp, by decide⟩), hp, hb, List.append_nil, ← flat_digestsOf (H := H) hs hp]
      rfl
    · simp [hb]
  · rw [if_pos hp] at hd; cases hd

end Refine.Seed.Batch.Proof
