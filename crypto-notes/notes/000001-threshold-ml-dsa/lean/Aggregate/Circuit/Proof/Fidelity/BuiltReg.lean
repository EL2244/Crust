import Aggregate.Circuit.Proof.Fidelity.PinsTie
import Aggregate.Circuit.Proof.Fidelity.ShownTree
import Aggregate.Circuit.Statement.Fidelity.Calls
import Aggregate.Outer.Proof.Decoder.Top
open Aggregate.Iop.Events Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.InnerGame Aggregate.Iop.Oracle Compressed

open Classical Finset

namespace Aggregate.Iop.Fidelity.Built

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.Placement
open Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Circuit Aggregate.Iop.InnerGame Aggregate.Iop.WalkGame
open Aggregate.Iop.Fields (K E4)

variable {Nw : ℕ}

theorem hashed_length (X : Model K Q) (s tag dom w) : (hashed X s tag dom w).length = 7 := by
  simp [hashed]

theorem hashed_getD (X : Model K Q) (s tag dom w) (i : Fin 7) :
    (hashed X s tag dom w).getD i 0 = hashT X (Shown.wide s) dom (Fields.word tag) w i := by
  simp [hashed, List.getD_eq_getElem?_getD]

theorem flat_length {f : ℕ → List K} (hf : ∀ j, (f j).length = 7) (n : ℕ) :
    ((List.range n).flatMap f).length = 7 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf]; ring

theorem flat_digest {f : ℕ → List K} (hf : ∀ j, (f j).length = 7) :
    ∀ {n k : ℕ}, k < n → digest ((List.range n).flatMap f) k = fun i : Fin 7 => (f k).getD i 0
  | n + 1, k, h => by
    have hl := flat_length hf n
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [← flat_digest hf h]
      funext i
      have := i.2
      simp only [digest]
      rw [List.getD_append _ _ _ _ (by rw [hl]; omega)]
    · funext i
      simp only [digest]
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl]
      simp

theorem digests_at {w : List K} {n k : ℕ} (hw : w.length = 7 * n) (hk : k < n) :
    (digests w)[k]? = some (digest w k) := by
  rw [digests, hw, Nat.mul_div_cancel_left _ (by norm_num), List.getElem?_map, List.getElem?_range hk]
  rfl

theorem dig_any {G : Oracle.Game Shown.sorts} (hG : G.dig = (base doms).dig)
    {D : DB (Oracle.Cell Shown.sorts) Shown.sorts.Val} {s tag dom w}
    (hd : dom < 2 ^ 24) (hw : w.length < 2 ^ 24) (h : Agrees limbs D (cell s tag dom w)) :
    digOf G D s (label tag dom) (input w) =
      some fun i : Fin 7 => (hashed limbs s tag dom w).getD i 0 := by
  obtain ⟨v, hv, e⟩ := h
  rw [digOf, show D (.hash s (label tag dom) (input w)) = some v from hv, Option.map_some]
  congr 1
  funext i
  rw [hashed_getD, hG]
  refine (e i).trans ?_
  rw [label_dom _ hd, input_val hw]; rfl

theorem depth_le (n : ℕ) : (classOf n).lc - (classOf n).ln ≤ 2 := by
  unfold classOf; split_ifs <;> norm_num

theorem tree_mem (F : Fixed Nw) (keys ps σ t) : (tree F keys ps σ t).x ∈ classes := by
  unfold tree
  cases h : classes.find? fun x => x.c.n = (classOf keys.length).ln with
  | none => exact List.mem_cons_self
  | some x => exact List.mem_of_find?_eq_some h

theorem capLog_of {x : Row} (hx : x ∈ classes) :
    (x.pins.capLog = 4 ∨ x.pins.capLog = 5) ∧ x.pins.n ≤ 12 ∧ x.c.descPre.length = 9 := by
  rcases mem_classes hx with rfl | rfl | rfl <;> decide

theorem cells_length (X : Model K Q) (T : Tree) (h : T.x ∈ classes) : (T.cells X).length ≤ 6000000 := by
  have e : (T.cells X).length = (T.steps.tails.map fun rest => 2 ^ (22 - rest.sum)).sum := by
    simp only [Tree.cells, List.length_flatMap, List.length_map, List.length_range]
  rw [e, Tree.steps]
  rcases (capLog_of h).1 with a | a <;> rw [a] <;> decide

theorem regCells_length (X : Model K Q) (F : Fixed Nw) (keys : List Bytes) (ps : List Vals)
    (σ : Salt) (h : keys.length ≤ 16320) :
    (regCells X F keys ps σ).length ≤ 2 ^ 25 - 2 ^ 20 := by
  have hd : (regCall X F keys ps σ).depth ≤ 2 := depth_le _
  have _ := h
  unfold regCells
  dsimp only
  generalize regCall X F keys ps σ = c at *
  rw [List.length_append, List.length_flatMap, List.length_flatMap]
  have a := List.sum_le_card_nsmul ((List.range (2 ^ c.depth)).map fun t => ((c.com t).elim [] fun w =>
    cell c.salt 0 0x1d w.1 :: (tree F keys ps σ t).cells X).length) 6000001 fun n hn => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hn
      cases c.com t with
      | none => exact Nat.zero_le _
      | some w => exact Nat.succ_le_succ (cells_length X _ (tree_mem F keys ps σ t))
  have b := List.sum_le_card_nsmul ((List.range c.depth).map fun h =>
    ((List.range (2 ^ (c.depth - 1 - h))).map fun j => cell c.salt 0 0x1e
      (indexDig X c h (2 * j) ++ indexDig X c h (2 * j + 1))).length) 4 fun n hn => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hn
      rw [List.length_map, List.length_range]
      exact Nat.pow_le_pow_right (n := 2) (by norm_num) (show _ ≤ 2 by omega)
  have p : 2 ^ c.depth ≤ 4 := Nat.pow_le_pow_right (n := 2) (by norm_num) hd
  simp only [List.length_map, List.length_range, smul_eq_mul] at a b ⊢
  omega

theorem index_length (X : Model K Q) (c : Events.Call Shown.index) : ∀ h j, (indexDig X c h j).length = 7
  | 0, t => by unfold indexDig; cases c.com t <;> simp [hashed_length]
  | _ + 1, _ => hashed_length ..

theorem ofFn_getD {w : List K} (h : w.length = 7) : List.ofFn (fun i : Fin 7 => w.getD i 0) = w := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]

theorem reg_dig {G : Oracle.Game Shown.sorts} (hG : G.dig = (base doms).dig) {D : DB (Oracle.Cell Shown.sorts) Shown.sorts.Val}
    {c : Events.Call Shown.index}
    (h0 : ∀ t < 2 ^ c.depth, ∀ w, c.com t = some w → Agrees limbs D (cell c.salt 0 0x1d w.1))
    (h1 : ∀ h < c.depth, ∀ j < 2 ^ (c.depth - 1 - h), Agrees limbs D
      (cell c.salt 0 0x1e (indexDig limbs c h (2 * j) ++ indexDig limbs c h (2 * j + 1)))) :
    ∀ h ≤ c.depth, ∀ j < 2 ^ (c.depth - h), regDig G D c h j =
      some fun i : Fin 7 => (indexDig limbs c h j).getD i 0
  | 0, _, t, ht => by
    unfold regDig indexDig
    cases hc : c.com t with
    | none =>
      refine congrArg some (funext fun i => ?_)
      show (0 : K) = _
      exact (List.getD_replicate (0 : K) i.2).symm
    | some w =>
      have := dig_any hG (by norm_num) w.2 (h0 t ht w hc)
      rw [show input w.1 = w from input_self w] at this
      exact this
  | h + 1, hh, j, hj => by
    have e : 2 ^ (c.depth - h) = 2 * 2 ^ (c.depth - (h + 1)) := by
      rw [← pow_succ']; congr 1; omega
    unfold regDig
    rw [reg_dig hG h0 h1 h (by omega) _ (by omega), reg_dig hG h0 h1 h (by omega) _ (by omega),
      Option.bind_some, Option.bind_some]
    have l : (indexDig limbs c h (2 * j) ++ indexDig limbs c h (2 * j + 1)).length < 2 ^ 24 := by
      simp [index_length]
    have := dig_any hG (by norm_num) l (h1 h (by omega) j (by rwa [Nat.sub_sub, Nat.add_comm 1]))
    refine Eq.trans ?_ this
    congr 1
    apply Subtype.ext
    rw [input_val l]
    exact congrArg₂ (· ++ ·) (ofFn_getD (index_length ..)) (ofFn_getD (index_length ..))

theorem derived_rows (eA : Expand) (S : Decode.Shard) (h : ∀ i < S.nKeys, (S.pk i).length = 1952) (bm M clear)
    (hM : ∀ i ∈ bm, (M i).length ≤ 207) : Decode.Derived eA S ⟨rowsOf eA S, bm, M, clear⟩ := by
  refine ⟨fun i _ k u _ => ⟨fun m => ?_, ?_, ?_⟩, fun π _ i _ t ht u _ => ⟨?_, ?_⟩, h, hM⟩
  · have a := k.2
    have b := m.2
    have e1 : Fin.ofNat 6 ((5 * k + m : ℕ) / 5) = k := Fin.ext (by simp only [Fin.val_ofNat]; omega)
    have e2 : Fin.ofNat 5 (5 * k + m : ℕ) = m := Fin.ext (by simp only [Fin.val_ofNat]; omega)
    simp only [rowsOf]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by simp), if_neg (by omega), if_neg (by omega), e1, e2]
  · have a := k.2
    have e1 : Fin.ofNat 6 (30 + k - 30 : ℕ) = k := Fin.ext (by simp only [Fin.val_ofNat]; omega)
    simp only [rowsOf]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by simp), if_neg (by omega), if_pos (by omega), e1]
  · simp [rowsOf]
  · simp only [rowsOf]
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · simp only [rowsOf]
    rw [if_pos (by omega), Nat.add_sub_cancel_left]

theorem shard_eq {F₀ F : Fixed Nw} (h : F.absent = F₀.absent) (l : Lst) (ps t) :
    shard F₀ (l.map Prod.fst) ps t = (roster F l ps).reg (classOf l.length) t := by
  unfold shard roster
  simp only [List.length_map, List.map_map, h]
  rfl

theorem steps_sum {T : Tree} (h : T.x ∈ classes) :
    T.x.pins.capLog + T.steps.sum = 22 ∧ ∀ a ∈ T.steps, a ≤ 2 := by
  rw [Tree.steps]
  rcases (capLog_of h).1 with a | a <;> rw [a] <;> decide

theorem np_half (n : ℕ) : (276 + np n) / 2 + (128 + np n) / 2 = 202 + np n ∧
    2 * ((276 + np n) / 2) = 276 + np n ∧ 2 * ((128 + np n) / 2) = 128 + np n := by
  unfold np; omega

theorem node_length (X : Model K Q) (T : Tree) (rest : List ℕ) (i : ℕ) : (T.node X rest i).length =
    match rest with | [] => 202 + np T.x.pins.n | a :: _ => 7 * 2 ^ a := by
  cases rest with
  | nil => simp [Tree.node, Tree.inner, (np_half _).1]
  | cons a r => exact flat_length (fun _ => hashed_length ..) _

theorem node_short (X : Model K Q) {T : Tree} (h : T.x ∈ classes) {pre rest : List ℕ}
    (e : T.steps = pre ++ rest) (i : ℕ) : (T.node X rest i).length < 2 ^ 24 := by
  rw [node_length]
  cases rest with
  | nil =>
    have : 2 ^ (T.x.pins.n / 2) ≤ 2 ^ 6 :=
      Nat.pow_le_pow_right (by norm_num) (by have := (capLog_of h).2.1; omega)
    simp only [np]; omega
  | cons a r =>
    have : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) ((steps_sum h).2 a (by simp [e]))
    dsimp only; omega

theorem node_mem (X : Model K Q) {T : Tree} (h : T.x ∈ classes) {pre rest : List ℕ} {i : ℕ}
    (e : T.steps = pre ++ rest) (hi : i < 2 ^ (T.x.pins.capLog + pre.sum)) :
    cell T.salt 1 (T.dom rest) (T.node X rest i) ∈ T.cells X := by
  have s := (steps_sum h).1
  rw [e, List.sum_append] at s
  refine List.mem_flatMap.2 ⟨rest, (List.mem_tails _ _).2 ⟨pre, e.symm⟩, List.mem_map.2 ⟨i, ?_, rfl⟩⟩
  rwa [List.mem_range, show 22 - rest.sum = T.x.pins.capLog + pre.sum by omega]

theorem dom_lt (T : Tree) (rest : List ℕ) : T.dom rest < 2 ^ 24 := by
  unfold Tree.dom
  split_ifs <;> simp only [doms] <;> omega

theorem locate_head {c n n' : ℕ} {s : List ℕ} {a b a' b' : Shown.sorts.Lab} {ts : List (WalkGame.Shape Shown.sorts)} :
    ∀ {p : Oracle.Pos} {rest i}, locate (⟨0, 0, c, s, a, b, n⟩ :: ts) p = some (0, rest, i) →
      locate (T := Shown.sorts) [⟨0, 0, c, s, a', b', n'⟩] p = some (0, rest, i)
  | .cap r e, rest, i, h => by
    obtain ⟨u, hu, h1, -, h2, rfl, rfl⟩ := locate_cap h
    obtain rfl := Option.some.inj hu
    dsimp only at h1 h2
    subst h1
    simp [locate, show e < 2 ^ c by omega]
  | .kid p k, rest, i, h => by
    obtain ⟨a, j, hp, hk, rfl⟩ := locate_kid h
    simp only [locate, locate_head hp, Option.bind_some, hk, if_true]

theorem undo_index {c k y : ℕ} (hc : c = 4 ∨ c = 5) (hk : k < 512) (hy : y < 8192) :
    let i := InnerGame.index c (k, y)
    let r := 13 - c
    i < 2 ^ 22 ∧ (i / 2 ^ r % 512, i / 2 ^ (9 + r) * 2 ^ r + i % 2 ^ r) = (k, y) := by
  have e : InnerGame.index c (k, y) = (y / 2 ^ (13 - c) * 512 + k) * 2 ^ (13 - c) + y % 2 ^ (13 - c) := by
    have a : k <<< (13 - c) < 2 ^ (9 + (13 - c)) := by
      rw [Nat.shiftLeft_eq, pow_add]; exact Nat.mul_lt_mul_of_pos_right hk (by positivity)
    have b : (y >>> (13 - c)) <<< (9 + (13 - c)) + k <<< (13 - c) =
        (y / 2 ^ (13 - c) * 512 + k) <<< (13 - c) := by
      simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, pow_add]; ring
    rw [InnerGame.index, ← Nat.shiftLeft_add_eq_or_of_lt a, b,
      ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by positivity)), Nat.shiftLeft_eq]
  intro i r
  simp only [i, r, e, Prod.mk.injEq]
  rcases hc with rfl | rfl <;> norm_num <;> omega

theorem pos_lt {x : ℕ × ℕ} : x ∈ positions → x.1 < 512 ∧ x.2 < 8192 := by
  rw [positions, mem_product, mem_range, mem_range]; exact id

theorem inner_half {β : Type} (ys : List (Shown.System β)) {T : Tree} (h : T.x ∈ classes) (l : Decode.InnerStmt)
    (hl : l.R = T.rows) {x : ℕ × ℕ} (hx : x.1 < 512 ∧ x.2 < 8192) (π : Fin 2) (w : ℕ) :
    InnerGame.half (wordOfCell (foldReader ys)) T.x.pins.n π
      (input (T.node limbs [] (InnerGame.index T.x.pins.capLog x))) w =
      leafItem Fields.β l T.x.pins.n π x w := by
  obtain ⟨k, y⟩ := x
  obtain ⟨hk, hy⟩ := hx
  have e := (undo_index (k := k) (y := y) (capLog_of h).1 hk hy).2
  have same : ∀ π w, leafItem Fields.β ⟨T.rows, ∅, fun _ => [], fun _ _ => 0⟩ T.x.pins.n π (k, y) w =
      leafItem Fields.β l T.x.pins.n π (k, y) w := fun π w => by
    simp only [leafItem, leafVal, keyCol, hl]
  obtain ⟨-, n0, n1⟩ := np_half T.x.pins.n
  rw [InnerGame.half, wordOfCell_eq, input_val (node_short limbs h (List.append_nil _).symm _)]
  simp only [Tree.node, Tree.inner, e]
  have two : π = 0 ∨ π = 1 := by omega
  rcases two with rfl | rfl
  · simp only [if_true, Nat.zero_add]
    split_ifs with a
    · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simpa using same _ _
    · rw [leafItem, if_neg (by simpa using a)]
  · simp only [show ¬ (1 : Fin 2) = 0 by decide, if_false]
    split_ifs with a
    · rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp; omega)]
      simpa using same _ _
    · rw [leafItem, if_neg (by simpa using a)]

noncomputable def Tree.shape (T : Tree) : WalkGame.Shape Shown.sorts :=
  ⟨0, 0, T.x.pins.capLog, T.steps, label 1 (T.dom []), label 1 (T.dom [0]), 202 + np T.x.pins.n⟩

noncomputable def Tree.cap (T : Tree) : List K := (List.range (2 ^ T.x.pins.capLog)).flatMap fun e =>
  hashed limbs T.salt 1 (T.dom T.steps) (T.node limbs T.steps e)

theorem cap_length (T : Tree) : T.cap.length = 7 * 2 ^ T.x.pins.capLog :=
  flat_length (fun _ => hashed_length ..) _

theorem word_at {T : Tree} {ts p rest i} (h : locate (T.shape :: ts) p = some (0, rest, i)) :
    T.word limbs p = input (T.node limbs rest i) := by
  unfold Tree.word
  rw [locate_head h, Option.elim_some]

theorem cap_of {T : Tree} (hx : T.x ∈ classes) {n a : ℕ} {w : List K}
    (hc : input (T.descriptor limbs n) = input
      (T.x.c.descPre.map Fields.word ++ cut w a (1 + 7 * 2 ^ T.x.pins.capLog))) :
    cut w (a + 1) (1 + 7 * 2 ^ T.x.pins.capLog - 1) = T.cap := by
  have cl := cap_length T
  unfold Tree.cap at cl
  have c5 : 2 ^ T.x.pins.capLog ≤ 2 ^ 5 :=
    Nat.pow_le_pow_right (by norm_num) (by have := (capLog_of hx).1; omega)
  have e := congrArg Subtype.val hc
  rw [input_val (by simp only [Tree.descriptor, List.length_append, List.length_map, List.length_cons,
      cl, (capLog_of hx).2.2]; omega),
    input_val (by
      have : (cut w a (1 + 7 * 2 ^ T.x.pins.capLog)).length ≤ _ := List.length_take_le _ _
      simp only [List.length_append, List.length_map, (capLog_of hx).2.2]; omega),
    Tree.descriptor] at e
  have b := congrArg (List.drop 1) (List.append_cancel_left e)
  rw [cut, List.drop_take, List.drop_drop] at b
  exact b.symm

theorem hashed_any {G : Oracle.Game Shown.sorts} {D : DB (Oracle.Cell Shown.sorts) Shown.sorts.Val} {T : Tree}
    {st : Start Shown.sorts} {ts : List (WalkGame.Shape Shown.sorts)} (hx : T.x ∈ classes)
    (hG : G.dig = (base doms).dig) (hlen : ∀ w, G.len w = w.1.length)
    (hkids : ∀ w, G.kids w = (digests w.1).take 4)
    (hshape : ∀ p, G.shape st p = shapeAt 7 (T.shape :: ts) p)
    (com : ∀ p, G.isCom st p ↔ ∃ rest i, locate (T.shape :: ts) p = some (0, rest, i))
    (hcaps : ∀ e < 2 ^ T.x.pins.capLog, (G.caps (.first st))[e]? = (digests T.cap)[e]?)
    (hA : ∀ c ∈ T.cells limbs, Agrees limbs D c) (hs : st.salt = T.salt) :
    Hashed G D (.first st) fun p => if G.isCom st p then some (T.word limbs p) else none := by
  intro p ws h
  dsimp only at h
  split_ifs at h with hp'
  obtain ⟨rest, i, hl⟩ := (com p).1 hp'
  obtain ⟨t, ht, -, pre, e, -, hi⟩ := locate_tree hl
  obtain rfl := Option.some.inj ht
  obtain rfl := Option.some.inj h
  have short := node_short limbs hx e i
  obtain ⟨v, hv, ev⟩ := Option.map_eq_some_iff.1
    (dig_any hG (dom_lt T rest) short (hA _ (node_mem limbs hx e hi)))
  refine ⟨_, ⟨label 1 (T.dom rest), v, ?_, by rw [word_at hl]; exact hs ▸ hv, ev⟩, ?_⟩
  · refine (hshape p).trans ?_
    rw [shapeAt, hl, Option.bind_some, List.getElem?_cons_zero, Option.map_some, word_at hl, hlen,
      input_val short, node_length]
    cases rest <;> rfl
  · cases p with
    | cap r e' =>
      obtain ⟨t, ht, a, -, c, rfl, rfl⟩ := locate_cap hl
      obtain rfl := Option.some.inj ht
      have c' : e' < 2 ^ T.x.pins.capLog := by simpa [Tree.shape] using c
      refine ⟨_, List.mem_singleton_self _, a, ?_⟩
      rw [hcaps _ c', digests_at (cap_length T) c', Tree.cap, flat_digest (fun _ => hashed_length ..) c']
      rfl
    | kid q k =>
      obtain ⟨a, j, hq, hk', rfl⟩ := locate_kid hl
      refine ⟨_, if_pos ((com q).2 ⟨_, _, hq⟩), ?_⟩
      obtain ⟨t, ht, -, pre', e', -, -⟩ := locate_tree hq
      obtain rfl := Option.some.inj ht
      have : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num)
        ((steps_sum hx).2 a (by rw [show T.steps = _ from e']; simp))
      rw [hkids, word_at hq, input_val (node_short limbs hx e' j), List.getElem?_take_of_lt (by omega),
        digests_at (node_length limbs T (a :: rest) j) hk', Tree.node,
        flat_digest (fun _ => hashed_length ..) hk']

theorem isC0_any {β : Type} (ys : List (Shown.System β)) {T : Tree} {ts : List (WalkGame.Shape Shown.sorts)} {all : ℕ}
    (hx : T.x ∈ classes) (spr : Spread (T.shape :: ts) all) {Z : Statement} (hp : Z.pins = T.x.pins)
    (hR : Z.l.R = T.rows) {c₀ : ℕ → Shown.sorts.Ws}
    (h : ∀ i, (∃ p, locate (T.shape :: ts) p = some (0, [], i)) →
      ∃ p, locate (T.shape :: ts) p = some (0, [], i) ∧ c₀ i = T.word limbs p) :
    IsC0 (wordOfCell (foldReader ys)) Z c₀ := by
  refine fun x => Function.comp (fun (hx' : x.1 < 512 ∧ x.2 < 8192) π w => ?_) pos_lt
  have i22 := (undo_index (capLog_of hx).1 hx'.1 hx'.2).1
  have s := (steps_sum hx).1
  obtain ⟨p, hl⟩ := spr.descend (x := InnerGame.index T.x.pins.capLog x) (j := 0) (t := T.shape) rfl (by
    show _ / 2 ^ T.steps.sum < 2 ^ T.x.pins.capLog
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact s ▸ i22) T.steps [] (List.append_nil _).symm
  rw [List.sum_nil, pow_zero, Nat.div_one] at hl
  obtain ⟨q, hq, e⟩ := h _ ⟨p, hl⟩
  rw [hp, e, word_at hq]
  exact inner_half ys hx _ hR hx' π w

theorem tree_class {x : Row} (hx : x ∈ classes) (F : Fixed Nw) (keys ps σ t)
    (hn : x.c.n = (classOf keys.length).ln) : (tree F keys ps σ t).x = x := by
  unfold tree
  rw [← hn]
  rcases mem_classes hx with rfl | rfl | rfl <;> rfl

end Aggregate.Iop.Fidelity.Built
