import Aggregate.Circuit.Proof.Fidelity.BuiltReg
import Aggregate.Circuit.Proof.Fidelity.ModJointB
import Aggregate.Circuit.Proof.Fidelity.ShownVerifier
import Aggregate.Outer.Proof.Indices.Cover
import Aggregate.Outer.Proof.Scheme.Top
open Aggregate.Iop.Events Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.InnerGame Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Indices Aggregate.Iop.Mod.InnerGame Aggregate.Iop.Mod.Tables Compressed

open Classical Finset Aggregate.Circuit
open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.WalkGame
open Aggregate.Iop.Fidelity.Shown hiding game Play Ruled Ok kindOf_eq head_eq spread Hosts Called play rowsOf
open Aggregate.Iop.Fidelity.PinsTie (Row)
open Aggregate.Iop.Fidelity.Built (asked hashed cell indexDig hashed_length flat_length flat_digest digests_at dig_any reg_dig locate_head undo_index pos_lt)
open Aggregate.Iop.InnerGame (wordOfCell Labels)
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Bytes Expand)
open Aggregate.Iop.KeyLists (Lst Salt)
open Aggregate.Iop.Mod.Scheme (Fixed Refuses build)
open Aggregate.Iop.Mod.Fidelity.End Aggregate.Iop.Mod.Fidelity.Last

namespace Aggregate.Iop.Mod.Fidelity.KeyTable

open Aggregate.Iop.Fields (K E4)

variable {Nw : ℕ}

theorem mem_classes {x : Row} (h : x ∈ classes) :
    x = ⟨All.moved Pins.c8, pins8, tabs8⟩ ∨ x = ⟨All.moved Pins.c10, pins10, tabs10⟩ ∨
      x = ⟨All.moved Pins.c12, pins12, tabs12⟩ := by
  simpa [classes] using h

theorem depth_le (n : ℕ) : (classOf n).lc - (classOf n).ln ≤ 2 := by
  unfold classOf; split_ifs <;> norm_num

theorem tree_mem (F : Scheme.Fixed Nw) (keys ms σ t) : (tree F keys ms σ t).x ∈ classes := by
  unfold tree classOf
  split_ifs
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem capLog_of {x : Row} (hx : x ∈ classes) :
    (x.pins.capLog = 4 ∨ x.pins.capLog = 5) ∧ x.pins.n ≤ 12 ∧ x.c.descPre.length = 9 := by
  rcases mem_classes hx with rfl | rfl | rfl <;> decide

theorem cells_length (X : Model K Q) (T : Built.Tree) (h : T.x ∈ classes) : (treeCells X T).length ≤ 6000000 := by
  have e : (treeCells X T).length = (T.steps.tails.map fun rest => 2 ^ (22 - rest.sum)).sum := by
    simp only [treeCells, List.length_flatMap, List.length_map, List.length_range]
  rw [e, Built.Tree.steps]
  rcases (capLog_of h).1 with a | a <;> rw [a] <;> decide

theorem regCells_length (X : Model K Q) (F : Scheme.Fixed Nw) (keys : List Bytes) (ms : List (Mat pinned))
    (σ : Salt) : (regCells X F keys ms σ).length ≤ 2 ^ 25 - 2 ^ 20 := by
  have hd : (regCall X F keys ms σ).depth ≤ 2 := depth_le _
  unfold regCells
  dsimp only
  generalize regCall X F keys ms σ = c at *
  rw [List.length_append, List.length_flatMap, List.length_flatMap]
  have a := List.sum_le_card_nsmul ((List.range (2 ^ c.depth)).map fun t => ((c.com t).elim [] fun w =>
    cell c.salt 0 0x1d w.1 :: treeCells X (tree F keys ms σ t)).length) 6000001 fun n hn => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hn
      cases c.com t with
      | none => exact Nat.zero_le _
      | some w => exact Nat.succ_le_succ (cells_length X _ (tree_mem F keys ms σ t))
  have b := List.sum_le_card_nsmul ((List.range c.depth).map fun h =>
    ((List.range (2 ^ (c.depth - 1 - h))).map fun j => cell c.salt 0 0x1e
      (indexDig X c h (2 * j) ++ indexDig X c h (2 * j + 1))).length) 4 fun n hn => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hn
      rw [List.length_map, List.length_range]
      exact Nat.pow_le_pow_right (n := 2) (by norm_num) (show _ ≤ 2 by omega)
  have p : 2 ^ c.depth ≤ 4 := Nat.pow_le_pow_right (n := 2) (by norm_num) hd
  simp only [List.length_map, List.length_range, smul_eq_mul] at a b ⊢
  omega

theorem derived_rows (eA : Expand) (S : Shard) (h : ∀ i < S.nKeys, (S.pk i).length = 1952)
    (bm M w) (hM : ∀ i ∈ bm, (M i).length ≤ 207) :
    Derived pinned eA S ⟨End.rowsOf eA S, bm, M, w⟩ := by
  have old := Built.derived_rows eA ⟨S.nKeys, S.pk, S.absent, 0, 0⟩ h bm M 0 hM
  refine ⟨fun i hi k u hu => ?_, fun π _ i _ t _ c hc u _ => ?_, h, hM⟩
  · have a := k.2
    obtain ⟨h1, h2, h3⟩ := old.keys i hi k u hu
    refine ⟨fun m => ?_, ?_, ?_⟩
    · have b := m.2
      exact (if_neg (by omega)).trans (h1 m)
    · exact (if_neg (by omega)).trans h2
    · exact h3
  · have hc' : c < 2 := hc
    show End.rowsOf eA S π i (37 + 2 * t + c) u = _
    rw [End.rowsOf, if_pos (by omega), show (37 + 2 * t + c - 37) / 2 = t by omega,
      show (37 + 2 * t + c - 37) % 2 = c by omega]

theorem steps_sum {T : Built.Tree} (h : T.x ∈ classes) :
    T.x.pins.capLog + T.steps.sum = 22 ∧ ∀ a ∈ T.steps, a ≤ 2 := by
  rw [Built.Tree.steps]
  rcases (capLog_of h).1 with a | a <;> rw [a] <;> decide

theorem np_half (n : ℕ) : (292 + np n) / 2 + (144 + np n) / 2 = 218 + np n ∧
    2 * ((292 + np n) / 2) = 292 + np n ∧ 2 * ((144 + np n) / 2) = 144 + np n := by
  unfold np; omega

theorem node_length (X : Model K Q) (T : Built.Tree) (rest : List ℕ) (i : ℕ) : (node X T rest i).length =
    match rest with | [] => 218 + np T.x.pins.n | a :: _ => 7 * 2 ^ a := by
  cases rest with
  | nil => simp [node, End.leaf, (np_half _).1]
  | cons a r => exact flat_length (fun _ => hashed_length ..) _

theorem node_short (X : Model K Q) {T : Built.Tree} (h : T.x ∈ classes) {pre rest : List ℕ}
    (e : T.steps = pre ++ rest) (i : ℕ) : (node X T rest i).length < 2 ^ 24 := by
  rw [node_length]
  cases rest with
  | nil =>
    have : 2 ^ (T.x.pins.n / 2) ≤ 2 ^ 6 :=
      Nat.pow_le_pow_right (by norm_num) (by have := (capLog_of h).2.1; omega)
    simp only [np]; omega
  | cons a r =>
    have : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) ((steps_sum h).2 a (by simp [e]))
    dsimp only; omega

theorem node_mem (X : Model K Q) {T : Built.Tree} (h : T.x ∈ classes) {pre rest : List ℕ} {i : ℕ}
    (e : T.steps = pre ++ rest) (hi : i < 2 ^ (T.x.pins.capLog + pre.sum)) :
    cell T.salt 1 (dom T rest) (node X T rest i) ∈ treeCells X T := by
  have s := (steps_sum h).1
  rw [e, List.sum_append] at s
  refine List.mem_flatMap.2 ⟨rest, (List.mem_tails _ _).2 ⟨pre, e.symm⟩, List.mem_map.2 ⟨i, ?_, rfl⟩⟩
  rwa [List.mem_range, show 22 - rest.sum = T.x.pins.capLog + pre.sum by omega]

theorem dom_lt (T : Built.Tree) (rest : List ℕ) : dom T rest < 2 ^ 24 := by
  unfold dom
  split_ifs <;> simp only [doms] <;> omega

theorem leaf_half {β : Type} (ys : List (Shown.System β)) {T : Built.Tree} (h : T.x ∈ classes) (l : InnerStmt)
    (hl : l.R = T.rows) {x : ℕ × ℕ} (hx : x.1 < 512 ∧ x.2 < 8192) (π : Fin 2) (w : ℕ) :
    InnerGame.half (wordOfCell (foldReader ys)) T.x.pins.n π
      (input (node limbs T [] (InnerGame.index T.x.pins.capLog x))) w =
      leafItem pinned Fields.β l T.x.pins.n π x w := by
  obtain ⟨k, y⟩ := x
  obtain ⟨hk, hy⟩ := hx
  have e := (undo_index (k := k) (y := y) (capLog_of h).1 hk hy).2
  have same : ∀ π w, leafItem pinned Fields.β ⟨T.rows, ∅, fun _ => [], 0⟩ T.x.pins.n π (k, y) w =
      leafItem pinned Fields.β l T.x.pins.n π (k, y) w := fun π w => by
    simp only [leafItem, leafVal, keyCol, hl]
  obtain ⟨-, n0, n1⟩ := np_half T.x.pins.n
  have hc : pinned.cols = 144 := rfl
  rw [InnerGame.half, wordOfCell_eq, input_val (node_short limbs h (List.append_nil _).symm _)]
  simp only [node, End.leaf, e]
  have two : π = 0 ∨ π = 1 := by omega
  rcases two with rfl | rfl
  · simp only [if_true, Nat.zero_add]
    split_ifs with a
    · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simpa using same _ _
    · rw [leafItem, hc, if_neg (by simpa using a)]
  · simp only [show ¬ (1 : Fin 2) = 0 by decide, if_false]
    split_ifs with a
    · rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp; omega)]
      simpa using same _ _
    · rw [leafItem, hc, if_neg (by simpa using a)]

noncomputable def shapeOf (T : Built.Tree) : WalkGame.Shape sorts :=
  ⟨0, 0, T.x.pins.capLog, T.steps, label 1 (dom T []), label 1 (dom T [0]), 218 + np T.x.pins.n⟩

noncomputable def capOf (T : Built.Tree) : List K := (List.range (2 ^ T.x.pins.capLog)).flatMap fun e =>
  hashed limbs T.salt 1 (dom T T.steps) (node limbs T T.steps e)

theorem cap_length (T : Built.Tree) : (capOf T).length = 7 * 2 ^ T.x.pins.capLog :=
  flat_length (fun _ => hashed_length ..) _

theorem word_at {T : Built.Tree} {ts p rest i} (h : locate (shapeOf T :: ts) p = some (0, rest, i)) :
    wordAt limbs T p = input (node limbs T rest i) := by
  unfold wordAt
  rw [locate_head h, Option.elim_some]

theorem cap_of {T : Built.Tree} (hx : T.x ∈ classes) {n a : ℕ} {w : List K}
    (hc : input (descriptor limbs T n) = input
      (T.x.c.descPre.map Fields.word ++ cut w a (1 + 7 * 2 ^ T.x.pins.capLog))) :
    cut w (a + 1) (1 + 7 * 2 ^ T.x.pins.capLog - 1) = capOf T := by
  have cl := cap_length T
  unfold capOf at cl
  have c5 : 2 ^ T.x.pins.capLog ≤ 2 ^ 5 :=
    Nat.pow_le_pow_right (by norm_num) (by have := (capLog_of hx).1; omega)
  have e := congrArg Subtype.val hc
  rw [input_val (by simp only [descriptor, List.length_append, List.length_map, List.length_cons,
      cl, (capLog_of hx).2.2]; omega),
    input_val (by
      have : (cut w a (1 + 7 * 2 ^ T.x.pins.capLog)).length ≤ _ := List.length_take_le _ _
      simp only [List.length_append, List.length_map, (capLog_of hx).2.2]; omega),
    descriptor] at e
  have b := congrArg (List.drop 1) (List.append_cancel_left e)
  rw [cut, List.drop_take, List.drop_drop] at b
  exact b.symm

theorem hashed_any {G : Game sorts} {D : DB (Cell sorts) sorts.Val} {T : Built.Tree}
    {st : Start sorts} {ts : List (WalkGame.Shape sorts)} (hx : T.x ∈ classes)
    (hG : G.dig = (base PinsTie.doms).dig) (hlen : ∀ w, G.len w = w.1.length)
    (hkids : ∀ w, G.kids w = (digests w.1).take 4)
    (hshape : ∀ p, G.shape st p = shapeAt 7 (shapeOf T :: ts) p)
    (com : ∀ p, G.isCom st p ↔ ∃ rest i, locate (shapeOf T :: ts) p = some (0, rest, i))
    (hcaps : ∀ e < 2 ^ T.x.pins.capLog, (G.caps (.first st))[e]? = (digests (capOf T))[e]?)
    (hA : ∀ c ∈ treeCells limbs T, Agrees limbs D c) (hs : st.salt = T.salt) :
    Hashed G D (.first st) fun p => if G.isCom st p then some (wordAt limbs T p) else none := by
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
  refine ⟨_, ⟨label 1 (dom T rest), v, ?_, by rw [word_at hl]; exact hs ▸ hv, ev⟩, ?_⟩
  · refine (hshape p).trans ?_
    rw [shapeAt, hl, Option.bind_some, List.getElem?_cons_zero, Option.map_some, word_at hl, hlen,
      input_val short, node_length]
    cases rest <;> rfl
  · cases p with
    | cap r e' =>
      obtain ⟨t, ht, a, -, c, rfl, rfl⟩ := locate_cap hl
      obtain rfl := Option.some.inj ht
      have c' : e' < 2 ^ T.x.pins.capLog := by simpa [shapeOf] using c
      refine ⟨_, List.mem_singleton_self _, a, ?_⟩
      rw [hcaps _ c', digests_at (cap_length T) c', capOf, flat_digest (fun _ => hashed_length ..) c']
      rfl
    | kid q k =>
      obtain ⟨a, j, hq, hk', rfl⟩ := locate_kid hl
      refine ⟨_, if_pos ((com q).2 ⟨_, _, hq⟩), ?_⟩
      obtain ⟨t, ht, -, pre', e', -, -⟩ := locate_tree hq
      obtain rfl := Option.some.inj ht
      have : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num)
        ((steps_sum hx).2 a (by rw [show T.steps = _ from e']; simp))
      rw [hkids, word_at hq, input_val (node_short limbs hx e' j), List.getElem?_take_of_lt (by omega),
        digests_at (node_length limbs T (a :: rest) j) hk', node,
        flat_digest (fun _ => hashed_length ..) hk']

theorem isC0_any {β : Type} (ys : List (Shown.System β)) {T : Built.Tree} {ts : List (WalkGame.Shape sorts)} {all : ℕ}
    (hx : T.x ∈ classes) (spr : Spread (shapeOf T :: ts) all) {Z : Statement} (hp : Z.pins = T.x.pins)
    (hR : Z.l.R = T.rows) {c₀ : ℕ → sorts.Ws}
    (h : ∀ i, (∃ p, locate (shapeOf T :: ts) p = some (0, [], i)) →
      ∃ p, locate (shapeOf T :: ts) p = some (0, [], i) ∧ c₀ i = wordAt limbs T p) :
    InnerGame.IsC0 (wordOfCell (foldReader ys)) Z c₀ := by
  refine fun x => Function.comp (fun (hx' : x.1 < 512 ∧ x.2 < 8192) π w => ?_) pos_lt
  have i22 := (undo_index (capLog_of hx).1 hx'.1 hx'.2).1
  have s := (steps_sum hx).1
  obtain ⟨p, hl⟩ := spr.descend (x := InnerGame.index T.x.pins.capLog x) (j := 0) (t := shapeOf T) rfl (by
    show _ / 2 ^ T.steps.sum < 2 ^ T.x.pins.capLog
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact s ▸ i22) T.steps [] (List.append_nil _).symm
  rw [List.sum_nil, pow_zero, Nat.div_one] at hl
  obtain ⟨q, hq, e⟩ := h _ ⟨p, hl⟩
  rw [hp, e, word_at hq]
  exact leaf_half ys hx _ hR hx' π w

theorem kindOf_eq {β : Type} {ys : List (Shown.System β)} {d : Doms} (ok : Tested ys d) {y : Shown.System β}
    (hy : y ∈ ys) {st : Start sorts} (ha : y.kind.Admits st) : kindOf ys st = some y.kind := by
  cases h : kindOf ys st with
  | none => exact absurd (decide_eq_true ha) (List.find?_eq_none.1 h _ (List.mem_map_of_mem hy))
  | some k =>
    obtain ⟨hk, y', hy', rfl⟩ := kindOf_mem h
    rw [ok.kinds y hy y' hy' st ha hk]

theorem spread {T : Sorts} (b : Labels T) (Z : Statement) :
    Spread (InnerGame.trees b Z) (innerRounds Z.old) := by
  obtain ⟨⟨t₀, t₁, rest, e, h⟩, h2⟩ := Shown.spread b Z.old
  rw [InnerGame.trees, e]
  rw [e] at h2
  refine ⟨⟨_, t₁, rest, rfl, h⟩, fun t ht => ?_⟩
  rcases List.mem_cons.1 ht with rfl | ht
  · exact h2 t₀ List.mem_cons_self
  · exact h2 t (List.mem_cons_of_mem _ ht)

theorem words_of {β : Type} {ys : List (Shown.System β)} {y : Shown.System β} {D : DB (Cell sorts) sorts.Val}
    (ok : Tested ys doms) (hy : y ∈ ys) {T : Built.Tree} (hx : T.x ∈ classes) (hk : y.kind = kind T.x)
    (hA : ∀ c ∈ treeCells limbs T, Agrees limbs D c) {st : Start sorts} (ha : y.kind.Admits st)
    (hs : st.salt = T.salt) {n : ℕ} (hc : input (descriptor limbs T n) = input
      (y.kind.pre.map Fields.word ++ cut (y.kind.words 0 st.msg) y.kind.cls.before.length y.kind.coms)) :
    (Hashed (game ys doms) D (.first st) fun p =>
      if (game ys doms).isCom st p then some (wordAt limbs T p) else none) ∧
    InnerGame.IsC0 (wordOfCell (foldReader ys)) ((headAt y.kind st).on [] T.rows)
      ((InnerGame.reading (innerReader ys doms) (foldReader ys)).rows st
        (fun p => {wordAt limbs T p}) 0) := by
  have hkind := kindOf_eq ok hy ha
  have hhead : (innerReader ys doms).head st = some (headAt y.kind st) := by
    simp only [innerReader, hkind, Option.map_some]
  have hp : (headAt y.kind st).pins = T.x.pins := by rw [hk]; rfl
  obtain ⟨ts, e₀⟩ : ∃ r, InnerGame.trees (innerReader ys doms).labels ((headAt y.kind st).on [] 0) =
      shapeOf T :: r := by
    refine ⟨(InnerGame.trees (innerReader ys doms).labels ((headAt y.kind st).on [] 0)).tail, ?_⟩
    rw [InnerGame.trees, Iop.InnerGame.trees, show ((headAt y.kind st).on [] 0).old.pins = T.x.pins from hp,
      show ((headAt y.kind st).on [] 0).pins = T.x.pins from hp]
    rfl
  have htrees : (InnerGame.reading (innerReader ys doms) (foldReader ys)).trees st = shapeOf T :: ts := by
    simp only [InnerGame.reading, hhead, Option.elim_some, e₀]
  have hadm : (InnerGame.reading (innerReader ys doms) (foldReader ys)).admits st := by
    simp [InnerGame.reading, hhead]
  have spr : Spread (shapeOf T :: ts) _ := e₀ ▸ spread _ _
  have hcoms : y.kind.coms = 1 + 7 * 2 ^ T.x.pins.capLog := by rw [hk]; rfl
  have hpre : y.kind.pre = T.x.c.descPre := by rw [hk]; rfl
  rw [hpre, hcoms] at hc
  refine ⟨hashed_any (ts := ts) hx rfl (fun _ => rfl) (fun _ => rfl)
    (fun p => (if_pos hadm).trans (htrees ▸ rfl))
    (fun p => ⟨fun h => htrees ▸ h.2, fun h => ⟨hadm, htrees ▸ h⟩⟩) (fun e he => ?_) hA hs,
    isC0_any ys hx spr hp rfl fun i ⟨p, hl⟩ => ?_⟩
  · have le : 0 + 2 ^ T.x.pins.capLog ≤ WalkGame.entries (shapeOf T :: ts) 0 :=
      spr.entries_le (j := 0) (t := shapeOf T) rfl
    show (if (InnerGame.reading (innerReader ys doms) (foldReader ys)).admits st then List.take
      (WalkGame.entries ((InnerGame.reading (innerReader ys doms) (foldReader ys)).trees st) 0)
      ((Shown.innerReader ys doms).caps st 0 st.msg) else [])[e]? = _
    rw [if_pos hadm, htrees, List.getElem?_take_of_lt (by omega)]
    simp only [Shown.innerReader, hkind, Option.elim_some, if_true, hcoms, cap_of hx hc]
    exact List.getElem?_append_left (by
      simp only [digests, List.length_map, List.length_range, cap_length]; omega)
  · have h : ∃ ws p, locate ((InnerGame.reading (innerReader ys doms) (foldReader ys)).trees st) p =
        some (0, [], i) ∧ ws ∈ ({wordAt limbs T p} : Set sorts.Ws) := ⟨_, p, htrees ▸ hl, rfl⟩
    rw [Reading.rows, dif_pos h]
    obtain ⟨q, hq, e⟩ := h.choose_spec
    exact ⟨q, htrees ▸ hq, e⟩

theorem tree_class {x : Row} (hx : x ∈ classes) (F : Scheme.Fixed Nw) (keys ms σ t)
    (hn : x.c.n = (classOf keys.length).ln) : (tree F keys ms σ t).x = x := by
  unfold tree
  rw [← hn]
  rcases mem_classes hx with rfl | rfl | rfl <;> rfl

theorem called_of {β : Type} {F : Scheme.Fixed Nw} {ys : List (Shown.System β)} {y : Shown.System β} {x : Row}
    {l : Lst} {ms : List (Mat pinned)} {σ : Salt} {D : DB (Cell sorts) sorts.Val}
    (h3 : ∀ i, F.root (l.map Prod.fst) ms σ i = let c := regCall limbs F (l.map Prod.fst) ms σ
      KeyLists.wd (Ran.num ((indexDig limbs c c.depth 0).getD i 0)))
    (ok : Tested ys doms) (hy : y ∈ ys) (hx : x ∈ classes) (hk : y.kind = kind x)
    (hn : x.c.n = (classOf l.length).ln) (hN : 16143 ≤ Nw) (hl : ¬ Scheme.Refuses l)
    (hA : ∀ c ∈ regCells limbs F (l.map Prod.fst) ms σ, Agrees limbs D c) :
    Last.Called F ys doms D (l.map Prod.fst) ms (Scheme.build F l ms σ) (classOf l.length) y
      (regCall limbs F (l.map Prod.fst) ms σ) (fun t => (tree F (l.map Prod.fst) ms σ t).rows) := by
  obtain ⟨-, -, b1, b2⟩ := (Scheme.layout.2.2 Nw F).2 l ms σ hN hl
  have len : l.length ≤ 16128 := by_contra fun a => hl (.inr (not_le.1 a))
  have hold := (class_all.1 _ len).1
  have kl : (l.map Prod.fst).length = l.length := List.length_map _
  have keys : ∀ t, (shard F (l.map Prod.fst) ms t).nKeys =
      (classOf l.length).keysIn l.length t := fun t => by
    simp only [shard, Class.reg, kl]
  obtain ⟨c, hc⟩ : ∃ c, c = regCall limbs F (l.map Prod.fst) ms σ := ⟨_, rfl⟩
  have dep : c.depth = (classOf l.length).lc - (classOf l.length).ln := by
    rw [hc, ← kl]; rfl
  have com : ∀ t, c.com t = if 0 < (classOf l.length).keysIn l.length t then some (input
      (descriptor limbs (tree F (l.map Prod.fst) ms σ t) ((classOf l.length).keysIn l.length t)))
      else none := fun t => by
    rw [hc, ← keys]; rfl
  have mem : ∀ t w, c.com t = some w → ∀ a ∈ cell c.salt 0 0x1d w.1 ::
      treeCells limbs (tree F (l.map Prod.fst) ms σ t), Agrees limbs D a := fun t w hw a ha => by
    have lt : t < 2 ^ c.depth := by
      have p : 0 < (classOf l.length).keysIn l.length t := by_contra fun n => by
        rw [com, if_neg n] at hw; cases hw
      have q : (classOf l.length).H * t < l.length := by
        have := (lt_min_iff.1 p).2; omega
      rw [dep]
      exact lt_of_mul_lt_mul_left (q.trans_le hold.2.2) (Nat.zero_le _)
    refine hA a (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 (hc ▸ lt), ?_⟩))
    rw [← hc, hw]; exact ha
  rw [← hc]
  refine ⟨⟨?_, dep⟩, ?_, fun t ht => ?_, fun t bm M w hM => ?_, fun t st ha hs hcom => ?_⟩
  · have h6 : (chunks8 (List.ofFn σ)).length = 7 := MessageClaim.chunks8_length 56 _ List.length_ofFn
    rw [b2, hc, inK]
    apply List.ext_getElem (by simp only [List.length_ofFn, List.length_map, List.length_mapIdx, h6])
    intro i i1 i2
    have : i < (chunks8 (List.ofFn σ)).length := by rw [List.length_ofFn] at i1; omega
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_mapIdx, List.getElem_map]
    show Fields.word (cleared i ((chunks8 (List.ofFn σ)).getD i 0).toFin).val = _
    rw [List.getD_eq_getElem _ _ this]
  · rw [reg_dig (G := game ys doms) rfl (fun t _ w hw => mem t w hw _ List.mem_cons_self)
      (fun h hh j hj => hA _ (List.mem_append_right _ (List.mem_flatMap.2
        ⟨h, List.mem_range.2 (hc ▸ hh), List.mem_map.2 ⟨j, List.mem_range.2 (hc ▸ hj), by rw [hc]⟩⟩)))
      _ le_rfl 0 (by positivity)]
    refine congrArg some (funext fun i => ?_)
    rw [b1, h3, hc]
    exact (Shown.word_num _).symm.trans (congrArg Fields.word (Nat.mod_eq_of_lt (num_lt _)).symm)
  · rw [com, if_pos (keys t ▸ ht)]; exact Option.some_ne_none _
  · refine derived_rows _ _ (fun i hi => ?_) _ _ _ hM
    have hi' : i < (classOf l.length).keysIn l.length t := keys t ▸ hi
    have q : (classOf l.length).index t i < l.length := (Class.lt_indices.1 hi').2
    simp only [shard, Class.reg, kl]
    rw [if_pos hi', List.getD_eq_getElem _ _ (kl ▸ q), List.getElem_map]
    exact by_contra fun a => hl (.inl (.inr (.inr (.inr (.inr (.inr ⟨_, List.getElem_mem _, a⟩))))))
  · have tx := tree_class hx F (l.map Prod.fst) ms σ t (kl ▸ hn)
    have := hcom
    rw [com] at this
    split_ifs at this
    rw [hc]
    exact words_of ok hy (tree_mem ..) (tx ▸ hk)
      (fun a ha => mem t _ hcom a (List.mem_cons_of_mem _ ha)) ha (hs.trans (hc ▸ rfl))
      (Option.some.inj this)

end Aggregate.Iop.Mod.Fidelity.KeyTable
