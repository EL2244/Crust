import Aggregate.Circuit.Proof.Fidelity.BuiltReg
import Aggregate.Unregistered.Proof.Fidelity.Pins
import Aggregate.Unregistered.Proof.Fidelity.ShownInner
import Aggregate.Unregistered.Statement.Fidelity.Built
open Aggregate.Iop.Events Aggregate.Iop.Fidelity.Shown.Any Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.InnerGame Compressed

open Classical Finset

namespace Aggregate.Iop.Fidelity.Built.Any

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Placement
open Aggregate.Iop.WalkGame (locate shapeAt locate_cap locate_kid locate_tree)
open Aggregate.Iop.Fidelity.Shown (input label wide unit cut digest digests fill input_val input_self label_dom num_lt word_num)
open Aggregate.Iop.Fidelity.Shown.Any
open Aggregate.Iop.Fidelity.Pinned.Any
open Aggregate.Iop.Fidelity.PinsTie.Any (Row classes mem_classes)
open Aggregate.Iop.InnerGame.Any (IsC0 reading trees half)
open Aggregate.Iop.FoldGame.Any (Pair muWords)
open Aggregate.Iop.Fields (K E4)

theorem dig_hash {G : Game sorts} (hG : G.dig = (base doms).frame.dig) {D : DB (Cell sorts) sorts.Val}
    {s tag dom w} (hd : dom < 2 ^ 24) (hw : w.length < 2 ^ 24) (h : Shown.Any.Agrees limbs D (Shown.Any.cell s tag dom w)) :
    digOf G D () (label tag dom) (salted s w) = some fun i : Fin 7 => hashA limbs s dom (Fields.word tag) w i := by
  obtain ⟨v, hv, e⟩ := h
  rw [digOf, show D (.hash () (label tag dom) (salted s w)) = some v from hv, Option.map_some]
  congr 1
  funext i
  rw [hG]
  refine (e i).trans ?_
  rw [label_dom _ hd, salted, input_val hw]; rfl

theorem dig_any {G : Game sorts} (hG : G.dig = (base doms).frame.dig) {D : DB (Cell sorts) sorts.Val}
    {s tag dom w} (hd : dom < 2 ^ 24) (h2 : dom ≠ 0x2a) (hw : w.length < 2 ^ 24)
    (h : Shown.Any.Agrees limbs D (Shown.Any.cell s tag dom w)) : digOf G D () (label tag dom) (salted s w) =
      some fun i : Fin 7 => (hashed limbs s tag dom w).getD i 0 := by
  rw [dig_hash hG hd hw h]
  exact congrArg some (funext fun i => by rw [hashed_getD, hashA_eq h2])

theorem tree_mem (ts a b n) : (tree ts a b n).x ∈ classes := by
  unfold tree
  cases h : classes.find? fun x => x.c.n = n with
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

theorem tableCells_length (X : Model K Q) (ts a b n) : (tableCells X ts a b n).length ≤ 2 ^ 23 := by
  have := cells_length X _ (tree_mem ts a b n)
  rw [tableCells, List.length_cons]
  omega

theorem steps_sum {T : Tree} (h : T.x ∈ classes) :
    T.x.pins.capLog + T.steps.sum = 22 ∧ ∀ a ∈ T.steps, a ≤ 2 := by
  rw [Tree.steps]
  rcases (capLog_of h).1 with a | a <;> rw [a] <;> decide

theorem np_half (n : ℕ) : (132 + np n) / 2 + (128 + np n) / 2 = 130 + np n ∧
    2 * ((132 + np n) / 2) = 132 + np n ∧ 2 * ((128 + np n) / 2) = 128 + np n := by
  unfold np; omega

theorem node_length (X : Model K Q) (T : Tree) (rest : List ℕ) (i : ℕ) : (T.node X rest i).length =
    match rest with | [] => 130 + np T.x.pins.n | a :: _ => 7 * 2 ^ a := by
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
    Shown.Any.cell T.salt 1 (T.dom rest) (T.node X rest i) ∈ T.cells X := by
  have s := (steps_sum h).1
  rw [e, List.sum_append] at s
  refine List.mem_flatMap.2 ⟨rest, (List.mem_tails _ _).2 ⟨pre, e.symm⟩, List.mem_map.2 ⟨i, ?_, rfl⟩⟩
  rwa [List.mem_range, show 22 - rest.sum = T.x.pins.capLog + pre.sum by omega]

theorem dom_lt (T : Tree) (rest : List ℕ) : T.dom rest < 2 ^ 24 := by
  unfold Tree.dom
  split_ifs <;> simp only [doms, PinsTie.Any.regLeaf, PinsTie.Any.regNode] <;> omega

theorem dom_ne (T : Tree) (rest : List ℕ) : T.dom rest ≠ 0x2a := by
  unfold Tree.dom
  split_ifs <;> simp only [doms, PinsTie.Any.regLeaf, PinsTie.Any.regNode] <;> omega

theorem locate_head {c n n' : ℕ} {s : List ℕ} {a b a' b' : sorts.Lab} {ts : List (WalkGame.Shape sorts)} :
    ∀ {p : Pos} {rest i}, locate (⟨0, 0, c, s, a, b, n⟩ :: ts) p = some (0, rest, i) →
      locate (T := sorts) [⟨0, 0, c, s, a', b', n'⟩] p = some (0, rest, i)
  | .cap r e, rest, i, h => by
    obtain ⟨u, hu, h1, -, h2, rfl, rfl⟩ := locate_cap h
    obtain rfl := Option.some.inj hu
    dsimp only at h1 h2
    subst h1
    simp [locate, show e < 2 ^ c by omega]
  | .kid p k, rest, i, h => by
    obtain ⟨a, j, hp, hk, rfl⟩ := locate_kid h
    simp only [locate, locate_head hp, Option.bind_some, hk, if_true]

theorem inner_half {β : Type} (ys : List (Shown.Any.System β)) {T : Tree} (h : T.x ∈ classes) (l : Circuit.Unregistered.KOk.KInner)
    (hl : l.a = T.a ∧ l.b = T.b) {x : ℕ × ℕ} (hx : x.1 < 512 ∧ x.2 < 8192) (π : Fin 2) (w : ℕ) :
    Any.half (Any.wordOfCell (foldReader ys)) T.x.pins.n π
      (salted T.salt (T.node limbs [] (index T.x.pins.capLog x))) w =
      Any.leafItem Fields.β l T.x.pins.n π x w := by
  obtain ⟨k, y⟩ := x
  obtain ⟨hk, hy⟩ := hx
  have e := (undo_index (k := k) (y := y) (capLog_of h).1 hk hy).2
  have same : ∀ π w, Any.leafItem Fields.β ⟨T.a, T.b, [], fun _ _ => 0⟩ T.x.pins.n π (k, y) w =
      Any.leafItem Fields.β l T.x.pins.n π (k, y) w := fun π w => by
    simp only [Any.leafItem, Any.leafVal, Any.pairCol, Any.pairRow, Circuit.Unregistered.KOk.KInner.rows,
      hl.1, hl.2]
  have zero : 128 + np T.x.pins.n ≤ 2 * w → Any.leafItem Fields.β l T.x.pins.n π (k, y) w = 0 := fun hi => by
    simp only [Any.leafItem, Any.leafVal]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp [wordOf]
  obtain ⟨-, n0, n1⟩ := np_half T.x.pins.n
  rw [Any.half, wordOfCell_eq, salted, input_val (node_short limbs h (List.append_nil _).symm _)]
  simp only [Tree.node, Tree.inner, e]
  have two : π = 0 ∨ π = 1 := by omega
  rcases two with rfl | rfl
  · simp only [if_true, Nat.zero_add]
    split_ifs with a
    · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simpa using same _ _
    · exact (zero (by omega)).symm
  · simp only [show ¬ (1 : Fin 2) = 0 by decide, if_false]
    split_ifs with a
    · rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp; omega)]
      simpa using same _ _
    · exact (zero (by omega)).symm

noncomputable def Tree.shape (T : Tree) : WalkGame.Shape sorts :=
  ⟨0, 0, T.x.pins.capLog, T.steps, label 1 (T.dom []), label 1 (T.dom [0]), 130 + np T.x.pins.n⟩

noncomputable def Tree.cap (T : Tree) : List K := (List.range (2 ^ T.x.pins.capLog)).flatMap fun e =>
  hashed limbs T.salt 1 (T.dom T.steps) (T.node limbs T.steps e)

theorem cap_length (T : Tree) : T.cap.length = 7 * 2 ^ T.x.pins.capLog :=
  flat_length (fun _ => hashed_length ..) _

theorem word_at {T : Tree} {ts p rest i} (h : locate (T.shape :: ts) p = some (0, rest, i)) :
    T.word limbs p = salted T.salt (T.node limbs rest i) := by
  unfold Tree.word
  rw [locate_head h, Option.elim_some]

theorem cap_of {T : Tree} {a : ℕ} {w : List K}
    (e : T.descriptor limbs = T.x.c.descPre.map Fields.word ++ Shown.cut w a (1 + 7 * 2 ^ T.x.pins.capLog)) :
    Shown.cut w (a + 1) (1 + 7 * 2 ^ T.x.pins.capLog - 1) = T.cap := by
  have b := congrArg (List.drop 1) (List.append_cancel_left e)
  rw [Shown.cut, List.drop_take, List.drop_drop] at b
  exact b.symm

theorem hashed_any {G : Game sorts} {D : DB (Cell sorts) sorts.Val} {T : Tree}
    {st : Start sorts} {ts : List (WalkGame.Shape sorts)} (hx : T.x ∈ classes)
    (hG : G.dig = (base doms).frame.dig) (hlen : ∀ w, G.len w = w.2.1.1.length)
    (hkids : ∀ w, G.kids w = (digests w.2.1.1).take 4)
    (hshape : ∀ p, G.shape st p = shapeAt 7 (T.shape :: ts) p)
    (com : ∀ p, G.isCom st p ↔ ∃ rest i, locate (T.shape :: ts) p = some (0, rest, i))
    (hcaps : ∀ e < 2 ^ T.x.pins.capLog, (G.caps (.first st))[e]? = (digests T.cap)[e]?)
    (hA : ∀ c ∈ T.cells limbs, Shown.Any.Agrees limbs D c) :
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
    (dig_any hG (dom_lt T rest) (dom_ne T rest) short (hA _ (node_mem limbs hx e hi)))
  refine ⟨_, ⟨label 1 (T.dom rest), v, ?_, by rw [word_at hl]; exact hv, ev⟩, ?_⟩
  · refine (hshape p).trans ?_
    rw [shapeAt, hl, Option.bind_some, List.getElem?_cons_zero, Option.map_some, word_at hl, hlen, salted,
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
      rw [hkids, word_at hq, salted, input_val (node_short limbs hx e' j), List.getElem?_take_of_lt (by omega),
        digests_at (node_length limbs T (a :: rest) j) hk', Tree.node,
        flat_digest (fun _ => hashed_length ..) hk']

theorem isC0_any {β : Type} (ys : List (Shown.Any.System β)) {T : Tree} {ts : List (WalkGame.Shape sorts)} {all : ℕ}
    (hx : T.x ∈ classes) (spr : Spread (T.shape :: ts) all) {Z : Any.Digested} (hp : Z.pins = T.x.pins)
    (hR : Z.l.a = T.a ∧ Z.l.b = T.b) {c₀ : ℕ → sorts.Ws}
    (h : ∀ i, (∃ p, locate (T.shape :: ts) p = some (0, [], i)) →
      ∃ p, locate (T.shape :: ts) p = some (0, [], i) ∧ c₀ i = T.word limbs p) :
    Any.IsC0 (Any.wordOfCell (foldReader ys)) Z c₀ := by
  refine fun x => Function.comp (fun (hx' : x.1 < 512 ∧ x.2 < 8192) π w => ?_) pos_lt
  have i22 := (undo_index (capLog_of hx).1 hx'.1 hx'.2).1
  have s := (steps_sum hx).1
  obtain ⟨p, hl⟩ := spr.descend (x := index T.x.pins.capLog x) (j := 0) (t := T.shape) rfl (by
    show _ / 2 ^ T.steps.sum < 2 ^ T.x.pins.capLog
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact s ▸ i22) T.steps [] (List.append_nil _).symm
  rw [List.sum_nil, pow_zero, Nat.div_one] at hl
  obtain ⟨q, hq, e⟩ := h _ ⟨p, hl⟩
  rw [hp, e, word_at hq]
  exact inner_half ys hx _ hR hx' π w

theorem words_of {β : Type} {ys : List (Shown.Any.System β)} {y : Shown.Any.System β} {D : DB (Cell sorts) sorts.Val}
    (ok : Ok ys doms) (hy : y ∈ ys) {T : Tree} (hx : T.x ∈ classes) (hk : y.kind = kind T.x)
    (hA : ∀ c ∈ T.cells limbs, Shown.Any.Agrees limbs D c) {st : Start sorts} (ha : y.kind.Admits st)
    (hc : y.kind.Under st (T.descriptor limbs)) :
    (Hashed (game ys doms).frame D (.first st) fun p =>
      if (game ys doms).frame.isCom st p then some (T.word limbs p) else none) ∧
    Any.IsC0 (Any.wordOfCell (foldReader ys)) ((y.kind.head st).on [] T.a T.b)
      ((Any.reading (innerReader ys doms) (foldReader ys)).frame.rows st (fun p => {T.word limbs p}) 0) := by
  have hkind := kindOf_eq ok hy ha
  have hhead := head_eq (d := doms) hkind
  have hp : (y.kind.head st).pins = T.x.pins := by rw [hk]; rfl
  obtain ⟨ts, e₀⟩ : ∃ r, Any.trees (innerReader ys doms).labels (y.kind.head st).blank = T.shape :: r := by
    refine ⟨(Any.trees (innerReader ys doms).labels (y.kind.head st).blank).tail, ?_⟩
    rw [Any.trees, show (y.kind.head st).blank.pins = T.x.pins from hp]
    rfl
  have htrees : (Any.reading (innerReader ys doms) (foldReader ys)).frame.trees st = T.shape :: ts := by
    simp only [Any.reading, hhead, Option.elim_some, e₀]
  have hadm : (Any.reading (innerReader ys doms) (foldReader ys)).frame.admits st := by
    simp [Any.reading, hhead]
  have spr : Spread (T.shape :: ts) _ := e₀ ▸ spread _ _
  have hcoms : y.kind.coms = 1 + 7 * 2 ^ T.x.pins.capLog := by rw [hk]; rfl
  have hpre : y.kind.pre = T.x.c.descPre := by rw [hk]; rfl
  rw [Kind.Under, hpre, hcoms] at hc
  refine ⟨hashed_any (ts := ts) hx rfl (fun _ => rfl) (fun _ => rfl)
    (fun p => (if_pos hadm).trans (htrees ▸ rfl))
    (fun p => ⟨fun h => htrees ▸ h.2, fun h => ⟨hadm, htrees ▸ h⟩⟩) (fun e he => ?_) hA,
    isC0_any ys hx spr hp ⟨rfl, rfl⟩ fun i ⟨p, hl⟩ => ?_⟩
  · have le : 0 + 2 ^ T.x.pins.capLog ≤ WalkGame.entries (T.shape :: ts) 0 :=
      spr.entries_le (j := 0) (t := T.shape) rfl
    show (if (Any.reading (innerReader ys doms) (foldReader ys)).frame.admits st then List.take
      (WalkGame.entries ((Any.reading (innerReader ys doms) (foldReader ys)).frame.trees st) 0)
      ((innerReader ys doms).caps st 0 st.msg) else [])[e]? = _
    rw [if_pos hadm, htrees, List.getElem?_take_of_lt (by omega)]
    simp only [innerReader, hkind, Option.elim_some, if_true, hcoms, cap_of hc]
    exact List.getElem?_append_left (by
      simp only [digests, List.length_map, List.length_range, cap_length]; omega)
  · have h : ∃ ws p, locate ((Any.reading (innerReader ys doms) (foldReader ys)).frame.trees st) p =
        some (0, [], i) ∧ ws ∈ ({T.word limbs p} : Set sorts.Ws) := ⟨_, p, htrees ▸ hl, rfl⟩
    rw [WalkGame.Reading.rows, dif_pos h]
    obtain ⟨q, hq, e⟩ := h.choose_spec
    exact ⟨q, htrees ▸ hq, e⟩

theorem tree_class {x : Row} (hx : x ∈ classes) (ts a b) : (tree ts a b x.c.n).x = x := by
  unfold tree
  rcases mem_classes hx with rfl | rfl | rfl <;> rfl

theorem descriptor_short (X : Model K Q) {T : Tree} (h : T.x ∈ classes) : (T.descriptor X).length < 2 ^ 24 := by
  have c5 : 2 ^ T.x.pins.capLog ≤ 2 ^ 5 :=
    Nat.pow_le_pow_right (by norm_num) (by have := (capLog_of h).1; omega)
  simp only [Tree.descriptor, List.length_append, List.length_map, List.length_cons, (capLog_of h).2.2,
    flat_length fun _ => hashed_length ..]
  omega

variable {β : Type} {ys : List (Shown.Any.System β)} {D : DB (Cell sorts) sorts.Val} {ts : List ℕ} {a b : ℕ → ℕ → ℤ}

theorem root_of {n : ℕ} (hA : ∀ c ∈ tableCells limbs ts a b n, Shown.Any.Agrees limbs D c) :
    ((tree ts a b n).descriptor limbs).length < 2 ^ 24 ∧ digOf (Shown.Any.frame doms) D () (label 0 0x1d)
      (salted (Shown.Any.saltOf ts) ((tree ts a b n).descriptor limbs)) = some (top limbs ts a b n) :=
  have h := descriptor_short limbs (tree_mem ts a b n)
  ⟨h, dig_hash rfl (by norm_num) h (hA _ List.mem_cons_self)⟩

theorem reg_of {y : Shown.Any.System β} {x : Row} (ok : Ok ys doms) (hy : y ∈ ys) (hx : x ∈ classes) (hk : y.kind = kind x)
    (hA : ∀ c ∈ tableCells limbs ts a b x.c.n, Shown.Any.Agrees limbs D c) {st : Start sorts} (ha : y.kind.Admits st)
    (hc : y.kind.Under st ((tree ts a b x.c.n).descriptor limbs)) :
    (Hashed (game ys doms).frame D (.first st) fun p =>
      if (game ys doms).frame.isCom st p then some ((tree ts a b x.c.n).word limbs p) else none) ∧
    Any.IsC0 (Any.wordOfCell (foldReader ys)) ((y.kind.head st).on [] a b)
      ((Any.reading (innerReader ys doms) (foldReader ys)).frame.rows st (fun p => {(tree ts a b x.c.n).word limbs p}) 0) :=
  words_of ok hy (tree_mem ..) ((tree_class hx ts a b).symm ▸ hk) (fun c hc => hA c (List.mem_cons_of_mem _ hc)) ha hc

theorem keyInput_length (pk) : (keyInput pk).length = 244 := by simp [keyInput, Circuit.Unregistered.keyWords]

theorem entries_length {X s} {L : List Pair} (h : ∀ e ∈ L, e.2.length = 64) : (entriesOf X s L).length = L.length := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [entriesOf, List.filterMap_cons, dif_pos (h e List.mem_cons_self)]
    exact congrArg (· + 1) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem pairs_entries {X s} {L : List Pair} (h : ∀ e ∈ L, e.1.length = 1952 ∧ e.2.length = 64) :
    (foldReader ys).pairs (entriesOf X s L) = L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [entriesOf, List.filterMap_cons, dif_pos (h e List.mem_cons_self).2]
    show (keyOf (input (keyInput e.1)).1, e.2) :: (foldReader ys).pairs (entriesOf X s L) = e :: L
    rw [input_val (by rw [keyInput_length]; norm_num), ih fun x hx => h x (List.mem_cons_of_mem _ hx), keyInput,
      keyOf_words (h e List.mem_cons_self).1]

theorem code_entries {X s} {L : List Pair} (h : ∀ e ∈ L, e.2.length = 64) :
    (((entriesOf X s L).map Prod.snd).flatMap fun t =>
      List.ofFn t.2.1 ++ (muWords t.2.2.1).map fun w => Fields.word w.toNat) =
    L.flatMap fun e => (List.range 7).map (hashA X s 0x2b (Fields.word 1) (keyInput e.1)) ++
      (muWords e.2).map fun w => Fields.word w.toNat := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [entriesOf, List.filterMap_cons, dif_pos (h e List.mem_cons_self), List.map_cons, List.flatMap_cons,
      List.flatMap_cons, ← ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    refine congrArg₂ _ (congrArg₂ _ (List.ext_getElem (by simp) fun i _ _ => by
      rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]) rfl) rfl

theorem digests_of {s} {L : List Pair} (h0 : L ≠ []) (h1 : ∀ e ∈ L, e.2.length = 64) (h2 : L.length ≤ 1008)
    (hA : ∀ c ∈ listCells (entriesOf limbs s L), Shown.Any.Agrees limbs D c) :
    Digests doms D (entriesOf limbs s L) (md limbs s L) := by
  have salts : ∀ t ∈ (entriesOf limbs s L).map Prod.snd, t.1 = s := fun t ht => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    obtain ⟨e, he, hx'⟩ := List.mem_filterMap.1 hx
    rw [dif_pos (h1 e he)] at hx'
    obtain rfl := Option.some.inj hx'
    rfl
  have len : ((entriesOf limbs s L).map Prod.snd).length = L.length := (List.length_map _).trans (entries_length h1)
  refine ⟨?_, fun x hx => ?_⟩
  · have c := code_length ((entriesOf limbs s L).map Prod.snd)
    have e : (Shown.Any.frame doms).code ((entriesOf limbs s L).map Prod.snd) = salted s
        (((entriesOf limbs s L).map Prod.snd).flatMap fun t =>
          List.ofFn t.2.1 ++ (muWords t.2.2.1).map fun w => Fields.word w.toNat) := by
      generalize (entriesOf limbs s L).map Prod.snd = ρ at *
      have hs : (ρ.map Prod.fst).headD 0 = s := by
        cases ρ with
        | nil => exact absurd (List.eq_nil_of_length_eq_zero len.symm) h0
        | cons t ρ => exact salts t List.mem_cons_self
      exact Prod.ext hs (Prod.ext rfl (Subtype.ext (if_pos fun t ht => (salts t ht).trans hs.symm)))
    have h := hA _ List.mem_cons_self
    rw [e] at h ⊢
    refine (dig_hash (tag := 1) (dom := 0x2a) rfl (by norm_num) (by rw [c]; omega) h).trans ?_
    rw [code_entries h1]; rfl
  · have hc := hA _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))
    obtain ⟨e, he, hx'⟩ := List.mem_filterMap.1 hx
    rw [dif_pos (h1 e he)] at hx'
    obtain rfl := Option.some.inj hx'
    have l := keyInput_length e.1
    exact ⟨by show (input _).1.length = 244; rw [input_val (by omega), l],
      dig_hash (tag := 1) (dom := 0x2b) rfl (by norm_num) (l.trans_lt (by norm_num)) hc⟩

end Aggregate.Iop.Fidelity.Built.Any
