import Aggregate.Circuit.Proof.Fidelity.ShownTree
import Aggregate.Circuit.Proof.Fidelity.Walk
import Aggregate.Circuit.Statement.Fidelity.OnRows
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Fidelity Compressed

open Classical Finset

namespace Aggregate.Iop.Fidelity.Shown

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Ran Aggregate.Iop.InnerGame Aggregate.Iop.Events Aggregate.Iop.WalkGame
open Aggregate.Iop.Fields (K E4)

def HashCalled (X : Model K Q) (D : DB (Cell sorts) sorts.Val) (salt : sorts.Salt) (tag dom : ℕ)
    (w : List K) : Prop :=
  w.length < 2 ^ 24 ∧ Agrees X D (.hash salt (label tag dom) (input w))

theorem _root_.Aggregate.Iop.Mod.Fidelity.lists_cut {X : Model K Q} {s tag ch rs} (h : Lists X s tag ch rs) :
    List.Forall₂ (fun (c : Chain sorts) (cut : List ℕ) => let u := (lastMsg c).1.reverse
      u.length = cut.length ∧ (List.zipWith List.take cut u).map fill = u) ch.prefixes.reverse
      (rs.reverse.map fun r => r.reverse.map List.length) := by
  have one : ∀ r : List (List K), (List.zipWith List.take (r.map List.length) (r.map fill)).map fill = r.map fill := by
    intro r; induction r <;> simp_all [fill]
  induction h with
  | first m r e => exact .cons (by simp only [lastMsg, e, ← List.map_reverse, one]; simp) .nil
  | next k m r _ _ e ih =>
    simp only [Chain.prefixes, List.reverse_cons, List.map_append]
    exact List.rel_append ih (.cons (by simp only [lastMsg, e, ← List.map_reverse, one]; simp) .nil)

structure InnerShown {β : Type} (ys : List (System β)) (d : Doms) (y : System β)
    (D : DB (Cell sorts) sorts.Val) (salt : sorts.Salt) (com bm dg : List K) (t : Ran.Run)
    (ch : Chain sorts) (rows : Pos → Option sorts.Ws) : Prop where
  salt : ch.start.salt = salt
  admits : y.kind.Admits ch.start
  kind : kindOf ys ch.start = some y.kind
  head : y.kind.head ch.start = y.kind.cls.head y.kind.clearAt bm t.s t.clear
  com : cut (y.kind.words 0 ch.start.msg) y.kind.cls.before.length y.kind.coms = com
  dg : cut (y.kind.words 0 ch.start.msg) (y.kind.atS + 1) 7 = dg
  linked : (game ys d).Linked D ch
  runs : (game ys d).runs ch
  hashed : Hashed (game ys d) D ch rows
  accepts : ∀ v, D ch.last = some v → ∀ ρ : List sorts.Txt,
    MM y.kind.cls.pins.n (MessageClaim.word (ρ.map Subtype.val)) t.left.zo t.left.zc = t.left.Mv →
    (∀ i < 5, ClaimFold.Holds (entrySum y.pinned.MU y.pinned.M y.pinned.key)
      (claim y.pinned.MU y.pinned.M y.pinned.Cz y.kind.cls.pins.n 0 t.left i)) →
    ∀ w opened, (∀ p ws, rows p = some ws → opened p = some ws) →
      (game ys d).accepts ⟨ch, [ρ], w, opened⟩ (ch.vals D) v
  cuts : Cut y.kind ch

theorem hashT_salt {X : Model K Q} {s s' : ℕ → K} (h : ∀ i < 7, s i = s' i) :
    hashT X s = hashT X s' := by
  funext dom tag ws i
  unfold hashT
  dsimp only
  congr 1
  funext l
  split_ifs with a <;> first | exact h l (by omega) | exact h 6 (by norm_num) | rfl

theorem ivFs_salt {X : Model K Q} {s s' : ℕ → K} (h : ∀ i < 7, s i = s' i) (tag : K) :
    ivFs X s tag = ivFs X s' tag := by
  unfold ivFs
  rw [List.map_congr_left fun i hi => h i ((List.mem_range.1 hi).trans (by norm_num)), h 6 (by norm_num)]

theorem climbs_head {node : List K → ℕ → K} {top cur : ℕ → K} {a x n : ℕ} {hi : List ℕ}
    {kids : List (List K)} (h : ClimbsBy node top (a :: hi) x cur (kids.drop n)) :
    (kids.getD n []).length = 7 * 2 ^ a ∧
      ∀ i < 7, cur i = (kids.getD n []).getD (7 * (x % 2 ^ a) + i) 0 := by
  have e : kids.getD n [] = (kids.drop n).getD 0 [] := by simp [List.getD_eq_getElem?_getD]
  rw [e]
  cases hk : kids.drop n with
  | nil => rw [hk] at h; exact h.elim
  | cons ws ks => rw [hk] at h; exact ⟨h.1, h.2.1⟩

theorem climbs_nil {node : List K → ℕ → K} {top cur : ℕ → K} {x : ℕ} {kids : List (List K)}
    (h : ClimbsBy node top [] x cur kids) : ∀ i < 7, cur i = top i := by
  cases kids with
  | nil => exact h
  | cons _ _ => exact h.elim

theorem length_entries (i : ℕ) (w : List K) : (Ran.entries i w).length = w.length / 7 := by
  unfold Ran.entries capOrder
  dsimp only
  split_ifs <;> simp

theorem path_of {X : Model K Q} {G : Game sorts} {D : DB (Cell sorts) sorts.Val} {salt : sorts.Salt}
    {s : ℕ → K} (hs : ∀ i < 7, s i = wide salt i)
    (hG : ∀ v i, G.dig v i = v.2 (Fin.castLE (by norm_num) i)) {c : Ran.Class} {t : WalkGame.Shape sorts}
    {cap : List K} {o : Opening K} (hl : t.leafLab = label c.treeTag (c.doms o.tree).1)
    (hn : t.nodeLab = label c.treeTag (c.doms o.tree).2) (hl' : (c.doms o.tree).1 < 2 ^ 24)
    (hn' : (c.doms o.tree).2 < 2 ^ 24) (h : Ran.Opens X c s (t.capLog, t.steps, t.rowLen) cap o)
    (hr : HashCalled X D salt c.treeTag (c.doms o.tree).1 o.row)
    (hk : ∀ w ∈ o.kids, HashCalled X D salt c.treeTag (c.doms o.tree).2 w) :
    Path G D salt t (fun e => digest ((Ran.entries o.tree cap).getD e []) 0) o := by
  obtain ⟨hc, hrow, hx, hcl⟩ := h
  rw [hashT_salt hs, List.sum_reverse] at hcl
  rw [length_entries, hc, List.sum_reverse, Nat.mul_div_cancel_left _ (by norm_num)] at hx
  refine ⟨hrow, hx, fun pre rest hp => ?_⟩
  have sp := climbs_split (lo := rest.reverse) (hi := pre.reverse) (by simpa [hp] using hcl)
  rw [List.length_reverse, List.sum_reverse] at sp
  have cell : (inp o rest.length).length < 2 ^ 24 ∧ ∃ v, D (.hash salt
      (if rest = [] then t.leafLab else t.nodeLab) (input (inp o rest.length))) = some v ∧
      ∀ i : Fin 7, G.dig v i = reached (hashT X (wide salt) (c.doms o.tree).2 (Fields.word c.treeTag))
        (hashT X (wide salt) (c.doms o.tree).1 (Fields.word c.treeTag) o.row) o.kids rest.length i := by
    cases rest with
    | nil =>
      obtain ⟨a, v, hv, e⟩ := hr
      refine ⟨a, v, by simpa [hl, inp] using hv, fun i => ?_⟩
      rw [hG, e i, label_dom _ hl', input_val a]; rfl
    | cons a r =>
      have m : o.kids.getD r.length [] ∈ o.kids := by
        rw [List.getD_eq_getElem _ _ (by simpa using sp.1)]; exact List.getElem_mem _
      obtain ⟨a, v, hv, e⟩ := hk _ m
      refine ⟨a, v, by simpa [hn, inp] using hv, fun i => ?_⟩
      rw [hG, e i, label_dom _ hn', input_val a]; rfl
  obtain ⟨a1, v, hv, e⟩ := cell
  refine ⟨a1, fun a r hr => ?_, v, hv, fun h0 => ?_, fun pre' a h0 => ?_⟩
  · subst hr
    have sp' := climbs_split (lo := r.reverse) (hi := a :: pre.reverse) (by simpa [hp] using hcl)
    rw [List.length_reverse] at sp'
    exact (climbs_head sp'.2).1
  · subst h0
    obtain rfl : t.steps = rest := hp
    funext i
    rw [e, climbs_nil sp.2 i i.2]
    simp [digest]
  · subst h0
    funext i
    have := sp.2
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at this
    rw [e, (climbs_head this).2 i i.2]
    rfl

theorem sizes_eq {T : Sorts} (b : Labels T) (Z : Statement) :
    Ran.sizes Z = (trees b Z).map fun t => (t.capLog, t.steps, t.rowLen) := by
  simp only [Ran.sizes, trees, List.map_append, List.map_map]
  rfl

theorem trees_labels {T : Sorts} (b : Labels T) (Z : Statement) {j : ℕ} {t : WalkGame.Shape T}
    (h : (trees b Z)[j]? = some t) :
    t.leafLab = (if j = 0 then b.regLeaf Z.pins.n else b.leaf) ∧
      t.nodeLab = if j = 0 then b.regNode Z.pins.n else b.node := by
  cases j with
  | zero => obtain rfl := Option.some.inj h; exact ⟨rfl, rfl⟩
  | succ j =>
    have m : t ∈ (trees b Z).tail := by
      rw [← List.getElem?_tail] at h; exact List.mem_of_getElem? h
    simp only [trees, List.cons_append, List.tail_cons, List.nil_append, List.mem_cons,
      List.mem_map] at m
    rcases m with rfl | rfl | rfl | ⟨x, -, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem Spread.entries_le {ts : List (WalkGame.Shape sorts)} {all j : ℕ} (h : Spread ts all) {t : WalkGame.Shape sorts}
    (ht : ts[j]? = some t) : t.first + 2 ^ t.capLog ≤ WalkGame.entries ts t.round := by
  obtain ⟨⟨t₀, t₁, rest, rfl, a0, b0, a1, b1, hrest, -⟩, -⟩ := h
  rcases j with _ | _ | j <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ht
  · subst ht; simp [WalkGame.entries, a0, b0, a1]
  · subst ht; simp [WalkGame.entries, a0, b1, a1]
  · have m := List.mem_of_getElem? ht
    rw [(hrest t m).1, Nat.zero_add]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨by simp [m], by simp⟩, rfl⟩)

theorem Spread.later {ts : List (WalkGame.Shape sorts)} {all j : ℕ} (h : Spread ts all) {t : WalkGame.Shape sorts}
    (ht : ts[j]? = some t) (hj : 2 ≤ j) : t.first = 0 ∧ 0 < t.round ∧ t.round < all := by
  obtain ⟨⟨t₀, t₁, rest, rfl, -, -, -, -, hrest, -⟩, -⟩ := h
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  exact hrest t (List.mem_of_getElem? (by simpa using ht))

theorem mem_later {ts : List (WalkGame.Shape sorts)} {j r : ℕ} :
    (j, r) ∈ (ts.zipIdx.drop 2).map (fun t => (t.2, t.1.round)) ↔
      2 ≤ j ∧ ∃ t ∈ ts[j]?, t.round = r := by
  rw [List.mem_map]
  simp only [Prod.mk.injEq, List.mem_iff_getElem?, List.getElem?_drop,
    List.getElem?_zipIdx, Option.map_eq_some_iff, Option.mem_def]
  constructor
  · rintro ⟨_, ⟨i, t, ht, rfl⟩, rfl, rfl⟩
    exact ⟨by simp, t, by simpa using ht, rfl⟩
  · rintro ⟨h2, t, ht, rfl⟩
    exact ⟨(t, j), ⟨j - 2, t, by rwa [show 2 + (j - 2) = j by omega], by simp; omega⟩, rfl, rfl⟩

noncomputable def rowsOf (ts : List (WalkGame.Shape sorts)) (w : Pos → Option sorts.Ws) (j x : ℕ) : sorts.Ws :=
  if h : ∃ ws p, locate ts p = some (j, [], x) ∧ ws ∈ {a | w p = some a} then h.choose else default

theorem rowsOf_eq {ts : List (WalkGame.Shape sorts)} {w : Pos → Option sorts.Ws} {j x : ℕ} {p : Pos}
    {ws : sorts.Ws} (hp : locate ts p = some (j, [], x)) (hw : w p = some ws) :
    rowsOf ts w j x = ws := by
  have h : ∃ ws p, locate ts p = some (j, [], x) ∧ ws ∈ {a | w p = some a} := ⟨ws, p, hp, hw⟩
  rw [rowsOf, dif_pos h]
  obtain ⟨p', hp', hw'⟩ := h.choose_spec
  rw [locate_inj hp' hp] at hw'
  exact Option.some.inj ((show w p = some _ from hw').symm.trans hw)

theorem digests_entry {w : List K} {e : ℕ} (he : e < w.length / 7) (l : List sorts.Dig) :
    (digests w ++ l)[e]? = some (digest ((Ran.entries 0 w).getD e []) 0) := by
  rw [List.getElem?_append_left (by simpa [digests] using he), digests, List.getElem?_map,
    List.getElem?_range he, Option.map_some]
  congr 1
  funext i
  simp [digest, Ran.entries, List.getD_eq_getElem?_getD, List.getElem?_range he,
    List.getElem?_take_of_lt i.2]

theorem words_eq {k : Kind} {rs : List (List (List K))}
    (hc : rs.reverse.map (fun r => r.reverse.map List.length) = k.cuts) {r : ℕ} {a : List (List K)}
    (hs : ∀ r ∈ rs, ∀ b ∈ r, b.length ≤ 16) (ha : rs.reverse[r]? = some a) {m : sorts.Msg}
    (hm : m.1 = a.map fill) :
    k.words r m = a.reverse.flatten := by
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 ha
  rw [Kind.words, ← hc, ← List.map_drop, List.drop_eq_getElem_cons l, e, hm, List.map_cons,
    ← List.map_reverse, unfill_fill fun b hb =>
      hs a (List.mem_reverse.1 (List.mem_of_getElem? ha)) b (List.mem_reverse.1 hb)]

theorem cells_at {X : Model K Q} {iv z : List K} {rs : List (List (List K))} {r : ℕ}
    {a : List (List K)} (ha : rs.reverse[r]? = some a) :
    ((cells X iv rs).map Prod.fst ++ [z]).getD r [] = a.reverse.flatten := by
  have e : (cells X iv rs).map Prod.fst = rs.reverse.map fun r => r.reverse.flatten := by
    rw [cells_by_calls, List.map_map]
    exact (List.map_map (g := List.flatten) (f := Prod.fst)).symm.trans (by rw [calls_fst, List.map_map]; rfl)
  have l := (List.getElem?_eq_some_iff.1 ha).1
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using l), List.getElem?_map, ha]
  rfl

theorem inner_shown {β : Type} {ys : List (System β)} {d : Doms} (hok : Ok ys d)
    {y : System β} (hy : y ∈ ys) {u : (ℕ → K) → ℕ → K} {D : DB (Cell sorts) sorts.Val}
    {salt : sorts.Salt} {s : ℕ → K} (hs : ∀ i < 7, s i = wide salt i) {com bm dg : List K}
    {t : Ran.Run} {ch : Chain sorts}
    (hF : Ran.Forces (unit u) y.kind.cls y.kind.clearAt y.kind.steps y.pinned.MU y.pinned.M y.pinned.Cz
      y.pinned.key s com bm dg t)
    (hL : Lists (unit u) salt (Fields.word y.kind.cls.tag) ch t.last.ended)
    (hA : ∀ c ∈ ch.prefixes, Agrees (unit u) D c.last)
    (hO : ∀ o ∈ t.opened, HashCalled (unit u) D salt d.tag (y.kind.cls.doms o.tree).1 o.row ∧
      ∀ w ∈ o.kids, HashCalled (unit u) D salt d.tag (y.kind.cls.doms o.tree).2 w)
    (ρ₀ : MsgList)
    (h₀ : MM y.kind.cls.pins.n (MessageClaim.word ρ₀) t.left.zo t.left.zc = t.left.Mv) :
    (game ys d).system.ST D ∨ ∃ rows, InnerShown ys d y D salt com bm dg t ch rows := by
  by_cases hst : (game ys d).system.ST D
  · exact .inl hst
  refine .inr ?_
  obtain ⟨hs1, hbm, hdg, hcom, hcap0, hcl, hsp, h1, hopen, hrun⟩ := hF
  have kok : y.kind.Ok d := (hok.systems y hy).2.2.2.1
  have n12 := kok.n_le
  obtain ⟨-, -, -, -, k1, k2, k3, k4, k5, ksound, klead, krest⟩ := kok
  set k := y.kind with hk
  set h := k.cls.head k.clearAt bm t.s t.clear with hh
  set b := (innerReader ys d).labels with hb
  set ts := trees b (h.on [] 0) with hts
  obtain ⟨krounds, ksites, -⟩ := krest bm t.s t.clear [] hs1
  have spr : Spread ts (innerRounds (h.on [] 0)) := spread _ _
  obtain ⟨c1, c2, c3⟩ := hL.start
  have tree : ∀ o ∈ t.opened, ∃ t' ∈ ts[o.tree]?,
      Ran.Opens (unit u) k.cls s (t'.capLog, t'.steps, t'.rowLen) (t.cap o.tree) o := by
    intro o ho
    obtain ⟨tr, htr, hop⟩ := hopen o ho
    rw [sizes_eq b, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at htr
    obtain ⟨t', ht', rfl⟩ := htr
    exact ⟨t', ht', hop⟩
  let top (j e : ℕ) : sorts.Dig := digest ((Ran.entries j (t.cap j)).getD e []) 0
  have paths : ∀ o ∈ t.opened, ∃ t' ∈ ts[o.tree]?, Path (game ys d) D salt t' (top o.tree) o := by
    intro o ho
    obtain ⟨t', ht', hop⟩ := tree o ho
    obtain ⟨l1, l2⟩ := trees_labels b _ ht'
    refine ⟨t', ht', path_of hs (fun _ _ => rfl) ?_ ?_ ?_ ?_ hop (k1 ▸ (hO o ho).1) (k1 ▸ (hO o ho).2)⟩
    · rw [l1, Ran.Class.doms, k1]; split_ifs
      · rw [k4]; rfl
      · rw [k2]; rfl
    · rw [l2, Ran.Class.doms, k1]; split_ifs
      · rw [k5]; rfl
      · rw [k3]; rfl
    · rw [Ran.Class.doms]; split_ifs
      · exact (hok.doms.2 _ (.inr (.inr ⟨_, .inl k4⟩))).1
      · exact (hok.doms.2 _ (.inl k2)).1
    · rw [Ran.Class.doms]; split_ifs
      · exact (hok.doms.2 _ (.inr (.inr ⟨_, .inr k5⟩))).1
      · exact (hok.doms.2 _ (.inr (.inl k3))).1
  have hw0 : (k.cls.first com bm dg t).length = k.atCap := by
    simp only [Ran.Class.first, List.length_append, List.length_map, List.length_replicate,
      List.length_singleton, hbm, hdg, hcom, hcl, hsp, Kind.atCap, Kind.atClear, Kind.atS,
      Kind.coms, Kind.bms]
  have hc1 : (t.cap 1).length % 7 = 0 ∧ k.atCap + (t.cap 1).length = k.len ∧ t.cap 1 ≠ [] := by
    obtain ⟨tr, htr, e⟩ := h1
    replace htr : (Ran.sizes ((k.cls.head k.clearAt [] 0 []).on [] 0))[1]? = some tr :=
      (sizes_one ((k.cls.head k.clearAt [] 0 []).on [] 0) (h.on [] 0)
        (show k.cls.pins = k.cls.pins from rfl) (show k.cls.ids₁ = k.cls.ids₁ from rfl)).trans htr
    refine ⟨by omega, ?_, List.ne_nil_of_length_pos (by rw [e]; positivity)⟩
    rw [Kind.len, List.getD_eq_getElem?_getD, htr, Option.getD_some, ← e]
  obtain ⟨hreach, hend, hsince⟩ := started_ok (X := unit u) (salt := s) (tag := Fields.word k.cls.tag)
    (k.cls.first com bm dg t) (t.cap 1) hc1.1
  dsimp only at hrun
  set m := started (unit u) s (Fields.word k.cls.tag) (k.cls.first com bm dg t) (t.cap 1) with hm
  have hlen : m.since.length = k.len := by rw [hsince, List.length_append, hw0, hc1.2.1]
  have hne : m.since ≠ [] := by rw [hsince]; simp [hc1.2.2]
  let trs (w : Pos → Option sorts.Ws) : Trees K sorts.Ws :=
    ⟨rowsOf ts w, fun j x => ∃ p, locate ts p = some (j, [], x) ∧ w p ≠ none, t.cap⟩
  have run : ∀ ρ, MM k.cls.pins.n (MessageClaim.word ρ) t.left.zo t.left.zc = t.left.Mv →
      ∀ w : Pos → Option sorts.Ws, (∀ p ws, table ts t.opened p = some ws → w p = some ws) → _ := fun ρ hρ w hw =>
    hrun ρ sorts.Ws (wordOfCell (foldReader ys)) (trs w) hρ rfl fun o ho => by
      obtain ⟨a, p, hp, hr⟩ := table_row hst spr paths ho
      refine ⟨⟨p, hp, by simp [hw p _ hr]⟩, fun i => ?_⟩
      rw [show (trs w).row o.tree o.x = input o.row from rowsOf_eq hp (hw p _ hr), wordOfCell_eq,
        input_val a]
  obtain ⟨out₀, hq₀, -⟩ := run ρ₀ h₀ _ fun _ _ a => a
  obtain ⟨r₀, hr₀, e₀⟩ := first_round (μ := _) (k := _) hq₀ hreach hend hne (hlen ▸ ksound) klead
  have hcuts : t.last.ended.reverse.map (fun r => r.reverse.map List.length) = k.cuts :=
    cuts_eq (h := hq₀) (hw := hw0) (hc := by omega)
  have msg0 : k.words 0 ch.start.msg = k.cls.first com bm dg t ++ t.cap 1 := by
    obtain ⟨a, ha, ea⟩ := hL.msg_zero.2
    rw [words_eq hcuts hL.short ha ea, ← hsince, ← e₀]
    rw [Option.mem_def, ← List.head?_eq_getElem?, List.head?_reverse, hr₀] at ha
    rw [Option.some.inj ha]
  have P := parsed c2 msg0 hs1 (hs1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    hbm hdg hcom hcl hsp h1
  have hkind : kindOf ys ch.start = some k := kindOf_eq hok hy P.admits
  have hhead : (innerReader ys d).head ch.start = some h := by rw [head_eq hkind, P.head]
  have htrees : (reading (innerReader ys d) (foldReader ys)).trees ch.start = ts := by
    simp only [reading, hhead, Option.elim_some]; rfl
  have hadm : (reading (innerReader ys d) (foldReader ys)).admits ch.start := by
    simp [reading, hhead]
  obtain ⟨-, w1, -, -, -, w2⟩ := Walk.walk_sound K Q _ _ (unit u) s _ _ _ _ _ _ _ hreach hend hne (hlen ▸ ksound) hq₀
  rw [length_cells, ← c3, krounds] at w1
  replace w1 : ch.round + 1 = innerRounds (h.on [] 0) := w1
  rw [ivFs_salt hs, hlen] at w2
  refine ⟨table ts t.opened, c1, P.admits, hkind, P.head, P.comAt, P.dgAt,
    hL.linked hA fun _ => rfl, ⟨hadm, ?_⟩, ?_, ?_, by rw [Cut, ← hcuts]; exact lists_cut hL⟩
  · simp only [reading, hhead, Option.elim_some]; omega
  · refine table_hashed hst spr (c1 ▸ paths) (fun p => ?_) (fun _ => rfl) (fun _ => rfl) ?_
    · show (if _ then _ else _) = _
      rw [if_pos hadm, htrees]; rfl
    intro o ho t' ht' e he
    have caps : ∀ pre : Chain sorts, pre.start = ch.start → pre.round = t'.round → ∀ g,
        ((innerReader ys d).caps ch.start t'.round (lastMsg pre))[t'.first + e]? = some g →
        ((game ys d).caps pre)[t'.first + e]? = some g := by
      intro pre a1 a2 g hg
      show (if (reading (innerReader ys d) (foldReader ys)).admits pre.start then List.take
        (WalkGame.entries ((reading (innerReader ys d) (foldReader ys)).trees pre.start) pre.round)
        ((innerReader ys d).caps pre.start pre.round (lastMsg pre)) else [])[_]? = _
      have := spr.entries_le ht'
      rw [a1, if_pos hadm, htrees, a2, List.getElem?_take_of_lt (by omega), hg]
    obtain ⟨t'', ht'', hc, -⟩ := tree o ho
    obtain rfl := Option.some.inj (ht'.symm.trans ht'')
    replace hc : (t.cap o.tree).length = 7 * 2 ^ t'.capLog := hc
    have hent : ∀ w : List K, w.length = 7 * 2 ^ t'.capLog → ∀ j,
        ((Ran.entries j w).map (digest · 0))[e]? = some (digest ((Ran.entries j w).getD e []) 0) := by
      intro w hw j
      have : e < (Ran.entries j w).length := by rw [length_entries, hw]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    generalize hj : o.tree = j at *
    rcases j with _ | _ | j
    · obtain rfl : _ = t' := Option.some.inj ht'
      refine ⟨_, hL.msg_zero.1, rfl, caps (.first ch.start) rfl rfl _ ?_⟩
      have he' : e < (t.cap 0).length / 7 := by
        rw [hc, Nat.mul_div_cancel_left _ (by norm_num)]; exact he
      show ((innerReader ys d).caps ch.start 0 ch.start.msg)[0 + e]? =
        some (digest ((Ran.entries 0 (t.cap 0)).getD e []) 0)
      simp only [innerReader, hkind, Option.elim_some, if_true, P.cap0, ← hcap0, Nat.zero_add]
      exact digests_entry he' _
    · obtain rfl : _ = t' := Option.some.inj ht'
      refine ⟨_, hL.msg_zero.1, rfl, caps (.first ch.start) rfl rfl _ ?_⟩
      have l0 : (digests (com.drop 1)).length = 2 ^ k.cls.pins.capLog := by
        simp [digests, hcom]
      show ((innerReader ys d).caps ch.start 0 ch.start.msg)[2 ^ k.cls.pins.capLog + e]? = _
      simp only [innerReader, hkind, Option.elim_some, if_true, P.cap0, P.cap1]
      rw [List.getElem?_append_right (by omega), l0, Nat.add_sub_cancel_left]
      exact hent _ hc _
    · obtain ⟨f0, f1, f2⟩ := spr.later ht' (by omega)
      obtain ⟨pre, m1, m2, m3, a, ha, m4⟩ := hL.msg (r := t'.round) (by omega)
      refine ⟨pre, m1, m2, caps _ m3 m2 _ ?_⟩
      have site : (j + 1 + 1, t'.round) ∈ (sites 0 k.len k.steps).map fun x => (x.1, x.2.1) := by
        rw [ksites b]; exact mem_later.2 ⟨by omega, t', ht', rfl⟩
      obtain ⟨x₀, hx₀, ex₀⟩ := List.mem_map.1 site
      simp only [innerReader, hkind, Option.elim_some, if_neg f1.ne']
      cases hf : (sites 0 k.len k.steps).find? fun x => x.2.1 = t'.round with
      | none => exact absurd (by simpa using congrArg Prod.snd ex₀) (List.find?_eq_none.1 hf x₀ hx₀)
      | some x =>
        have hx := List.mem_of_find?_eq_some hf
        have hr : x.2.1 = t'.round := by simpa using List.find?_some hf
        have : (x.1, x.2.1) ∈ (sites 0 k.len k.steps).map fun x => (x.1, x.2.1) :=
          List.mem_map.2 ⟨x, hx, rfl⟩
        rw [ksites b] at this
        obtain ⟨g1, t₂, g2, g3⟩ := mem_later.1 this
        obtain ⟨g4, -⟩ := spr.later g2 g1
        have ej : x.1 = j + 1 + 1 := spr.unique (E := 0) g2 ht' (g3.trans hr) (by omega)
          (by positivity) (by omega) (by positivity)
        have ec := w2 x hx
        rw [hr, cells_at ha, ← words_eq hcuts hL.short ha m4, ej] at ec
        simp only [Option.map_some, Option.getD_some, f0, Nat.zero_add, ej]
        rw [show cut (k.words t'.round (lastMsg pre)) x.2.2.1 x.2.2.2 = t.cap (j + 1 + 1) from ec.symm]
        exact hent _ hc _
  · intro v hv ρ hρ five w opened hw
    obtain ⟨out, hq, hgood⟩ := run (ρ.map Subtype.val) hρ opened hw
    obtain ⟨-, -, a1, a2, -, -⟩ :=
      Walk.walk_sound K Q _ _ (unit u) s _ _ _ _ _ _ _ hreach hend hne (hlen ▸ ksound) hq
    obtain ⟨b1, b2⟩ := reread_walk (readQ (innerQ (wordOfCell (foldReader ys)) e4
      (h.on (ρ.map Subtype.val) 0)) k.steps k.len)
      (calls (unit u) (ivFs (unit u) (wide salt) (Fields.word k.cls.tag)) t.last.ended)
      (rowsOf ts opened) t.last.since fun a ha c hc => by
        have m := List.mem_map_of_mem (f := Prod.fst) ha
        rw [calls_fst] at m
        obtain ⟨r, hr, e⟩ := List.mem_map.1 m
        exact hL.short r (List.mem_reverse.1 hr) c (List.mem_reverse.1 (e ▸ hc))
    have ecut : (calls (unit u) (ivFs (unit u) (wide salt) (Fields.word k.cls.tag)) t.last.ended).map
        (fun a => a.1.map List.length) = k.cuts :=
      (List.map_map (g := List.map List.length) (f := Prod.fst)).symm.trans
        (by rw [calls_fst, List.map_map, ← hcuts]; rfl)
    rw [ivFs_salt hs, hlen, cells_by_calls, List.map_map] at a1 a2
    rw [ecut, ← hL.past hA (reading (innerReader ys d) (foldReader ys)) (fun _ _ => rfl)
      (fun _ => rfl) hv] at b1 b2
    replace a1 := b1.trans a1
    replace a2 := fun a (ha : a ∈ _) => a2 a (b2 ▸ ha)
    have eq : (reading (innerReader ys d) (foldReader ys)).q ch.start ρ = reread (readQ
        (innerQ (wordOfCell (foldReader ys)) e4 (h.on (ρ.map Subtype.val) 0)) k.steps k.len) k.cuts := by
      simp only [reading, innerReader, hkind, Option.elim_some]
      rw [P.head]
    have er : (reading (innerReader ys d) (foldReader ys)).rows ch.start
        (fun p => {a | opened p = some a}) = rowsOf ts opened := by
      rw [← htrees]; rfl
    refine ⟨fun _ => [t.last.since], out, ?_, fun h' hh' x hx => ?_, ?_⟩
    · show FlatQ.ends _ (FlatQ.walk _ _ ((reading _ _).q ch.start ρ)) _ = _
      rw [eq, er]; exact a1
    · obtain rfl : h = h' := Option.some.inj (hhead.symm.trans hh')
      exact hgood five x hx
    · show ∀ a ∈ FlatQ.places _ _ _ ((reading _ _).q ch.start ρ), ∃ p,
        locate ((reading _ _).trees ch.start) p = _ ∧ _
      rw [eq, er, htrees]; exact a2

end Aggregate.Iop.Fidelity.Shown
