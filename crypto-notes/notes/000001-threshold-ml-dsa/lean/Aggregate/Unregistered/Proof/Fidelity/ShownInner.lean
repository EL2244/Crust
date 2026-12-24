import Aggregate.Circuit.Proof.Fidelity.ShownVerifier
import Aggregate.Inner.Proof.Events.Top
import Aggregate.Unregistered.Proof.Fidelity.ShownChain
import Aggregate.Unregistered.Proof.Fidelity.ShownRead
open Aggregate.Circuit Aggregate.Circuit.Unregistered Aggregate.Iop.ClaimFold Aggregate.Iop.Fields Aggregate.Iop.FoldGame.Any Aggregate.Iop.Inner.Any Aggregate.Iop.InnerGame.Any Compressed

open Classical Finset
open Aggregate.Circuit.Unregistered.KDefine (Entry GameK RulesK yK)

namespace Aggregate.Iop.Fidelity.Shown.Any

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.WalkGame hiding entries
open Aggregate.Iop.Fidelity.Ran (num e4 entries started)
open Aggregate.Iop.Fidelity.Ran.Any (sizes Forces)
open Aggregate.Iop.InnerGame (Labels proofTree)
open Aggregate.Iop.InnerGame.Any (Head Reader IsC0 trees reading wordOfCell boundaryAt firstBoundary)
open Aggregate.Iop.FoldGame.Any (caps foldGame foldFrame muWords Tested)
open Aggregate.Iop.Events (Hashed digOf)
open Aggregate.Circuit.Unregistered.Gm (claimK)
open Aggregate.Iop.Fields (K E4)

def HashCalled (X : Model K Q) (D : DB (Cell sorts) sorts.Val) (salt : Salt) (tag dom : ℕ)
    (w : List K) : Prop :=
  w.length < 2 ^ 24 ∧ Agrees X D (cell salt tag dom w)

structure InnerShown {β : Type} (ys : List (System β)) (d : Doms) (y : System β)
    (D : DB (Cell sorts) sorts.Val) (salt : Salt) (com : List K) (cnt : K) (dg : List K) (t : Ran.Any.Run)
    (ch : Chain sorts) (rows : Pos → Option sorts.Ws) : Prop where
  salt : ch.start.msg.1 = salt
  admits : y.kind.Admits ch.start
  kind : kindOf ys ch.start = some y.kind
  head : y.kind.head ch.start = y.kind.cls.head y.kind.clearAt (num cnt) t.clear
  com : cut (y.kind.words 0 ch.start.msg) y.kind.cls.before.length y.kind.coms = com
  dg : cut (y.kind.words 0 ch.start.msg) (y.kind.atS + 1) 7 = dg
  linked : (game ys d).frame.Linked D ch
  runs : (game ys d).frame.runs ch
  hashed : Hashed (game ys d).frame D ch rows
  accepts : ∀ v, D ch.last = some v → ∀ ρ : List (KDefine.Entry sorts), num cnt = 16 + ρ.length →
    pt (algebraMap K E4 xK) y.kind.cls.pins.n (FoldGame.Any.rowsOf ((foldReader ys).pairs ρ))
      t.left.cs t.left.cw = t.left.Pv →
    (∀ i < 6, ClaimFold.Holds (entrySum y.pinned.MU y.pinned.M y.pinned.key)
      (claimK y.pinned.MU y.pinned.M y.pinned.Cz y.kind.cls.pins.n 0 t.left i)) →
    ∀ w opened, (∀ p ws, rows p = some ws → opened p = some ws) →
      (game ys d).accepts ⟨ch, [ρ], w, opened⟩ (ch.vals D) v
  cuts : y.kind.Cut ch

theorem path_of {X : Model K Q} {G : Game sorts} {D : DB (Cell sorts) sorts.Val} {salt : Salt}
    {s : ℕ → K} (hs : ∀ i < 7, s i = wide salt i)
    (hG : ∀ v i, G.dig v i = v.2 (Fin.castLE (by norm_num) i)) {c : Ran.Any.Class} {t : WalkGame.Shape sorts}
    {cap : List K} {o : Paths.Opening K} (hl : t.leafLab = label c.treeTag (c.doms o.tree).1)
    (hn : t.nodeLab = label c.treeTag (c.doms o.tree).2) (hl' : (c.doms o.tree).1 < 2 ^ 24)
    (hn' : (c.doms o.tree).2 < 2 ^ 24) (hl2 : (c.doms o.tree).1 ≠ 0x2a) (hn2 : (c.doms o.tree).2 ≠ 0x2a) (h : Ran.Any.Opens X c s (t.capLog, t.steps, t.rowLen) cap o)
    (hr : HashCalled X D salt c.treeTag (c.doms o.tree).1 o.row)
    (hk : ∀ w ∈ o.kids, HashCalled X D salt c.treeTag (c.doms o.tree).2 w) :
    Path G D salt t (fun e => digest ((Ran.entries o.tree cap).getD e []) 0) o := by
  obtain ⟨hc, hrow, hx, hcl⟩ := h
  rw [hashT_salt hs, List.sum_reverse] at hcl
  rw [length_entries, hc, List.sum_reverse, Nat.mul_div_cancel_left _ (by norm_num)] at hx
  refine ⟨hrow, hx, fun pre rest hp => ?_⟩
  have sp := climbs_split (lo := rest.reverse) (hi := pre.reverse) (by simpa [hp] using hcl)
  rw [List.length_reverse, List.sum_reverse] at sp
  have cell : (inp o rest.length).length < 2 ^ 24 ∧ ∃ v, D (.hash ()
      (if rest = [] then t.leafLab else t.nodeLab) (salted salt (inp o rest.length))) = some v ∧
      ∀ i : Fin 7, G.dig v i = reached (hashT X (wide salt) (c.doms o.tree).2 (Fields.word c.treeTag))
        (hashT X (wide salt) (c.doms o.tree).1 (Fields.word c.treeTag) o.row) o.kids rest.length i := by
    cases rest with
    | nil =>
      obtain ⟨a, v, hv, e⟩ := hr
      refine ⟨a, v, by simpa [hl, inp, cell] using hv, fun i => ?_⟩
      rw [hG, e i, label_dom _ hl', hashA_eq hl2, salted, input_val a]; rfl
    | cons a r =>
      have m : o.kids.getD r.length [] ∈ o.kids := by
        rw [List.getD_eq_getElem _ _ (by simpa using sp.1)]; exact List.getElem_mem _
      obtain ⟨a, v, hv, e⟩ := hk _ m
      refine ⟨a, v, by simpa [hn, inp, cell] using hv, fun i => ?_⟩
      rw [hG, e i, label_dom _ hn', hashA_eq hn2, salted, input_val a]; rfl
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

theorem sizes_eq {T : Sorts} (b : Labels T) (Z : Digested) :
    sizes Z = (trees b Z).map fun t => (t.capLog, t.steps, t.rowLen) := by
  simp only [sizes, trees, List.map_append, List.map_map]
  rfl

theorem trees_labels {T : Sorts} (b : Labels T) (Z : Digested) {j : ℕ} {t : WalkGame.Shape T}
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

theorem words_eq {k : Kind} {rs : List (List (List K))}
    (hc : rs.reverse.map (fun r => r.reverse.map List.length) = k.cuts) {r : ℕ} {a : List (List K)}
    (hs : ∀ r ∈ rs, ∀ b ∈ r, b.length ≤ 16) (ha : rs.reverse[r]? = some a) {m : sorts.Msg}
    (hm : m.2.1 = a.map fill) :
    k.words r m = a.reverse.flatten := by
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 ha
  rw [Kind.words, ← hc, ← List.map_drop, List.drop_eq_getElem_cons l, e, hm, List.map_cons,
    ← List.map_reverse, unfill_fill fun b hb =>
      hs a (List.mem_reverse.1 (List.mem_of_getElem? ha)) b (List.mem_reverse.1 hb)]

theorem data_eq (h : Head) (ρ : List FoldGame.Any.Pair) : (h.on ρ 0 0).data = h.blank.data :=
  have e : ∀ (M : Inner.Any.Rm K) p p' i i' l l', Digested.data ⟨p, M, i, l⟩ = Digested.data ⟨p', M, i', l'⟩ :=
    fun _ _ _ _ _ _ _ => by unfold Digested.data; dsimp only
  e ..

theorem inner_shown {β : Type} {ys : List (System β)} {d : Doms} (hok : Ok ys d)
    {y : System β} (hy : y ∈ ys) {u : (ℕ → K) → ℕ → K} {D : DB (Cell sorts) sorts.Val}
    {salt tsalt : Salt} {s s₀ : ℕ → K} (hs : ∀ i < 7, s i = wide salt i) (hs₀ : ∀ i < 7, s₀ i = wide tsalt i)
    {com dg : List K} {cnt : K}
    {t : Ran.Any.Run} {ch : Chain sorts}
    (hF : Forces (unit u) y.kind.cls y.kind.clearAt y.kind.steps y.pinned.MU y.pinned.M y.pinned.Cz
      y.pinned.key s s₀ com cnt dg t)
    (hL : Lists (unit u) salt (Fields.word y.kind.cls.tag) ch t.last.ended)
    (hA : ∀ c ∈ ch.prefixes, Agrees (unit u) D c.last)
    (hO : ∀ o ∈ t.opened,
      HashCalled (unit u) D (if o.tree = 0 then tsalt else salt) d.tag (y.kind.cls.doms o.tree).1 o.row ∧
      ∀ w ∈ o.kids, HashCalled (unit u) D (if o.tree = 0 then tsalt else salt) d.tag (y.kind.cls.doms o.tree).2 w)
    (ρ₀ : List FoldGame.Any.Pair) (g1 : 1 ≤ ρ₀.length) (g2 : ρ₀.length ≤ 2 ^ y.kind.cls.pins.n - 16)
    (g3 : num cnt = 16 + ρ₀.length)
    (h₀ : pt (algebraMap K E4 xK) y.kind.cls.pins.n (FoldGame.Any.rowsOf ρ₀) t.left.cs t.left.cw =
      t.left.Pv) :
    (game ys d).system.ST D ∨ ∃ rows, InnerShown ys d y D salt com cnt dg t ch rows := by
  by_cases hst : (game ys d).system.ST D
  · exact .inl hst
  refine .inr ?_
  obtain ⟨-, hdg, hcom, hcap0, hcl, hsp, h1, hopen, -, -, hrun⟩ := hF
  let sl (j : ℕ) : Salt := if j = 0 then tsalt else salt
  have kok : y.kind.Ok d := (hok.systems y hy).2.2.2.1
  have hs1 : 16 < num cnt := by omega
  have hs2 : num cnt ≤ 2 ^ y.kind.cls.pins.n := by omega
  obtain ⟨-, -, -, -, k1, k2, k3, k4, k5, ksound, klead, krest⟩ := kok
  set k := y.kind with hk
  set h := k.cls.head k.clearAt (num cnt) t.clear with hh
  set b := (innerReader ys d).labels with hb
  set ts := trees b h.blank with hts
  obtain ⟨krounds, ksites, -⟩ := krest (num cnt) t.clear (List.replicate (h.M.s - 16) ([], [])) hs1 hs2
  have spr : Spread ts (innerRounds h.blank) := spread _ _
  obtain ⟨c1, c2, c3⟩ := hL.start
  have tree : ∀ o ∈ t.opened, ∃ t' ∈ ts[o.tree]?,
      Ran.Any.Opens (unit u) k.cls (if o.tree = 0 then s₀ else s) (t'.capLog, t'.steps, t'.rowLen) (t.cap o.tree) o := by
    intro o ho
    obtain ⟨tr, htr, hop⟩ := hopen o ho
    rw [sizes_eq b, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at htr
    obtain ⟨t', ht', rfl⟩ := htr
    exact ⟨t', ht', hop⟩
  let top (j e : ℕ) : sorts.Dig := digest ((Ran.entries j (t.cap j)).getD e []) 0
  have paths : ∀ o ∈ t.opened, ∃ t' ∈ ts[o.tree]?, Path (game ys d).frame D (sl o.tree) t' (top o.tree) o := by
    intro o ho
    obtain ⟨t', ht', hop⟩ := tree o ho
    obtain ⟨l1, l2⟩ := trees_labels b _ ht'
    refine ⟨t', ht', path_of (fun i hi => by simp only [sl]; split_ifs; exacts [hs₀ i hi, hs i hi]) (fun _ _ => rfl)
      ?_ ?_ ?_ ?_ ?_ ?_ hop (k1 ▸ (hO o ho).1) (k1 ▸ (hO o ho).2)⟩
    · rw [l1, Ran.Any.Class.doms, k1]; split_ifs
      · rw [k4]; rfl
      · rw [k2]; rfl
    · rw [l2, Ran.Any.Class.doms, k1]; split_ifs
      · rw [k5]; rfl
      · rw [k3]; rfl
    · rw [Ran.Any.Class.doms]; split_ifs
      · exact (hok.doms.2.2.2 _ (.inr (.inr ⟨_, .inl k4⟩))).1
      · exact (hok.doms.2.2.2 _ (.inl k2)).1
    · rw [Ran.Any.Class.doms]; split_ifs
      · exact (hok.doms.2.2.2 _ (.inr (.inr ⟨_, .inr k5⟩))).1
      · exact (hok.doms.2.2.2 _ (.inr (.inl k3))).1
    · rw [Ran.Any.Class.doms, ← hok.msgList]; split_ifs
      · exact (hok.doms.2.2.2 _ (.inr (.inr ⟨_, .inl k4⟩))).2.1
      · exact (hok.doms.2.2.2 _ (.inl k2)).2.1
    · rw [Ran.Any.Class.doms, ← hok.msgList]; split_ifs
      · exact (hok.doms.2.2.2 _ (.inr (.inr ⟨_, .inr k5⟩))).2.1
      · exact (hok.doms.2.2.2 _ (.inr (.inl k3))).2.1
  have hw0 : (k.cls.first com cnt dg t).length = k.atCap := by
    simp only [Ran.Any.Class.first, List.length_append, List.length_map, List.length_replicate,
      List.length_singleton, hdg, hcom, hcl, hsp, Kind.atCap, Kind.atClear, Kind.atS,
      Kind.coms]
  have hc1 : (t.cap 1).length % 7 = 0 ∧ k.atCap + (t.cap 1).length = k.len ∧ t.cap 1 ≠ [] := by
    obtain ⟨tr, htr, e⟩ := h1
    replace htr : (sizes (k.cls.head k.clearAt 0 []).blank)[1]? = some tr :=
      (sizes_one (k.cls.head k.clearAt 0 []).blank h.blank
        (show k.cls.pins = k.cls.pins from rfl) (show k.cls.ids₁ = k.cls.ids₁ from rfl)).trans htr
    refine ⟨by omega, ?_, List.ne_nil_of_length_pos (by rw [e]; positivity)⟩
    rw [Kind.len, List.getD_eq_getElem?_getD, htr, Option.getD_some, ← e]
  obtain ⟨hreach, hend, hsince⟩ := started_ok (X := unit u) (salt := s) (tag := Fields.word k.cls.tag)
    (k.cls.first com cnt dg t) (t.cap 1) hc1.1
  dsimp only at hrun
  set m := started (unit u) s (Fields.word k.cls.tag) (k.cls.first com cnt dg t) (t.cap 1) with hm
  have hlen : m.since.length = k.len := by rw [hsince, List.length_append, hw0, hc1.2.1]
  have hne : m.since ≠ [] := by rw [hsince]; simp [hc1.2.2]
  let trs (w : Pos → Option sorts.Ws) : Trees K sorts.Ws :=
    ⟨rowsOf ts w, fun j x => ∃ p, locate ts p = some (j, [], x) ∧ w p ≠ none, t.cap⟩
  have run : ∀ ρ : List FoldGame.Any.Pair, num cnt = 16 + ρ.length →
      pt (algebraMap K E4 xK) k.cls.pins.n (FoldGame.Any.rowsOf ρ) t.left.cs t.left.cw = t.left.Pv →
      ∀ w : Pos → Option sorts.Ws, (∀ p ws, table ts sl t.opened p = some ws → w p = some ws) → _ := fun ρ hl hρ w hw =>
    hrun ρ sorts.Ws (wordOfCell (foldReader ys)) (trs w) (by omega) (by omega) hl hρ rfl fun o ho => by
      obtain ⟨a, p, hp, hr⟩ := table_row (G := (game ys d).frame) hst spr paths ho
      refine ⟨⟨p, hp, by simp [hw p _ hr]⟩, fun i => ?_⟩
      rw [show (trs w).row o.tree o.x = salted (sl o.tree) o.row from rowsOf_eq hp (hw p _ hr), wordOfCell_eq,
        salted, input_val a]
  obtain ⟨out₀, hq₀, -⟩ := run ρ₀ g3 h₀ _ fun _ _ a => a
  obtain ⟨r₀, hr₀, e₀⟩ := first_round (μ := _) (k := _) hq₀ hreach hend hne (hlen ▸ ksound) klead
  have hcuts : t.last.ended.reverse.map (fun r => r.reverse.map List.length) = k.cuts :=
    cuts_eq (h := hq₀) (hw := hw0) (hc := by omega)
  have msg0 : k.words 0 ch.start.msg = k.cls.first com cnt dg t ++ t.cap 1 := by
    obtain ⟨a, ha, ea⟩ := hL.msg_zero.2
    rw [words_eq hcuts hL.short ha ea, ← hsince, ← e₀]
    rw [Option.mem_def, ← List.head?_eq_getElem?, List.head?_reverse, hr₀] at ha
    rw [Option.some.inj ha]
  have P := parsed c2 msg0 hs1 hs2 hdg hcom hcl hsp h1
  have hkind : kindOf ys ch.start = some k := kindOf_eq hok hy P.admits
  have hhead : (innerReader ys d).head ch.start = some h := by rw [head_eq hkind, P.head]
  have htrees : (reading (innerReader ys d) (foldReader ys)).frame.trees ch.start = ts := by
    simp only [reading, hhead, Option.elim_some]; rfl
  have hadm : (reading (innerReader ys d) (foldReader ys)).frame.admits ch.start := by
    simp [reading, hhead]
  obtain ⟨-, w1, -, -, -, w2⟩ := Walk.walk_sound K Q _ _ (unit u) s _ _ _ _ _ _ _ hreach hend hne (hlen ▸ ksound) hq₀
  rw [length_cells, ← c3, krounds] at w1
  replace w1 : ch.round + 1 = innerRounds h.blank := w1
  rw [ivFs_salt hs, hlen] at w2
  refine ⟨table ts sl t.opened, c1, P.admits, hkind, P.head, P.comAt, P.dgAt,
    hL.linked hA fun _ => rfl, ⟨hadm, ?_⟩, ?_, ?_, by rw [Kind.Cut, ← hcuts]; exact lists_cut hL⟩
  · simp only [reading, hhead, Option.elim_some]; omega
  · refine table_hashed (G := (game ys d).frame) hst spr paths (fun p => ?_) (fun _ => rfl) (fun _ => rfl) ?_
    · show (if _ then _ else _) = _
      rw [if_pos hadm, htrees]; rfl
    intro o ho t' ht' e he
    have caps : ∀ pre : Chain sorts, pre.start = ch.start → pre.round = t'.round → ∀ g,
        ((innerReader ys d).caps ch.start t'.round (lastMsg pre))[t'.first + e]? = some g →
        ((game ys d).frame.caps pre)[t'.first + e]? = some g := by
      intro pre a1 a2 g hg
      show (if (reading (innerReader ys d) (foldReader ys)).frame.admits pre.start then List.take
        (WalkGame.entries ((reading (innerReader ys d) (foldReader ys)).frame.trees pre.start) pre.round)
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
          (Nat.add_pos_right _ (Nat.two_pow_pos _)) (by omega) (Nat.add_pos_right _ (Nat.two_pow_pos _))
        have ec := w2 x hx
        rw [hr, cells_at ha, ← words_eq hcuts hL.short ha m4, ej] at ec
        simp only [Option.map_some, Option.getD_some, f0, Nat.zero_add, ej]
        rw [show cut (k.words t'.round (lastMsg pre)) x.2.2.1 x.2.2.2 = t.cap (j + 1 + 1) from ec.symm]
        exact hent _ hc _
  · intro v hv ρ hl hρ five w opened hw
    obtain ⟨out, hq, hgood⟩ := run ((foldReader ys).pairs ρ)
      (by rw [FoldGame.Any.Reader.pairs, List.length_map]; exact hl) hρ opened hw
    obtain ⟨-, -, a1, a2, -, -⟩ :=
      Walk.walk_sound K Q _ _ (unit u) s _ _ _ _ _ _ _ hreach hend hne (hlen ▸ ksound) hq
    obtain ⟨b1, b2⟩ := reread_walk (readQ (innerQ (wordOfCell (foldReader ys)) e4
      (h.on ((foldReader ys).pairs ρ) 0 0)) k.steps k.len)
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
    rw [ecut, ← hL.past hA (reading (innerReader ys d) (foldReader ys)).frame (fun _ _ => rfl)
      (fun _ => rfl) hv] at b1 b2
    replace a1 := b1.trans a1
    replace a2 := fun a (ha : a ∈ _) => a2 a (b2 ▸ ha)
    have eq : (reading (innerReader ys d) (foldReader ys)).q ch.start ρ = reread (readQ
        (innerQ (wordOfCell (foldReader ys)) e4 (h.on ((foldReader ys).pairs ρ) 0 0)) k.steps k.len) k.cuts := by
      simp only [reading, innerReader, hkind, Option.elim_some]
      rw [P.head]
    have er : (reading (innerReader ys d) (foldReader ys)).frame.rows ch.start
        (fun p => {a | opened p = some a}) = rowsOf ts opened := by
      rw [← htrees]; rfl
    refine ⟨fun _ => [t.last.since], out, ?_, fun h' hh' x hx => ?_, ?_⟩
    · show FlatQ.ends _ (FlatQ.walk _ _ ((reading _ _).q ch.start ρ)) _ = _
      rw [eq, er]; exact a1
    · obtain rfl : h = h' := Option.some.inj (hhead.symm.trans hh')
      exact data_eq h _ ▸ hgood five x hx
    · show ∀ a ∈ FlatQ.places _ _ _ ((reading _ _).q ch.start ρ), ∃ p,
        locate ((reading _ _).frame.trees ch.start) p = _ ∧ _
      rw [eq, er, htrees]; exact a2

theorem InnerShown.accepted {β : Type} {ys : List (System β)} {d : Doms} {y : System β} {D : DB (Cell sorts) sorts.Val}
    {salt com cnt t ch rows} {dg : sorts.Dig} (s : InnerShown ys d y D salt com cnt (List.ofFn dg) t ch rows)
    (hst : ¬ (game ys d).system.ST D) {ρ : List (KDefine.Entry sorts)} (h1 : 1 ≤ ρ.length)
    (h2 : ρ.length ≤ 2 ^ y.kind.cls.pins.n - 16) (hc : num cnt = 16 + ρ.length) (hd : Digests d D ρ dg)
    {C0 : Pos → sorts.Ws} (hder : (game ys d).frame.derived ch.start C0)
    (hreg : Hashed (game ys d).frame D (.first ch.start) fun x =>
      if (game ys d).frame.isCom ch.start x then some (C0 x) else none)
    {u} (hu : D ch.last = some u) (hacc : ∀ opened, (∀ p ws, rows p = some ws → opened p = some ws) →
      (game ys d).accepts ⟨ch, [ρ], C0, opened⟩ (ch.vals D) u) :
    ∃ opened, (foldGame (foldReader ys) (game ys d)).Accepted D ⟨ch, [ρ], C0, opened⟩ := by
  have hh := head_eq (d := d) s.kind
  have hl : (game ys d).frame.inner ch.start := fun h => by
    change (innerReader ys d).head _ = none at h
    rw [hh] at h; cases h
  have hw : (game ys d).frame.weight ch.start = ρ.length := by
    change ((innerReader ys d).head ch.start).elim 0 _ = _
    rw [hh, s.head, hc]; exact Nat.add_sub_cancel_left ..
  have hptr : (game ys d).frame.msgPtrs ch.start = [dg] := by
    change [(kindOf ys ch.start).elim 0 _] = _
    rw [s.kind, Option.elim_some, s.dg, digest_ofFn]
  have hroom : (game ys d).frame.room ch.start = 2 ^ y.kind.cls.pins.n - 16 := by
    refine (if_pos hl).trans ?_
    change ((innerReader ys d).head ch.start).elim 0 _ = _
    rw [hh]; rfl
  have hrows := s.hashed
  have hlink := s.linked
  have hruns := s.runs
  have hmem : ρ ∈ (game ys d).lists D ch.start 0 := by
    obtain ⟨v, hv, hdv⟩ := Option.map_eq_some_iff.1 hd.1
    refine ⟨⟨⟨by simpa using h1, by rw [hroom]; simpa using h2, fun _ => by rw [hw]; simp⟩, v, hv, ?_⟩, fun x hx => ?_⟩
    · rw [hptr, ← hdv]; rfl
    · obtain ⟨u, hu, hdu⟩ := Option.map_eq_some_iff.1 (hd.2 x hx).2
      exact ⟨(hd.2 x hx).1, u, hu, hdu⟩
  generalize game ys d = G at *
  generalize foldReader ys = F at *
  let opened : Pos → Option sorts.Ws := fun p => if G.frame.isCom ch.start p then some (C0 p) else rows p
  have hext : ∀ p ws, rows p = some ws → opened p = some ws := fun p ws h => by
    by_cases hc : G.frame.isCom ch.start p
    · have a := hrows.mem_words p ws h
      have c := Game.words_of_mem_prefixes (Chain.first_mem_prefixes ch) p
        (hreg.mem_words p (C0 p) (if_pos hc))
      simp only [opened, if_pos hc, Game.words_unique (G := G.frame) hst _ _ a c]
    · simp only [opened, if_neg hc, h]
  have caps : ∀ pre ∈ ch.prefixes, (foldGame F G).frame.caps pre = G.frame.caps pre := fun pre h => by
    simp [foldGame, foldFrame, Chain.start_of_mem_prefixes h, hl]
  have hN : (foldGame F G).Named D ch.start [ρ] := by
    refine (named_inner hl).2 ⟨by simp [hptr], fun i ρ' hi => ?_⟩
    cases i with
    | succ i => simp at hi
    | zero => cases hi; exact hmem
  have hN' : (foldGame F G).frame.Named D ch.start [ρ.map Prod.snd] := ⟨hN.1, fun i ρ' hi => by
    cases i with
    | succ i => simp at hi
    | zero => cases hi; exact (hN.2 0 ρ rfl).1⟩
  refine ⟨opened, ⟨FoldGame.Any.linked_iff.2 hlink, (if_pos hl).mpr hruns, hN',
    fun _ => ⟨hder, fun p hc => if_pos hc⟩, ?_⟩, hN, u, hu, (if_pos hl).mpr (hacc opened hext)⟩
  intro p ws h
  replace h : opened p = some ws := h
  by_cases hc : G.frame.isCom ch.start p
  · obtain ⟨dg, hres, hm⟩ := hreg p ws (by simpa only [opened, if_pos hc] using h)
    refine ⟨dg, (resolves_inner hl).2 hres, ?_⟩
    cases p with
    | cap i e =>
      obtain ⟨pre, hpre, hi, he⟩ := hm
      have hpre' := Chain.mem_prefixes_trans hpre (Chain.first_mem_prefixes ch)
      exact ⟨pre, hpre', hi, caps pre hpre' ▸ he⟩
    | kid p' k =>
      obtain ⟨ws', hw', hk⟩ := hm
      by_cases hc' : G.frame.isCom ch.start p'
      · exact ⟨ws', show opened p' = some ws' by simpa only [opened, if_pos hc'] using hw', hk⟩
      · simp only [if_neg hc'] at hw'; cases hw'
  · obtain ⟨dg, hres, hm⟩ := hrows p ws (by simpa only [opened, if_neg hc] using h)
    refine ⟨dg, (resolves_inner hl).2 hres, ?_⟩
    cases p with
    | cap i e =>
      obtain ⟨pre, hpre, hi, he⟩ := hm
      exact ⟨pre, hpre, hi, caps pre hpre ▸ he⟩
    | kid p' k =>
      obtain ⟨ws', hw', hk⟩ := hm
      exact ⟨ws', hext _ _ hw', hk⟩

end Aggregate.Iop.Fidelity.Shown.Any
