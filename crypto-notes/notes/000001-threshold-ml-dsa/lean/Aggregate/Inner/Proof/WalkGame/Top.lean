import Aggregate.Inner.Statement.WalkGame
import Aggregate.Outer.Proof.Opening.Frame
import Aggregate.Outer.Proof.Opening.Local
import Aggregate.Outer.Proof.Oracle.Step
open Compressed

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.WalkGame

open Aggregate.Iop.Oracle

variable {T : Sorts} {U Y S : Type}

def depth : Pos → ℕ
  | .cap _ _ => 0
  | .kid p _ => depth p + 1

theorem locate_cap {ts : List (Shape T)} {r e j i : ℕ} {rest : List ℕ}
    (h : locate ts (.cap r e) = some (j, rest, i)) :
    ∃ t, ts[j]? = some t ∧ t.round = r ∧ t.first ≤ e ∧ e < t.first + 2 ^ t.capLog ∧
      rest = t.steps ∧ i = e - t.first := by
  obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 h
  have hp := List.find?_some hx
  have hm := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hx)
  simp only [decide_eq_true_eq] at hp
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨x.1, hm, hp.1, hp.2.1, hp.2.2, rfl, rfl⟩

theorem locate_kid {ts : List (Shape T)} {p : Pos} {k j i : ℕ} {rest : List ℕ}
    (h : locate ts (.kid p k) = some (j, rest, i)) :
    ∃ a i₀, locate ts p = some (j, a :: rest, i₀) ∧ k < 2 ^ a ∧ i = 2 ^ a * i₀ + k := by
  obtain ⟨⟨j₀, l, i₀⟩, hx, he⟩ := Option.bind_eq_some_iff.1 h
  cases l with
  | nil => cases he
  | cons a l =>
    by_cases hk : k < 2 ^ a
    · simp only [hk, if_true, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨a, i₀, hx, hk, rfl⟩
    · simp [hk] at he

theorem locate_tree {ts : List (Shape T)} : ∀ {p : Pos} {j i : ℕ} {rest : List ℕ},
    locate ts p = some (j, rest, i) → ∃ t, ts[j]? = some t ∧ t.round = p.round ∧
      ∃ pre, t.steps = pre ++ rest ∧ pre.length = depth p ∧ i < 2 ^ (t.capLog + pre.sum)
  | .cap r e, j, i, rest, h => by
    obtain ⟨t, ht, hr, h1, h2, rfl, rfl⟩ := locate_cap h
    exact ⟨t, ht, hr, [], rfl, rfl, by simp only [List.sum_nil, Nat.add_zero]; omega⟩
  | .kid p k, j, i, rest, h => by
    obtain ⟨a, i₀, hp, hk, rfl⟩ := locate_kid h
    obtain ⟨t, ht, hr, pre, hs, hl, hi⟩ := locate_tree hp
    refine ⟨t, ht, hr, pre ++ [a], by simp [hs], by simp [depth, hl], ?_⟩
    rw [List.sum_append, List.sum_singleton, ← Nat.add_assoc, pow_add]
    calc 2 ^ a * i₀ + k < 2 ^ a * (i₀ + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ 2 ^ a * 2 ^ (t.capLog + pre.sum) := Nat.mul_le_mul_left _ hi
      _ = _ := Nat.mul_comm _ _

theorem depth_eq {ts : List (Shape T)} {p p' : Pos} {j i i' : ℕ} {rest : List ℕ}
    (h : locate ts p = some (j, rest, i)) (h' : locate ts p' = some (j, rest, i')) :
    depth p = depth p' := by
  obtain ⟨t, ht, -, pre, hs, hl, -⟩ := locate_tree h
  obtain ⟨t', ht', -, pre', hs', hl', -⟩ := locate_tree h'
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  rw [← hl, ← hl', List.append_cancel_right (hs.symm.trans hs')]

theorem locate_inj {ts : List (Shape T)} : ∀ {p p' : Pos} {j i : ℕ} {rest : List ℕ},
    locate ts p = some (j, rest, i) → locate ts p' = some (j, rest, i) → p = p'
  | .cap r e, .cap r' e', _, _, _, h, h' => by
    obtain ⟨t, ht, hr, h1, -, -, hi⟩ := locate_cap h
    obtain ⟨t', ht', hr', h1', -, -, hi'⟩ := locate_cap h'
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    rw [← hr, ← hr', show e = e' by omega]
  | .cap _ _, .kid _ _, _, _, _, h, h' => by simpa [depth] using depth_eq h h'
  | .kid _ _, .cap _ _, _, _, _, h, h' => by simpa [depth] using depth_eq h h'
  | .kid p k, .kid p' k', _, _, rest, h, h' => by
    obtain ⟨a, i₀, hp, hk, hi⟩ := locate_kid h
    obtain ⟨a', i₀', hp', hk', hi'⟩ := locate_kid h'
    obtain ⟨t, ht, -, pre, hs, -, -⟩ := locate_tree hp
    obtain ⟨t', ht', -, pre', hs', -, -⟩ := locate_tree hp'
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    have e : pre ++ [a] = pre' ++ [a'] :=
      List.append_cancel_right (bs := rest) (by simpa using hs.symm.trans hs')
    obtain rfl : a = a' := by simpa using List.append_inj_right' e rfl
    have e1 : k = k' := by
      have := congrArg (· % 2 ^ a) (hi.symm.trans hi')
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] using this
    subst e1
    obtain rfl : i₀ = i₀' :=
      Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) (Nat.add_right_cancel (hi.symm.trans hi'))
    rw [locate_inj hp hp']

def placeSet (j : ℕ) : ℕ → List ℕ → Finset (ℕ × List ℕ × ℕ)
  | c, [] => (Finset.range (2 ^ c)).image fun i => (j, [], i)
  | c, a :: rest => ((Finset.range (2 ^ c)).image fun i => (j, a :: rest, i)) ∪
      placeSet j (c + a) rest

theorem card_placeSet (j : ℕ) : ∀ (l : List ℕ) (c : ℕ), (placeSet j c l).card ≤ places c l
  | [], _ => Finset.card_image_le.trans (Finset.card_range _).le
  | a :: rest, c => (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans (Finset.card_range _).le) (card_placeSet j rest (c + a)))

theorem mem_placeSet (j i : ℕ) (rest : List ℕ) : ∀ (pre : List ℕ) (c : ℕ), i < 2 ^ (c + pre.sum) →
    (j, rest, i) ∈ placeSet j c (pre ++ rest)
  | [], c, h => by
    cases rest with
    | nil => exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 h, rfl⟩
    | cons a l => exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 h, rfl⟩)
  | a :: pre, c, h => Finset.mem_union_right _
      (mem_placeSet j i rest pre (c + a) (by rwa [List.sum_cons, ← Nat.add_assoc] at h))

def allPlaces : List (Shape T) → ℕ → Finset (ℕ × List ℕ × ℕ)
  | [], _ => ∅
  | t :: ts, o => placeSet o t.capLog t.steps ∪ allPlaces ts (o + 1)

theorem card_allPlaces : ∀ (ts : List (Shape T)) (o : ℕ),
    (allPlaces ts o).card ≤ (ts.map fun t => places t.capLog t.steps).sum
  | [], _ => le_rfl
  | _ :: ts, o => (Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_placeSet o _ _) (card_allPlaces ts (o + 1)))

theorem subset_allPlaces {t : Shape T} : ∀ (ts : List (Shape T)) (o j : ℕ), ts[j]? = some t →
    placeSet (o + j) t.capLog t.steps ⊆ allPlaces ts o
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, h => by
    obtain rfl := Option.some.inj h
    exact Finset.subset_union_left
  | _ :: ts, o, j + 1, h => by
    have := subset_allPlaces ts (o + 1) j h
    rw [show o + (j + 1) = o + 1 + j by omega]
    exact this.trans Finset.subset_union_right

theorem encard_shape (hw : ℕ) (ts : List (Shape T)) : Set.encard {p | shapeAt hw ts p ≠ none} ≤
    ((ts.map fun t => places t.capLog t.steps).sum : ℕ) := by
  have loc : ∀ p, shapeAt hw ts p ≠ none → ∃ x, locate ts p = some x := fun p hp => by
    cases h : locate ts p with
    | none => simp [shapeAt, h] at hp
    | some x => exact ⟨x, rfl⟩
  refine (Set.encard_le_encard_of_injOn (t := (allPlaces ts 0 : Set _))
    (f := fun p => (locate ts p).getD (0, [], 0)) (fun p hp => ?_) fun p hp p' hp' he => ?_).trans ?_
  · obtain ⟨⟨j, rest, i⟩, hx⟩ := loc p hp
    obtain ⟨t, ht, -, pre, hs, -, hi⟩ := locate_tree hx
    have := subset_allPlaces ts 0 j ht
    rw [Nat.zero_add, hs] at this
    simpa [hx] using this (mem_placeSet j i rest pre _ hi)
  · obtain ⟨⟨j, rest, i⟩, hx⟩ := loc p hp
    obtain ⟨x', hx'⟩ := loc p' hp'
    simp only [hx, hx', Option.getD_some] at he
    exact locate_inj hx (he ▸ hx')
  · rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast card_allPlaces ts 0

theorem label_of_shape {hw : ℕ} {ts : List (Shape T)} {p : Pos} {lab : T.Lab} {l : ℕ}
    (h : shapeAt hw ts p = some (lab, l)) : ∃ t ∈ ts, lab = t.leafLab ∨ lab = t.nodeLab := by
  obtain ⟨⟨j, rest, i⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.1 h
  refine ⟨t, List.mem_of_getElem? ht, ?_⟩
  cases rest with
  | nil => exact Or.inl (Prod.mk.inj he).1.symm
  | cons a l => exact Or.inr (Prod.mk.inj he).1.symm

namespace Reading
variable (c : Reading T U Y S)

theorem rows_eq {st : Start T} {w : Pos → Set T.Ws} (hw : ∀ p, (w p).Subsingleton) {p : Pos}
    {j x : ℕ} {ws : T.Ws} (hp : locate (c.trees st) p = some (j, [], x)) (hm : ws ∈ w p) :
    c.rows st w j x = ws := by
  have h : ∃ ws p, locate (c.trees st) p = some (j, [], x) ∧ ws ∈ w p := ⟨ws, p, hp, hm⟩
  obtain ⟨p', hp', hm'⟩ := h.choose_spec
  obtain rfl := locate_inj hp hp'
  rw [rows, dif_pos h]
  exact hw p hm' hm

theorem rows_congr {st : Start T} {w w' : Pos → Set T.Ws} {j : ℕ}
    (h : ∀ p x, locate (c.trees st) p = some (j, [], x) → w' p = w p) :
    c.rows st w' j = c.rows st w j := by
  funext x
  have e : (fun ws => ∃ p, locate (c.trees st) p = some (j, [], x) ∧ ws ∈ w' p) =
      fun ws => ∃ p, locate (c.trees st) p = some (j, [], x) ∧ ws ∈ w p :=
    funext fun ws => propext (exists_congr fun p => and_congr_right fun hp => by rw [h p x hp])
  exact congrArg (fun P : T.Ws → Prop => if h : ∃ ws, P ws then h.choose else c.fill) e

end Reading

theorem points_next {G : Game T} {D : DB (Cell T) T.Val} {ch : Chain T} {k : T.CV} {m : T.Msg}
    {p : Pos} {dg : T.Dig} (h : G.Points D (.next ch k m) p dg) :
    p.round ≤ ch.round → G.Points D ch p dg := by
  induction h with
  | cap hpre hc =>
    intro hr
    rcases Chain.mem_prefixes_next.1 hpre with rfl | hpre
    · simp [Pos.round, Chain.round] at hr
    · exact .cap hpre hc
  | kid _ hr hk ih => exact fun h => .kid (ih h) hr hk

theorem words_next {G : Game T} {D : DB (Cell T) T.Val} {ch : Chain T} {k : T.CV} {m : T.Msg}
    {p : Pos} (hp : p.round ≤ ch.round) : G.words D (.next ch k m) p = G.words D ch p :=
  Set.Subset.antisymm (fun _ ⟨dg, h, hr⟩ => ⟨dg, points_next h hp, hr⟩)
    (Game.words_of_mem_prefixes
      (Chain.mem_prefixes_next.2 (Or.inr ch.mem_prefixes_self)) p)

section Walk
variable {Row : Type} {ts : List (Shape T)}

def Before (ts : List (Shape T)) (r j : ℕ) : Prop := ∃ t ∈ ts[j]?, t.round < r

theorem Before.mono {r r' j : ℕ} (h : Before ts r j) (hr : r ≤ r') : Before ts r' j :=
  let ⟨t, ht, hl⟩ := h; ⟨t, ht, lt_of_lt_of_le hl hr⟩

theorem walk_append (ws : ℕ → ℕ → Row) (a : (ℕ → U) × Y) :
    ∀ (tr : List ((ℕ → U) × Y)) (q : FlatQ U Y Row S),
      q.walk ws (tr ++ [a]) = (q.walk ws tr).step ws a.2 a.1
  | [], _ => rfl
  | b :: tr, q => walk_append ws a tr (q.step ws b.2 b.1)

theorem fair_walk [Fintype Y] [Nonempty Y] (ws : ℕ → ℕ → Row) :
    ∀ (tr : List ((ℕ → U) × Y)) (q : FlatQ U Y Row S), q.Fair → (q.walk ws tr).Fair
  | [], _, h => h
  | b :: tr, q, h => fair_walk ws tr _ ((Local.walk_sends ws q b.1 h).2 b.2)

theorem step_before {ws ws' : ℕ → ℕ → Row} {r : ℕ} (h : ∀ j, Before ts (r + 1) j → ws' j = ws j)
    (y : Y) (q : FlatQ U Y Row S) : ∀ n m, q.iop.Ordered n → Timed ts q.iop r →
    (∀ j < n, Before ts (r + 1) j) → q.step ws' y m = q.step ws y m ∧
      ∃ n', (q.step ws y m).iop.Ordered n' ∧ Timed ts (q.step ws y m).iop (r + 1) ∧
        ∀ j < n', Before ts (r + 1) j := by
  induction q with
  | done o => exact fun n _ _ _ hb => ⟨rfl, n, trivial, trivial, hb⟩
  | send M parse k ih => exact fun n m ho ht hb => ih _ n _ (ho _) (ht _) hb
  | commit i M parse k ih =>
      intro n m ho ht hb
      refine ih _ (n + 1) _ (ho.2 _) (ht.2 _) fun j hj => ?_
      by_cases e : j = n
      · obtain ⟨t, ht', hr⟩ := ht.1
        rw [e, ← ho.1]
        exact ⟨t, ht', by omega⟩
      · exact hb j (by omega)
  | chal C μ take k ih => exact fun n m ho ht hb => ⟨rfl, n, ho _, ht _, hb⟩
  | read i t xs k ih =>
      intro n m ho ht hb
      have e : ws' i = ws i := h i (hb i ho.1)
      simp only [FlatQ.step, e]
      exact ih _ n m (ho.2 _) (ht _) hb

theorem walk_before {ws ws' : ℕ → ℕ → Row} : ∀ (tr : List ((ℕ → U) × Y))
    (q : FlatQ U Y Row S) (n r : ℕ), tr ≠ [] → q.iop.Ordered n → Timed ts q.iop r →
    (∀ j < n, Before ts (r + 1) j) → (∀ j, Before ts (r + tr.length) j → ws' j = ws j) →
    q.walk ws' tr = q.walk ws tr ∧
      ∃ n', (q.walk ws tr).iop.Ordered n' ∧ ∀ j < n', Before ts (r + tr.length) j
  | [], _, _, _, h, _, _, _, _ => absurd rfl h
  | [a], q, n, r, _, ho, ht, hb, h => by
      obtain ⟨h1, n', h2, -, h4⟩ := step_before h a.2 q n a.1 ho ht hb
      exact ⟨h1, n', h2, h4⟩
  | a :: b :: tr, q, n, r, _, ho, ht, hb, h => by
      have hl : r + (a :: b :: tr).length = r + 1 + (b :: tr).length := by
        simp only [List.length_cons]; omega
      obtain ⟨h1, n', h2, h3, h4⟩ := step_before (ws := ws) (ws' := ws')
        (fun j hj => h j (hj.mono (by simp only [List.length_cons]; omega))) a.2 q n a.1 ho ht hb
      obtain ⟨h5, h6⟩ := walk_before (b :: tr) (q.step ws a.2 a.1) n' (r + 1) (by simp) h2 h3
        (fun j hj => (h4 j hj).mono (by omega)) (by rw [← hl]; exact h)
      rw [hl]
      refine ⟨?_, h6⟩
      show (q.step ws' a.2 a.1).walk ws' (b :: tr) = _
      rw [h1]
      exact h5

end Walk

namespace Reading
variable {c : Reading T U Y S} {G : Game T} {N : Nums} {D : DB (Cell T) T.Val}

theorem past_next {ch : Chain T} {k : T.CV} {m : T.Msg} {u : T.Val} (hu : D ch.last = some u) :
    c.past (.next ch k m) ((Chain.next ch k m).vals D) =
      c.past ch (ch.vals D) ++ [(c.items (lastMsg ch), c.stream u)] := by
  simp [past, Chain.vals, hu]

theorem length_past {G' : Game T} : ∀ {ch : Chain T}, G'.Linked D ch →
    (c.past ch (ch.vals D)).length = ch.round
  | .first _, _ => rfl
  | .next _ _ _, ⟨hl, _, hu, _⟩ => by
    rw [past_next hu, List.length_append, length_past hl]
    rfl

variable [Fintype Y] [Nonempty Y]

theorem code_fit (ok : c.Ok G N) {st : Start T} {ρ ρ' : List T.Txt}
    (h : (c.game N.κ G).Fit st ρ) (h' : (c.game N.κ G).Fit st ρ') (he : G.code ρ = G.code ρ') :
    ρ = ρ' := by
  by_cases ha : c.admits st
  · exact (ok st ha).2.2.2.2.2.1 ρ ρ' (h.2.1.trans (if_pos ha).le) (h'.2.1.trans (if_pos ha).le) he
  · have := h.1.trans (h.2.1.trans (if_neg ha).le)
    omega

omit [Fintype Y] [Nonempty Y] in
theorem msgList_mem {κ : ℚ} {ch : Chain T} (hr : (c.game κ G).Ready D ch) :
    msgList ((c.game κ G).view D ch) ∈ (c.game κ G).msgLists D ch.start 0 := by
  have h : ((c.game κ G).msgLists D ch.start 0).Nonempty := hr.2.2.1 0 Nat.one_pos
  have e : msgList ((c.game κ G).view D ch) = h.some := dif_pos h
  rw [e]
  exact h.some_mem

theorem msgList_named (ok : c.Ok G N) (hst : ¬ (c.game N.κ G).system.ST D) {ch : Chain T}
    (hr : (c.game N.κ G).Ready D ch) {l : List (List T.Txt)}
    (hl : (c.game N.κ G).Named D ch.start l) : msgList ((c.game N.κ G).view D ch) = l.headD [] := by
  obtain ⟨ρ, rfl⟩ := List.length_eq_one_iff.1 hl.1
  have h1 := hl.2 0 ρ rfl
  exact code_fit ok (msgList_mem hr).1 h1.1 (Game.msgList_cell_unique hst (msgList_mem hr) h1)

omit [Fintype Y] [Nonempty Y] in
theorem rows_com {κ : ℚ} (hst : ¬ (c.game κ G).system.ST D) {st : Start T} (ha : c.admits st)
    {com : Pos → T.Ws} (hc : (c.game κ G).ComIs D st com) :
    c.rows st ((c.game κ G).words D (.first st)) 0 = c.rows st (fun p => {com p}) 0 :=
  c.rows_congr fun p x hp => (Game.words_unique hst _ p).eq_singleton_of_mem
    ((hc ha).2 p ⟨ha, [], x, hp⟩)

theorem doom_keeps (ok : c.Ok G N) {ch : Chain T} {k : T.CV} {m : T.Msg} {u : T.Val}
    (hr : (c.game N.κ G).Ready D (.next ch k m)) (hu : D ch.last = some u)
    (ha : (c.game N.κ G).after ((c.game N.κ G).view D ch) u) :
    (c.game N.κ G).before ((c.game N.κ G).view D (.next ch k m)) := by
  obtain ⟨h0, -, -, -, -, -, hq⟩ := ok ch.start hr.2.1.1
  obtain ⟨-, ho, ht, -⟩ := hq (msgList ((c.game N.κ G).view D ch))
  set ws := c.rows ch.start ((c.game N.κ G).words D ch)
  set ws' := c.rows ch.start ((c.game N.κ G).words D (.next ch k m))
  set tr := c.past ch (ch.vals D) ++ [(c.items (lastMsg ch), c.stream u)] with htr
  have hlen : tr.length = ch.round + 1 := by
    rw [htr, List.length_append, length_past hr.1.1]
    rfl
  have hagree : ∀ j, Before (c.trees ch.start) (0 + tr.length) j → ws' j = ws j := by
    rintro j ⟨t, ht', hlt⟩
    refine c.rows_congr fun p x hp => words_next ?_
    obtain ⟨t', ht'', hround, -⟩ := locate_tree hp
    obtain rfl := Option.some.inj (ht''.symm.trans ht')
    omega
  obtain ⟨h1, n', h2, h3⟩ := walk_before tr _ 2 0 (by simp [htr]) ho ht
    (fun j hj => let ⟨t, ht', hz⟩ := h0 j hj; ⟨t, ht', by omega⟩) hagree
  show Doomed _ (c.good ch.start) (((c.q ch.start (msgList ((c.game N.κ G).view D ch))).walk ws'
    (c.past (.next ch k m) ((Chain.next ch k m).vals D))).iop.tree ws')
  rw [past_next hu, ← htr, h1, Local.tree_congr _ n' _ ws' h2 fun j hj => hagree j (h3 j hj), htr,
    walk_append]
  exact ha

theorem doom_refuses (ok : c.Ok G N) (hst : ¬ (c.game N.κ G).system.ST D) {r : Run T} {u : T.Val}
    (hr : (c.game N.κ G).Ready D r.chain) (hl : (c.game N.κ G).Named D r.chain.start r.named)
    (ho : ∀ p ws, r.opened p = some ws → ws ∈ (c.game N.κ G).words D r.chain p)
    (ha : (c.game N.κ G).after ((c.game N.κ G).view D r.chain) u) :
    ¬ (c.game N.κ G).accepts r (r.chain.vals D) u := by
  rintro ⟨m, out, hend, hgood, hplaces⟩
  have hf := ((ok r.chain.start hr.2.1.1).2.2.2.2.2.2 (r.named.headD [])).1
  set ws' := c.rows r.chain.start ((c.game N.κ G).words D r.chain)
  have hloc := (Local.walk_local (ws' := ws') m _ _ fun a hmem => by
    obtain ⟨p, hp, hne⟩ := hplaces a hmem
    obtain ⟨row, hrow⟩ := Option.ne_none_iff_exists'.1 hne
    rw [c.rows_eq (w := fun p => {w | r.opened p = some w})
      (fun p _ h _ h' => Option.some.inj (h.symm.trans h')) hp hrow]
    exact c.rows_eq (Game.words_unique hst _) hp (ho p row hrow)).2.2
  have hd : Doomed (ENNReal.ofReal N.κ) (c.good r.chain.start)
      (((c.q r.chain.start (r.named.headD [])).walk ws' (c.past r.chain (r.chain.vals D) ++
        [(c.items (lastMsg r.chain), c.stream u)])).iop.tree ws') := by
    rw [walk_append, ← msgList_named ok hst hr hl]
    exact ha
  exact ((open_walk U Y T.Ws S _ ws' m (fair_walk ws' _ _ hf)).2.2 _ _ hd).2 out
    (hloc.trans hend) hgood

theorem doom_line [Fintype T.Val] (hκ : 0 ≤ N.κ)
    (hy : ∀ y, chance {u | c.stream u = y} = 1 / Fintype.card Y) (ok : c.Ok G N) {ch : Chain T}
    (hr : (c.game N.κ G).Ready D ch) (hb : (c.game N.κ G).before ((c.game N.κ G).view D ch)) :
    chance {u | ¬ (c.game N.κ G).after ((c.game N.κ G).view D ch) u} ≤ N.κ := by
  set v := (c.game N.κ G).view D ch
  have hf : (c.left v).Fair := fair_walk _ _ _ ((ok ch.start hr.2.1.1).2.2.2.2.2.2 (msgList v)).1
  have h1 := ((open_walk U Y T.Ws S _ _ (c.items (lastMsg ch)) hf).2.2 _ _ hb).1
  rw [Pr_uniform_eq_chance, ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast hκ)] at h1
  set B := {y | ¬ Doomed (ENNReal.ofReal N.κ) (c.good v.chain.start)
    (((c.left v).step (c.rows v.chain.start v.words) y (c.items (lastMsg ch))).iop.tree
      (c.rows v.chain.start v.words))}
  have h2 := chance_le_of_encard (I := B) (n := B.ncard) (Set.toFinite B).cast_ncard_eq.ge
    (fun y => {u | c.stream u = y}) (B := {u | c.stream u ∈ B}) (p := 1 / Fintype.card Y)
    (by positivity) (fun u hu => ⟨_, hu, rfl⟩) fun y => (hy y).le
  rw [mul_one_div] at h2
  exact h2.trans (by exact_mod_cast h1)

end Reading

theorem walk_rules : WalkRulesStmt := by
  intro T U Y S _ _ _ c G N hκ ⟨hd, hc, hy, hk⟩ ok
  refine ⟨hd, hc, fun st ρ ρ' => Reading.code_fit ok, fun st p lab l hs => ?_, ⟨fun ch => ?_, hk⟩,
    fun ch hr => ⟨?_, fun pre hp => ?_⟩, fun ch hr => ⟨?_, fun _ => le_rfl, fun h => absurd hr.1 h⟩,
    fun st p hp => ?_, fun D st hst hr hx => ?_,
    fun D ch k m u _ hr hu ha => Reading.doom_keeps ok hr hu ha,
    fun D r u hst hr hl ho ha => Reading.doom_refuses ok hst hr hl ho ha,
    fun D ch _ hr hb _ => Reading.doom_line hκ hy ok hr hb, fun _ => ⟨hκ, fun _ => le_rfl⟩,
    fun D st com l hst hr hcom hl hx => ?_⟩
  · by_cases ha : c.admits st
    · obtain ⟨t, ht, h⟩ := label_of_shape ((if_pos ha).symm.trans hs)
      have := (ok st ha).2.2.2.2.1 t ht
      rcases h with rfl | rfl
      exacts [this.1, this.2]
    · cases (if_neg ha).symm.trans hs
  · by_cases ha : c.admits ch.start
    · refine le_trans (le_of_eq (congrArg List.length (if_pos ha))) ?_
      exact (List.length_take_le _ _).trans ((ok _ ha).2.2.2.1 _)
    · exact le_trans (le_of_eq (congrArg List.length (if_neg ha))) (Nat.zero_le _)
  · exact le_trans hr.2 (ok _ hr.1).2.1
  · have hs := Chain.start_of_mem_prefixes hp
    exact ⟨hs ▸ hr.1, hs ▸ lt_of_le_of_lt (Chain.round_le_of_mem_prefixes hp) hr.2⟩
  · have e : {p | (c.game N.κ G).shape ch.start p ≠ none} =
        {p | shapeAt c.hw (c.trees ch.start) p ≠ none} :=
      Set.ext fun p => by simp [Reading.game, hr.1]
    rw [e]
    exact (encard_shape _ _).trans (by exact_mod_cast (ok _ hr.1).2.2.1)
  · obtain ⟨ha, rest, x, hp⟩ := hp
    obtain ⟨t, ht, hr, -⟩ := locate_tree hp
    obtain ⟨t', ht', hz⟩ := (ok st ha).1 0 Nat.two_pos
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    omega
  · obtain ⟨com, hcom⟩ := hr.2.2.2
    have ha : c.admits st := hr.2.1.1
    exact ((ok st ha).2.2.2.2.2.2 _).2.2.2.2 _ (Reading.msgList_mem hr).1
      ((Reading.rows_com hst ha hcom).symm ▸ (hcom ha).1) hx
  · have ha : c.admits st := hr.2.1.1
    have h := ((ok st ha).2.2.2.2.2.2 _).2.2.2.1 _ _ hx
    have e1 := Reading.rows_com hst ha hcom
    have e2 := Reading.msgList_named ok hst hr hl
    show c.holds st (c.rows st (fun p => {com p}) 0) (l.headD [])
    rw [← e1, ← e2]
    exact h

end Aggregate.Iop.WalkGame
