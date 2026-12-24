import LedgerRules.SafeTry
import LedgerRules.WitnessedChains
/-! A core whose list asks go to the read box loses syncList: a held note ages through empty blocks past its epoch. -/
set_option linter.unusedSectionVars false
namespace LedgerRules
open List
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {mde : Mode} {w : World c}
/-- a list ask with the birth row wants more than one private read -/
def Boxed (c : Core W) : Prop := ∀ ks dk ch y lo hi ex co q, lo < hi →
  c.ask ks dk ch y { lo, hi, mode := 0, birth := true } ex co = some q → 1 < (c.want q.1).length
theorem session_none (b : Boxed c) {a m lo hi t d} (l : lo < hi) : session E w a m 0 lo hi true t d = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun z h => ?_
  replace h := bind_some h; obtain ⟨n, -, h⟩ := h
  replace h := bind_some h; obtain ⟨v, r, h⟩ := h
  replace h := bind_some h; obtain ⟨q, hq, h⟩ := h
  replace h := bind_some h; obtain ⟨_, g, -⟩ := h
  have g := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (guard_some.1 g)).1).2
  replace r := bind_some r; obtain ⟨v1, s1, r⟩ := r
  replace r := bind_some r; obtain ⟨v2, s2, r⟩ := r
  cases r
  replace s2 := bind_some s2; obtain ⟨_, -, s2⟩ := s2
  replace s2 := bind_some s2; obtain ⟨_, -, s2⟩ := s2
  have e : v.asks = v1.asks := by cases s2; rfl
  replace s1 := bind_some s1; obtain ⟨_, -, s1⟩ := s1
  replace s1 := bind_some s1; obtain ⟨_, -, s1⟩ := s1
  cases s1
  rw [e] at hq
  simp only [World.emit, World.save, getLast?_concat, Option.bind_some] at hq
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hq
  obtain ⟨_, -, hy⟩ := Option.bind_eq_some_iff.1 hy
  have := b _ _ _ _ _ _ _ _ _ l hy
  simp at g; omega
variable (mde w) in
/-- a fair world with a held note, under a tip of length k whose transactions are all of epoch 0 -/
def aged (k : Nat) : Bool := fair mde w && w.nodes.zipIdx.any fun (n, t) => n.chain.length == k && n.path.contains t &&
  n.exec.all (·.epoch == 0) && (held w n).any (·.2.2 ≤ t)
theorem addBlock_ev {tip b tab hd vs} : ∃ i p e f ok, (addBlock E w tip b tab hd vs true).ev = .block i p e vs f true ok :: w.ev := by
  unfold addBlock
  split
  · exact ⟨_, _, _, _, _, rfl⟩
  · dsimp only
    generalize hw : World.nameChg w _ = w1
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ nameChg_eq _ _
    exact ⟨_, _, _, _, _, rfl⟩
theorem aged_step (nil : ∀ ch, c.txs (c.mkBlk ch []) = []) (sv : win mde E w .survive = false) {k} (lt : k + 1 < 2 ^ 24) (h : aged mde w k = true) :
    ∃ t v, step E w (.mine t []) = some v ∧ aged mde v (k + 1) = true := by
  simp only [aged, Bool.and_eq_true, any_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨fr, ⟨n, t⟩, m, ⟨⟨a, b⟩, e⟩, y, hy, yt⟩ := h
  have hn := mem_zipIdx_iff_getElem?.1 m
  have tl : t < w.nodes.length := (List.getElem?_eq_some_iff.1 hn).1
  simp only [win, Game.classI, Game.ever, fr, Bool.false_eq_true, ite_false, Bool.or_true, Bool.true_and] at sv
  have := any_eq_false.1 sv _ m
  simp only [winAt, Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isNone_eq_false_iff] at this
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 this.1
  obtain ⟨n', ks, tb, st, a', mx, hk, f, eu⟩ := tryMine_iff.1 hu
  cases hn.symm.trans a'
  obtain ⟨tb', ss, x⟩ := extend_iff.2 ⟨n, tb, st, hn, f, eu⟩
  refine ⟨t, _, step_mine hn mx hk, ?_⟩
  obtain ⟨S, nd, -⟩ := addBlock_eq (E := E) (tip := t) (b := c.mkBlk n.chain (ks.map (·.pack))) (tab := ks.flatMap (·.tab))
    (held := (ks.flatMap fun k => (c.claims k.pack).2).filter w.log.contains) hk
  obtain ⟨_, _, _, _, _, ev⟩ := addBlock_ev (E := E) (w := w) (tip := t) (b := c.mkBlk n.chain (ks.map (·.pack))) (tab := ks.flatMap (·.tab))
    (hd := (ks.flatMap fun k => (c.claims k.pack).2).filter w.log.contains) (vs := [])
  rw [x] at nd
  generalize addBlock E w t _ _ _ _ true = v at S nd ev ⊢
  cases hk
  have ex : u.exec = n.exec := by rw [eu]; simp [child, linkOn, Link.exec, nil]
  have pa : u.path = w.nodes.length :: n.path := by rw [eu]; rfl
  have ln : u.chain.length = k + 1 := by rw [eu, ← a]; rfl
  have so : ∀ z, seedsOn v z = seedsOn w z := fun z => by simp only [seedsOn, plansOf, World.planL, S.plans]
  have su : seedsOn w u = seedsOn w n := by simp only [seedsOn, ex]
  simp only [aged, Bool.and_eq_true, any_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨?_, (u, w.nodes.length), mem_zipIdx_iff_getElem?.2 (by simp [nd]), ⟨⟨ln, by simp [pa]⟩, ex ▸ e⟩, y, ?_, by omega⟩
  · simp only [fair, fair0, taped, ev, nd, so, all_cons, any_cons, all_append, Option.map_some, Option.toList_some, all_nil, su, Bool.and_eq_true, Bool.or_eq_true,
      Bool.false_or, Bool.true_and, Bool.and_true, decide_eq_true_eq] at fr ⊢
    exact ⟨⟨fr.1.1, fr.1.2.imp id fun z => ⟨z.1, z.2, all_eq_true.1 z.2 n (mem_of_getElem? hn)⟩⟩, fr.2, by omega⟩
  · simp only [held, after, mem_filter, S.credits, S.bad, ex, pa, Bool.and_eq_true, contains_cons, Bool.or_eq_true] at hy ⊢
    exact ⟨hy.1, ⟨hy.2.1.1, .inr hy.2.1.2⟩, hy.2.2⟩
/-- some fair run wins syncList or holds a list session over a closed epoch -/
theorem list_run (nil : ∀ ch, c.txs (c.mkBlk ch []) = []) (pos : 0 < c.E) {k} (lt : k + c.lag + c.E < 2 ^ 24)
    (sv : ∀ ms w, run E (World.start c) ms = some w → win mde E w .survive = false)
    (sw : ∀ ms w t n y, run E (World.start c) ms = some w → fair mde w = true → w.nodes[t]? = some n → y ∈ held w n → sweep E w y.1 y.2.1 t 0 = true)
    {ms} (h : (run E (World.start c) ms).any (aged mde · k) = true) : ∃ ms w, run E (World.start c) ms = some w ∧ fair mde w = true ∧
      (win mde E w .syncList = true ∨ ∃ a m hi t, 0 < hi ∧ (session E w a m 0 0 hi true t 0).isSome = true) := by
  have go : ∀ j, k + j < 2 ^ 24 → ∃ ms w, run E (World.start c) ms = some w ∧ aged mde w (k + j) = true := fun j => by
    induction j with
    | zero => exact fun _ => ⟨ms, (Option.any_eq_true ..).1 h⟩
    | succ j ih =>
      intro l
      obtain ⟨ms, w, r, a⟩ := ih (by omega)
      obtain ⟨t, v, s, a⟩ := aged_step nil (sv ms w r) l a
      exact ⟨ms ++ [.mine t []], v, by unfold run at r ⊢; simp [foldlM_append, r, s], a⟩
  obtain ⟨ms, w, r, h⟩ := go (c.lag + c.E) (by omega)
  simp only [aged, Bool.and_eq_true, any_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨fr, ⟨n, t⟩, m, ⟨⟨a, p⟩, e⟩, y, hy, yt⟩ := h
  have hn := mem_zipIdx_iff_getElem?.1 m
  refine ⟨ms, w, r, fr, Decidable.or_iff_not_imp_left.2 fun nw => Classical.byContradiction fun ns =>
    nw (Bool.and_eq_true_iff.2 ⟨fr, any_eq_true.2 ⟨_, m, any_eq_true.2 ⟨y, hy, ?_⟩⟩⟩)⟩
  have ep : 0 < tagEpoch c n := Nat.div_pos (by dsimp only at a; omega) pos
  have : synced E w [0] y.1 y.2.1 y.2.2 t n = false := by
    simp only [synced, any_cons, any_nil, Bool.or_false]
    refine any_eq_false.2 fun x mx => ?_
    have z : x.epoch = 0 := beq_iff_eq.1 (all_eq_true.1 e x (mem_filter.1 mx).1)
    rw [z, if_neg (by omega)]
    intro h
    have := all_eq_true.1 h t (mem_filter.2 ⟨contains_iff_mem.1 p, decide_eq_true yt⟩)
    simp only [hn, Option.all_some, Option.not_isSome_iff_eq_none.1 fun q => ns ⟨_, _, _, _, ep, q⟩] at this
    simp at this; omega
  rw [sw ms w t n y r fr hn hy, this]; simp
end LedgerRules
