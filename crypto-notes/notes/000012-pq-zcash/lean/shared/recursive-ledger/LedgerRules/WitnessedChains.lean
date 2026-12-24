import LedgerRules.SafeRun
import LedgerRules.GameWinReductions
import LedgerRules.SafeLedger
/-! Facts of witnessed chains (Wch); the tree shape and the graft reading from Inv; Led from the abstract ledger. -/
set_option linter.unusedSectionVars false
namespace LedgerRules
open List
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w : World c} {ls : List (Link c)} {i : Nat} {n : Node c}

theorem Link.mem_exec {l : Link c} {x} (h : x ∈ l.exec) : x.node = l.id ∧ x.epoch = l.ep ∧
    ∃ t ∈ c.txs l.blk, x.head = c.head t ∧ x.mv = c.moves l.blk (look l.tab) t := by
  obtain ⟨t, ht, rfl⟩ := mem_map.1 h; exact ⟨rfl, rfl, t, ht, rfl, rfl⟩
theorem Link.heads (l : Link c) : l.exec.map (·.head) = (c.txs l.blk).map c.head := by simp [Link.exec]
theorem Wch.node (h : Wch E w ls i n) : w.nodes[i]? = some n := by cases h <;> assumption
theorem Wch.mem (h : Wch E w ls i n) : n ∈ w.nodes := mem_of_getElem? h.node
theorem Wch.path_eq (h : Wch E w ls i n) : n.path = ls.map (·.id) ++ [0] := by
  induction h <;> simp_all
theorem Wch.chain_eq (h : Wch E w ls i n) : n.chain = ls.map (·.blk) := by
  induction h <;> simp_all
theorem Wch.exec_eq (h : Wch E w ls i n) : n.exec = ls.reverse.flatMap Link.exec := by
  induction h <;> simp_all
theorem Wch.head (h : Wch E w ls i n) : n.path.head? = some i := by cases h <;> rfl
theorem Wch.mem_exec (h : Wch E w ls i n) {x} : x ∈ n.exec ↔ ∃ l ∈ ls, x ∈ l.exec := by simp [h.exec_eq]
theorem Wch.le (h : Wch E w ls i n) : (∀ x ∈ n.exec, x.node ≤ i) ∧ ∀ u ∈ n.path, u ≤ i := by
  induction h with
  | nil => simp
  | cons _ lt _ _ _ _ _ _ _ _ ih =>
    refine ⟨fun x hx => ?_, fun u hu => ?_⟩
    · rcases mem_append.1 hx with hx | hx
      · have := ih.1 x hx; omega
      · exact Nat.le_of_eq (Link.mem_exec hx).1
    · rcases mem_cons.1 hu with rfl | hu
      · exact Nat.le_refl _
      · have := ih.2 u hu; omega
/-- the block under the head: its node, the epoch of the head, the fresh transactions -/
theorem Wch.tail {l} (h : Wch E w (l :: ls) i n) : i = l.id ∧ l.ep = ls.length / c.E ∧ fresh n = l.exec ∧
    ∃ j m, Wch E w ls j m ∧ j < i ∧ n.path = i :: m.path ∧ n.exec = m.exec ++ l.exec := by
  cases h with
  | cons h lt ep _ _ _ _ _ _ _ =>
    refine ⟨rfl, by simp [ep, nextEpoch, h.chain_eq], ?_, _, _, h, lt, rfl, rfl⟩
    simp only [fresh, head?_cons, filter_append]
    rw [filter_eq_nil_iff.2 fun x hx => by have := h.le.1 x hx; simp; omega,
      filter_eq_self.2 fun x hx => by simp [(Link.mem_exec hx).1]]; rfl
/-- a block on the path is the end of a suffix; its transactions are those with node ≤ u -/
theorem Wch.anc (h : Wch E w ls i n) {u} (hu : u ∈ n.path) : ∃ ls' n', ls' <:+ ls ∧ Wch E w ls' u n' ∧
    n.exec = n'.exec ++ after n u ∧ n'.exec = n.exec.filter (·.node ≤ u) ∧ n'.path <:+ n.path := by
  have top : ∀ {ls i n}, Wch E w ls i n → n.exec = n.exec ++ after n i ∧ n.exec = n.exec.filter (·.node ≤ i) := fun h =>
    ⟨by rw [after, filter_eq_nil_iff.2 fun x hx => by have := h.le.1 x hx; simp; omega]; simp,
     (filter_eq_self.2 fun x hx => by simpa using h.le.1 x hx).symm⟩
  induction ls generalizing i n with
  | nil => have t := top h; cases h with
    | nil g => cases mem_singleton.1 hu; exact ⟨_, _, suffix_refl _, .nil g, t.1, t.2, suffix_refl _⟩
  | cons l ls ih =>
    obtain ⟨e, _, _, j, m, g, lt, p, x⟩ := h.tail
    rcases mem_cons.1 (p ▸ hu) with rfl | hu
    · exact ⟨_, _, suffix_refl _, h, (top h).1, (top h).2, suffix_refl _⟩
    · obtain ⟨ls', n', s, k, a, b, d⟩ := ih g hu
      have := g.le.2 u hu
      refine ⟨ls', n', s.trans (suffix_cons _ _), k, ?_, ?_, p ▸ d.trans (suffix_cons _ _)⟩
      · rw [after, x, filter_append, filter_eq_self (l := l.exec).2 fun y hy => by simp [(Link.mem_exec hy).1]; omega,
          ← append_assoc]
        exact congrArg (· ++ l.exec) a
      · rw [x, filter_append, filter_eq_nil_iff (l := l.exec).2 fun y hy => by simp [(Link.mem_exec hy).1]; omega,
          append_nil, ← b]
theorem Wch.suffix (h : Wch E w ls i n) {ls'} (s : ls' <:+ ls) : ∃ u n', Wch E w ls' u n' ∧ u ∈ n.path := by
  induction ls generalizing i n with
  | nil => cases suffix_nil.1 s; exact ⟨i, n, h, mem_of_mem_head? h.head⟩
  | cons l ls ih =>
    rcases suffix_cons_iff.1 s with rfl | s
    · exact ⟨i, n, h, mem_of_mem_head? h.head⟩
    · obtain ⟨_, _, _, j, m, g, _, p, _⟩ := h.tail
      obtain ⟨u, n', k, a⟩ := ih g s
      exact ⟨u, n', k, p ▸ .tail _ a⟩
theorem Wch.fresh_of (h : Wch E w ls i n) {x} (hx : x ∈ n.exec) : ∃ n' ∈ w.nodes, x ∈ fresh n' := by
  obtain ⟨l, hl, hx⟩ := h.mem_exec.1 hx
  obtain ⟨a, b, rfl⟩ := append_of_mem hl
  obtain ⟨u, n', k, _⟩ := h.suffix (suffix_append a _)
  exact ⟨n', k.mem, k.tail.2.2.1 ▸ hx⟩

/-- what the coin lane demands of one head above node n -/
theorem extOk_head {hs : List (Head W)} (h : extOk w n hs = true) {x} (hx : x ∈ hs) :
    (x.ext.till = 0 ∨ n.chain.length ≤ x.ext.till) ∧ (x.ext.coin = 0 → 0 ≤ x.pub + x.fee) ∧
    (x.ext.coin ≠ 0 → (∀ y ∈ n.exec, y.head.ext.coin ≠ x.ext.coin) ∧ (hs.filter (·.ext.coin == x.ext.coin)).length = 1) ∧
    (x.ext.coin % 2 = 1 → ∃ y ∈ w.presses, (y.1 = coinOwner x.ext.coin ∧ y.2.txid = x.txid) ∧ y.2.ext = x.ext) := by
  have := all_eq_true.1 h x hx
  by_cases z : x.ext.coin = 0
  · simp [z] at this ⊢; exact this
  · simp only [beq_iff_eq, z, ite_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      any_eq_true, ← Bool.not_eq_true, contains_iff_mem, mem_map, not_exists, not_and] at this
    obtain ⟨a, ⟨b, d⟩, e⟩ := this
    exact ⟨a, fun g => (z g).elim, fun _ => ⟨b, d⟩, fun g => e.resolve_left (by omega)⟩
theorem pairwise_of_once {α} {l : List α} {f : α → Nat} (h : ∀ x ∈ l, f x ≠ 0 → (l.filter fun y => f y == f x).length ≤ 1) :
    l.Pairwise fun x y => f x ≠ 0 → f x ≠ f y := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    refine .cons (fun y hy z e => ?_) (ih fun x hx z => Nat.le_trans ((sublist_cons_self a l).filter _).length_le (h x (.tail _ hx) z))
    have u := h a (.head _) z
    have v := length_pos_of_mem (mem_filter (p := fun y => f y == f a).2 ⟨hy, by simp [e]⟩)
    rw [filter_cons_of_pos (by simp), length_cons] at u; omega
/-- a coin is used once on a branch -/
theorem Wch.coins (h : Wch E w ls i n) : n.exec.Pairwise fun x y => x.head.ext.coin ≠ 0 → x.head.ext.coin ≠ y.head.ext.coin := by
  induction h with
  | nil => exact .nil
  | @cons _ _ _ l _ _ _ _ _ _ _ _ _ _ _ ex _ _ ih =>
    rw [← l.heads] at ex
    refine pairwise_append.2 ⟨ih, ?_, fun x hx y hy z e => ?_⟩
    · exact pairwise_map.1 (pairwise_of_once (f := fun h : Head W => h.ext.coin) fun x hx z =>
        Nat.le_of_eq ((extOk_head ex hx).2.2.1 z).2)
    · exact ((extOk_head ex (mem_map_of_mem hy)).2.2.1 (e ▸ z)).1 x hx e
theorem Wch.coins_nodup (h : Wch E w ls i n) : ((n.exec.map (·.head.ext.coin)).filter (· ≠ 0)).Nodup :=
  pairwise_filter.2 (pairwise_map.2 (h.coins.imp fun g a _ => g (by simpa using a)))
/-- value enters only with a coin; an honest party's coin moves only on a press -/
theorem Wch.ext (h : Wch E w ls i n) {x} (hx : x ∈ n.exec) : (x.head.pub + x.head.fee < 0 → x.head.ext.coin ≠ 0) ∧
    (x.head.ext.coin % 2 = 1 → ∃ y ∈ w.presses, (y.1 = coinOwner x.head.ext.coin ∧ y.2.txid = x.head.txid) ∧ y.2.ext = x.head.ext) := by
  induction h with
  | nil => cases hx
  | @cons _ _ _ l _ _ _ _ _ _ _ _ _ _ _ ex _ _ ih =>
    rcases mem_append.1 hx with hx | hx
    · exact ih hx
    · rw [← l.heads] at ex
      obtain ⟨_, a, _, b⟩ := extOk_head ex (mem_map_of_mem hx)
      exact ⟨fun g z => by have := a z; omega, b⟩
theorem Wch.till {l} (h : Wch E w (l :: ls) i n) {x} (hx : x ∈ l.exec) : x.head.ext.till = 0 ∨ ls.length ≤ x.head.ext.till := by
  cases h with
  | cons h _ _ _ _ _ _ ex _ _ =>
    rw [← l.heads] at ex
    simpa [h.chain_eq] using (extOk_head ex (mem_map_of_mem hx)).1

variable {G : Ghost c} {mde : Mode}
theorem Inv.wch (h : Inv E w G) (hn : n ∈ w.nodes) : ∃ i ls, Wch E w ls i n :=
  let ⟨i, e⟩ := getElem?_of_mem hn; ⟨i, h.node i n e⟩
theorem Inv.tree (h : Inv E w G) : Tree w where
  anc _ hn _ hu := let ⟨_, _, k⟩ := h.wch hn; let ⟨_, n', _, g, a, _⟩ := k.anc hu; ⟨n', g.node, a⟩
  frs _ hn _ hx := let ⟨_, _, k⟩ := h.wch hn; k.fresh_of hx
theorem Inv.creditIn (h : Inv E w G) : CreditIn w := fun y hy => by
  obtain ⟨_, _, _, _, _, _, _, ⟨j, _, a⟩, _⟩ := h.credit y hy
  simp only [allNotes, mem_append]
  exact .inl (.inl (.inr (mem_map.2 ⟨_, a, rfl⟩)))
theorem Inv.no_supply (h : Inv E w G) (L : Leds w) (C : CreditSound E w) (J : NidInj w) : win mde E w .supply = false :=
  LedgerRules.no_supply h.tree L C h.creditIn J
/-- a won graft, with the plan that made the note -/
theorem Inv.graft (h : Inv E w G) (g : win mde E w .graft = true) : fair0 mde w = true ∧ ∃ n ∈ w.nodes, ∃ x ∈ fresh n,
    ∃ s ∈ x.made, ∃ r m, c.nid m = s.1 ∧ m ∈ allNotes w ∧ Src w G r m ∧
      (.reveal (.plan r) ∉ w.ev ∧ m ∉ madeBy w x.head ∧
      ∀ z ∈ w.presses, z.2.txid = x.head.txid → ∀ q, w.plan? r = some q → q.p ≠ z.1) ∧
      (∃ q, w.plan? r = some q ∧ q.p ∉ w.bad ∧ (q.req.ext.coin = 0 ∨ q.req.ext.coin % 2 = 1)) ∧
      ∀ q, planAt w x = some q → m ∉ madeAll c q.plan x.head.fee := by
  obtain ⟨f, n, hn, x, hx, s, hs, y, hy, r, m, a, b, d, k, e⟩ := graft_read g
  obtain ⟨m', d', z⟩ := (h.name y hy).src r b
  cases d.symm.trans d'
  refine ⟨f, n, hn, x, hx, s, hs, r, m, ((h.name y hy).nid m d).trans a, ?_, z, k, e⟩
  simp only [allNotes, mem_append]
  exact .inl (.inl (.inl (mem_filterMap.2 ⟨y, hy, d⟩)))

section bridge
open Safe
variable {τ α β : Type} {g : Sig τ α β W} {L : List τ} {ex : τ → Exec c}
/-- ex reads the bundles of the abstract ledger as transactions of the games -/
structure Reads (g : Sig τ α β W) (L : List τ) (ex : τ → Exec c) : Prop where
  ins : ∀ y ∈ L, (ex y).mv.ins.map sv ~ (g.sps y).map fun p => (g.scm p, g.sv p)
  made : ∀ y ∈ L, (ex y).made ~ (g.mks y).map fun n => (g.mcm n, g.mv n)
theorem Reads.tail {y} (h : Reads g (y :: L) ex) : Reads g L ex :=
  ⟨fun z a => h.ins z (.tail _ a), fun z a => h.made z (.tail _ a)⟩
theorem Reads.made_perm (h : Reads g L ex) : LedgerRules.made (L.reverse.map ex) ~ (g.M L).map fun n => (g.mcm n, g.mv n) := by
  induction L with
  | nil => exact .refl _
  | cons y L ih =>
    rw [reverse_cons, map_append, made_append, Sig.M_cons, map_append]
    exact perm_append_comm.trans (Perm.append (by simpa [LedgerRules.made] using h.made y (.head _)) (ih h.tail))
theorem Reads.spent_perm (h : Reads g L ex) : spent (L.reverse.map ex) ~ (g.S L).map g.scm := by
  induction L with
  | nil => exact .refl _
  | cons y L ih =>
    rw [reverse_cons, map_append, spent_append, Sig.S_cons, map_append]
    exact perm_append_comm.trans (Perm.append
      (by simpa [spent, sv, Function.comp_def] using (h.ins y (.head _)).map Prod.fst) (ih h.tail))
theorem Reads.born (h : Reads g L ex) (b : g.Born L) :
    ∀ a x r, L.reverse.map ex = a ++ x :: r → ∀ m ∈ x.mv.ins, sv m ∈ LedgerRules.made a := by
  induction L with
  | nil => intro a x r e; simp at e
  | cons y L ih =>
    intro a x r e m hm
    rw [reverse_cons, map_append] at e
    rcases eq_nil_or_concat r with rfl | ⟨r, z, rfl⟩
    · obtain ⟨rfl, e'⟩ := append_inj' e rfl
      obtain rfl : ex y = x := by simpa using e'
      obtain ⟨p, hp, q⟩ := mem_map.1 ((h.ins y (.head _)).subset (mem_map_of_mem hm))
      obtain ⟨k, hk, u, _, v⟩ := b.1 p hp
      exact h.tail.made_perm.symm.subset (mem_map.2 ⟨k, hk, by rw [u, v, q]⟩)
    · rw [concat_eq_append, ← cons_append, ← append_assoc] at e
      exact ih h.tail b.2 a x r (append_inj' e rfl).1 m hm
/-- the abstract laws, balance, and a shared root under equal ids give the ledger laws of the games -/
theorem Led.of_laws (h : g.Laws L) (r : Reads g L ex)
    (bal : ∀ y ∈ L, total (ex y).mv.ins = totalS (ex y).mv.outs + totalS (ex y).mv.chg + (ex y).head.pub + (ex y).head.fee)
    (id : ∀ y ∈ L, ∀ z ∈ L, (ex y).head.txid = (ex z).head.txid → ∃ u ∈ g.roots y, u ∈ g.roots z) :
    Led (L.reverse.map ex) where
  born := r.born h.born
  sN := r.spent_perm.nodup_iff.2 h.unique.1
  mN := (r.made_perm.map Prod.fst).nodup_iff.2 (by rw [map_map]; exact h.unique.2.1)
  bal x hx := by obtain ⟨y, hy, rfl⟩ := mem_map.1 hx; exact bal y (mem_reverse.1 hy)
  tN := by
    rw [map_map, map_reverse, nodup_reverse, Nodup, pairwise_map]
    exact h.unique.2.2.imp_of_mem fun {y z} hy hz d e => let ⟨u, a, b⟩ := id y hy z hz e; d u a b
end bridge

/-- what a core must show of a reachable world -/
structure Sound (E : Env W) (w : World c) : Prop where
  led : Leds w
  credit : CreditSound E w
  nid : NidInj w
  cls : ClsInj w
  same : SameId w
  plan : PlanMatch w
  cover : Covered E w
def integrity : List Game := [.balance, .oneSpend, .supply, .phantom, .authority, .once, .nm, .twin]
/-- the eight integrity games are not won, in either mode -/
theorem Inv.no_win (h : Inv E w G) (s : Sound E w) : ∀ g ∈ integrity, win mde E w g = false := by
  simp only [integrity, forall_mem_cons]
  exact ⟨no_balance s.led, no_oneSpend s.led, h.no_supply s.led s.credit s.nid, no_phantom s.led s.credit,
    no_authority s.cover, no_once s.led, no_nm s.nid s.same s.plan, no_twin s.cls, nofun⟩
theorem run_no_win {ms : List (Move c)} (r : run E (World.start c) ms = some w) (s : Inv E w (ghost E ms) → Sound E w) :
    ∀ g ∈ integrity, win mde E w g = false := (run_inv r).no_win (s (run_inv r))
end LedgerRules
