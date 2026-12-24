import LedgerRules.SafeRun
import LedgerRules.GameWin
/-! Core-generic reading of the hypothetical moves inside the win conditions: extend, tryMine, voided, sweep, fair. -/
set_option linter.unusedSectionVars false
namespace LedgerRules
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c} {G : Ghost c} {mde : Mode}

def heads (b : c.Blk) : List (Head W) := (c.txs b).map c.head
/-- the link and the node that block b with table tb would be above n -/
def linkOn (w : World c) (n : Node c) (b : c.Blk) (tb : Tab c) : Link c := ⟨b, tb, w.nodes.length, nextEpoch c n, fun id => (planOf w id).isSome⟩
def child (_ : World c) (n : Node c) (l : Link c) (st : c.St) : Node c :=
  ⟨l.id :: n.path, l.blk :: n.chain, st, n.exec ++ l.exec, l.exec.all (·.planned)⟩

variable (E) in
/-- block b is acceptable above n with the proofs of tab (tb is the part used), the clear signatures cs
    and the coin approvals oks -/
structure Fits (w : World c) (n : Node c) (b : c.Blk) (tab tb : Tab c) (st : c.St) (cs : List (W × W)) (oks : List W) :
    Prop where
  app : ∃ fs ss, c.apply n.st b = some (st, fs, ss) ∧ restrict tab fs = some tb ∧
    ∀ x ∈ ss, sigOk E w (cs.filter w.log.contains) x = true
  ext : extOk w n (heads b) = true
  coin : coinsOk oks (c.txs b) = true

theorem extend_iff {tip b tab n' cs oks} : (∃ tb ss, (if coinsOk oks (c.txs b) then
    extend E w tip b tab (cs.filter w.log.contains) else none) = some (n', tb, ss)) ↔
    ∃ n tb st, w.nodes[tip]? = some n ∧ Fits E w n b tab tb st cs oks ∧ n' = child w n (linkOn w n b tb) st := by
  constructor
  · rintro ⟨tb, ss, x⟩
    obtain ⟨co, x⟩ := ite_some x
    replace x := bind_some x; obtain ⟨n, a, x⟩ := x
    replace x := bind_some x; obtain ⟨⟨st, fs, ss'⟩, ap, x⟩ := x
    replace x := bind_some x; obtain ⟨tb', re, x⟩ := x
    replace x := bind_some x; obtain ⟨_, gd, x⟩ := x
    have gd := guard_some.1 gd
    rw [Bool.and_eq_true, List.all_eq_true] at gd
    cases x
    exact ⟨n, tb, st, a, ⟨⟨fs, ss, ap, re, gd.1⟩, gd.2, co⟩, rfl⟩
  · rintro ⟨n, tb, st, a, ⟨⟨fs, ss, ap, re, sg⟩, ex, co⟩, rfl⟩
    refine ⟨tb, ss, ?_⟩
    have gd : (ss.all (sigOk E w (cs.filter w.log.contains)) && extOk w n ((c.txs b).map c.head)) = true := by
      rw [Bool.and_eq_true, List.all_eq_true]; exact ⟨sg, ex⟩
    simp only [co, extend, a, ap, re, gd, Option.bind_eq_bind, Option.bind_some, guard, ite_true]
    rfl

/-- what a block leaves alone -/
structure Same (w v : World c) : Prop where
  log : v.log = w.log := by rfl
  presses : v.presses = w.presses := by rfl
  bad : v.bad = w.bad := by rfl
  plans : v.plans = w.plans := by rfl
  packs : v.packs = w.packs := by rfl
  disks : v.disks = w.disks := by rfl
  credits : v.credits = w.credits := by rfl
  taint : v.taint = w.taint := by rfl

theorem filterMap_mapM {α β} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → l.filterMap f = r
  | [], r, h => by cases h; rfl
  | a :: l, r, h => by obtain ⟨b, t, p, q, rfl⟩ := mapM_cons_some h; rw [List.filterMap_cons_some p, filterMap_mapM q]

theorem addBlock_eq {tip b tab held vs ks} (hk : vs.mapM w.pack? = some ks) : Same w (addBlock E w tip b tab held vs true) ∧
    (addBlock E w tip b tab held vs true).nodes = w.nodes ++
      ((if coinsOk (ks.flatMap (·.oks)) (c.txs b) then extend E w tip b tab held else none).map (·.1)).toList ∧
    (addBlock E w tip b tab held vs true).t = w.t + 1 := by
  unfold addBlock
  simp only [ite_true, filterMap_mapM hk]
  split
  · rename_i x; rw [x]; exact ⟨{}, (List.append_nil _).symm, rfl⟩
  · rename_i n tb ss x
    rw [x]
    generalize hw : World.nameChg w _ = w1
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ nameChg_eq _ _
    exact ⟨{}, rfl, rfl⟩

theorem step_mine {t : Nat} {vs n ks} (a : w.nodes[t]? = some n) (m : mixOk w vs = true) (hk : vs.mapM w.pack? = some ks) :
    step E w (.mine t vs) = some (addBlock E w t (c.mkBlk n.chain (ks.map (·.pack))) (ks.flatMap (·.tab))
      ((ks.flatMap fun k => (c.claims k.pack).2).filter w.log.contains) vs true) := by
  rw [step, List.filter_flatMap]; simp [a, m, hk, guard]

theorem tryMine_iff {t vs b} : tryMine E w t vs = some b ↔ ∃ n ks tb st, w.nodes[t]? = some n ∧ mixOk w vs = true ∧
    vs.mapM w.pack? = some ks ∧ Fits E w n (c.mkBlk n.chain (ks.map (·.pack))) (ks.flatMap (·.tab)) tb st
      (ks.flatMap fun k => (c.claims k.pack).2) (ks.flatMap (·.oks)) ∧
    b = child w n (linkOn w n (c.mkBlk n.chain (ks.map (·.pack))) tb) st := by
  unfold tryMine
  constructor
  · intro h
    replace h := bind_some h; obtain ⟨v, s, h⟩ := h
    have s0 := s
    replace s := bind_some s; obtain ⟨n, a, s⟩ := s
    replace s := bind_some s; obtain ⟨_, m, s⟩ := s
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have g := guard_some.1 g
    have m := guard_some.1 m
    split at s
    · cases s; exact absurd g (Nat.lt_irrefl _)
    rename_i ks hk
    cases (step_mine a m hk).symm.trans s0
    rw [(addBlock_eq hk).2.1] at g h
    generalize x : ite (coinsOk _ (c.txs _) = true) (extend E w ..) none = o at g h
    cases o with
    | none => simp at g
    | some y =>
      obtain ⟨n', tb, ss⟩ := y
      have : n' = b := by simpa using h
      subst this
      obtain ⟨_, tb, st, a', f, e⟩ := extend_iff.1 ⟨tb, ss, x⟩
      cases a.symm.trans a'
      exact ⟨n, ks, tb, st, a, m, hk, f, e⟩
  · rintro ⟨n, ks, tb, st, a, m, hk, f, e⟩
    obtain ⟨tb', ss, x⟩ := extend_iff.2 ⟨n, tb, st, a, f, e⟩
    simp only [step_mine a m hk, Option.bind_eq_bind, Option.bind_some, (addBlock_eq hk).2.1, x]
    simp [guard]

theorem mixOk_one (u) : mixOk w [u] = true := by simp only [mixOk, List.any_cons, List.all_cons]; cases w.taint.contains u <;> rfl
theorem mixOk_of {vs} (h : ∀ j ∈ vs, j ∉ w.taint) : mixOk w vs = true := by
  rw [mixOk, List.any_eq_false.2 fun j hj => by simpa using h j hj]; rfl
/-- honest packs mix freely -/
theorem Inv.mixOk (i : Inv E w G) {vs ks} (hk : vs.mapM w.pack? = some ks) (h : ∀ k ∈ ks, k.hon = true) : mixOk w vs = true :=
  mixOk_of fun j hj t => let ⟨k, p, q⟩ := mapM_all hk j hj; nomatch (h k p).symm.trans ((i.taint j t).2 k q)

theorem tryMine_one {t u b} : tryMine E w t [u] = some b ↔ ∃ n k tb st, w.nodes[t]? = some n ∧ w.pack? u = some k ∧
    Fits E w n (c.mkBlk n.chain [k.pack]) k.tab tb st (c.claims k.pack).2 k.oks ∧
    b = child w n (linkOn w n (c.mkBlk n.chain [k.pack]) tb) st := by
  rw [tryMine_iff]
  constructor
  · rintro ⟨n, ks, tb, st, a, -, hk, f, e⟩
    obtain ⟨k, r, p, q, rfl⟩ := mapM_cons_some hk
    cases q
    exact ⟨n, k, tb, st, a, p, by simpa using f, e⟩
  · rintro ⟨n, k, tb, st, a, p, f, e⟩
    exact ⟨n, [k], tb, st, a, mixOk_one u, by simp [p], by simpa using f, e⟩

theorem fresh_child (i : Inv E w G) {t : Nat} {n b tb st} (a : w.nodes[t]? = some n) :
    fresh (child w n (linkOn w n b tb) st) = (linkOn w n b tb).exec := by
  obtain ⟨ls, wc⟩ := i.node t n a
  have lt := (List.getElem?_eq_some_iff.1 a).1
  simp only [fresh, child, List.head?_cons, List.filter_append]
  rw [List.filter_eq_nil_iff.2, List.filter_eq_self.2, List.nil_append]
  · intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; simp
  · intro x hx
    have := wc.node_le x hx
    simp only [linkOn, beq_iff_eq, Option.some.injEq]; omega

/-- a block that fits is a witnessed chain of the world with this one node added; tables, log and presses stay -/
theorem Fits.wch (i : Inv E w G) {ls t n b tab tb st cs oks} (wc : Wch E w ls t n) (f : Fits E w n b tab tb st cs oks)
    (g : ∀ y ∈ tab, y ∈ wits w) : Wch E { w with nodes := w.nodes ++ [child w n (linkOn w n b tb) st] }
      (linkOn w n b tb :: ls) w.nodes.length (child w n (linkOn w n b tb) st) := by
  obtain ⟨⟨fs, ss, ap, re, sg⟩, ex, _⟩ := f
  have le : Le w { w with nodes := w.nodes ++ [child w n (linkOn w n b tb) st] } := { nodes := List.prefix_append .. }
  refine .cons (l := linkOn w n b tb) (wc.mono le) (List.getElem?_eq_some_iff.1 wc.at).1 rfl ap (restrict_cov re)
    (fun y hy => ⟨g y (restrict_sub re y hy), i.good y (g y (restrict_sub re y hy))⟩) (fun x hx => .held (w := w) filter_log (sg x hx)) ex ⟨rfl, fun id cl => ?_⟩
    List.getElem?_concat_length
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 cl
  obtain ⟨x, p, q⟩ := planOf_some e
  exact ⟨r, x, p, i.closed p q, q⟩

theorem restrict_of {tab : Tab c} : ∀ {fs}, (∀ f ∈ fs, ∃ x, look tab f = some x) → ∃ tb, restrict tab fs = some tb
  | [], _ => ⟨[], rfl⟩
  | f :: fs, h => by
    obtain ⟨x, a⟩ := h f List.mem_cons_self
    obtain ⟨tb, b⟩ := restrict_of fun g hg => h g (List.mem_cons_of_mem _ hg)
    exact ⟨(f, x) :: tb, by unfold restrict at b ⊢; simp [List.mapM_cons, a, b]⟩

/-- restricting does not change the answers on the facts kept -/
theorem look_restrict {tab tb : Tab c} {fs f} (h : restrict tab fs = some tb) (hf : f ∈ fs) : look tb f = look tab f := by
  obtain ⟨x, a, b⟩ := (restrict_cov h).look hf
  rw [a, restrict_look h _ b]

theorem Covers.restrict {tab : Tab c} {cs fs} (h : Covers tab cs) (s : ∀ f ∈ fs, f ∈ cs) : ∃ tb, restrict tab fs = some tb :=
  restrict_of fun f hf => let ⟨x, a, _⟩ := h.look (s f hf); ⟨x, a⟩

/-! ### voided versions -/
structure Due (E : Env W) (w : World c) (x : PlanRec c) (n : Node c) : Prop where
  hon : x.p ∉ w.bad
  pure : x.mixed = false
  fresh : taped w = false
  keep : ∀ k, c.keep = some k → ∃ u, w.nodes[x.tip]? = some u ∧ nextEpoch c n ≤ epochAt c u + k
  kept : ∀ id, x.txid = some id → ∀ j y, w.plan? j = some y → y.id = some id → ∀ z ∈ after n x.tip, z.planned = false →
    .reveal (.plan j) ∉ w.ev ∧ (opened E w j = true → ∀ u ∈ w.presses, u.1 = x.p → u.2.txid ≠ z.head.txid)
  till : x.req.ext.till = 0 ∨ n.chain.length ≤ x.req.ext.till
  seeds : ∀ s ∈ x.seeds, s ∉ seedsOn w n
  once : x.seeds.eraseDups = x.seeds
  txid : ∀ y ∈ n.exec, some y.head.txid ≠ x.txid
  coin : ∀ y ∈ n.exec, x.req.ext.coin = 0 ∨ y.head.ext.coin ≠ x.req.ext.coin

theorem due_read {x n} (h : due E w x n = true) : Due E w x n := by
  simp only [due, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq, List.contains_eq_mem, decide_eq_false_iff_not, Option.all_eq_true, Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, p⟩, k⟩, o⟩, d⟩, e⟩, g⟩, f⟩ := h
  refine ⟨a, b, p, k, fun id t j y hy hi z hz pl => ?_, d, e, g, fun y hy => (f y hy).1, fun y hy => (f y hy).2⟩
  have := List.any_eq_false.1 o (y, j) (by simpa [t] using mem_plansOf.2 ⟨hy, hi⟩)
  have := List.any_eq_false.1 (Bool.eq_false_iff.2 this) z hz
  simp only [pl, Bool.not_false, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
    decide_eq_true_eq, not_or, not_and, not_exists] at this
  exact this

/-- the outside lane admits transactions of due plans -/
theorem ext_of_due {n n0} {hs : List (Head W)} (h : extOk w n0 hs = true) (e : ∀ y ∈ hs, ∃ x, Due E w x n ∧ y.ext = x.req.ext) :
    extOk w n hs = true := by
  simp only [extOk, List.all_eq_true, Bool.and_eq_true] at h ⊢
  intro y hy
  obtain ⟨_, b⟩ := h y hy
  obtain ⟨x, d, e⟩ := e y hy
  refine ⟨by simpa [e] using d.till, ?_⟩
  split
  · rename_i g; simpa only [g, ite_true] using b
  · rename_i g
    simp only [g, Bool.false_eq_true, ite_false, Bool.and_eq_true] at b ⊢
    refine ⟨⟨?_, b.1.2⟩, b.2⟩
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map]
    rintro ⟨z, hz, q⟩
    rw [e] at g q
    exact (d.coin z hz).elim (fun a => g (by simp [a])) fun a => a q
theorem Due.ext {x n n0} {hs : List (Head W)} (d : Due E w x n) (h : extOk w n0 hs = true) (e : ∀ y ∈ hs, y.ext = x.req.ext) :
    extOk w n hs = true := ext_of_due h fun y hy => ⟨x, d, e y hy⟩

/-- the one transaction of a pressed, due plan passes the outside lane -/
theorem Due.ext_one (i : Inv E w G) {r x n} {y : Head W} (d : Due E w x n) (hx : w.plan? r = some x) (e : y.ext = x.req.ext)
    (t : x.txid = some y.txid) (l : x.req.ext.coin ≠ 0 ∨ y.pub + y.fee ≥ 0)
    (co : x.req.ext.coin % 2 = 0 ∨ coinOwner x.req.ext.coin = x.p)
    (s : ∀ D, device c E x.p (c.sreq x.plan x.p) = some (D, x.sigs) → D.ext = x.req.ext) : extOk w n [y] = true := by
  obtain ⟨b, hb, _, po⟩ := i.plan r x hx
  obtain ⟨_, D, pr, q⟩ := po.press _ t
  simp only [extOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, e]
  refine ⟨by simpa using d.till, ?_⟩
  split
  · rename_i g; simpa using l.resolve_left (by simpa using g)
  · rename_i g
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.mem_map]
    refine ⟨⟨fun ⟨z, hz, q⟩ => ?_, by simp [e]⟩, co.imp id fun a => ⟨_, pr.press, ⟨a.symm, q⟩, s D pr.sign⟩⟩
    exact (d.coin z hz).elim (fun a => g (by simp [a])) fun a => a q

/-- honest pack k fitted above n0, is inside its life, its plans are due, none of its inputs was spent above its anchor,
    and it does not fit above n -/
structure Voided (E : Env W) (w : World c) (n : Node c) (k : PackRec c) (n0 : Node c) (tb : Tab c)
    (st : c.St) : Prop where
  mem : some k ∈ w.packs
  hon : k.hon = true
  life : ∀ j ∈ k.anchor :: k.was, j ∈ n.path ∧ ∃ a, w.nodes[j]? = some a ∧ n.chain.length + c.early < (tagEpoch c a + 2) * c.E
  tip : w.nodes[k.tip]? = some n0
  fits : Fits E w n0 (c.mkBlk n0.chain [k.pack]) k.tab tb st (c.claims k.pack).2 k.oks
  plan : ∀ y ∈ (linkOn w n0 (c.mkBlk n0.chain [k.pack]) tb).exec, (∃ r x, w.plan? r = some x ∧ x.id = some y.head.txid) ∧
    ∀ r x, w.plan? r = some x → x.id = some y.head.txid → Due E w x n
  free : ∀ y ∈ (linkOn w n0 (c.mkBlk n0.chain [k.pack]) tb).exec, ∀ m ∈ y.mv.ins,
    ∀ z ∈ after n (k.was.foldl min k.anchor), m ∉ z.mv.ins
  lost : ∀ tb st, ¬ Fits E w n (c.mkBlk n.chain [k.pack]) k.tab tb st (c.claims k.pack).2 k.oks

theorem voided_read (i : Inv E w G) {t : Nat} {n k} (hn : w.nodes[t]? = some n) (h : k ∈ voided E w t n) :
    ∃ n0 tb st, Voided E w n k n0 tb st := by
  replace h := List.mem_map.1 h
  obtain ⟨⟨k, u⟩, h, rfl⟩ := h
  obtain ⟨m, h⟩ := List.mem_filter.1 h
  have hk := mem_packL.1 m
  simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨d, l⟩, b, hb, f⟩, z⟩ := h
  obtain ⟨n0, k', tb, st, h0, hk', ft, rfl⟩ := tryMine_one.1 hb
  cases hk.symm.trans hk'
  rw [fresh_child i h0] at f
  refine ⟨n0, tb, st, pack?_mem hk, d, l, h0, ft, fun y hy => ?_,
    fun y hy m hm s hs => (f y hy).2 s hs m hm, fun tb st g => ?_⟩
  · obtain ⟨p, q⟩ := (f y hy).1
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
    obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 p
    exact ⟨⟨r, planOf_some e⟩, fun r x a b => due_read (q (x, r) (mem_plansOf.2 ⟨a, b⟩))⟩
  · exact nomatch z.symm.trans (tryMine_one.2 ⟨n, k, tb, st, hn, hk, g, rfl⟩)

theorem coinsOk_heads {oks} {b : c.Blk} :
    coinsOk oks (c.txs b) = (heads b).all fun h => h.ext.coin % 2 == 0 || oks.contains h.txid := by
  simp only [coinsOk, heads, List.all_map]; rfl
theorem approval_ne {x : PlanRec c} (h : (approval x).isEmpty = false) : coinOwner x.req.ext.coin = x.p ∧ approval x = x.txid.toList := by
  unfold approval at h ⊢; split at h <;> simp_all

/-- a voided version is refused by the validator itself -/
theorem Voided.refused (i : Inv E w G) {n k n0 tb st} (h : Voided E w n k n0 tb st)
    (hh : heads (c.mkBlk n.chain [k.pack]) = heads (c.mkBlk n0.chain [k.pack]))
    (he : ∀ y ∈ (linkOn w n0 (c.mkBlk n0.chain [k.pack]) tb).exec, ∀ r x, w.plan? r = some x →
      x.id = some y.head.txid → y.head.ext = x.req.ext)
    {st' fs ss} (ap : c.apply n.st (c.mkBlk n.chain [k.pack]) = some (st', fs, ss)) (hf : ∀ f ∈ fs, f ∈ (c.claims k.pack).1)
    (hs : ∀ s ∈ ss, sigOk E w ((c.claims k.pack).2.filter w.log.contains) s = true) : False := by
  obtain ⟨tb', re⟩ := (i.pack k h.mem).cov.restrict hf
  refine h.lost tb' st' ⟨⟨fs, ss, ap, re, hs⟩, hh ▸ ext_of_due (E := E) h.fits.ext fun y hy => ?_,
    by rw [coinsOk_heads, hh, ← coinsOk_heads]; exact h.fits.coin⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  obtain ⟨⟨r, x, a, b⟩, q⟩ := h.plan _ (List.mem_map_of_mem ht)
  exact ⟨x, q r x a b, he _ (List.mem_map_of_mem ht) r x a b⟩

/-! ### fairness and coins -/
theorem Inv.co (i : Inv E w G) (h : taped w = false) : ∀ b ∈ G.B, b.co E = E.coin b.t := by
  intro b hb
  obtain ⟨_, e, he, q⟩ := (i.born b hb).tape
  have := List.any_eq_false.1 h e he
  have z : b.tape = 0 := by rw [← q]; cases e <;> first | rfl | simpa [Ev.tape] using this
  simp [Birth.co, z]

/-- a request inside the declared caps -/
def Capped (q : Req c.Note W) : Prop := q.ins.length + q.outs.length ≤ max c.maxActs 64 ∧ q.memo.length ≤ max c.maxMemo 64 ∧
  q.ext.coin + q.ext.till < 2 ^ 32 ∧ q.pub.natAbs + q.cap + (q.outs.map (·.2.1)).sum ≤ max c.maxValue 2100000000000000

theorem fair_fair0 (h : fair mde w = true) : fair0 mde w = true ∧ ∀ n ∈ w.nodes, n.chain.length < max (life c) (2 ^ 24) := by
  simpa only [fair, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using h
theorem fair_read (h : fair0 mde w = true) : (∀ q : Req c.Note W, (∃ e ∈ w.ev, e.Of q) → Capped q) ∧
    (mde = .fresh → taped w = false ∧ ∀ n ∈ w.nodes, (seedsOn w n).eraseDups.length = (seedsOn w n).length) := by
  simp only [fair0, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h
  refine ⟨fun q ⟨e, he, o⟩ => ?_, fun e => h.2.resolve_left (by simp [e])⟩
  have := h.1 e he
  cases e with
  | plan =>
    obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := o
    have l := congrArg List.length b
    simp only [List.length_map] at l
    simpa only [Capped, a, b, l, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using this
  | _ => cases o
theorem fair_tape (i : Inv E w G) (h : fair0 .fresh w = true) : ∀ b ∈ G.B, b.co E = E.coin b.t := i.co ((fair_read h).2 rfl).1

/-- two births are one, or differ in time and number -/
theorem Inv.birth_eq (i : Inv E w G) {a b} (ha : a ∈ G.B) (hb : b ∈ G.B) : a = b ∨ a.t ≠ b.t ∧ a.r ≠ b.r := by
  obtain ⟨j, l, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨k, l', rfl⟩ := List.getElem_of_mem hb
  have p := List.pairwise_iff_getElem.1 i.rise
  rcases Nat.lt_trichotomy j k with g | rfl | g
  · have := p j k l l' g; exact .inr (by omega)
  · exact .inl rfl
  · have := p k j l' l g; exact .inr (by omega)

/-! ### prove, then mine -/
theorem runSteps_congr (hb : v.bad = w.bad) (_ : v.log = w.log) {Kn held} (st : Steps c) (tab : Tab c) :
    runSteps E v Kn held tab st = runSteps E w Kn held tab st := runSteps_bad hb st tab

theorem Fits.congr (hb : v.bad = w.bad) (hl : v.log = w.log) (hp : v.presses = w.presses) {n b tab tb st cs oks} :
    Fits E v n b tab tb st cs oks ↔ Fits E w n b tab tb st cs oks := by
  have a : sigOk E v (cs.filter v.log.contains) = sigOk E w (cs.filter w.log.contains) := by rw [sigOk_congr hb, hl]
  have b : extOk v = extOk w := by funext n hs; simp only [extOk, hp]
  exact ⟨fun h => ⟨a ▸ h.app, b ▸ h.ext, h.coin⟩, fun h => ⟨a ▸ h.app, b ▸ h.ext, h.coin⟩⟩

variable (E) in
/-- the host proves plan pl above n from disk dk; cl are the proofs that the pack k carries -/
def Proves (w : World c) (n : Node c) (p : Nat) (pl : c.Plan) (ss : List (W × W)) (dk : c.Disk × Tab c) (fee dp : Nat)
    (co : Nat → W) (k : c.Pack) (cl : Tab c) : Prop :=
  ∃ st dk' tb, c.prove (keys c E p) dk.1 n.chain pl ss [] fee dp co = some (k, st, dk') ∧
    runSteps E w none ss dk.2 st = some tb ∧ restrict tb (c.claims k).1 = some cl

theorem step_prove {r d t f dp : Nat} {n an na} (hn : w.nodes[t]? = some n) (ha : n.path[dp]? = some an)
    (hna : w.nodes[an]? = some na) : ∃ v o, step E w (.prove r d t f dp []) = some v ∧ v.nodes = w.nodes ∧ v.log = w.log ∧
      v.presses = w.presses ∧ v.bad = w.bad ∧ v.plans = w.plans ∧ v.t = w.t + 1 ∧ v.packs = w.packs ++ [o] ∧
      ∀ k, o = some k ↔ ∃ x, w.plan? r = some x ∧ x.txid.isSome = true ∧
        Proves E w n x.p x.plan x.sigs (diskOf w x.p d) f dp (E.coin w.t) k.pack k.tab ∧ k = ⟨k.pack, k.tab, some r, t, an, true, [], approval x, w.t⟩ := by
  rw [step]
  simp only [hn, ha, hna, Option.bind_eq_bind, Option.bind_some, List.isEmpty_nil, Bool.or_true, guard, ite_true, Option.pure_def]
  generalize e : Option.bind (Option.filter _ _) _ = res
  have back : ∀ k : PackRec c, (∃ x, w.plan? r = some x ∧ x.txid.isSome = true ∧
        Proves E w n x.p x.plan x.sigs (diskOf w x.p d) f dp (E.coin w.t) k.pack k.tab ∧
        k = ⟨k.pack, k.tab, some r, t, an, true, [], approval x, w.t⟩) → res.map Prod.snd = some k := by
    rintro k ⟨x, hx, g, ⟨st, dk', tb, pr, rs, re⟩, q⟩
    rw [← e, q]
    simp [hx, Option.filter_some, g, pr, rs, re]
  cases res with
  | none => exact ⟨_, none, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k => ⟨nofun, back k⟩⟩
  | some y =>
    replace e := bind_some e; obtain ⟨x, hx, e⟩ := e
    replace e := bind_some e; obtain ⟨hs, hh, e⟩ := e
    replace e := bind_some e; obtain ⟨⟨k', st, dk'⟩, pr, e⟩ := e
    replace e := bind_some e; obtain ⟨tb, rs, e⟩ := e
    replace e := bind_some e; obtain ⟨cl, re, e⟩ := e
    obtain ⟨hx, g⟩ := Option.filter_eq_some_iff.1 hx
    cases e
    cases hh
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k => ⟨fun q => ?_, back k⟩⟩
    cases q
    exact ⟨x, hx, g, ⟨st, dk', tb, pr, by simpa using rs, re⟩, by simp⟩

theorem prove_then {r d t f dp : Nat} {n an na} (hn : w.nodes[t]? = some n) (ha : n.path[dp]? = some an)
    (hna : w.nodes[an]? = some na) : ∃ v, step E w (.prove r d t f dp []) = some v ∧ v.log = w.log ∧ v.bad = w.bad ∧
    v.plans = w.plans ∧ v.t = w.t + 1 ∧ ∀ b, tryMine E v t [w.packs.length] = some b ↔
    ∃ x k cl tb st, w.plan? r = some x ∧ x.txid.isSome = true ∧
      Proves E w n x.p x.plan x.sigs (diskOf w x.p d) f dp (E.coin w.t) k cl ∧
      Fits E w n (c.mkBlk n.chain [k]) cl tb st (c.claims k).2 (approval x) ∧
      b = child w n (linkOn w n (c.mkBlk n.chain [k]) tb) st := by
  obtain ⟨v, o, s, e1, e2, e3, e4, e5, et, e6, h⟩ := step_prove (E := E) (r := r) (d := d) (f := f) hn ha hna
  have pk : v.pack? w.packs.length = o := by simp [World.pack?, e6]
  have ch : ∀ b tb st, child v n (linkOn v n b tb) st = child w n (linkOn w n b tb) st := by
    intro b tb st; simp only [child, linkOn, planOf, e1, e5]
  refine ⟨v, s, e2, e4, e5, et, fun b => ?_⟩
  rw [tryMine_one, e1, hn, pk]
  constructor
  · rintro ⟨_, k, tb, st, ⟨⟩, hk, ft, rfl⟩
    obtain ⟨x, a, g, pr, q⟩ := (h k).1 hk
    rw [show k.oks = approval x by rw [q]] at ft
    exact ⟨x, k.pack, k.tab, tb, st, a, g, pr, (Fits.congr e4 e2 e3).1 ft, ch ..⟩
  · rintro ⟨x, k, cl, tb, st, a, g, pr, ft, rfl⟩
    exact ⟨n, ⟨k, cl, some r, t, an, true, [], approval x, w.t⟩, tb, st, rfl, (h _).2 ⟨x, a, g, pr, rfl⟩, (Fits.congr e4 e2 e3).2 ft, (ch ..).symm⟩

/-- proving plan r above t and mining the pack at once -/
theorem prove_mine {r d t f dp : Nat} {n an na b} (hn : w.nodes[t]? = some n) (ha : n.path[dp]? = some an)
    (hna : w.nodes[an]? = some na) :
    ((step E w (.prove r d t f dp [])).bind fun w' => tryMine E w' t [w.packs.length]) = some b ↔
    ∃ x k cl tb st, w.plan? r = some x ∧ x.txid.isSome = true ∧
      Proves E w n x.p x.plan x.sigs (diskOf w x.p d) f dp (E.coin w.t) k cl ∧
      Fits E w n (c.mkBlk n.chain [k]) cl tb st (c.claims k).2 (approval x) ∧ b = child w n (linkOn w n (c.mkBlk n.chain [k]) tb) st := by
  obtain ⟨v, s, _, _, _, _, h⟩ := prove_then (E := E) (r := r) (d := d) (f := f) hn ha hna
  rw [s, Option.bind_some, h]

/-! ### sweep -/
/-- one move later, with the same blocks, packs and corruptions -/
structure Tick (w v : World c) : Prop where
  t : v.t = w.t + 1 := by rfl
  nodes : v.nodes = w.nodes := by rfl
  bad : v.bad = w.bad := by rfl
  packs : v.packs = w.packs := by rfl

theorem diskOf_save {p d dk tab} (hd : d ≤ (w.disks.filter (·.1 == p)).length) (h : v.disks = w.disks ++ [(p, dk, tab)]) :
    diskOf v p d = diskOf w p d := by
  unfold diskOf
  split
  · rfl
  · rw [h, List.filter_append, List.getElem?_append_left (by omega)]

variable (E) in
def sweepReq (a : Acct) (m : c.Note) : Req c.Note W := ⟨[(a, m)], [], c.value m, 0, pkOf c E a, [], {}⟩

theorem step_plan1 {a m j d} {t : Nat} {n} (hn : w.nodes[t]? = some n) (ha : a ∈ E.accts) (hm : noteAt w j = some m)
    (hc : credited w n a m = true) (hd : d ≤ (w.disks.filter (·.1 == a.1)).length) :
    ∃ v e, step E w (.plan a.1 d t { ins := [(a, j)], outs := [], pub := c.value m, cap := 0, chg := .acct a } 0) = some v ∧
      Tick w v ∧ v.log = w.log ∧ v.presses = w.presses ∧ v.ev = e :: w.ev ∧ e.uses = none ∧ e.opens = some (w.plans.length, 1) ∧
      diskOf v a.1 d = diskOf w a.1 d ∧
      v.plans = w.plans ++ [(c.part (keys c E a.1) (diskOf w a.1 d).1 n.chain (sweepReq E a m) fun i => E.coin w.t (2 * i)).map
        fun z => ⟨a.1, t, sweepReq E a m, z.1, z.2.1, [], [], false, true, false, none, [], none⟩] := by
  have g : (E.accts.any (·.1 == a.1)) = true := List.any_eq_true.2 ⟨a, ha, by simp⟩
  have k : payee E w (.acct a) = some (pkOf c E a) := by simp [payee, ha]
  have p2 : IReq.coinOk ({ ins := [(a, j)], outs := [], pub := c.value m, cap := 0, chg := .acct a } : IReq W)
    c.joint a.1 = true := by simp [IReq.coinOk]
  have hm : ∀ l, noteAt { w with hkeys := l } j = some m := fun _ => by cases j <;> exact hm
  have hc : ∀ l, credited { w with hkeys := l } n a m = true := fun _ => hc
  have hk : ∀ l, diskOf { w with hkeys := l } a.1 d = diskOf w a.1 d := fun _ => rfl
  rw [step]
  simp only [hn, g, k, hm, hc, hk, p2, guard, Option.bind_eq_bind, Option.bind_some, Nat.zero_le, decide_true, Bool.and_self,
    List.all_cons, List.all_nil, beq_self_eq_true, ite_true, List.zipIdx_nil, List.mapM_nil, List.mapM_cons,
    Option.pure_def, Option.filter_some, Option.map_some, List.range_zero, List.map_nil, sweepReq]
  split
  · rename_i e; rw [e]; exact ⟨_, _, rfl, {}, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i e; rw [e]; exact ⟨_, _, rfl, {}, rfl, rfl, rfl, rfl, rfl, diskOf_save hd rfl, rfl⟩

theorem guard_bind {α} {p : Prop} [Decidable p] {f : Unit → Option α} {y} (h : p) (e : f () = y) : (guard p >>= f) = y := by
  rw [guard_some.2 h]; exact e

theorem step_join0 {r} (hr : r < w.plans.length) (hj : ∀ e ∈ w.ev, e.uses ≠ some r) :
    ∃ v e, step E w (.join r [] []) = some v ∧ Tick w v ∧ v.log = w.log ∧ v.presses = w.presses ∧ v.disks = w.disks ∧
      v.ev = e :: w.ev ∧ e.joins = some r ∧ v.plans.length = w.plans.length ∧
      v.plan? r = (w.plan? r).bind fun x => (c.join x.plan [] (List.range (acts w [r]))).map fun pl =>
        { x with plan := pl, outs := x.outs.map (·.map (c.closeOut pl)), closed := true, alone := true, mixed := false,
                 id := (c.sign (E.seed x.p) (c.sreq pl x.p)).map (·.1.txid) } := by
  rw [step]
  dsimp only
  generalize hw : List.foldl _ w _ = w1
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ w
  refine ⟨_, _, guard_bind ?_ rfl, {}, rfl, rfl, rfl, rfl, rfl, List.length_set, ?_⟩
  · have : joinOk E w r [] 0 [] = true := by simp [joinOk, List.eraseDups_cons]
    simp only [hr, this, List.length_nil, List.all_nil, Bool.true_and, Bool.and_true, decide_true, List.all_eq_true]
    intro e he; have := hj e he; cases e <;> simp_all [Ev.uses]
  simp only [World.emit, World.name, World.nameS, World.plan?, List.getElem?_set_self hr, Option.join_some]
  cases w.plans[r]?.join with
  | none => rfl
  | some x => cases e : c.join x.plan [] (List.range (acts w [r])) <;> simp [e]

theorem ite_false' {α} {b : Bool} {o : Option α} (h : b = false) : (if b then none else o) = o := by subst h; rfl

theorem step_press {r to} (hr : r < w.plans.length) (hj : ∀ e ∈ w.ev, e.uses = some r → e.joins = some r) :
    ∃ v, step E w (.press r to) = some v ∧ Tick w v ∧ v.disks = w.disks ∧
    ((∃ x D ss, w.plan? r = some x ∧ x.closed = true ∧ device c E x.p (c.sreq x.plan x.p) = some (D, ss) ∧
        v.plan? r = some { x with txid := some D.txid, sigs := ss } ∧ v.log = ss ++ w.log ∧ v.presses = (x.p, D) :: w.presses) ∨
      v.plans = w.plans ∧ ∀ x, w.plan? r = some x → x.closed = true → device c E x.p (c.sreq x.plan x.p) = none) := by
  refine ⟨_, ite_false' ?_, ?_⟩
  · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le, hr, true_and, List.any_eq_false]
    intro e he; have := hj e he; cases e <;> simp_all [Ev.uses, Ev.joins]
  split
  · rename_i e
    exact ⟨{}, rfl, .inr ⟨rfl, fun x a g => by simp [a, Option.filter_some, g] at e⟩⟩
  rename_i x hx
  obtain ⟨hx, g⟩ := Option.filter_eq_some_iff.1 hx
  dsimp only
  split
  · exact ⟨{}, rfl, .inr ⟨rfl, fun y a _ => by cases hx.symm.trans a; assumption⟩⟩
  · exact ⟨{}, rfl, .inl ⟨x, _, _, hx, g, ‹_›, plan?_set_self hx, rfl, rfl⟩⟩

def World.signed (w : World c) (p : Nat) (D : Display c.Note W) (ss : List (W × W)) : World c :=
  { w with log := ss ++ w.log, presses := (p, D) :: w.presses }

variable (E) in
/-- host, device and validator carry note m out of the pool above n, with the coins of times τ and τ + 3 -/
def Sweeps (w : World c) (n : Node c) (a : Acct) (m : c.Note) (dk : c.Disk × Tab c) (τ : Nat)
    (only : Option (List W)) : Prop :=
  ∃ pl pt d1 pl' D ss k cl tb st,
    c.part (keys c E a.1) dk.1 n.chain (sweepReq E a m) (fun i => E.coin τ (2 * i)) = some (pl, pt, d1) ∧
    c.join pl [] [0] = some pl' ∧ device c E a.1 (c.sreq pl' a.1) = some (D, ss) ∧
    Proves E (w.signed a.1 D ss) n a.1 pl' ss dk 0 0 (E.coin (τ + 3)) k cl ∧
    Fits E (w.signed a.1 D ss) n (c.mkBlk n.chain [k]) cl tb st (c.claims k).2
      (if coinOwner 0 == a.1 then [D.txid] else []) ∧
    (∀ ws, only = some ws →
      let kn := ws ++ pruned c n ++ (c.docNote m).words ++ (c.docPK (keys c E a.1 a)).words ++ (docSigs ss).words ++
        [τ, τ + 3].flatMap fun s => (List.range 64).map (E.coin s)
      can E kn (c.docPlan pl') = true ∧ ∃ y, c.prove (keys c E a.1) dk.1 n.chain pl' ss [] 0 0 (E.coin (τ + 3)) = some y ∧
        (runSteps E (w.signed a.1 D ss) (some kn) (ss ++ w.log) dk.2 y.2.1).isSome = true) ∧
    ∃ x ∈ c.txs (c.mkBlk n.chain [k]), (c.moves (c.mkBlk n.chain [k]) (look tb) x).ins = [m] ∧ (c.head x).pub = c.value m

theorem Proves.congr (hb : v.bad = w.bad) (hl : v.log = w.log) {n p pl ss dk f dp co k cl} :
    Proves E v n p pl ss dk f dp co k cl ↔ Proves E w n p pl ss dk f dp co k cl := by
  simp only [Proves, runSteps_congr hb hl]

/-- a sweep, read off the core's functions: coins of times w.t (plan) and w.t + 3 (proof) -/
theorem sweep_iff (i : Inv E w G) {a m d only} {t : Nat} {n} (hn : w.nodes[t]? = some n) (ha : a ∈ E.accts)
    (hc : credited w n a m = true) (hd : d ≤ (w.disks.filter (·.1 == a.1)).length) : sweep E w a m t d only = true ↔
    (c.accept (keys c E a.1) (diskOf w a.1 d).1 n.chain (inboxAt w a.1 n) (a, m)).1 = true ∧
      Sweeps E w n a m (diskOf w a.1 d) w.t only := by
  have nu : ∀ e ∈ w.ev, e.uses ≠ some w.plans.length := fun x hx a => Nat.lt_irrefl _ (i.joins x hx _ a)
  obtain ⟨v1, e, s1, k1, l1, p1, ev, je, oe, d1, q1⟩ := step_plan1 (w := { w with got := w.got ++ [m] })
    (j := .got ((w.got ++ [m]).length - 1)) hn ha (by simp [noteAt]) hc hd
  have nu1 : ∀ e ∈ v1.ev, e.uses ≠ some w.plans.length := ev ▸ List.forall_mem_cons.2 ⟨by simp [je], nu⟩
  have ac : acts v1 [w.plans.length] = 1 := by
    have := acts_emit (w := w) e .nil w.plans.length
    rw [i.noActs _ (Nat.le_refl _), oe] at this
    unfold acts at this ⊢; rw [ev]; exact this.trans (by simp [Option.filter_some])
  obtain ⟨v2, e2, s2, k2, l2, p2, d2, ev2, j2, n2, q2⟩ := step_join0 (E := E) (w := v1) (r := w.plans.length) (by simp [q1]) nu1
  obtain ⟨v3, s3, k3, d3, q3⟩ := step_press (E := E) (w := v2) (r := w.plans.length) (to := []) (by simp [n2, q1])
    (ev2 ▸ List.forall_mem_cons.2 ⟨fun _ => j2, fun x hx a => absurd a (nu1 x hx)⟩)
  have i3 := (step_ok (step_ok (step_ok (i.ok.got [m]).inv s1).inv s2).inv s3).inv
  have n3 : v3.nodes[t]? = some n := by rw [k3.nodes, k2.nodes, k1.nodes, hn]
  have b3 : v3.bad = w.bad := by rw [k3.bad, k2.bad, k1.bad]
  have t3 : v3.t = w.t + 3 := by rw [k3.t, k2.t, k1.t]
  have d0 : diskOf { w with got := w.got ++ [m] } a.1 d = diskOf w a.1 d := rfl
  have dk : diskOf v3 a.1 d = diskOf w a.1 d := by rw [← d0, ← d1]; simp only [diskOf, d3, d2]
  have hp : n.path[0]? = some t := by obtain ⟨_, wc⟩ := i.node t n hn; cases wc <;> rfl
  obtain ⟨v4, s4, l4, b4, q4, t4, pm⟩ := prove_then (E := E) (r := w.plans.length) (d := d) (f := 0) n3 hp n3
  have q4 : v4.plan? w.plans.length = v3.plan? w.plans.length := by simp only [World.plan?, q4]
  have t4 : v4.t - 1 = w.t + 3 := by omega
  rw [k3.packs, k2.packs, k1.packs] at pm
  rw [show v1.plan? w.plans.length = _ by rw [World.plan?, q1, List.getElem?_concat_length, Option.join_some], ac, d0] at q2
  simp only [sweep, hn, run, List.foldlM_cons, List.foldlM_nil, s1, s2, s3, s4, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.isSome_iff_exists, Option.bind_eq_some_iff, guard_some, exists_const, exists_and_left, pm, q4,
    t4, d0, runSteps_congr b4 l4, l4, Option.any_some]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, tx, k, cl, pr, tb, st, ft, rfl⟩, on, g⟩
    obtain ⟨y, hy, g⟩ := List.any_eq_true.1 g
    rw [fresh_child i3 n3] at hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have old : ∀ x, v2.plan? w.plans.length = some x → ∃ pl pt d1, c.part (keys c E a.1) (diskOf w a.1 d).1 n.chain
        (sweepReq E a m) (fun i => E.coin w.t (2 * i)) = some (pl, pt, d1) ∧ c.join pl [] [0] = some x.plan ∧
        x.p = a.1 ∧ x.req = sweepReq E a m ∧ x.txid = none := by
      intro x hx
      obtain ⟨x1, h1, h2⟩ := Option.bind_eq_some_iff.1 (q2.symm.trans hx)
      obtain ⟨z, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
      obtain ⟨pl, h4, rfl⟩ := Option.map_eq_some_iff.1 h2
      exact ⟨_, _, _, h3, h4, rfl, rfl, rfl⟩
    rcases q3 with ⟨x', D, ss, h2, _, sg, h3, l3, p3⟩ | ⟨h3, _⟩
    · obtain ⟨pl, pt, d1, u1, u2, u3, u4, _⟩ := old x' h2
      cases hx.symm.trans h3
      rw [l2, l1] at l3; rw [p2, p1, u3] at p3
      dsimp only at pr
      rw [u3] at sg pr; rw [dk, t3] at pr
      rw [h3, l3] at on
      simp only [approval, u3, u4] at ft
      refine ⟨pl, pt, d1, _, D, ss, k, cl, tb, st, u1, u2, sg, (Proves.congr (w := w.signed a.1 D ss) b3 l3).1 pr,
        (Fits.congr (w := w.signed a.1 D ss) b3 l3 p3).1 ft, fun ws e => ?_, z, hz, by simpa [linkOn] using g⟩
      subst e
      simp only [Option.all_some, Option.any_some, runSteps_congr (w := w.signed a.1 D ss) b3 l3] at on
      exact (Bool.and_eq_true_iff.1 on).imp id (Option.any_eq_true _ _).1
    · obtain ⟨_, _, _, _, _, _, _, u⟩ := old x (by rwa [World.plan?, h3] at hx)
      simp [u] at tx
  · rintro ⟨pl, pt, d1, pl', D, ss, k, cl, tb, st, u1, u2, sg, pr, ft, on, z, hz, g⟩
    simp only [u1, Option.map_some, Option.bind_some, List.range_one, u2] at q2
    rcases q3 with ⟨x', D', ss', h2, _, sg', h3, l3, p3⟩ | ⟨_, h3⟩
    · cases q2.symm.trans h2
      cases sg.symm.trans sg'
      rw [l2, l1] at l3; rw [p2, p1] at p3
      refine ⟨_, ⟨_, h3, ⟨_, rfl⟩, k, cl, ?_, tb, st, (Fits.congr (w := w.signed a.1 D ss) b3 l3 p3).2 ft, rfl⟩, ?_, ?_⟩
      · dsimp only; rw [dk, t3]; exact (Proves.congr (w := w.signed a.1 D ss) b3 l3).2 pr
      · cases only with
        | none => rfl
        | some ws =>
          rw [h3, l3]
          simp only [Option.all_some, Option.any_some, runSteps_congr (w := w.signed a.1 D ss) b3 l3]
          exact Bool.and_eq_true_iff.2 ((on ws rfl).imp id (Option.any_eq_true _ _).2)
      · rw [fresh_child i3 n3]
        exact List.any_eq_true.2 ⟨_, List.mem_map_of_mem hz, by simpa [linkOn] using g⟩
    · exact nomatch sg.symm.trans (h3 _ q2 rfl)

theorem held_read {n y} : y ∈ held w n ↔ y ∈ w.credits ∧ y.1.1 ∉ w.bad ∧ 0 < c.value y.2.1 ∧ y.2.2 ∈ n.path ∧
    ∀ x ∈ after n y.2.2, y.2.1 ∉ x.mv.ins := by
  simp only [held, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, and_assoc, gt_iff_lt]

theorem held_credited {n y} (h : y ∈ held w n) : credited w n y.1 y.2.1 = true :=
  credited_iff.2 ⟨_, (held_read.1 h).2.2.2.1, (held_read.1 h).1⟩

theorem lost_read {t n y} : y ∈ lost E w t n ↔ y ∈ held w n ∧
    sweep E w y.1 y.2.1 t 0 = false ∧ (y.2.2 = t ∨ ∃ u, n.path[1]? = some u ∧ sweep E w y.1 y.2.1 u 0 = true) := by
  simp only [lost, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, Option.any_eq_true,
    and_assoc]

theorem diskIds_le {p d} (h : d ∈ diskIds w p) : d ≤ (w.disks.filter (·.1 == p)).length :=
  Nat.le_of_lt_succ (List.mem_range.1 (List.mem_filter.1 h).1)

/-- the block dp steps below the tip -/
theorem Wch.down {ls i n} (h : Wch E w ls i n) : ∀ {dp u}, n.path[dp]? = some u →
    ∃ a, Wch E w (ls.drop dp) u a ∧ a.chain = n.chain.drop dp ∧ a.path = n.path.drop dp ∧ dp ≤ n.chain.length := by
  induction h with
  | nil g =>
    intro dp u e
    cases dp with
    | zero => cases e; exact ⟨_, .nil g, rfl, rfl, Nat.le_refl _⟩
    | succ k => cases e
  | cons h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih =>
    intro dp u e
    cases dp with
    | zero => cases e; exact ⟨_, .cons h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, rfl, rfl, Nat.zero_le _⟩
    | succ k => obtain ⟨a, p, q, r, s⟩ := ih e; exact ⟨a, p, q, r, Nat.succ_le_succ s⟩

/-- plan x, number r, cannot be proved at fee f from disk d on the anchor a, dp steps below n, and mined above n -/
structure Stalled (E : Env W) (w : World c) (reborn : Bool) (fs : Nat → List Nat) (n : Node c) (r : Nat) (x : PlanRec c)
    (an dp : Nat) (a : Node c) (f d : Nat) : Prop where
  get : w.plan? r = some x
  alone : x.alone = true
  pressed : x.txid.isSome = true
  coin : x.req.ext.coin % 2 = 0 ∨ (approval x).isEmpty = false
  due : Due E w x n
  path : n.path[dp]? = some an
  anchor : w.nodes[an]? = some a
  life : dp = 0 ∨ n.chain.length + c.early < (tagEpoch c a + 2) * c.E
  ins : ∀ z ∈ x.req.ins, ∃ y ∈ held w n, y.2.1 = z.2 ∧ y.2.2 ≤ an ∧
    (reborn = true ∨ ∃ u, w.nodes[x.tip]? = some u ∧ y.2.2 ∈ u.path)
  fee : f ∈ fs x.req.cap
  lane : x.req.ext.coin ≠ 0 ∨ x.req.pub + f ≥ 0
  disk : d ∈ diskIds w x.p
  stuck : ∀ k cl tb st, Proves E w n x.p x.plan x.sigs (diskOf w x.p d) f dp (E.coin w.t) k cl →
    Fits E w n (c.mkBlk n.chain [k]) cl tb st (c.claims k).2 (approval x) →
    ∀ y ∈ c.txs (c.mkBlk n.chain [k]), some (c.head y).txid = x.txid → (c.head y).fee ≠ f

theorem stalled_read (i : Inv E w G) {rb fs} {t : Nat} {n} (hn : w.nodes[t]? = some n) (h : stalled E w rb fs t n = true) :
    ∃ r x an dp a f d, Stalled E w rb fs n r x an dp a f d := by
  simp only [stalled, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true,
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem, bne_iff_ne, Bool.not_eq_true'] at h
  obtain ⟨⟨x, r⟩, hx, ⟨⟨⟨h1, h2⟩, h0⟩, h3⟩, ⟨an, dp⟩, hp, ⟨⟨a, ha, h5⟩, h6⟩, f, hf, h7, d, hd, h8⟩ := h
  have hx := mem_planL.1 hx
  have hp := List.mem_zipIdx_iff_getElem?.1 hp
  refine ⟨r, x, an, dp, a, f, d, hx, h1, h2, h0, due_read h3, hp, ha, h5, fun z hz => ?_, hf, h7, hd,
    fun k cl tb st pr ft y hy e1 e2 => ?_⟩
  · obtain ⟨y, p, ⟨q, s⟩, u⟩ := h6 z hz; exact ⟨y, p, q, s, u⟩
  · rw [(prove_mine hn hp ha).2 ⟨x, k, cl, tb, st, hx, h2, pr, ft, rfl⟩, Option.any_some, fresh_child i hn] at h8
    exact List.any_eq_false.1 h8 _ (List.mem_map_of_mem hy) (by simp [e1, e2])

/-! ### strangers -/
variable (E) in
/-- the stranger's code turns packs ks into k above node n, number t, with the coins of time τ -/
def Aggs (w : World c) (t : Nat) (n : Node c) (op : AggOp) (ks : List (PackRec c)) (τ : Nat) (k : PackRec c) : Prop :=
  let pub := pruned c n ++ ks.flatMap (fun k => (c.docPack k.pack).words) ++
    (List.range (16 + (ks.map fun k => (c.docPack k.pack).size).sum)).map (E.coin τ)
  ∃ st tb, (match op with | .lift dp => n.path[dp]? | _ => ks.head?.map (·.anchor)) = some k.anchor ∧
    c.agg n.chain op (ks.map (·.pack)) (E.coin τ) = some (k.pack, st) ∧ can E pub (c.docPack k.pack) = true ∧
    runSteps E w (some pub) [] (ks.flatMap (·.tab)) st = some tb ∧
    restrict tb (c.claims k.pack).1 = some k.tab ∧ k.plan = none ∧ k.tip = t ∧ k.hon = ks.all (·.hon) ∧
    k.was = ks.flatMap (fun x => x.anchor :: x.was) ∧ k.oks = oksIn k.pack ((if op == .merge then ks else ks.take 1).flatMap (·.oks)) ∧
    k.rel = ((ks.find? fun x => c.docPack x.pack == c.docPack k.pack).map (·.rel)).getD τ

/-- v is w, j moves later, with nodes ns and packs l added -/
structure Added (w v : World c) (j : Nat) (ns : List (Node c)) (l : List (Option (PackRec c))) : Prop where
  t : v.t = w.t + j
  nodes : v.nodes = w.nodes ++ ns
  bad : v.bad = w.bad
  log : v.log = w.log
  presses : v.presses = w.presses
  plans : v.plans = w.plans
  taint : v.taint = w.taint
  packs : v.packs = w.packs ++ l

theorem Added.old {j ns l u k} (h : Added w v j ns l) (a : w.pack? u = some k) : v.pack? u = some k :=
  pack?_iff.2 (h.packs ▸ pre_get (List.prefix_append ..) (pack?_iff.1 a))
theorem Added.new {j ns l} (h : Added w v j ns l) (i) : v.pack? (w.packs.length + i) = l[i]?.join := by
  rw [World.pack?, h.packs, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
theorem Added.node {j ns l n} {t : Nat} (h : Added w v j ns l) (a : w.nodes[t]? = some n) : v.nodes[t]? = some n :=
  h.nodes ▸ pre_get (List.prefix_append ..) a
theorem Added.fits {j ns l n b tab tb st cs oks} (h : Added w v j ns l) :
    Fits E v n b tab tb st cs oks ↔ Fits E w n b tab tb st cs oks :=
  Fits.congr h.bad h.log h.presses

theorem Added.agg {j ns l ks n} (h : Added w v j ns l) (t op args) (hn : v.nodes[t]? = some n) (ht : ∀ i ∈ args, i ∉ w.taint)
    (hk : args.mapM v.pack? = some ks) : ∃ v' o, step E v (.agg 0 t op args) = some v' ∧ Added w v' (j + 1) ns (l ++ [o]) ∧
      ∀ k, Aggs E w t n op ks (w.t + j) k → o = some k := by
  have nt : args.any v.taint.contains = false := List.any_eq_false.2 fun i hi => by simpa [h.taint] using ht i hi
  have mx : mixOk v args = true := mixOk_of (h.taint ▸ ht)
  rw [step]
  simp only [hn, hk, mx, nt, guard, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true,
    ite_false, List.nil_append]
  refine ⟨_, _, rfl, ⟨congrArg (· + 1) h.t, h.nodes, h.bad, h.log, h.presses, h.plans, h.taint,
    by rw [← List.append_assoc, ← h.packs]; rfl⟩, ?_⟩
  rintro ⟨kp, kt, k1, k2, ka, k3, k5, k6, k4⟩ ⟨st, tb, ha, pr, cn, rs, re, e1, e2, e3, e5, e6, e4⟩
  rw [← runSteps_congr h.bad h.log] at rs
  rw [← h.t] at pr cn rs e4
  dsimp only at *
  subst e1 e2 e3 e4 e5 e6
  cases op <;> (dsimp only at ha; simp only [ha, pr, cn, rs, re, Option.bind_some, ite_true])

theorem Added.mine {j l k n tb st} {t u : Nat} (h : Added w v j [] l) (hn : w.nodes[t]? = some n) (hk : w.pack? u = some k)
    (f : Fits E w n (c.mkBlk n.chain [k.pack]) k.tab tb st (c.claims k.pack).2 k.oks) : ∃ v', step E v (.mine t [u]) = some v' ∧
      Added w v' (j + 1) [child w n (linkOn w n (c.mkBlk n.chain [k.pack]) tb) st] l := by
  refine ⟨_, step_mine (ks := [k]) (h.node hn) (mixOk_one u) (by simp [h.old hk]), ?_⟩
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  obtain ⟨_, _, x⟩ := extend_iff.2 ⟨n, tb, st, h.node hn, h.fits.2 f, rfl⟩
  obtain ⟨s, a, b⟩ := addBlock_eq (E := E) (w := v) (tip := t) (b := c.mkBlk n.chain [k.pack]) (tab := k.tab)
    (held := (c.claims k.pack).2.filter v.log.contains) (vs := [u]) (ks := [k]) (by simp [h.old hk])
  rw [List.flatMap_singleton, x] at a
  refine ⟨by rw [b, h.t]; rfl, ?_, s.bad.trans h.bad, s.log.trans h.log, s.presses.trans h.presses, s.plans.trans h.plans,
    s.taint.trans h.taint, s.packs.trans h.packs⟩
  simp [a, h.nodes, child, linkOn, planOf, h.plans]

/-- n' is the node made by mining pack v above n -/
theorem aggOk_of (i : Inv E w G) {t u v dp : Nat} {n n' ku kv k1 k2 k3 k4 tb3 st3 tb4 st4 tbv stv} (hn : w.nodes[t]? = some n)
    (hu : w.pack? u = some ku) (hv : w.pack? v = some kv) (ou : ku.hon = true) (ov : kv.hon = true)
    (a1 : Aggs E w t n (.lift dp) [ku] w.t k1) (a2 : Aggs E w t n (.lift dp) [kv] (w.t + 1) k2)
    (a3 : Aggs E w t n .merge [k1, k2] (w.t + 2) k3) (a4 : Aggs E w t n .cut [k3, k2] (w.t + 3) k4)
    (s3 : same ((c.packTxs k3.pack).map c.docTx) ((c.packTxs ku.pack).map c.docTx ++ (c.packTxs kv.pack).map c.docTx) = true)
    (s4 : same ((c.packTxs k4.pack).map c.docTx) ((c.packTxs ku.pack).map c.docTx) = true)
    (sz : slim (c := c) E (c.docPack k3.pack) ((c.packTxs k3.pack).map c.docTx) = true)
    (f3 : Fits E w n (c.mkBlk n.chain [k3.pack]) k3.tab tb3 st3 (c.claims k3.pack).2 k3.oks)
    (sb : same ((c.txs (c.mkBlk n.chain [k3.pack])).map c.docTx) ((c.packTxs k3.pack).map c.docTx) = true)
    (f4 : Fits E w n (c.mkBlk n.chain [k4.pack]) k4.tab tb4 st4 (c.claims k4.pack).2 k4.oks)
    (fv : Fits E w n (c.mkBlk n.chain [kv.pack]) kv.tab tbv stv (c.claims kv.pack).2 kv.oks)
    (e' : n' = child w n (linkOn w n (c.mkBlk n.chain [kv.pack]) tbv) stv)
    (a5 : ∀ tb st, Fits E w n' (c.mkBlk n'.chain [ku.pack]) ku.tab tb st (c.claims ku.pack).2 ku.oks → ∃ k5 tb5 st5,
      Aggs E w w.nodes.length n' .cut [k3, k2] (w.t + 5) k5 ∧
      same ((c.packTxs k5.pack).map c.docTx) ((c.packTxs ku.pack).map c.docTx) = true ∧
      Fits E w n' (c.mkBlk n'.chain [k5.pack]) k5.tab tb5 st5 (c.claims k5.pack).2 k5.oks) : aggOk E w t u v dp = true := by
  have h0 : Added w w 0 [] [] := ⟨rfl, (List.append_nil _).symm, rfl, rfl, rfl, rfl, rfl, (List.append_nil _).symm⟩
  have hon : ∀ {j k}, w.pack? j = some k → k.hon = true → ∀ x ∈ [j], x ∉ w.taint := fun a b x hx t => by
    cases List.mem_singleton.1 hx; exact nomatch b.symm.trans ((i.taint _ t).2 _ a)
  have new : ∀ a b, ∀ x ∈ [w.packs.length + a, w.packs.length + b], x ∉ w.taint := fun a b x hx t => by
    have := (i.taint x t).1; simp at hx; omega
  obtain ⟨v1, _, e1, h1, q⟩ := h0.agg (E := E) (ks := [ku]) t (.lift dp) [u] hn (hon hu ou) (by simp [hu])
  cases q _ a1
  obtain ⟨v2, _, e2, h2, q⟩ := h1.agg (E := E) (ks := [kv]) t (.lift dp) [v] (h1.node hn) (hon hv ov) (by simp [h1.old hv])
  cases q _ a2
  obtain ⟨v3, _, e3, h3, q⟩ := h2.agg (E := E) (ks := [k1, k2]) t .merge [w.packs.length, w.packs.length + 1] (h2.node hn)
    (new 0 1) (by simp [show v2.pack? w.packs.length = _ from h2.new 0, h2.new 1])
  cases q _ a3
  obtain ⟨v4, _, e4, h4, q⟩ := h3.agg (E := E) (ks := [k3, k2]) t .cut [w.packs.length + 2, w.packs.length + 1] (h3.node hn)
    (new 2 1) (by simp [h3.new])
  cases q _ a4
  obtain ⟨v5, e5, h5⟩ := h4.mine hn hv fv
  rw [← e'] at h5
  obtain ⟨v6, o, e6, h6, q⟩ := h5.agg (E := E) (ks := [k3, k2]) (n := n') w.nodes.length .cut
    [w.packs.length + 2, w.packs.length + 1] (by simp [h5.nodes]) (new 2 1) (by simp [h5.new])
  have n6 : v6.nodes[w.nodes.length]? = some n' := by simp [h6.nodes]
  have p3 : v6.pack? (w.packs.length + 2) = some k3 := h6.new 2
  have p4 : v6.pack? (w.packs.length + 3) = some k4 := h6.new 3
  have m3 := tryMine_one.2 ⟨n, k3, tb3, st3, h6.node hn, p3, h6.fits.2 f3, rfl⟩
  have m4 := tryMine_one.2 ⟨n, k4, tb4, st4, h6.node hn, p4, h6.fits.2 f4, rfl⟩
  simp only [aggOk, run, List.foldlM_cons, List.foldlM_nil, e1, e2, e3, e4, e5, e6, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.any_some, bodies, p3, p4, hu, hv, m3, m4, Option.map_some, Option.getD_some, s3, s4, child,
    linkOn, List.head?_cons, sb, sz, decide_true, Option.isSome_some, Bool.true_and]
  cases m : tryMine E v6 w.nodes.length [u] with
  | none => rfl
  | some b =>
    obtain ⟨_, _, tb, st, x, y, f, _⟩ := tryMine_one.1 m
    cases n6.symm.trans x; cases (h6.old hu).symm.trans y
    obtain ⟨k5, tb5, st5, a, s5, f5⟩ := a5 tb st (h6.fits.1 f)
    cases q _ a
    have p5 : v6.pack? (w.packs.length + 4) = some k5 := h6.new 4
    simp [p5, s5, tryMine_one.2 ⟨n', k5, tb5, st5, n6, p5, h6.fits.2 f5, rfl⟩]

theorem mem_inboxAt {p n a m} : (a, m) ∈ inboxAt w p n ↔ a.1 = p ∧ ∃ j ∈ n.path, (a, m, j) ∈ w.inbox := by
  simp only [inboxAt, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq]
  exact ⟨fun ⟨⟨_, _, j⟩, ⟨s, t, u⟩, e⟩ => by cases e; exact ⟨t, j, u, s⟩, fun ⟨t, j, u, s⟩ => ⟨_, ⟨s, t, u⟩, rfl⟩⟩

/-- the block made of pack k alone above n -/
abbrev alone (w : World c) (n : Node c) (k : PackRec c) (tb : Tab c) : Link c := linkOn w n (c.mkBlk n.chain [k.pack]) tb

structure Apart (E : Env W) (w : World c) (n : Node c) (ku kv : PackRec c) (tu tv : Tab c) (su sv : c.St) : Prop where
  fu : Fits E w n (c.mkBlk n.chain [ku.pack]) ku.tab tu su (c.claims ku.pack).2 ku.oks
  fv : Fits E w n (c.mkBlk n.chain [kv.pack]) kv.tab tv sv (c.claims kv.pack).2 kv.oks
  size : ((((alone w n ku tu).exec ++ (alone w n kv tv).exec).filterMap (planAt w)).map fun r =>
    2 * (r.req.ins.length + r.req.outs.length) + 1).sum ≤ 2 * max c.maxActs 64 + 1
  solo : ∀ y ∈ (alone w n ku tu).exec ++ (alone w n kv tv).exec, ∀ r, planAt w y = some r → r.alone = true
  due : ∀ y ∈ (alone w n kv tv).exec, ∃ x, planAt w y = some x ∧ Due E w x (child w n (alone w n ku tu) su)
  disj : ∀ y ∈ (alone w n kv tv).exec, ∀ x ∈ (alone w n ku tu).exec, ∀ m ∈ x.mv.ins, m ∉ y.mv.ins

theorem apart_read (i : Inv E w G) {t u v : Nat} {n ku kv} (hn : w.nodes[t]? = some n) (hu : w.pack? u = some ku)
    (hv : w.pack? v = some kv) (h : apart E w t u v = true) : ∃ tu tv su sv, Apart E w n ku kv tu tv su sv := by
  simp only [apart, Option.any_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨a, ha, b, hb, h⟩ := h
  obtain ⟨_, _, tu, su, p, q, fu, rfl⟩ := tryMine_one.1 ha
  cases hn.symm.trans p; cases hu.symm.trans q
  obtain ⟨_, _, tv, sv, p, q, fv, rfl⟩ := tryMine_one.1 hb
  cases hn.symm.trans p; cases hv.symm.trans q
  simp only [fresh_child i hn] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨tu, tv, su, sv, fu, fv, h1, fun y hy r e => h2 r (List.mem_filterMap.2 ⟨y, hy, e⟩),
    fun y hy => let ⟨x, p, q⟩ := (h3 y hy).1; ⟨x, p, due_read q⟩, fun y hy => (h3 y hy).2⟩

def tagAt (w : World c) (j : Nat) : Option Nat := (w.nodes[j]?).map (tagEpoch c)
theorem agg_read (i : Inv E w G) {t : Nat} {n} (hn : w.nodes[t]? = some n) (h : winAt E w t n .agg = true) :
    ∃ u v ku kv tu tv su sv, w.pack? u = some ku ∧ w.pack? v = some kv ∧ u ≠ v ∧ ku.hon = true ∧ kv.hon = true ∧
      Apart E w n ku kv tu tv su sv ∧ (tryMine E w t [u, v] = none ∨
        (∀ j ∈ kv.anchor :: ku.was ++ kv.was, tagAt w j = tagAt w ku.anchor) ∧
        ∃ dp, n.path.findIdx? (fun j => tagAt w j == tagAt w ku.anchor) = some dp ∧ aggOk E w t u v dp = false) := by
  simp only [winAt, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true, List.all_eq_true,
    bne_iff_ne, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨⟨ku, u⟩, a, ⟨kv, v⟩, b, ⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := h
  obtain ⟨tu, tv, su, sv, ap⟩ := apart_read i hn (mem_packL.1 a) (mem_packL.1 b) h4
  exact ⟨u, v, ku, kv, tu, tv, su, sv, mem_packL.1 a, mem_packL.1 b, h1, h2, h3, ap, h5⟩

/-- no plain plan is undelegable if each job is made of plan, proving keys and chain, and each step has a maker -/
theorem undelegable_false {early all n} (h : ∀ r x, w.plan? r = some x → x.alone = true → x.txid.isSome = true →
    let ks := keys c E x.p
    let co := (List.range (64 * (1 + x.req.ins.length + x.req.outs.length))).map (E.coin w.t)
    let j := c.job ks n.chain x.plan (if early then [] else x.sigs) x.req.cap 0
    let far := j.1.words ++ n.chain.flatMap (fun b => (c.docBlk b).words) ++ co
    let near := if all then [] else (c.docPlan x.plan).words ++ x.req.ins.flatMap (fun y => (c.docPK (ks y.1)).words) ++ co
    can E ((c.docPlan x.plan).words ++ (docSigs x.sigs).words ++ x.req.ins.flatMap (fun y => (c.docPak (ks y.1)).words) ++
      n.chain.flatMap fun b => (c.docBlk b).words) j.1 = true ∧
    ∀ z, c.prove ks c.disk0 n.chain x.plan x.sigs [] x.req.cap 0 (E.coin w.t) = some z →
      (∀ f y, .own f y ∈ z.2.1 → (all = false ∧ can E near (c.docWit y) = true) ∨ can E far (c.docWit y) = true ∧
        ∃ s, c.R f y = some s ∧ ∀ g ∈ s, sigOk E w (if all then x.sigs ++ j.2 else j.2) g = true) ∧
      ∀ op ps, .via op ps ∈ z.2.1 → can E near (c.docOp op) = true ∨ can E far (c.docOp op) = true) :
    undelegable E w early all n = false := by
  refine List.any_eq_false.2 fun ⟨x, r⟩ hx g => ?_
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.any_eq_true, List.any_eq_true] at g
  obtain ⟨a, b⟩ := h r x (mem_planL.1 hx) g.1.1 g.1.2
  rcases g.2 with g | ⟨z, p, s, hs, g⟩
  · exact nomatch a.symm.trans g
  · cases s with
    | own f y =>
      have := (b z p).1 f y hs
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true,
        List.all_eq_true] at g this
      exact g this
    | via op ps =>
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.or_eq_true] at g
      exact g ((b z p).2 op ps hs)

/-! ### sessions -/
variable (E) in
/-- what the honest service and the private-read box hand back for ask q at time τ -/
def served (w : World c) (n : Node c) (q : c.Ask) (τ : Nat) : Tab c :=
  let pub := n.chain.flatMap (fun b => (c.docBlk b).words) ++ (c.docAsk q).words ++
    (List.range (16 + (c.docAsk q).size)).map (E.coin τ)
  (runSteps E w (some pub) [] [] (c.serve n.chain q (E.coin τ)).1).getD [] ++
    ((c.want q).take (c.docAsk q).size).filterMap fun y => ((runSteps E w (some pub) [] [] (c.store n.chain)).getD []).find?
      fun x => (c.rowKey x.1).any fun k => k.1 == y.1 && (k.2.1 == some y.2 || k.2.1.all (E.lt · y.2) && k.2.2.all (E.lt y.2 ·))
abbrev disksOf (w : World c) (p : Nat) : Nat := (w.disks.filter (·.1 == p)).length

theorem diskOf_last {p dk tab} (h : v.disks = w.disks ++ [(p, dk, tab)]) :
    disksOf v p = disksOf w p + 1 ∧ diskOf v p (disksOf w p + 1) = (dk, tab) := by
  simp [disksOf, diskOf, h, List.filter_append]

/-- v is w after a session of party p that left disk dk -/
structure Sess (w v : World c) (p : Nat) (dk : c.Disk × Tab c) : Prop where
  t : v.t = w.t + 2
  nodes : v.nodes = w.nodes
  credits : v.credits = w.credits
  inbox : v.inbox = w.inbox
  bad : v.bad = w.bad
  log : v.log = w.log
  presses : v.presses = w.presses
  count : disksOf v p = disksOf w p + 2
  disk : diskOf v p (disksOf w p + 2) = dk

theorem session_of (i : Inv E w G) {a m mode lo hi birth d q dk} {t : Nat} {n} (hn : w.nodes[t]? = some n)
    (hc : credited w n a m = true) (hd : d ≤ disksOf w a.1)
    (ha : c.ask (keys c E a.1) (diskOf w a.1 d).1 n.chain (a, m) { lo, hi, mode, birth } none (E.coin w.t) = some (q, dk))
    (g1 : can E (pruned c n ++ (c.docNote m).words ++ (c.docPK (keys c E a.1 a)).words ++
      (List.range (64 * (1 + hi - lo))).map (E.coin w.t) ++
      (diskOf w a.1 d).2.flatMap fun x => (c.docFact x.1).words) (.cons (c.docAsk q) (.ws ((c.want q).map (·.2)))) = true)
    (md : mode ≤ 2) (g4 : (mode != 0 || decide ((c.want q).length ≤ birth.toNat)) = true) (g2 : (c.docAsk q).size ≤ c.bound.1 + c.bound.2 * (hi - lo))
    (g3 : ((served E w n q (w.t + 1)).map fun x => (c.docFact x.1).size).sum ≤
      c.bound.1 * (1 + (n.chain.map fun b => 1 + (c.docBlk b).size).sum.log2) * (1 + hi - lo)) :
    ∃ v, session E w a m mode lo hi birth t d = some (v, disksOf w a.1 + 2) ∧ Inv E v G ∧
      Sess w v a.1 (c.absorb (keys c E a.1) dk n.chain ((served E w n q (w.t + 1)).map Prod.fst),
        served E w n q (w.t + 1) ++ (diskOf w a.1 d).2) := by
  obtain ⟨v1, s1, t1, n1, c1, b1, x1, l1, p1, a1, d1⟩ : ∃ v, step E { w with got := w.got ++ [m] }
      (.ask a (.got w.got.length) d t { lo, hi, mode, birth } []) = some v ∧ v.t = w.t + 1 ∧ v.nodes = w.nodes ∧
      v.credits = w.credits ∧ v.inbox = w.inbox ∧ v.bad = w.bad ∧ v.log = w.log ∧ v.presses = w.presses ∧
      v.asks = w.asks ++ [(a.1, some q)] ∧ v.disks = w.disks ++ [(a.1, dk, (diskOf w a.1 d).2)] := by
    have e1 : noteAt { w with got := w.got ++ [m] } (.got w.got.length) = some m := by simp [noteAt]
    have e2 : credited { w with got := w.got ++ [m] } n a m = true := hc
    have e3 : diskOf { w with got := w.got ++ [m] } a.1 d = diskOf w a.1 d := rfl
    rw [step]
    simp only [hn, e1, e2, e3, ha, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.filter_some, ite_true, md, guard, Option.pure_def]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k1, k2⟩ := diskOf_last d1
  obtain ⟨v2, s2, t2, n2, c2, b2, x2, l2, p2, a2, d2⟩ : ∃ v, step E v1 (.serve w.asks.length (disksOf w a.1 + 1) t) = some v ∧
      v.t = v1.t + 1 ∧ v.nodes = v1.nodes ∧ v.credits = v1.credits ∧ v.inbox = v1.inbox ∧ v.bad = v1.bad ∧ v.log = v1.log ∧
      v.presses = v1.presses ∧ v.asks = v1.asks ∧ v.disks = v1.disks ++ [(a.1, c.absorb (keys c E a.1) dk n.chain
        ((served E w n q (w.t + 1)).map Prod.fst), served E w n q (w.t + 1) ++ (diskOf w a.1 d).2)] := by
    have e1 : v1.asks[w.asks.length]? = some (a.1, some q) := a1 ▸ List.getElem?_concat_length
    have e2 : v1.nodes[t]? = some n := n1 ▸ hn
    rw [step, ← t1]
    simp only [e1, e2, k2, served, Option.bind_eq_bind, Option.bind_some, Option.toList_some, List.flatMap_singleton,
      Option.map_some, Option.getD_some, runSteps_congr x1 l1, List.map_singleton, List.sum_singleton]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k3, k4⟩ := diskOf_last d2
  rw [k1] at k3 k4
  have old : diskOf v2 a.1 d = diskOf w a.1 d := (diskOf_save (show d ≤ disksOf v1 a.1 by omega) d2).trans (diskOf_save hd d1)
  refine ⟨v2, ?_, (step_ok (step_ok (i.ok.got [m]).inv s1).inv s2).inv,
    by omega, n2.trans n1, c2.trans c1, b2.trans b1, x2.trans x1, l2.trans l1, p2.trans p1, k3, k4⟩
  unfold disksOf at s2 k4 ⊢
  simp only [session, hn, run, List.foldlM_cons, List.foldlM_nil, s1, s2, a2, a1, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, List.getLast?_concat, k4, old, g1, g2, g4, List.map_append, List.sum_append]
  exact guard_bind (by simp only [decide_true, Bool.true_and, decide_eq_true_eq]; omega) rfl

theorem Sess.credited {p dk n a m} (h : Sess w v p dk) : credited v n a m = credited w n a m := by
  simp only [LedgerRules.credited, h.credits]
theorem Sess.inboxAt {p dk q n} (h : Sess w v p dk) : inboxAt v q n = inboxAt w q n := by simp only [LedgerRules.inboxAt, h.inbox]
theorem Sweeps.congr (hb : v.bad = w.bad) (hl : v.log = w.log) (hp : v.presses = w.presses) {n a m dk τ only} :
    Sweeps E v n a m dk τ only ↔ Sweeps E w n a m dk τ only := by
  have p := fun D ss => @Proves.congr W _ c E (w.signed a.1 D ss) (v.signed a.1 D ss) hb (congrArg (ss ++ ·) hl)
  have q := fun D ss => @Fits.congr W _ c E (w.signed a.1 D ss) (v.signed a.1 D ss) hb (congrArg (ss ++ ·) hl)
    (congrArg ((a.1, D) :: ·) hp)
  have r := fun D ss => @runSteps_congr W _ c E (w.signed a.1 D ss) (v.signed a.1 D ss) hb (congrArg (ss ++ ·) hl)
  simp only [Sweeps, p, q, r, hl]

theorem synced_of {modes a m mode x} {u t : Nat} {n} (hm : mode ∈ modes) (hx : x ∈ n.exec) (hu : x.node ≤ u)
    (mk : sv m ∈ x.mv.outs ++ x.mv.chg) (young : tagEpoch c n ≤ x.epoch → sweep E w a m t 0 (some []) = true)
    (old : x.epoch < tagEpoch c n → ∀ j ∈ n.path, u ≤ j → ∀ n', w.nodes[j]? = some n' → x.epoch < tagEpoch c n' →
      ∃ w1 d1 w2 d2, session E w a m mode x.epoch (tagEpoch c n') true j 0 = some (w1, d1) ∧
        (if tagEpoch c n' == tagEpoch c n then some (w1, d1) else
          session E w1 a m mode (tagEpoch c n') (tagEpoch c n) false t d1) = some (w2, d2) ∧
        sweep E w2 a m t d2 (some ((diskOf w2 a.1 d2).2.flatMap fun y => (c.docFact y.1).words)) = true) :
    synced E w modes a m u t n = true := by
  refine List.any_eq_true.2 ⟨mode, hm, List.any_eq_true.2 ⟨x, List.mem_filter.2 ⟨hx, by
    simp only [hu, decide_true, Bool.true_and, List.contains_iff_mem, mk]⟩, ?_⟩⟩
  dsimp only
  split
  · exact young ‹_›
  refine List.all_eq_true.2 fun j hj => (Option.all_eq_true _ _).2 fun n' hn' => ?_
  obtain ⟨p, q⟩ := List.mem_filter.1 hj
  by_cases e : tagEpoch c n' ≤ x.epoch
  · simp [e]
  obtain ⟨w1, d1, w2, d2, s1, s2, s3⟩ := old (by omega) j p (by simpa using q) n' hn' (by omega)
  rw [Bool.or_eq_true]; right
  rw [s1]
  split at s2
  · cases s2; simp only [‹(_ == _) = true›, Option.bind_eq_bind, Option.bind_some, ite_true, s3, guard]; rfl
  · simp only [‹¬(_ == _) = true›, Option.bind_eq_bind, Option.bind_some, s2, s3, guard, ite_true, Bool.false_eq_true,
      ite_false]; rfl

end LedgerRules
