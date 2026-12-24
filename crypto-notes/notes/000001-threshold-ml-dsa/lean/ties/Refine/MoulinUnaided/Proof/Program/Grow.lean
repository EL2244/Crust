import Refine.MoulinUnaided.Proof.Program.Frame
/-! # Programs with longer tables, and programs with one more node -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable {R : Run} {p p' : program.Program} {ws : program.Wires} {nd : program.Node}

/-- The tables of p' go on from those of p. -/
structure Longer (p p' : program.Program) : Prop where
  terms : p.terms.val <+: p'.terms.val
  inputs : p.inputs.val <+: p'.inputs.val
  lists : p.lists.val <+: p'.lists.val
  greatest : p.greatest.val <+: p'.greatest.val
  stored : p.stored.val <+: p'.stored.val
  count : p.count.val ≤ p'.count.val

theorem Longer.wireAt (e : Longer p p') {b} (h : Under p b ws) {i} (hi : i < ws.len.val) : wireAt p' ws i = wireAt p ws i := by
  unfold Prog.wireAt; split
  · rfl
  · rw [prefix_get e.lists (by have := (h.listed ‹_›).2.1; omega)]
theorem Longer.under (e : Longer p p') {b b'} (h : Under p b ws) (hb : b ≤ b') : Under p' b' ws := by
  refine ⟨fun i hi => by rw [e.wireAt h hi]; exact (h.below i hi).trans_le hb,
    fun hl => ⟨(h.run hl).1, by have := (h.run hl).2; omega⟩, fun hl => ?_, h.one⟩
  obtain ⟨h1, h2, h3⟩ := h.listed hl
  refine ⟨h1.trans e.greatest.length_le, h2.trans e.lists.length_le, fun i hi => ?_⟩
  rw [e.wireAt h hi, prefix_get e.greatest (by omega)]; exact h3 i hi
theorem Longer.factor (e : Longer p p') {m m' len f} (h : FactorOk p m len f) (hm : m ≤ m') :
    FactorOk p' m' len f ∧ ∀ i < len, lane R p' f i = lane R p f i := by
  obtain ⟨h0, h1, h2⟩ := h
  have ok (s : program.Source) (hs : SourceOk p m len s) : SourceOk p' m' len s ∧ ∀ i < len, source R p' s i = source R p s i := by
    cases s with
    | Nothing _ _ => exact ⟨trivial, fun _ _ => rfl⟩
    | Opened a b => exact ⟨fun h => (hs h).trans_le hm, fun _ _ => rfl⟩
    | Stored a _ =>
      have hs : a.val + len ≤ p.stored.val.length := hs
      exact ⟨hs.trans e.stored.length_le, fun i hi => congrArg fp (prefix_get e.stored (by omega))⟩
  exact ⟨⟨h0, (ok _ h1).1, (ok _ h2).1⟩, fun i hi => by rw [lane, (ok _ h1).2 i hi, (ok _ h2).2 i hi, lane]⟩
theorem Longer.node (e : Longer p p') (h : NodeOk p nd) :
    NodeOk p' nd ∧ ∀ d, ∀ i < nd.len.val, output R p' d nd i = output R p d nd i := by
  unfold NodeOk at h ⊢; unfold output
  cases k : nd.kind <;> simp only [k] at h ⊢
  · obtain ⟨h1, h2, h3⟩ := h
    have at' (j) (hj : j < nd.count.val) := prefix_get e.terms (i := nd.first.val + j) (by omega)
    exact ⟨⟨h1, h2.trans e.terms.length_le, fun j hj => by rw [at' j hj]; exact h3 j hj⟩,
      fun d i _ => sum_congr rfl fun j hj => by rw [at' j (mem_range.1 hj)]⟩
  · obtain ⟨h2, h3⟩ := h
    have at' (j) (hj : j < nd.count.val) := prefix_get e.inputs (i := nd.first.val + j) (by omega)
    refine ⟨⟨h2.trans e.inputs.length_le, fun j hj => ?_⟩, fun d i hi => sum_congr rfl fun j hj => ?_⟩
    · rw [at' j hj]; obtain ⟨a, b, c⟩ := h3 j hj
      exact ⟨a, e.under b le_rfl, (e.factor (R := R) c e.count).1⟩
    · rw [at' j (mem_range.1 hj)]; obtain ⟨a, b, c⟩ := h3 j (mem_range.1 hj)
      rw [(e.factor c e.count).2 i hi, e.wireAt b (a ▸ hi)]
  · obtain ⟨h1, h2, a, b, c⟩ := h
    rw [prefix_get e.inputs h1]
    exact ⟨⟨h1.trans_le e.inputs.length_le, h2, a, e.under b le_rfl, c⟩,
      fun d i _ => sum_congr rfl fun j hj => by rw [e.wireAt b (a ▸ mem_range.1 hj)]⟩
theorem Longer.supplied (e : Longer p p') (g : Formed R p) (ho : p'.outside = p.outside) (hn : p.nodes.val <+: p'.nodes.val)
    (d n i) : supplied p' d n i = supplied p d n i := by
  unfold Prog.supplied
  rw [ho]
  refine congrArg _ (List.map_congr_left fun o h => ?_)
  have k := g.outside o h
  rw [prefix_get hn k.node, sum_congr rfl fun j hj => by rw [e.wireAt k.input (mem_range.1 hj)]]
theorem Longer.after (e : Longer p p') (g : Formed R p) (ho : p'.outside = p.outside) (hn : p.nodes.val <+: p'.nodes.val)
    {l : List program.Node} (h : ∀ n ∈ l, NodeOk p n) : after R p' l = after R p l := by
  unfold Prog.after
  generalize (cell : ℕ → Val) = d
  induction l generalizing d with
  | nil => rfl
  | cons n l ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih fun m hm => h m (.tail _ hm)]
    congr 1; funext w; split
    · rw [(e.node (h n (.head _))).2 d _ (by omega), e.supplied g ho hn]
    · rfl
theorem OutOk.mono {o} (h : OutOk p o) (e : Longer p p') (hn : p.nodes.val <+: p'.nodes.val)
    (hw : ∀ k ∈ p'.waiting.val, k ∈ p.waiting.val ∨ p.nodes.val.length ≤ k.val) : OutOk p' o := by
  have same := prefix_get hn h.node
  refine ⟨h.node.trans_le hn.length_le, same ▸ h.bare, same ▸ e.under h.input le_rfl, same ▸ h.acts, fun k hk => ?_⟩
  exact (hw k hk).elim (h.ready k) fun c => by have := h.node; omega
/-- The same nodes, and no more that wait. -/
theorem Formed.outs_kept (g : Formed R p) (e : Longer p p') (ho : p'.outside = p.outside) (hn : p'.nodes = p.nodes)
    (hw : ∀ k ∈ p'.waiting.val, k ∈ p.waiting.val) : ∀ o ∈ p'.outside.val, OutOk p' o :=
  fun o h => (g.outside o (ho ▸ h)).mono e (by rw [hn]) fun k hk => .inl (hw k hk)

/-! ## The places of nodes -/
theorem sum_take_le (l : List program.Node) {j k : ℕ} (h : j < k) (hj : j < l.length) :
    ((l.take j).map (·.len.val)).sum + l[j]!.len.val ≤ ((l.take k).map (·.len.val)).sum := by
  have e : ((l.take (j + 1)).map (·.len.val)).sum = ((l.take j).map (·.len.val)).sum + l[j]!.len.val := by
    rw [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append, getElem!_pos l j hj]; simp
  rw [← e]
  exact ((List.take_prefix_take_left (by omega)).sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem Formed.out_lt (g : Formed R p) {j k : ℕ} (h : j < k) (hk : k < p.nodes.val.length) :
    p.nodes.val[j]!.out.val + p.nodes.val[j]!.len.val ≤ p.nodes.val[k]!.out.val := by
  have := sum_take_le p.nodes.val h (h.trans hk); rw [g.outs j (h.trans hk), g.outs k hk]; omega
theorem Formed.out_le (g : Formed R p) {j : ℕ} (hj : j < p.nodes.val.length) :
    p.nodes.val[j]!.out.val + p.nodes.val[j]!.len.val ≤ p.wires.val := by
  have := sum_take_le p.nodes.val hj hj; rw [List.take_length] at this; rw [g.outs j hj, g.wires]; omega
/-- Two nodes with outputs differ. -/
theorem Formed.node_inj (g : Formed R p) {j k : ℕ} (hj : j < p.nodes.val.length) (hk : k < p.nodes.val.length)
    (e : p.nodes.val[j]! = p.nodes.val[k]!) (pos : 0 < p.nodes.val[k]!.len.val) : j = k := by
  rcases Nat.lt_trichotomy j k with h | h | h
  · have := g.out_lt h hk; rw [e] at this; omega
  · exact h
  · have := g.out_lt h hj; rw [e] at this; omega
theorem supplied_zero {d n i} (h : ∀ o ∈ p.outside.val, p.nodes.val[o.node.val]! ≠ n) : supplied p d n i = 0 :=
  List.sum_eq_zero fun x hx => by obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx; exact if_neg (h o ho)
/-- No supplied map serves a new node. -/
theorem Formed.supplied_new (g : Formed R p) (out : nd.out.val = p.wires.val) {d i} (hi : i < nd.len.val) :
    supplied p d nd i = 0 := supplied_zero fun o ho e => by
  have := g.out_le (g.outside o ho).node; rw [e] at this; omega
theorem Formed.rdy_above (g : Formed R p) {w} (h : p.wires.val ≤ w) : Rdy p w := fun k hk => by
  have := g.out_le (g.waiting.2 k hk).1; dsimp only; omega

/-! ## Longer tables alone -/
structure Grows (p p' : program.Program) : Prop extends Longer p p' where
  (layout : p'.layout = p.layout) (shares : p'.shares = p.shares) (holds : p'.holds_shares = p.holds_shares)
  (wires : p'.wires = p.wires) (nodes : p'.nodes = p.nodes) (opening : p'.opening = p.opening)
  (returned : p'.returned = p.returned) (count_eq : p'.count = p.count) (values : p'.values = p.values)
  (waiting : p'.waiting = p.waiting) (floor : p'.floor = p.floor) (used : p'.used = p.used) (outside : p'.outside = p.outside)
  below : ∀ x ∈ p'.stored.val, x.val < Moulin.P
theorem grows (p : program.Program) {t i l g s} (ht : p.terms.val <+: t.val) (hi : p.inputs.val <+: i.val)
    (hl : p.lists.val <+: l.val) (hg : p.greatest.val <+: g.val) (hs : p.stored.val <+: s.val) (hb : ∀ x ∈ s.val, x.val < Moulin.P) :
    Grows p { p with terms := t, inputs := i, lists := l, greatest := g, stored := s } :=
  ⟨⟨ht, hi, hl, hg, hs, le_rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb⟩
theorem Grows.den (e : Grows p p') (g : Formed R p) : den R p' = den R p := by
  rw [Prog.den, e.nodes, e.toLonger.after g e.outside (by rw [e.nodes]) g.nodes]; rfl
theorem Grows.rdy (e : Grows p p') (w) : Rdy p' w ↔ Rdy p w := by unfold Rdy; rw [e.waiting, e.nodes]
theorem opens_eq (g : Formed R p) (e : Longer p p') (ho : p'.opening = p.opening)
    (hd : ∀ w < p.wires.val, den R p' w = den R p w) : opens R p' = opens R p := by
  unfold opens; rw [ho]
  refine List.flatMap_congr fun ws hw => List.map_congr_left fun i hi => ?_
  have v := (g.opening ws hw).1; have hi := List.mem_range.1 hi
  rw [e.wireAt v hi, hd _ (v.below i hi)]
theorem Grows.formed (e : Grows p p') (g : Formed R p) (small : size p' < 2 ^ 31) : Formed R p' := by
  have one : oneAt p' = oneAt p := by unfold oneAt; rw [e.layout]
  refine ⟨by rw [e.layout]; exact ⟨g.small.1, g.small.2.1, small⟩, by rw [e.nodes, one]; exact g.outs,
    by rw [e.nodes, one, e.wires]; exact g.wires, fun n hn => (e.toLonger.node (R := R) (g.nodes n (e.nodes ▸ hn))).1, e.below,
    by rw [e.values]; exact g.values, fun ws hw => ?_, by rw [e.count_eq, e.opening]; exact g.count,
    by rw [e.returned, e.opening, e.values]; exact g.returned, by rw [e.waiting, e.nodes]; exact g.waiting,
    by rw [e.floor, e.waiting, e.nodes]; exact g.floor, by rw [e.used, e.layout]; exact g.used,
    g.outs_kept e.toLonger e.outside e.nodes fun k hk => e.waiting ▸ hk⟩
  obtain ⟨v, r⟩ := g.opening ws (e.opening ▸ hw)
  exact ⟨e.toLonger.under v (by rw [e.wires]), fun i hi => by rw [e.toLonger.wireAt v hi, e.rdy]; exact r i hi⟩
theorem Grows.quiet (e : Grows p p') (g : Good R p) {c} (hc : size p' ≤ size p + c) (room : size p + c < 2 ^ 31) :
    Quiet R p p' c := by
  have d := e.den g.toFormed
  refine ⟨⟨e.layout, e.holds, by rw [e.wires], fun _ _ => by rw [d], fun w _ => (e.rdy w).2, e.lists, e.greatest, e.stored,
    e.count, by rw [e.values]⟩, ⟨e.formed g.toFormed (by omega), ?_⟩, e.values,
    by rw [opens_eq g.toFormed e.toLonger e.opening fun _ _ => by rw [d], List.append_nil],
    fun s u => .inl (by unfold Used at u ⊢; rwa [e.used] at u), hc⟩
  have := g.shares; unfold Shares at this ⊢
  simp only [e.holds, e.shares, e.wires, d, e.rdy]; exact this

/-! ## One more node -/
structure Added (p : program.Program) (nd : program.Node) (waits : Bool) (p' : program.Program) : Prop where
  (layout : p'.layout = p.layout) (holds : p'.holds_shares = p.holds_shares) (terms : p'.terms = p.terms)
  (inputs : p'.inputs = p.inputs) (lists : p'.lists = p.lists) (greatest : p'.greatest = p.greatest)
  (stored : p'.stored = p.stored) (opening : p'.opening = p.opening) (returned : p'.returned = p.returned)
  (count : p'.count = p.count) (values : p'.values = p.values) (used : p'.used = p.used) (outside : p'.outside = p.outside)
  out : nd.out.val = p.wires.val
  nodes : p'.nodes.val = p.nodes.val ++ [nd]
  wires : p'.wires.val = p.wires.val + nd.len.val
  waiting : if waits then ∃ k : U32, k.val = p.nodes.val.length ∧ p'.waiting.val = p.waiting.val ++ [k] ∧
      p'.floor.val = min p.wires.val p.floor.val ∧ 0 < nd.len.val
    else p'.waiting = p.waiting ∧ p'.floor = p.floor
variable {waits : Bool}
theorem Added.longer (e : Added p nd waits p') : Longer p p' :=
  ⟨by rw [e.terms], by rw [e.inputs], by rw [e.lists], by rw [e.greatest], by rw [e.stored], by rw [e.count]⟩
theorem Added.old (e : Added p nd waits p') {k} (hk : k < p.nodes.val.length) : p'.nodes.val[k]! = p.nodes.val[k]! :=
  prefix_get (e.nodes ▸ List.prefix_append _ _) hk
theorem Added.new (e : Added p nd waits p') : p'.nodes.val[p.nodes.val.length]! = nd := by
  rw [e.nodes, getElem!_pos _ _ (by simp)]; simp
theorem Added.den (e : Added p nd waits p') (g : Formed R p) (ok : NodeOk p nd) (w) : den R p' w =
    if p.wires.val ≤ w ∧ w < p.wires.val + nd.len.val then output R p (den R p) nd (w - p.wires.val) else den R p w := by
  rw [Prog.den, e.nodes, e.longer.after g e.outside (e.nodes ▸ List.prefix_append _ _) (l := p.nodes.val ++ [nd]) fun n hn =>
    (List.mem_append.1 hn).elim (g.nodes n) fun h => List.mem_singleton.1 h ▸ ok]
  unfold after; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, e.out]
  split
  · rw [g.supplied_new e.out (by omega), add_zero]; rfl
  · rfl
theorem Added.rdy (e : Added p nd waits p') (g : Formed R p) (w) :
    Rdy p' w ↔ Rdy p w ∧ (waits → ¬ (p.wires.val ≤ w ∧ w < p.wires.val + nd.len.val)) := by
  have h := e.waiting
  have same : (∀ k ∈ p.waiting.val, ¬ (p'.nodes.val[k.val]!.out.val ≤ w ∧ w < p'.nodes.val[k.val]!.out.val + p'.nodes.val[k.val]!.len.val))
      ↔ Rdy p w := forall₂_congr fun k hk => by rw [e.old (g.waiting.2 k hk).1]
  cases waits
  · simp only [Bool.false_eq_true, if_false] at h
    rw [← same]; unfold Rdy; rw [h.1]; simp
  · obtain ⟨k, h1, h2, -⟩ := h
    rw [← same]; unfold Rdy; rw [h2]
    simp only [List.forall_mem_append, List.forall_mem_singleton, h1, e.new, e.out, forall_true_left]
theorem Added.formed (e : Added p nd waits p') (g : Formed R p) (ok : NodeOk p nd) (room : size p + nd.len.val + 1 < 2 ^ 31) :
    Formed R p' ∧ size p' = size p + nd.len.val + 1 := by
  have one : oneAt p' = oneAt p := by unfold oneAt; rw [e.layout]
  have sz : size p' = size p + nd.len.val + 1 := by
    unfold size
    rw [e.wires, e.nodes, e.terms, e.inputs, e.lists, e.greatest, e.stored, e.opening, e.count, e.outside, List.length_append]; simp; omega
  have len : p'.nodes.val.length = p.nodes.val.length + 1 := by rw [e.nodes]; simp
  have h := e.waiting
  refine ⟨⟨by rw [e.layout]; exact ⟨g.small.1, g.small.2.1, by omega⟩, fun k hk => ?_, ?_, fun n hn => ?_,
    by rw [e.stored]; exact g.stored, by rw [e.values]; exact g.values, fun ws hw => ?_, by rw [e.count, e.opening]; exact g.count,
    by rw [e.returned, e.opening, e.values]; exact g.returned, ?_, ?_, by rw [e.used, e.layout]; exact g.used,
    fun o ho => (g.outside o (e.outside ▸ ho)).mono e.longer (e.nodes ▸ List.prefix_append _ _) fun k hk => ?_⟩, sz⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (len ▸ hk) with h | rfl
    · rw [e.old h, g.outs k h, one, e.nodes, List.take_append_of_le_length h.le]
    · rw [e.new, e.out, g.wires, one, e.nodes, List.take_left']; rfl
  · rw [e.wires, g.wires, one, e.nodes, List.map_append, List.sum_append]; simp; omega
  · exact (e.longer.node (R := R) ((List.mem_append.1 (e.nodes ▸ hn)).elim (g.nodes n) fun h => List.mem_singleton.1 h ▸ ok)).1
  · obtain ⟨v, r⟩ := g.opening ws (e.opening ▸ hw)
    refine ⟨e.longer.under v (by rw [e.wires]; omega), fun i hi => ?_⟩
    rw [e.longer.wireAt v hi, e.rdy g]
    exact ⟨r i hi, fun _ h => by have := v.below i hi; omega⟩
  · have old : ∀ k ∈ p.waiting.val, k.val < p'.nodes.val.length ∧ 0 < p'.nodes.val[k.val]!.len.val := fun k hk => by
      have := g.waiting.2 k hk; rw [e.old this.1]; exact ⟨by omega, this.2⟩
    cases waits
    · simp only [Bool.false_eq_true, if_false] at h; rw [h.1]; exact ⟨g.waiting.1, old⟩
    · obtain ⟨k, h1, h2, -, h4⟩ := h
      rw [h2]
      refine ⟨?_, List.forall_mem_append.2 ⟨old, List.forall_mem_singleton.2 ⟨by omega, by rw [h1, e.new]; exact h4⟩⟩⟩
      unfold nats; rw [List.map_append, List.pairwise_append]
      refine ⟨g.waiting.1, by simp, fun a ha b hb => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      have := (g.waiting.2 x hx).1
      simp at hb; omega
  · have f := g.floor; have w := g.waiting.2
    cases waits
    · simp only [Bool.false_eq_true, if_false] at h; rw [h.1, h.2, f]
      cases hw : p.waiting.val with
      | nil => rfl
      | cons k l => exact (congrArg (·.out.val) (e.old (w k (hw ▸ .head _)).1)).symm
    · obtain ⟨k, h1, h2, h3, -⟩ := h
      rw [h2, h3, f]
      cases hw : p.waiting.val with
      | nil =>
        have := g.wires_lt
        simp only [List.nil_append, h1, e.new, e.out]; exact min_eq_left (by scalar_tac)
      | cons j l =>
        have hj := (w j (hw ▸ .head _)).1; have := g.out_le hj
        simp only [List.cons_append, e.old hj]; exact min_eq_right (by omega)
  · cases waits
    · simp only [Bool.false_eq_true, if_false] at h; exact .inl (h.1 ▸ hk)
    · obtain ⟨j, h1, h2, -⟩ := h
      rw [h2, List.mem_append, List.mem_singleton] at hk
      exact hk.imp_right fun c => by rw [c, h1]
/-- The step is quiet once the shares are right. -/
theorem Added.quiet (e : Added p nd waits p') (g : Good R p) (ok : NodeOk p nd) (room : size p + nd.len.val + 1 < 2 ^ 31)
    (sh : p.holds_shares → p'.shares.val.length = p'.wires.val ∧ (∀ w < p.wires.val, p'.shares.val[w]! = p.shares.val[w]!) ∧
      ∀ i < nd.len.val, if waits then p'.shares.val[p.wires.val + i]!.val = 0
        else Word p'.shares.val[p.wires.val + i]! (output R p (Prog.den R p) nd i R.σ)) :
    Quiet R p p' (nd.len.val + 1) := by
  obtain ⟨f, sz⟩ := e.formed g.toFormed ok room
  have d (w) (hw : w < p.wires.val) : Prog.den R p' w = Prog.den R p w := by rw [e.den g.toFormed ok, if_neg (by omega)]
  have r (w) (hw : w < p.wires.val) : Rdy p' w ↔ Rdy p w := by
    rw [e.rdy g.toFormed]; exact and_iff_left fun _ h => by omega
  refine ⟨⟨e.layout, e.holds, by rw [e.wires]; omega, d, fun w hw => (r w hw).2, e.longer.lists, e.longer.greatest,
    e.longer.stored, e.longer.count, by rw [e.values]⟩, ⟨f, ?_⟩, e.values,
    by rw [opens_eq g.toFormed e.longer e.opening d, List.append_nil],
    fun s u => .inl (by unfold Used at u ⊢; rwa [e.used] at u), by omega⟩
  have old := g.shares; unfold Shares at old ⊢
  rw [e.holds]
  split
  · rename_i hs
    obtain ⟨s1, s2, s3⟩ := sh hs
    rw [if_pos hs] at old
    refine ⟨s1, fun w hw => ?_⟩
    rcases Nat.lt_or_ge w p.wires.val with h | h
    · rw [r w h, d w h, s2 w h]; exact old.2 w h
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      have hi : i < nd.len.val := by have := e.wires; omega
      have := s3 i hi
      rw [e.rdy g.toFormed, e.den g.toFormed ok, if_pos ⟨h, by omega⟩, Nat.add_sub_cancel_left]
      cases waits
      · exact ⟨fun _ => this, fun n => absurd ⟨g.rdy_above h, nofun⟩ n⟩
      · exact ⟨fun n => absurd ⟨h, by omega⟩ (n.2 rfl), fun _ => this⟩
  · rename_i hs; rwa [if_neg hs] at old
end Refine.MoulinUnaided.Prog
