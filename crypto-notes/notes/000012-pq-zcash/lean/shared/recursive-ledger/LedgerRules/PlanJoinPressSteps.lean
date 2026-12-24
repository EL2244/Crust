import LedgerRules.SafeRun
/-! What the moves plan, join and press do, for any design; join only for designs that are not joint. -/
namespace LedgerRules
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c} {G : Ghost c}
def Quiet (w v : World c) (e : Ev) (d : Doc W) : Prop := v.ev = e :: w.ev ∧ v.view = d :: w.view ∧
  (v.t = w.t + 1 ∧ v.taint = w.taint ∧ v.packs = w.packs ∧ v.nodes = w.nodes ∧ v.inbox = w.inbox) ∧ v.got = w.got ∧ v.bad = w.bad
theorem mapM_get {α β} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → ∀ (i : Nat) a b, l[i]? = some a → r[i]? = some b → f a = some b
  | [], _, _, _, _, _, e, _ => by simp at e
  | _ :: _, _, h, i, _, _, e, k => by
    obtain ⟨_, _, p, q, rfl⟩ := mapM_cons_some h
    cases i with
    | zero => cases e; cases k; exact p
    | succ i => exact mapM_get q i _ _ e k
theorem inv_plan {p d tip q tape} (h : step E w (.plan p d tip q tape) = some v) : ∃ (outs : List (W × Nat × W)) (chg : W) (y : Option (PlanRec c)),
    Quiet w v (.plan w.plans.length p tip q.ins ((outs.zip q.outs).map fun x => (acctOf c E x.1.1, x.2.2)) q.pub q.cap (acctOf c E chg) q.memo q.len q.ext
      ((outs.map Prod.fst ++ [chg]).map fun k => if (acctOf c E k).isSome then 0 else v.hkeys.idxOf k + 1) tape y.isSome) .nil ∧
    v.hkeys = (w.hkeys ++ (outs.map Prod.fst ++ [chg]).filter fun k => (acctOf c E k).isNone).eraseDups ∧ v.plans = w.plans ++ [y] ∧
    outs.length = q.outs.length ∧ (∀ (i : Nat) a b, q.outs[i]? = some a → outs[i]? = some b → b.2 = (a.2.1,
      if a.2.2 = 0 then E.coin (if tape = 0 then w.t else tape - 1) (2 * i + 1) else E.nseed (a.2.2 - 1))) ∧
    ∀ x, y = some x → (x.p = p ∧ x.tip = tip) ∧ x.closed = false ∧ x.txid = none ∧ ∃ ins, x.req = ⟨ins, outs, q.pub, q.cap, chg, (List.range q.len).map (E.memo (2 * q.memo)), q.ext⟩ ∧
      ins.length = q.ins.length ∧ ∀ (i : Nat) a b, q.ins[i]? = some a → ins[i]? = some b → noteAt w a.2 = some b.2 := by
  replace h := bind_some h; obtain ⟨n, -, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, -, h⟩ := h
  have o1 : outs.length = q.outs.length := by rw [mapM_length ho, List.length_zipIdx]
  have o2 : ∀ (i : Nat) a b, q.outs[i]? = some a → outs[i]? = some b → b.2 = (a.2.1,
      if a.2.2 = 0 then E.coin (if tape = 0 then w.t else tape - 1) (2 * i + 1) else E.nseed (a.2.2 - 1)) := fun i a b e k => by
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 (mapM_get ho i (a, i) b (by simp [e]) k); rfl
  dsimp only at h
  split at h
  · cases h; exact ⟨outs, chg, none, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, o1, o2, nofun⟩
  rename_i ins hi
  split at h
  · cases h; exact ⟨outs, chg, none, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, o1, o2, nofun⟩
  generalize hw : List.foldl _ _ (List.zipIdx _) = w1 at h
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { ({ w with hkeys := _ } : World c) with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
  cases h
  refine ⟨outs, chg, some _, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, o1, o2, fun x e => ?_⟩
  cases e
  refine ⟨⟨rfl, rfl⟩, rfl, rfl, ins, rfl, mapM_length hi, fun i a b e k => ?_⟩
  obtain ⟨m, z, rfl⟩ := Option.map_eq_some_iff.1 (mapM_get hi i a b e k)
  have := (Option.filter_eq_some_iff.1 z).1; cases e : a.2 <;> rw [e] at this <;> exact this
theorem inv_join (i : Inv E w G) (nj : c.joint = false) {r hon hos ord} (h : step E w (.join r hon hos ord) = some v) : ∃ (y : Option (PlanRec c)) (o : List Nat),
    Quiet w v (.join r hon hos.length o y.isSome) .nil ∧ v.hkeys = w.hkeys ∧ v.plans = w.plans.set r y ∧ r < w.plans.length ∧
    (∀ x, w.plan? r = some x → x.closed = false) ∧ ∀ z, y = some z → ∃ x l, w.plan? r = some x ∧ c.join x.plan l o = some z.plan ∧
      z.p = x.p ∧ z.req = x.req ∧ z.outs = x.outs.map (·.map (c.closeOut z.plan)) ∧ z.closed = true ∧ z.txid = x.txid := by
  replace h := bind_some h; obtain ⟨_, g, h⟩ := h
  have g := guard_some.1 g
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at g
  have jo := g.1.1.2
  simp only [joinOk, nj, Bool.and_eq_true, Bool.false_or, beq_iff_eq, List.length_eq_zero_iff] at jo
  obtain rfl := jo.1.1.2.2
  dsimp only at h
  generalize hy : (w.plan? r >>= _ : Option (PlanRec c)) = y at h
  generalize hw : List.foldl _ w _ = w1 at h
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ w
  cases h
  refine ⟨y, _, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, g.1.1.1, fun x hx => ?_, fun z e => ?_⟩
  · obtain ⟨b, _, rfl, po⟩ := i.plan r x hx
    refine Bool.eq_false_iff.2 fun cl => ?_
    obtain ⟨e, a, d⟩ := po.ev cl
    have := g.2 e a
    cases e <;> simp_all [Ev.joins]
  · subst e
    replace hy := bind_some hy; obtain ⟨x, hx, hy⟩ := hy
    replace hy := bind_some hy; obtain ⟨ps, -, hy⟩ := hy
    replace hy := bind_some hy; obtain ⟨pl, hj, hy⟩ := hy
    cases hy; exact ⟨x, _, hx, hj, rfl, rfl, rfl, rfl, rfl⟩
theorem inv_press {r to} (h : step E w (.press r to) = some v) : r < w.plans.length ∧ v.hkeys = w.hkeys ∧
    (((w.plan? r).filter (·.closed) = none ∧ Quiet w v (.press r to false) (shown E to (.n 0)) ∧ v.plans = w.plans) ∨
     ∃ x, (w.plan? r).filter (·.closed) = some x ∧ (v.ev = .press r to false :: w.ev ∨ ∃ m ss, Quiet w v (.press r to true) (shown E to (c.docSReq (c.sreq x.plan x.p))) ∧
      v.plans = w.plans.set r (some { x with txid := some m, sigs := ss }))) := by
  simp only [step] at h; split at h
  · cases h
  rename_i g; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at g
  refine ⟨by omega, ?_⟩; cases h; split
  · exact ⟨rfl, .inl ⟨‹_›, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩⟩
  · split
    · exact ⟨rfl, .inr ⟨_, ‹_›, .inl rfl⟩⟩
    · exact ⟨rfl, .inr ⟨_, ‹_›, .inr ⟨_, _, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩⟩⟩
theorem reach_step {m} (r : ∃ ms, run E (World.start c) ms = some w) (h : step E w m = some v) : ∃ ms, run E (World.start c) ms = some v :=
  let ⟨ms, r⟩ := r; ⟨ms ++ [m], by unfold run at r ⊢; simp [List.foldlM_append, r, h]⟩
end LedgerRules
