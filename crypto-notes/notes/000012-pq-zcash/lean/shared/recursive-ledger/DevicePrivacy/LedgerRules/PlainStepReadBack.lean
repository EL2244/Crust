import DevicePrivacy.LedgerRules.ClosedPlanShapes
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! A step of a plain run, read back from its event. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
/-- what plain asks of each event -/
def pe : Ev → Bool
  | .plan r p _ _ o _ _ _ m _ e _ _ ok => ok && (e.coin % 2 == 0 || coinOwner e.coin == p) && m == r && o.all (·.2.2 == 0)
  | .join _ h k _ ok => ok && h.isEmpty && k == 0 | .press _ to ok => ok && to.isEmpty
  | .prove _ _ _ _ _ _ h ok => ok && h.isEmpty | .send .. => true | .credit _ _ _ ok => ok | .nop => true
  | .agg _ _ _ _ _ ok => ok
  | e@(.deliver _ n _) => allowAll e && n.src.isNone && n.clsRef == n.ref
  | e@(.block _ _ _ _ _ hon ok) => if hon then ok else allowAll e | e => allowAll e
theorem pe_of {x e} (h : inPlain x = true) (m : e ∈ x) : pe e = true := by
  simp only [inPlain, wide, Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.2 e m
  cases e <;> exact this
variable {W : Type} [DecidableEq W] {c : Core W} (E : Env W) (u : World c)
structure Sk (c : Core W) where
  plans : List (Option (PlanRec c))
  packs : List (Option (PackRec c))
  nodes : List (Node c)
  hkeys : List W
  bad : List Nat
  got : List c.Note
  credits : List (Acct × c.Note × Nat)
def sk : Sk c := ⟨u.plans, u.packs, u.nodes, u.hkeys, u.bad, u.got, u.credits⟩
def coOf (tape : Nat) : Nat → W := E.coin (if tape = 0 then u.t else tape - 1)
def blkD (tip : Nat) (vs : List Nat) (b : c.Blk) : Doc W :=
  .list [.n tip, .list (vs.filterMap fun v => (u.pack? v).map fun k => relW E k.rel), c.docBlk b, .bag ((owed E u (c.txs b)).map c.docNote)]
inductive Did : Move c → Ev → Doc W → Sk c → Prop
  | plan {p d tip tape n os ck is pl pt dk dk' hks rq} {q : IReq W} : u.nodes[tip]? = some n → (∀ x ∈ q.ins, x.1.1 = p) →
      q.outs.zipIdx.mapM (fun (x, i) => (payee E u x.1).map fun k =>
        (k, x.2.1, if x.2.2 = 0 then coOf E u tape (2 * i + 1) else E.nseed (x.2.2 - 1))) = some os → payee E u q.chg = some ck →
      q.ins.mapM (fun x => ((noteAt u x.2).filter (credited u n x.1)).map fun m => (x.1, m)) = some is →
      rq = ⟨is, os, q.pub, q.cap, ck, (List.range q.len).map (E.memo (2 * q.memo)), q.ext⟩ →
      c.part (keys c E p) dk n.chain rq (fun i => coOf E u tape (2 * i)) = some (pl, pt, dk') →
      hks = (u.hkeys ++ (os.map Prod.fst ++ [ck]).filter fun k => (acctOf c E k).isNone).eraseDups →
      Did (.plan p d tip q tape) (.plan u.plans.length p tip q.ins ((os.zip q.outs).map fun x => (acctOf c E x.1.1, x.2.2)) q.pub q.cap
        (acctOf c E ck) q.memo q.len q.ext ((os.map Prod.fst ++ [ck]).map fun k => if (acctOf c E k).isSome then 0 else hks.idxOf k + 1) tape true) .nil
        { sk u with hkeys := hks, plans := u.plans ++ [some ⟨p, tip, rq, pl, pt, align (c.made pl 0).1 os,
          (q.outs.map (·.2.2)).filter (· != 0), false, true, false, none, [], none⟩] }
  | join {r od od' x y} : u.plan? r = some x → c.join x.plan [] od' = some y.plan → (∀ e ∈ u.ev, e.joins ≠ some r) →
      y.p = x.p → y.req = x.req → y.outs = x.outs.map (·.map (c.closeOut y.plan)) → y.closed = true →
      Did (.join r [] [] od) (.join r [] 0 od' true) .nil { sk u with plans := u.plans.set r (some y) }
  | press {r x id ss} : u.plan? r = some x → x.closed = true →
      Did (.press r []) (.press r [] true) .nil { sk u with plans := u.plans.set r (some { x with txid := some id, sigs := ss }) }
  | prove {r d tip fee dp n an na x dk st dk'} {k : PackRec c} : u.nodes[tip]? = some n → n.path[dp]? = some an → u.nodes[an]? = some na → u.plan? r = some x → x.txid.isSome = true →
      c.prove (keys c E x.p) dk n.chain x.plan x.sigs [] fee dp (E.coin u.t) = some (k.pack, st, dk') → k.rel = u.t → k.oks = approval x →
      Did (.prove r d tip fee dp []) (.prove u.packs.length r fee tip an (tagEpoch c na) [] true) .nil { sk u with packs := u.packs ++ [some k] }
  | agg {a tip op args n ks st} {k : PackRec c} : u.nodes[tip]? = some n → args.mapM u.pack? = some ks →
      c.agg n.chain op (ks.map (·.pack)) (E.coin u.t) = some (k.pack, st) → k.oks = oksIn k.pack ((if op == .merge then ks else ks.take 1).flatMap (·.oks)) →
      k.rel = ((ks.find? fun x => c.docPack x.pack == c.docPack k.pack).map (·.rel)).getD u.t →
      Did (.agg a tip op args) (.agg u.packs.length a tip op args true) .nil { sk u with packs := u.packs ++ [some k] }
  | send {v to} : v < u.packs.length → Did (.send v to) (.send v to) (shown E to (((u.pack? v).map fun k =>
      .list [.n (if coinsOk k.oks (c.packTxs k.pack) then 1 else 0), relW E k.rel, c.docPack k.pack,
        .bag ((owed E u (c.packTxs k.pack)).map c.docNote)]).getD (.n 0))) (sk u)
  | mine {tip vs n ks n' ep fs} : u.nodes[tip]? = some n → vs.mapM u.pack? = some ks →
      Did (.mine tip vs) (.block u.nodes.length tip ep vs fs true true) (blkD E u tip vs (c.mkBlk n.chain (ks.map (·.pack)))) { sk u with nodes := u.nodes ++ [n'] }
  | forge {tip b st n' ep fs} : Did (.forge tip b st) (.block u.nodes.length tip ep [] fs false true) (blkD E u tip [] b) { sk u with nodes := u.nodes ++ [n'] }
  | refused {tip b st ep} : Did (.forge tip b st) (.block 0 tip ep [] [] false false) (.list [.n tip, c.docBlk b]) (sk u)
  | offer {st l} {k : PackRec c} : k.rel = u.t → Did (.offer k.pack st) (.offer u.packs.length l) (.cons (relW E u.t) (c.docPack k.pack))
      { sk u with packs := u.packs ++ [some k] }
  | deliver {a m tip n} : Did (.deliver a m tip) (.deliver a n tip) (c.docNote m) { sk u with got := u.got ++ [m] }
  | serve {s d tip o} : (∀ k : PackRec c, o = some k → ∃ ch q co, (c.serve ch q co).2 = some k.pack) →
      Did (.serve s d tip) (.absorb s tip u.packs.length true) .nil { sk u with packs := u.packs ++ [o] }
  | answer {t s d tip st fs} : Did (.answer t d tip st fs) (.absorb s tip 0 false) (.list (fs.map c.docFact)) (sk u)
  | credit {a i d tip n m} : u.nodes[tip]? = some n → noteAt u i = some m → (a, m) ∈ inboxAt u a.1 n → Did (.credit a i d tip) (.credit a i tip true)
      (if (match i with | .got _ => true | _ => false) && !credited u n a m then .n 1 else .nil) { sk u with credits := (a, m, tip) :: u.credits }
  | pk {a} : a ∈ E.accts → Did (.reveal (.pk a)) (.reveal (.pk a)) (.w (pkOf c E a)) (sk u)
  | note {i} : Did (.reveal (.note i)) (.reveal (.note i)) (((noteAt u i).map c.docNote).getD (.n 0)) (sk u)
  | ask {a i d tip pol to s dk ch m pv z} : c.ask (keys c E a.1) dk ch (a, m) pol pv (E.coin u.t) = some z →
      Did (.ask a i d tip pol to) (.ask s a tip i pol to true) (shown E to (c.docAsk z.1)) (sk u)
  | nop : Did .nop .nop .nil (sk u)
def Stp (m : Move c) (v : World c) : Prop :=
  ∃ e d, v.ev = e :: u.ev ∧ v.view = d :: u.view ∧ v.t = u.t + 1 ∧ (pe e = true → Did E u m e d (sk v))
variable {E u} {v : World c}
theorem owed_congr {w : World c} (a : w.plans = u.plans) (b : w.hkeys = u.hkeys) (d : w.bad = u.bad) : owed E w = owed E u := by
  unfold owed madeBy plansOf World.planL hostileKey; rw [a, b, d]
theorem stp_block {tip b tab held vs hon m} (y : ∀ n' ep fs, Did E u m (.block u.nodes.length tip ep vs fs hon true) (blkD E u tip vs b) { sk u with nodes := u.nodes ++ [n'] })
    (z : hon = false → ∀ ep, Did E u m (.block 0 tip ep vs [] false false) (.list [.n tip, c.docBlk b]) (sk u)) :
    Stp E u m (addBlock E u tip b tab held vs hon) := by
  unfold addBlock
  split
  · cases hon
    · exact ⟨_, _, rfl, rfl, rfl, fun _ => z rfl _⟩
    · exact ⟨_, _, rfl, rfl, rfl, fun h => by simp [pe] at h⟩
  extract_lets id xs mail w1 w2 fm w3 w4
  obtain ⟨ns, e⟩ : ∃ ns, w1 = { u with names := ns } := fold_names (fun w x => fold_names (fun w x => ⟨_, rfl⟩) _ w) _ u
  clear_value w1
  subst e
  exact ⟨_, _, rfl, rfl, rfl, fun _ => y _ _ _⟩
theorem stp_plan {p d tip q tape} (h : step E u (.plan p d tip q tape) = some v) : Stp E u (.plan p d tip q tape) v := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, g, h⟩ := h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, hc, h⟩ := h
  have g := guard_some.1 g
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at g
  dsimp only at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl, rfl, fun h => by simp [pe] at h⟩
  rename_i ins hi
  split at h
  · cases h; exact ⟨_, _, rfl, rfl, rfl, fun h => by simp [pe] at h⟩
  rename_i pl pt dk hp
  generalize hh : List.eraseDups (u.hkeys ++ _) = hks at h hi
  generalize hw : List.foldl _ _ (List.zipIdx _) = w1 at h
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { u with names := ns, hkeys := hks } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
  cases h
  exact ⟨_, _, rfl, rfl, rfl, fun _ => .plan hn g.2 ho hc hi rfl hp hh.symm⟩
theorem stp_join {r hon hos od} (h : step E u (.join r hon hos od) = some v) : Stp E u (.join r hon hos od) v := by
  replace h := bind_some h; obtain ⟨_, g, h⟩ := h
  replace g := (Bool.and_eq_true_iff.1 (guard_some.1 g)).2
  extract_lets od' al y w1 no w2 at h
  obtain ⟨ns, e⟩ : ∃ ns, w1 = { u with names := ns } := fold_names (fun w x => ⟨_, rfl⟩) _ u
  clear_value no w1
  subst e
  cases h
  refine ⟨_, _, rfl, rfl, rfl, fun k => ?_⟩
  simp only [pe, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, List.length_eq_zero_iff] at k
  obtain ⟨⟨k, rfl⟩, rfl⟩ := k
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 k
  have e' := e
  replace e' := bind_some e'; obtain ⟨x, a, e'⟩ := e'
  replace e' := bind_some e'; obtain ⟨ps, b, e'⟩ := e'
  replace e' := bind_some e'; obtain ⟨pl, j, e'⟩ := e'
  cases b
  clear_value y; subst e; cases e'
  refine .join a j (fun e m q => ?_) rfl rfl rfl rfl
  have := List.all_eq_true.1 g e m
  cases e <;> cases q; simp at this
theorem stp_prove {r d tip fee dp hs} (h : step E u (.prove r d tip fee dp hs) = some v) : Stp E u (.prove r d tip fee dp hs) v := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨an, ha, h⟩ := h
  replace h := bind_some h; obtain ⟨na, hb, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  extract_lets res at h
  obtain ⟨rs, e, e0⟩ : ∃ rs, res = rs ∧ res = rs := ⟨_, rfl, rfl⟩
  unfold res at e
  clear_value res
  subst e0
  cases h
  cases res with
  | none => exact ⟨_, _, rfl, rfl, rfl, fun h => by simp [pe] at h⟩
  | some z =>
    replace e := bind_some e; obtain ⟨x, a, e⟩ := e
    replace e := bind_some e; obtain ⟨ks, b, e⟩ := e
    replace e := bind_some e; obtain ⟨⟨k, st, dk⟩, f, e⟩ := e
    replace e := bind_some e; obtain ⟨tb, -, e⟩ := e
    replace e := bind_some e; obtain ⟨cl, -, e⟩ := e
    cases e
    refine ⟨_, _, rfl, rfl, rfl, fun g => ?_⟩
    simp only [pe, Bool.and_eq_true, List.isEmpty_iff] at g
    obtain ⟨_, rfl⟩ := g
    cases b
    have a := Option.filter_eq_some_iff.1 a
    exact .prove (k := ⟨k, cl, _, _, _, _, _, _, _⟩) hn ha hb a.1 a.2 f rfl (List.append_nil _)
theorem stp_no {m e d} {w : World c} (a : w.ev = u.ev) (b : w.view = u.view) (t : w.t = u.t) (n : pe e = false) : Stp E u m (w.emit e d) :=
  ⟨e, d, congrArg _ a, congrArg _ b, congrArg (· + 1) t, fun h => nomatch n.symm.trans h⟩
theorem step_did {m} (h : step E u m = some v) : Stp E u m v := by
  cases m with
  | plan => exact stp_plan h
  | join => exact stp_join h
  | prove => exact stp_prove h
  | part r to => cases (ite_none h).2; exact stp_no rfl rfl rfl rfl
  | press r to =>
    cases (ite_none h).2
    split
    · exact stp_no rfl rfl rfl rfl
    rename_i x a
    have a := Option.filter_eq_some_iff.1 a
    dsimp only; split
    · exact stp_no rfl rfl rfl rfl
    · refine ⟨_, _, rfl, rfl, rfl, fun g => ?_⟩
      cases (show to = [] by simpa [pe] using g); exact .press a.1 a.2
  | pressX p s =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    split at h <;> cases h <;> exact stp_no rfl rfl rfl rfl
  | job r tip fee dp to =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    refine stp_no ?_ ?_ ?_ rfl <;> (split <;> rfl)
  | send k to =>
    have l : k < u.packs.length := Nat.lt_of_not_le fun l => by rw [step, if_pos l] at h; cases h
    cases ite_none' h
    have := Did.send (E := E) (to := to) l
    split
    · rename_i e; rw [show u.pack? k = none from e] at this; exact ⟨_, _, rfl, rfl, rfl, fun _ => this⟩
    · rename_i y e; rw [show u.pack? k = some y from e] at this
      dsimp only; cases sees E to <;> exact ⟨_, _, rfl, rfl, rfl, fun _ => this⟩
  | agg a tip op args =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    extract_lets w1 res at h
    obtain ⟨rs, e, e0⟩ : ∃ rs, res = rs ∧ res = rs := ⟨_, rfl, rfl⟩
    unfold res at e
    clear_value res
    subst e0
    cases h
    cases res with
    | none => exact stp_no rfl rfl rfl rfl
    | some z =>
      replace e := bind_some e; obtain ⟨ks, b, e⟩ := e
      have : ∀ {o : Option Nat} {f : Nat → Option (PackRec c)}, (o >>= f) = some z → (∀ an, f an = some z → ∃ st,
          c.agg n.chain op (ks.map (·.pack)) (E.coin u.t) = some (z.pack, st) ∧ z.oks = oksIn z.pack ((if op == .merge then ks else ks.take 1).flatMap (·.oks)) ∧
          z.rel = ((ks.find? fun x => c.docPack x.pack == c.docPack z.pack).map (·.rel)).getD u.t) → _ := fun e f => let ⟨an, _, e⟩ := bind_some e; f an e
      obtain ⟨st, f1, f2, f3⟩ : ∃ st, c.agg n.chain op (ks.map (·.pack)) (E.coin u.t) = some (z.pack, st) ∧ z.oks = oksIn z.pack ((if op == .merge then ks else ks.take 1).flatMap (·.oks)) ∧
          z.rel = ((ks.find? fun x => c.docPack x.pack == c.docPack z.pack).map (·.rel)).getD u.t := by
        cases op <;> refine this e fun an e => ?_ <;>
          (replace e := bind_some e; obtain ⟨⟨k, st⟩, f, e⟩ := e
           replace e := bind_some e; obtain ⟨_, -, e⟩ := e
           replace e := bind_some e; obtain ⟨cl, -, e⟩ := e
           cases e; exact ⟨st, f, rfl, rfl⟩)
      exact ⟨_, _, rfl, rfl, rfl, fun _ => .agg hn b f1 f2 f3⟩
  | ask a i d tip pol to =>
    replace h := bind_some h; obtain ⟨n, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    dsimp only at h
    generalize e : Option.bind _ _ = rs at h
    cases h
    cases rs with
    | none => exact stp_no rfl rfl rfl rfl
    | some z => obtain ⟨m, _, e⟩ := Option.bind_eq_some_iff.1 e; exact ⟨_, _, rfl, rfl, rfl, fun _ => .ask e⟩
  | serve s d tip =>
    replace h := bind_some h; obtain ⟨⟨p, q⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨n, -, h⟩ := h
    cases h
    refine ⟨_, _, rfl, rfl, rfl, fun _ => .serve fun k e => ?_⟩
    obtain ⟨y, a, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    cases q with
    | none => cases a
    | some q => exact ⟨_, _, _, a⟩
  | answer t d tip st fs =>
    iterate 5 (replace h := bind_some h; obtain ⟨_, -, h⟩ := h)
    cases h; exact ⟨_, _, rfl, rfl, rfl, fun _ => .answer⟩
  | mine tip vs =>
    replace h := bind_some h; obtain ⟨n, a, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    split at h <;> cases h
    · exact stp_no rfl rfl rfl rfl
    · exact stp_block (fun _ _ _ => .mine a ‹_›) nofun
  | forge tip b st =>
    iterate 2 (replace h := bind_some h; obtain ⟨_, -, h⟩ := h)
    cases h; exact stp_block (fun _ _ _ => .forge) fun _ _ => .refused
  | offer k st =>
    iterate 2 (replace h := bind_some h; obtain ⟨_, -, h⟩ := h)
    cases h; exact ⟨_, _, rfl, rfl, rfl, fun _ => .offer (k := ⟨k, _, _, _, _, _, _, _, _⟩) rfl⟩
  | deliver a m tip =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    obtain ⟨ns, e⟩ : ∃ ns, u.nameChg [sv m] = { u with names := ns } := fold_names (fun w x => fold_names (fun w x => ⟨_, rfl⟩) _ w) _ u
    rw [e] at h; cases h; exact ⟨_, _, rfl, rfl, rfl, fun _ => .deliver⟩
  | credit a i d tip =>
    replace h := bind_some h; obtain ⟨n, a1, h⟩ := h
    dsimp only at h
    generalize e : Option.filter _ _ = o at h
    cases o with
    | none => cases h; exact stp_no rfl rfl rfl rfl
    | some m =>
      have e := Option.filter_eq_some_iff.1 e
      generalize Option.getD _ (false, _) = z at h
      obtain ⟨_ | _, dk⟩ := z <;> cases h
      · exact stp_no rfl rfl rfl rfl
      · exact ⟨_, _, rfl, rfl, rfl, fun _ => .credit a1 e.1 (List.contains_iff_mem.1 e.2)⟩
  | reveal x =>
    obtain ⟨g, h⟩ := ite_none h
    cases x with
    | pk a => cases h; exact ⟨_, _, rfl, rfl, rfl, fun _ => .pk (by simpa [revOk] using g)⟩
    | note i => cases h; exact ⟨_, _, rfl, rfl, rfl, fun _ => .note⟩
    | plan r => cases h; split <;> exact stp_no rfl rfl rfl rfl
    | _ => cases h; exact stp_no rfl rfl rfl rfl
  | nop => cases h; exact ⟨_, _, rfl, rfl, rfl, fun _ => .nop⟩
end DevicePrivacy.LedgerRules.Criterion
