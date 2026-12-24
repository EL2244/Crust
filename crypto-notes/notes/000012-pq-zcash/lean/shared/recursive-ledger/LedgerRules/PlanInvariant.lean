import LedgerRules.LiveDuty
import LedgerRules.LiveLaw
import LedgerRules.RecursiveGames
import LedgerRules.AdmissibilityClause
/-! Privacy on plain runs with an invariant I of plans and accounts kept in range; no stolen disk, so held statements are not followed. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.PlanInvariant
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c} {P : W → Prop} {I : c.Plan → Prop}
structure Duty (c : Core W) (E : Env W) (P : W → Prop) (I : c.Plan → Prop) : Prop where
  coin : ∀ t i, P (E.coin t i)
  memo : ∀ t i, P (E.memo t i)
  nseed : ∀ k, P (E.nseed k)
  pk : ∀ a ∈ E.accts, P (pkOf c E a)
  pak : ∀ a ∈ E.accts, (c.docPak (keys c E a.1 a)).Cl P
  host : ∀ a ∈ E.accts, (c.docPK (keys c E a.1 a)).Cl P
  disk0 : (c.docDisk c.disk0).Cl P
  part : ∀ p dk ch q co z, (c.docDisk dk).Cl P → ClChain P ch → ClReq P q → (∀ y ∈ q.ins, y.1 ∈ E.accts) → (∀ i, P (co i)) →
    c.part (keys c E p) dk ch q co = some z → I z.1 ∧ (c.docPart z.2.1).Cl P ∧ (c.docDisk z.2.2).Cl P
  join : ∀ pl ps od pl', I pl → (∀ a ∈ ps, (c.docPart a).Cl P) → c.join pl ps od = some pl' →
    I pl'
  close : ∀ pl m, I pl → (c.docNote m).Cl P → (c.docNote (c.closeOut pl m)).Cl P
  sreq : ∀ pl p, I pl → (c.docSReq (c.sreq pl p)).Cl P
  sign : ∀ p s z, (c.docSReq s).Cl P → c.sign (E.seed p) s = some z → ClSigs P z.2
  made : ∀ pl f, I pl → ClNotes P (madeAll c pl f)
  prove : ∀ p dk ch pl ss hs f d t z, (c.docDisk dk).Cl P → ClChain P ch → I pl → ClSigs P ss → ClPacks P hs →
    c.prove (keys c E p) dk ch pl ss hs f d (E.coin t) = some z → (c.docPack z.1).Cl P ∧ (c.docDisk z.2.2).Cl P
  shows : ∀ pl, I pl → (c.docPlan pl).Cl P
  job : ∀ p ch pl ss f d, ClChain P ch → I pl → ClSigs P ss →
    (c.job (keys c E p) ch pl ss f d).1.Cl P ∧ ClSigs P (c.job (keys c E p) ch pl ss f d).2
  agg : ∀ ch op ks t z, ClChain P ch → ClPacks P ks → c.agg ch op ks (E.coin t) = some z → (c.docPack z.1).Cl P
  mkBlk : ∀ ch ks, ClChain P ch → ClPacks P ks → (c.docBlk (c.mkBlk ch ks)).Cl P
  ask : ∀ p dk ch y pol o t z, (c.docDisk dk).Cl P → ClChain P ch → (c.docNote y.2).Cl P →
    (∀ q, o = some q → (c.docAsk q).Cl P) → c.ask (keys c E p) dk ch y pol o (E.coin t) = some z →
    (c.docAsk z.1).Cl P ∧ (c.docDisk z.2).Cl P
  serve : ∀ ch q t k, ClChain P ch → (c.docAsk q).Cl P → (c.serve ch q (E.coin t)).2 = some k → (c.docPack k).Cl P
  absorb : ∀ p dk ch fs, (c.docDisk dk).Cl P → ClChain P ch → (c.docDisk (c.absorb (keys c E p) dk ch fs)).Cl P
  accept : ∀ p dk ch box y, (c.docDisk dk).Cl P → ClChain P ch → ClNotes P (box.map (·.2)) → (c.docNote y.2).Cl P →
    (c.docDisk (c.accept (keys c E p) dk ch box y).2).Cl P

structure ClPlan (P : W → Prop) (I : c.Plan → Prop) (x : PlanRec c) : Prop where
  plan : I x.plan
  part : (c.docPart x.part).Cl P
  sigs : ClSigs P x.sigs
  outs : ∀ m, some m ∈ x.outs → (c.docNote m).Cl P

theorem Duty.rel (D : Duty c E P I) (t) : (relW E t).Cl P := cl_w.2 (D.memo ..)
theorem Duty.device (D : Duty c E P I) {p s z} (a : (c.docSReq s).Cl P) (e : device c E p s = some z) : ClSigs P z.2 := by
  obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 e; exact fun x m => D.sign p s y a q x (List.mem_filter.1 m).1
structure Clean (E : Env W) (P : W → Prop) (I : c.Plan → Prop) (w : World c) : Prop where
  nodes : ∀ n ∈ w.nodes, ClChain P n.chain
  plans : ∀ x, some x ∈ w.plans → ClPlan P I x
  packs : ∀ k, some k ∈ w.packs → (c.docPack k.pack).Cl P
  asks : ∀ y ∈ w.asks, ∀ q, y.2 = some q → (c.docAsk q).Cl P
  got : ClNotes P w.got
  disks : ∀ y ∈ w.disks, (c.docDisk y.2.1).Cl P
  inbox : ∀ y ∈ w.inbox, (c.docNote y.2.1).Cl P ∧ y.1 ∈ E.accts
  cred : ∀ y ∈ w.credits, y.1 ∈ E.accts
  view : ∀ d ∈ w.view, d.Cl P
namespace Clean
variable (h : Clean E P I w)
include h
theorem emit (e) {d} (g : d.Cl P) : Clean E P I (w.emit e d) :=
  { h with view := List.forall_mem_cons.2 ⟨g, h.view⟩ }
theorem save (p) {d tab} (a : (c.docDisk d).Cl P) : Clean E P I (w.save p d tab) :=
  { h with disks := all_app h.disks (all_one a) }
theorem plan {r x} (a : w.plan? r = some x) : ClPlan P I x := h.plans x (mem_plans.2 ⟨r, a⟩)
theorem node {t : Nat} {n} (a : w.nodes[t]? = some n) : ClChain P n.chain := h.nodes n (List.mem_of_getElem? a)
theorem disk (D : Duty c E P I) (p d) : (c.docDisk (diskOf w p d).1).Cl P := by
  unfold diskOf
  split
  · exact D.disk0
  · cases g : (w.disks.filter (·.1 == p))[d - 1]? with
    | none => exact D.disk0
    | some z => exact h.disks z (List.mem_filter.1 (List.mem_of_getElem? g)).1
theorem note (D : Duty c E P I) {j m} (a : noteAt w j = some m) : (c.docNote m).Cl P := by
  cases j with
  | out r i =>
    obtain ⟨x, p, q⟩ := Option.bind_eq_some_iff.1 a
    exact (h.plan p).outs m (List.mem_of_getElem? (Option.join_eq_some_iff.1 q))
  | chg r f =>
    obtain ⟨x, p, q⟩ := Option.bind_eq_some_iff.1 a
    split at q
    · exact D.made _ f (h.plan p).plan m (List.mem_append_right _ (List.mem_of_head? q))
    · cases q
  | got k => exact h.got m (List.mem_of_getElem? a)
theorem madeBy (D : Duty c E P I) {y m} (a : m ∈ madeBy w y) : (c.docNote m).Cl P :=
  let ⟨_, _, p, _, q⟩ := mem_madeBy.1 a; D.made _ _ (h.plan p).plan m q
theorem owed (D : Duty c E P I) (ts) : (Doc.bag ((owed E w ts).map c.docNote)).Cl P :=
  cl_map.2 fun _ hm => let ⟨_, _, hm⟩ := List.mem_flatMap.1 hm; h.madeBy D (List.mem_filter.1 hm).1
theorem payee (D : Duty c E P I) {y k} (a : payee E w y = some k) (g : ∀ x, y = .word x → P x) : P k := by
  cases y <;> (unfold LedgerRules.payee at a; dsimp only at a; split at a <;> cases a)
  · exact D.pk _ (List.contains_iff_mem.1 ‹_›)
  · exact g _ rfl
theorem helpers {is : List Nat} {ks} (a : is.mapM w.pack? = some ks) :
    ClPacks P (ks.map (·.pack)) := List.forall_mem_map.2 fun k hk => h.packs k (mapM_pack a k hk)
end Clean
theorem Clean.block (h : Clean E P I w) (D : Duty c E P I) {tip b tab held packs hon} (g : (c.docBlk b).Cl P) :
    Clean E P I (addBlock E w tip b tab held packs hon) := by
  unfold addBlock
  split
  · refine h.emit _ ?_
    split
    · exact cl_n
    · exact cl_cons.2 ⟨cl_n, cl_cons.2 ⟨g, cl_nil⟩⟩
  rename_i n tb ss x
  replace x := (ite_some x).2
  extract_lets id xs mail w1 w2 fm w3 w4
  obtain ⟨ns, e⟩ : ∃ ns, w1 = { w with names := ns } := nameChg_eq _ _
  clear_value w1
  subst e
  have hn : ClChain P n.chain := by
    replace x := bind_some x; obtain ⟨n0, a, x⟩ := x
    replace x := bind_some x; obtain ⟨⟨st, fs, ss'⟩, -, x⟩ := x
    replace x := bind_some x; obtain ⟨_, -, x⟩ := x
    replace x := bind_some x; obtain ⟨_, -, x⟩ := x
    cases x
    exact List.forall_mem_cons.2 ⟨g, h.node a⟩
  have hm : ∀ y ∈ mail, (c.docNote y.2.1).Cl P ∧ y.1 ∈ E.accts := fun y hy => by
    obtain ⟨_, _, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨m, hm, hy⟩ := List.mem_filterMap.1 hy
    obtain ⟨_, z, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨h.madeBy D hm, List.mem_of_find?_eq_some z⟩
  have h4 : Clean E P I w4 := { h with nodes := all_app h.nodes (all_one hn), inbox := all_app h.inbox hm }
  refine h4.emit _ (cl_cons.2 ⟨cl_n, cl_cons.2 ⟨cl_list.2 fun d hd => ?_, cl_cons.2 ⟨g, cl_cons.2 ⟨h4.owed D _, cl_nil⟩⟩⟩⟩)
  obtain ⟨_, _, e⟩ := List.mem_filterMap.1 hd
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
  exact D.rel _
theorem Clean.ite {b : Bool} (h : Clean E P I w) (g : Clean E P I v) : Clean E P I (if b then w else v) := by cases b <;> assumption
theorem clean_plan (D : Duty c E P I) (i : Clean E P I w) {p d tip q tape} (h : step E w (.plan p d tip q tape) = some v)
    (hI : (Move.plan (c := c) p d tip q tape).input.Cl P) : Clean E P I v := by
  have pw : ∀ y ∈ q.outs.map (·.1) ++ [q.chg], ∀ x, y = .word x → P x := fun y m x e =>
    cl_w.1 (cl_list.1 hI _ (List.mem_filterMap.2 ⟨y, m, by rw [e]⟩))
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, hc, h⟩ := h
  have no : ∀ k l, Clean E P I { w with plans := w.plans ++ [none], hkeys := k, refused := l } :=
    fun _ _ => { i with plans := some_snoc i.plans nofun }
  dsimp only at h
  split at h
  · cases h; exact (no _ _).emit _ cl_nil
  rename_i ins hi
  split at h
  · cases h; exact (no _ _).emit _ cl_nil
  rename_i pl pt dk hp
  obtain ⟨a, b, e⟩ := D.part _ _ _ _ _ _ (i.disk D p d) (i.node hn) ⟨List.forall_mem_map.2 fun y hy => by
      obtain ⟨z, _, b⟩ := mapM_mem hi y hy
      obtain ⟨m, b', rfl⟩ := Option.map_eq_some_iff.1 b
      exact Clean.note (by exact { i with }) D (Option.filter_eq_some_iff.1 b').1, fun o hy => by
      obtain ⟨z, mz, b⟩ := mapM_mem ho o hy
      obtain ⟨m, b', rfl⟩ := Option.map_eq_some_iff.1 b
      exact ⟨i.payee D b' (pw _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 mz))))), by dsimp only; split; exact D.coin ..; exact D.nseed _⟩, i.payee D hc (pw _ (List.mem_append_right _ (.head _))),
      List.forall_mem_map.2 fun _ _ => D.memo ..⟩ (fun y hy => by
      obtain ⟨z, _, b⟩ := mapM_mem hi y hy
      obtain ⟨m, b', rfl⟩ := Option.map_eq_some_iff.1 b
      obtain ⟨u, mu, k⟩ := List.any_eq_true.1 (Option.filter_eq_some_iff.1 b').2
      simp only [Bool.and_eq_true, beq_iff_eq] at k; exact k.1.1 ▸ i.cred u mu) (fun _ => D.coin ..) hp
  generalize List.eraseDups (w.hkeys ++ _) = hks at h
  generalize hw : List.foldl _ _ (List.zipIdx _) = w1 at h
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns, hkeys := hks } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
  cases h
  refine Clean.emit ?_ _ cl_nil
  refine { i.save p e with plans := some_snoc i.plans fun y hy => ?_ }
  cases hy; exact ⟨a, b, nofun, fun m hm => D.made _ 0 a m (List.mem_append_left _ (align_mem hm))⟩
theorem clean_prove (D : Duty c E P I) (i : Clean E P I w) {r d tip fee depth help}
    (h : step E w (.prove r d tip fee depth help) = some v) : Clean E P I v := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨an, -, h⟩ := h
  replace h := bind_some h; obtain ⟨na, -, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  dsimp only at h
  generalize e : (Option.filter _ _ >>= _ : Option (World c × PackRec c)) = res at h
  cases h
  refine Clean.emit ?_ _ cl_nil
  cases res with
  | none => exact { i with packs := some_snoc i.packs nofun }
  | some y =>
    replace e := bind_some e; obtain ⟨x, hx, e⟩ := e
    replace e := bind_some e; obtain ⟨hs, hh, e⟩ := e
    replace e := bind_some e; obtain ⟨⟨k', st, dk'⟩, pr, e⟩ := e
    replace e := bind_some e; obtain ⟨tb, rs, e⟩ := e
    replace e := bind_some e; obtain ⟨cl, re, e⟩ := e
    cases e
    have px := i.plan (Option.filter_eq_some_iff.1 hx).1
    obtain ⟨a, e⟩ := D.prove _ _ _ _ _ _ _ _ _ _ (i.disk D _ d) (i.node hn) px.plan px.sigs (i.helpers hh) pr
    exact { i.save x.p e with
      packs := some_snoc i.packs fun k e => by cases e; exact a }
theorem clean_serve (D : Duty c E P I) (i : Clean E P I w) {s d tip} (h : step E w (.serve s d tip) = some v) : Clean E P I v := by
  replace h := bind_some h; obtain ⟨⟨p, q⟩, hq, h⟩ := h
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  have hq := i.asks _ (List.mem_of_getElem? hq)
  dsimp only at h hq
  generalize ep : List.flatMap _ n.chain ++ _ ++ _ = pub at h
  generalize e : Option.getD (runSteps E w _ _ _ _) [] ++ List.flatMap _ _ = tb at h
  cases h
  refine (Clean.save ?_ p (D.absorb _ _ _ _ (i.disk D p d) (i.node hn))).emit _ cl_nil
  refine { i with packs := some_snoc i.packs fun k hk => ?_ }
  obtain ⟨k', a, hk⟩ := Option.bind_eq_some_iff.1 hk
  obtain ⟨cl, re, rfl⟩ := Option.map_eq_some_iff.1 hk
  cases q with
  | none => cases a
  | some q => exact D.serve _ q _ _ (i.node hn) (hq q rfl) a
theorem clean_reveal (D : Duty c E P I) (i : Clean E P I w) {x} (h : step E w (.reveal x) = some v)
    (hb : ∀ p ∈ v.bad, P (E.seed p)) (nd : ∀ p d, x ≠ .disk p d) : Clean E P I v := by
  have ok : revOk E x = true := by simpa using (ite_none h).1
  replace h := (ite_none h).2
  cases x with
  | pk a => cases h; exact i.emit _ (cl_w.2 (D.pk a (List.contains_iff_mem.1 ok)))
  | pak a => cases h; exact Clean.emit (by exact { i with }) _ (D.pak a (List.contains_iff_mem.1 ok))
  | host a => cases h; exact Clean.emit (by exact { i with }) _ (D.host a (List.contains_iff_mem.1 ok))
  | seed p =>
    cases h
    refine Clean.emit (by exact { i with }) _ (cl_cons.2 ⟨cl_w.2 (hb p List.mem_cons_self), cl_map.2 fun m hm => ?_⟩)
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 hm)
    cases (ite_some e).2; exact (i.inbox y hy).1
  | note j => cases h; exact i.emit _ (cl_getD fun _ => i.note D)
  | nseed k => cases h; exact i.emit _ (cl_w.2 (D.nseed k))
  | disk p d => exact absurd rfl (nd p d)
  | plan r =>
    cases h
    split
    · exact i.emit _ cl_n
    · have p := i.plan (Option.filter_eq_some_iff.1 ‹_›).1
      exact Clean.emit (by exact { i with }) _ (cl_cons.2 ⟨cl_n, cl_cons.2 ⟨D.shows _ p.plan, cl_cons.2 ⟨cl_sigs p.sigs, cl_nil⟩⟩⟩)
theorem step_clean (D : Duty c E P I) (i : Clean E P I w) {m} (h : step E w m = some v) (hb : ∀ p ∈ v.bad, P (E.seed p))
    (hI : m.input.Cl P) (nd : ∀ p d, m ≠ .reveal (.disk p d)) :
    Clean E P I v := by
  cases m with
  | plan => exact clean_plan D i h hI
  | prove => exact clean_prove D i h
  | serve => exact clean_serve D i h
  | reveal => exact clean_reveal D i h hb fun p d e => nd p d (e ▸ rfl)
  | nop => cases h; exact i.emit _ cl_nil
  | part => cases (ite_none h).2; exact i.emit _ (cl_shown (cl_getD fun _ a => (i.plan a).part))
  | join r hon hos =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have hh : ∀ a ∈ hos, (c.docPart a).Cl P := cl_map.1 hI
    dsimp only at h
    generalize hw : List.foldl _ w _ = w1 at h
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ w
    cases h
    refine Clean.emit ?_ _ (cl_map.2 hh)
    refine { i with plans := some_set i.plans fun y hy => ?_ }
    replace hy := bind_some hy; obtain ⟨x, hx, hy⟩ := hy
    replace hy := bind_some hy; obtain ⟨ps, hp, hy⟩ := hy
    replace hy := bind_some hy; obtain ⟨pl, hj, hy⟩ := hy
    cases hy
    suffices cp : I pl by
      refine { i.plan hx with plan := cp, outs := fun m hm => ?_ }
      obtain ⟨z, a, b⟩ := List.mem_map.1 hm
      obtain ⟨m', rfl, rfl⟩ := Option.map_eq_some_iff.1 b
      exact D.close _ _ cp ((i.plan hx).outs m' a)
    refine D.join _ _ _ _ (i.plan hx).plan (all_app (fun a ha => ?_) hh) hj
    obtain ⟨j, _, e⟩ := mapM_mem hp a ha
    obtain ⟨z, e1, e2⟩ := Option.map_eq_some_iff.1 e
    exact e2 ▸ (i.plan e1).part
  | press r tu =>
    cases (ite_none h).2
    split
    · exact i.emit _ (cl_shown cl_n)
    rename_i x hx
    have px := i.plan (Option.filter_eq_some_iff.1 hx).1
    have s := D.sreq _ x.p px.plan
    dsimp only
    split
    · exact i.emit _ (cl_shown s)
    · refine Clean.emit ?_ _ (cl_shown s)
      refine { i with plans := some_set i.plans fun y hy => ?_ }
      cases hy; exact { px with sigs := D.device s ‹_› }
  | pressX p s =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have s := cl_tup.1 hI _ (.tail _ (.head _))
    split at h <;> cases h
    · exact i.emit _ (cl_cons.2 ⟨s, cl_n⟩)
    · exact Clean.emit (by exact { i with }) _ (cl_cons.2 ⟨s, cl_sigs (D.device s ‹_›)⟩)
  | job r tip fee depth tu =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    refine (Clean.ite (by exact { i with }) i).emit _ (cl_shown ?_)
    cases e : (w.plan? r).filter (·.closed) with
    | none => exact cl_cons.2 ⟨cl_n, cl_nil⟩
    | some x =>
      have px := i.plan (Option.filter_eq_some_iff.1 e).1
      exact cl_cons.2 ((D.job _ _ _ _ fee depth (i.node hn) px.plan px.sigs).imp id cl_sigs)
  | send j tu =>
    cases ite_none' h
    generalize (if sees E tu then [j] else []) ++ w.sent = l
    have i1 : Clean E P I { w with sent := l } := { i with }
    split
    · exact i1.emit _ (cl_shown cl_n)
    · exact (Clean.ite (by exact { i with }) i1).emit _ (cl_shown (cl_cons.2 ⟨cl_n, cl_cons.2 ⟨D.rel _,
        cl_cons.2 ⟨i1.packs _ (pack?_mem ‹_›), cl_cons.2 ⟨i1.owed D _, cl_nil⟩⟩⟩⟩))
  | agg a tip op args =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    refine Clean.emit ?_ _ cl_nil
    refine { i with packs := some_snoc i.packs fun k e => ?_ }
    replace e := bind_some e; obtain ⟨ks, hh, e⟩ := e
    cases op <;>
    · dsimp only at e
      replace e := bind_some e; obtain ⟨an, -, e⟩ := e
      replace e := bind_some e; obtain ⟨⟨k', st⟩, pr, e⟩ := e
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      replace e := bind_some e; obtain ⟨cl, re, e⟩ := e
      obtain ⟨tb, -, re⟩ := Option.bind_eq_some_iff.1 re
      cases e
      exact D.agg _ _ _ _ _ (i.node hn) (i.helpers hh) pr
  | ask a j d tip pol tu =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    dsimp only at h
    generalize e : Option.bind (Option.filter _ _) _ = res at h
    have k : ∀ z, res = some z → (c.docAsk z.1).Cl P ∧ (c.docDisk z.2).Cl P := by
      intro z hz
      obtain ⟨m, p, q⟩ := Option.bind_eq_some_iff.1 (e.trans hz)
      refine D.ask _ _ _ (a, m) _ _ _ _ (i.disk D _ d) (i.node hn) (i.note D (Option.filter_eq_some_iff.1 p).1)
        (fun q' hq => ?_) q
      obtain ⟨_, _, hq⟩ := Option.bind_eq_some_iff.1 hq
      obtain ⟨y, hy, hq⟩ := Option.bind_eq_some_iff.1 hq
      exact i.asks y (List.mem_of_getElem? hy) _ hq
    cases h
    refine (Clean.save ?_ _ ?_).emit _
      (cl_shown (cl_getD fun z hz => (k z hz).1))
    · refine { i with asks := all_app i.asks (all_one fun q hq => ?_) }
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hq; exact (k z hz).1
    · cases res with
      | none => exact (i.disk D _ d)
      | some z => exact (k z rfl).2
  | answer t d tip st fs =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨⟨p, q⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨tb, e, h⟩ := h
    obtain ⟨tb', -, re⟩ := Option.bind_eq_some_iff.1 e
    have f : ClFacts P fs := cl_map.1 (cl_tup.1 hI _ (.tail _ (.tail _ (.head _))))
    cases h
    exact (i.save _ (D.absorb _ _ _ _ (i.disk D p d) (i.node hn))).emit _ (cl_map.2 f)
  | mine =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    split at h <;> cases h
    · exact i.emit _ cl_n
    · exact i.block D (D.mkBlk _ _ (i.node hn) (i.helpers ‹_›))
  | forge =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    exact i.block D (cl_tup.1 hI _ (.tail _ (.head _)))
  | offer =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨cl, e, h⟩ := h
    obtain ⟨tb', -, re⟩ := Option.bind_eq_some_iff.1 e
    have g := cl_tup.1 hI _ (.head _)
    cases h
    refine Clean.emit ?_ _ (cl_cons.2 ⟨D.rel _, g⟩)
    refine { i with packs := some_snoc i.packs fun k e => ?_ }
    cases e; exact g
  | deliver =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have k := cl_tup.1 hI _ (.tail _ (.head _))
    obtain ⟨ns, e⟩ := nameChg_eq w [sv ‹c.Note›]
    rw [e] at h
    cases h
    exact Clean.emit (by exact { i with inbox := all_app i.inbox (all_one ⟨k, by have := guard_some.1 g; simp only [Bool.and_eq_true] at this; exact List.contains_iff_mem.1 this.1.2⟩), got := all_app i.got (all_one k) }) _ k
  | credit a j d tip =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    cases h
    refine ((Clean.ite (by exact { i with cred := all_app (List.forall_mem_map.2 fun m z => by
      obtain ⟨y, u, e⟩ := List.mem_map.1 (List.contains_iff_mem.1 (Option.filter_eq_some_iff.1 (Option.mem_toList.1 z)).2)
      exact (Prod.mk.inj e).1 ▸ (i.inbox y (List.mem_filter.1 u).1).2) i.cred }) i).save _ ?_).emit _ (cl_ite cl_n cl_nil)
    generalize e : Option.filter _ _ = o
    cases o with
    | none => exact (i.disk D _ d)
    | some m =>
      refine D.accept _ _ _ _ (a, m) (i.disk D _ d) (i.node hn) (List.forall_mem_map.2 fun y hy => ?_)
        (i.note D (Option.filter_eq_some_iff.1 e).1)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact (i.inbox z (List.mem_filter.1 hz).1).1
theorem clean_from (D : Duty c E P I) (hb : ∀ p, P (E.seed p)) :
    ∀ {ms : List (Move c)} {w}, Clean E P I w → (∀ m ∈ ms, m.input.Cl P ∧ ∀ p d, m ≠ .reveal (.disk p d)) → run E w ms = some v → Clean E P I v
  | [], _, i, _, h => by cases h; exact i
  | _ :: _, _, i, k, h => let ⟨_, a, b⟩ := run_cons h
    clean_from D hb (step_clean D i a (fun p _ => hb p) (k _ (.head _)).1 (k _ (.head _)).2) (fun m u => k m (.tail _ u)) b
theorem clean_start : Clean E P I (World.start c) := ⟨all_one nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
end LedgerRules.PlanInvariant
