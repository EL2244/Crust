import LedgerRules.SafeKnow
import LedgerRules.GameWin
/-! Secrecy of what unopened plans hold. P: words that may be public; coins need not meet P. Plans may hold other
words, so long as what they make is clean (Seal) and each plan that is opened meets O. Result: run_sealed. -/
set_option linter.unusedSectionVars false
namespace LedgerRules
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c} {G : Ghost c} {P : W → Prop}
  {O : c.Plan → Nat → Prop}

/-- the time whose coins the plan drew -/
def Birth.τ (b : Birth c) : Nat := if b.tape = 0 then b.t else b.tape - 1
variable (E) in
/-- record x was built by the host's code on the coins of time τ -/
def Made (x : PlanRec c) (τ : Nat) : Prop := ∃ dk ch pl dk',
  c.part (keys c E x.p) dk ch x.req (fun i => E.coin τ (2 * i)) = some (pl, x.part, dk') ∧
  (x.closed = false → x.plan = pl) ∧ (x.closed = true → ∃ ps od, c.join pl ps od = some x.plan) ∧
  ∀ m, some m ∈ x.outs → ∃ k ∈ (c.made pl 0).1, m = k ∨ m = c.closeOut x.plan k
theorem Inv.made (i : Inv E w G) {r x} (a : w.plan? r = some x) : ∃ b ∈ G.B, b.r = r ∧ Made E x b.τ := by
  obtain ⟨b, hb, e, po⟩ := i.plan r x a
  obtain ⟨n, dk, dk', _, _, p⟩ := (i.born b hb).made
  obtain ⟨s1, _, s3, s4, s5, _⟩ := po.same
  refine ⟨b, hb, e, dk, n.chain, b.x.plan, dk', by rw [s1, s3, s4]; exact p, fun g => by rw [po.opn g],
    fun g => let ⟨_, _, _, q, _⟩ := po.join g; ⟨_, _, q⟩, fun m hm => ?_⟩
  cases g : x.closed with
  | false => rw [po.opn g, (i.born b hb).align] at hm; exact ⟨m, align_mem hm, .inl rfl⟩
  | true =>
    rw [s5 g, (i.born b hb).align] at hm
    obtain ⟨_, u, e⟩ := List.mem_map.1 hm
    obtain ⟨k, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨k, align_mem u, .inr rfl⟩

def ClReq0 (P : W → Prop) (q : Req c.Note W) : Prop :=
  ClNotes P (q.ins.map (·.2)) ∧ (∀ o ∈ q.outs, P o.1) ∧ P q.chg ∧ ∀ x ∈ q.memo, P x
/-- all that opening the plan shows is clean -/
def Shown (E : Env W) (P : W → Prop) (x : PlanRec c) : Prop :=
  (c.docPlan x.plan).Cl P ∧ (c.docSReq (c.sreq x.plan x.p)).Cl P ∧ ∀ ch f d, ClChain P ch →
    (c.job (keys c E x.p) ch x.plan x.sigs f d).1.Cl P ∧ ClSigs P (c.job (keys c E x.p) ch x.plan x.sigs f d).2

structure Seal (c : Core W) (E : Env W) (P : W → Prop) (O : c.Plan → Nat → Prop) : Prop where
  knows : ∀ K x, (∀ k ∈ K, P k) → E.knows K x = true → P x
  memo : ∀ t i, P (E.memo t i)
  nseed : ∀ k, P (E.nseed k)
  pk : ∀ a, P (pkOf c E a)
  pak : ∀ a : Acct, (c.docPak (keys c E a.1 a)).Cl P
  host : ∀ a : Acct, (c.docPK (keys c E a.1 a)).Cl P
  disk0 : (c.docDisk c.disk0).Cl P
  part : ∀ p dk ch q co z, (c.docDisk dk).Cl P → ClChain P ch → ClReq0 P q →
    c.part (keys c E p) dk ch q co = some z → (c.docDisk z.2.2).Cl P
  sign : ∀ p s z, c.sign (E.seed p) s = some z → ClSigs P z.2
  made : ∀ (x : PlanRec c) τ, Made E x τ → ClReq0 P x.req → (c.docPart x.part).Cl P ∧
    (∀ m, some m ∈ x.outs → (c.docNote m).Cl P) ∧ ∀ f, x.closed = true → ClNotes P (madeAll c x.plan f)
  prove : ∀ (x : PlanRec c) τ dk ch hs f d co z, Made E x τ → ClReq0 P x.req → (c.docDisk dk).Cl P → ClChain P ch →
    ClPacks P hs → c.prove (keys c E x.p) dk ch x.plan x.sigs hs f d co = some z →
    (c.docPack z.1).Cl P ∧ ClSteps P z.2.1 ∧ (c.docDisk z.2.2).Cl P
  shown : ∀ (x : PlanRec c) τ, Made E x τ → ClReq0 P x.req → x.closed = true → O x.plan τ → Shown E P x
  steps : ∀ ch q co, ClChain P ch → (c.docAsk q).Cl P → ClSteps P (c.serve ch q co).1
  store : ∀ ch, ClChain P ch → ClSteps P (c.store ch)
  post : ∀ op ps f, (c.docOp op).Cl P → ClFacts P ps → c.postF op ps = some f → (c.docFact f).Cl P
  claims : ∀ k, (c.docPack k).Cl P → ClFacts P (c.claims k).1
  agg : ∀ ch op ks t z, ClChain P ch → ClPacks P ks → c.agg ch op ks (E.coin t) = some z → (c.docPack z.1).Cl P
  mkBlk : ∀ ch ks, ClChain P ch → ClPacks P ks → (c.docBlk (c.mkBlk ch ks)).Cl P
  ask : ∀ p dk ch y pol o t z, (c.docDisk dk).Cl P → ClChain P ch → (c.docNote y.2).Cl P →
    (∀ q, o = some q → (c.docAsk q).Cl P) → c.ask (keys c E p) dk ch y pol o (E.coin t) = some z →
    (c.docAsk z.1).Cl P ∧ (c.docDisk z.2).Cl P
  serve : ∀ ch q t k, ClChain P ch → (c.docAsk q).Cl P → (c.serve ch q (E.coin t)).2 = some k → (c.docPack k).Cl P
  absorb : ∀ p dk ch fs, (c.docDisk dk).Cl P → ClChain P ch → ClFacts P fs → (c.docDisk (c.absorb (keys c E p) dk ch fs)).Cl P
  accept : ∀ p dk ch box y, (c.docDisk dk).Cl P → ClChain P ch → ClNotes P (box.map (·.2)) → (c.docNote y.2).Cl P →
    (c.docDisk (c.accept (keys c E p) dk ch box y).2).Cl P

structure Sealed (P : W → Prop) (w : World c) : Prop where
  K : ∀ x ∈ w.K, P x
  nodes : ∀ n ∈ w.nodes, ClChain P n.chain
  plans : ∀ x, some x ∈ w.plans → ClReq0 P x.req ∧ ClSigs P x.sigs
  packs : ∀ k, some k ∈ w.packs → (c.docPack k.pack).Cl P ∧ ClFacts P (k.tab.map (·.1))
  asks : ∀ y ∈ w.asks, ∀ q, y.2 = some q → (c.docAsk q).Cl P
  got : ClNotes P w.got
  disks : ∀ y ∈ w.disks, (c.docDisk y.2.1).Cl P ∧ ClFacts P (y.2.2.map (·.1))
  inbox : ∀ y ∈ w.inbox, (c.docNote y.2.1).Cl P

namespace Sealed
variable (h : Sealed P w)
include h
theorem emit (e) {d} (g : d.Cl P) : Sealed P (w.emit e d) :=
  { h with K := fold_inv (P := fun l => ∀ x ∈ l, P x) _ _ (fun l x hx a => by
      split; exact a; exact List.forall_mem_cons.2 ⟨g x hx, a⟩) h.K }
theorem save (p) {d tab} (a : (c.docDisk d).Cl P) (b : ClFacts P (tab.map (·.1))) : Sealed P (w.save p d tab) :=
  { h with disks := all_app h.disks (all_one ⟨a, b⟩) }
theorem plan {r x} (a : w.plan? r = some x) : ClReq0 P x.req ∧ ClSigs P x.sigs := h.plans x (mem_plans.2 ⟨r, a⟩)
theorem node {t : Nat} {n} (a : w.nodes[t]? = some n) : ClChain P n.chain := h.nodes n (List.mem_of_getElem? a)
theorem can (D : Seal c E P O) {d} (a : can E w.K d = true) : d.Cl P := fun x hx => D.knows _ x h.K (can_iff.1 a x hx)
theorem disk (D : Seal c E P O) (p d) : (c.docDisk (diskOf w p d).1).Cl P ∧ ClFacts P ((diskOf w p d).2.map (·.1)) := by
  unfold diskOf
  split
  · exact ⟨D.disk0, nofun⟩
  · cases g : (w.disks.filter (·.1 == p))[d - 1]? with
    | none => exact ⟨D.disk0, nofun⟩
    | some z => exact h.disks z (List.mem_filter.1 (List.mem_of_getElem? g)).1
theorem made (D : Seal c E P O) (j : Inv E w G) {r x} (a : w.plan? r = some x) : (c.docPart x.part).Cl P ∧
    (∀ m, some m ∈ x.outs → (c.docNote m).Cl P) ∧ ∀ f, x.closed = true → ClNotes P (madeAll c x.plan f) :=
  let ⟨_, _, _, m⟩ := j.made a; D.made x _ m (h.plan a).1
theorem note (D : Seal c E P O) (i : Inv E w G) {j m} (a : noteAt w j = some m) : (c.docNote m).Cl P := by
  cases j with
  | out r _ =>
    obtain ⟨x, p, q⟩ := Option.bind_eq_some_iff.1 a
    exact (h.made D i p).2.1 m (List.mem_of_getElem? (Option.join_eq_some_iff.1 q))
  | chg r f =>
    obtain ⟨x, p, q⟩ := Option.bind_eq_some_iff.1 a
    split at q
    · exact (h.made D i p).2.2 f ‹_› m (List.mem_append_right _ (List.mem_of_head? q))
    · cases q
  | got k => exact h.got m (List.mem_of_getElem? a)
theorem madeBy (D : Seal c E P O) (i : Inv E w G) {y m} (a : m ∈ madeBy w y) : (c.docNote m).Cl P :=
  let ⟨_, _, p, e, q⟩ := mem_madeBy.1 a; (h.made D i p).2.2 _ (i.closed p e) m q
theorem owed (D : Seal c E P O) (i : Inv E w G) (ts) : (Doc.bag ((owed E w ts).map c.docNote)).Cl P :=
  cl_map.2 fun _ hm => let ⟨_, _, hm⟩ := List.mem_flatMap.1 hm; h.madeBy D i (List.mem_filter.1 hm).1
theorem payee (D : Seal c E P O) {y k} (a : payee E w y = some k) : P k := by
  cases y <;> (unfold LedgerRules.payee at a; dsimp only at a; split at a <;> cases a)
  · exact D.pk _
  · exact D.knows _ _ h.K ‹_›
theorem helpers {is : List Nat} {ks} (a : is.mapM w.pack? = some ks) :
    ClPacks P (ks.map (·.pack)) ∧ ClFacts P ((ks.flatMap (·.tab)).map (·.1)) := by
  refine ⟨List.forall_mem_map.2 fun k hk => (h.packs k (mapM_pack a k hk)).1, List.forall_mem_map.2 fun y hy => ?_⟩
  obtain ⟨k, hk, hy⟩ := List.mem_flatMap.1 hy
  exact (h.packs k (mapM_pack a k hk)).2 _ (List.mem_map_of_mem hy)
end Sealed

theorem Seal.run (D : Seal c E P O) {Kn held} : ∀ {st : Steps c} {tab tb : Tab c}, ClSteps P st →
    runSteps E w Kn held tab st = some tb → ClFacts P (tab.map (·.1)) → ClFacts P (tb.map (·.1))
  | [], tab, tb, _, h, g => by cases h; exact g
  | .own f x :: r, tab, tb, s, h, g => by
    rw [runSteps] at h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    exact D.run (fun y hy => s y (List.mem_cons_of_mem _ hy)) h (List.forall_mem_cons.2 ⟨s _ List.mem_cons_self, g⟩)
  | .via op ps :: r, tab, tb, s, h, g => by
    rw [runSteps] at h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨prem, hp, h⟩ := h
    replace h := bind_some h; obtain ⟨⟨f, x⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, po, h⟩ := h
    exact D.run (fun y hy => s y (List.mem_cons_of_mem _ hy)) h (List.forall_mem_cons.2 ⟨D.post op ps f (s _ List.mem_cons_self)
      (restrict_fst hp ▸ List.forall_mem_map.2 fun y hy => g _ (List.mem_map_of_mem (restrict_sub hp y hy)))
      (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (guard_some.1 po)).1), g⟩)

theorem cl_shown' {to d} (h : sees E to = true → Doc.Cl P d) : (shown E to d).Cl P := by
  cases e : sees E to with
  | false => simp only [shown, e]; exact cl_nil
  | true => exact cl_shown (h e)

theorem Sealed.claims (D : Seal c E P O) {k : c.Pack} {tb cl : Tab c} (a : (c.docPack k).Cl P)
    (re : restrict tb (c.claims k).1 = some cl) : (c.docPack k).Cl P ∧ ClFacts P (cl.map (·.1)) :=
  ⟨a, restrict_fst re ▸ D.claims k a⟩

theorem Seal.rel (D : Seal c E P O) (t) : (relW E t).Cl P := cl_w.2 (D.memo ..)

theorem Sealed.block (h : Sealed P w) (D : Seal c E P O) (j : Inv E w G) {tip b tab held packs hon} (g : (c.docBlk b).Cl P) :
    Sealed P (addBlock E w tip b tab held packs hon) := by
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
  have hm : ∀ y ∈ mail, (c.docNote y.2.1).Cl P := fun y hy => by
    obtain ⟨_, _, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨m, hm, hy⟩ := List.mem_filterMap.1 hy
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact h.madeBy D j hm
  have h4 : Sealed P w4 := { h with nodes := all_app h.nodes (all_one hn), inbox := all_app h.inbox hm }
  refine h4.emit _ (cl_cons.2 ⟨cl_n, cl_cons.2 ⟨cl_list.2 fun d hd => ?_, cl_cons.2 ⟨g, cl_cons.2 ⟨(h.owed D j _ :), cl_nil⟩⟩⟩⟩)
  obtain ⟨_, _, e⟩ := List.mem_filterMap.1 hd
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
  exact D.rel _

theorem Sealed.ite {b : Bool} (h : Sealed P w) (g : Sealed P v) : Sealed P (if b then w else v) := by cases b <;> assumption

theorem Seal.device (D : Seal c E P O) {p s d ss} (e : device c E p s = some (d, ss)) : ClSigs P ss :=
  let ⟨_, p, q⟩ := device_some e; fun y hy => D.sign _ _ _ p y ((q y).1 hy).1

theorem sealed_plan (D : Seal c E P O) (j : Inv E w G) (i : Sealed P w) {p d tip q tape} (h : step E w (.plan p d tip q tape) = some v) :
    Sealed P v := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, hc, h⟩ := h
  have no : ∀ k l, Sealed P { w with plans := w.plans ++ [none], hkeys := k, refused := l } :=
    fun _ _ => { i with plans := some_snoc i.plans nofun }
  dsimp only at h
  split at h
  · cases h; exact (no _ _).emit _ cl_nil
  rename_i ins hi
  split at h
  · cases h; exact (no _ _).emit _ cl_nil
  rename_i pl pt dk hp
  have rq : ClReq0 P ⟨ins, outs, q.pub, q.cap, chg, (List.range q.len).map (E.memo (2 * q.memo)), q.ext⟩ :=
    ⟨List.forall_mem_map.2 fun y hy => by
      obtain ⟨z, _, b⟩ := mapM_mem hi y hy
      obtain ⟨m, b', rfl⟩ := Option.map_eq_some_iff.1 b
      exact Sealed.note (by exact { i with }) D (j.ok.hkeys _).inv (Option.filter_eq_some_iff.1 b').1, fun o hy => by
      obtain ⟨z, _, b⟩ := mapM_mem ho o hy
      obtain ⟨m, b', rfl⟩ := Option.map_eq_some_iff.1 b
      exact i.payee D b', i.payee D hc, List.forall_mem_map.2 fun _ _ => D.memo ..⟩
  have e := D.part _ _ _ _ _ _ (i.disk D p d).1 (i.node hn) rq hp
  generalize List.eraseDups (w.hkeys ++ _) = hks at h
  generalize hw : List.foldl _ _ (List.zipIdx _) = w1 at h
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns, hkeys := hks } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
  cases h
  refine Sealed.emit ?_ _ cl_nil
  refine { i.save p e (i.disk D p d).2 with plans := some_snoc i.plans fun y hy => ?_ }
  cases hy; exact ⟨rq, nofun⟩

theorem sealed_prove (D : Seal c E P O) (j : Inv E w G) (i : Sealed P w) {r d tip fee depth help}
    (h : step E w (.prove r d tip fee depth help) = some v) : Sealed P v := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨an, -, h⟩ := h
  replace h := bind_some h; obtain ⟨na, -, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  dsimp only at h
  generalize e : (Option.filter _ _ >>= _ : Option (World c × PackRec c)) = res at h
  cases h
  refine Sealed.emit ?_ _ cl_nil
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
    obtain ⟨_, _, _, mk⟩ := j.made (Option.filter_eq_some_iff.1 hx).1
    obtain ⟨a, b, e⟩ := D.prove _ _ _ _ _ _ _ _ _ mk px.1 (i.disk D _ d).1 (i.node hn) (i.helpers hh).1 pr
    exact { i.save x.p e (D.run b rs ((i.disk D _ d).2.app (i.helpers hh).2)) with
      packs := some_snoc i.packs fun k e => by cases e; exact Sealed.claims D a re }

theorem sealed_serve (D : Seal c E P O) (i : Sealed P w) {s d tip} (h : step E w (.serve s d tip) = some v) : Sealed P v := by
  replace h := bind_some h; obtain ⟨⟨p, q⟩, hq, h⟩ := h
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  have hq := i.asks _ (List.mem_of_getElem? hq)
  dsimp only at h hq
  generalize List.flatMap _ n.chain ++ _ ++ _ = pub at h
  have g0 : ∀ st, ClSteps P st → ClFacts P (((runSteps E w (some pub) [] [] st).getD []).map (·.1)) := fun st s => by
    cases e : runSteps E w (some pub) [] [] st with
    | none => nofun
    | some tb => exact D.run s e nofun
  generalize e : Option.getD (runSteps E w _ _ _ _) [] ++ List.flatMap _ _ = tb at h
  have gt : ClFacts P (tb.map (·.1)) := e ▸ (g0 _ (by
      cases q with
      | none => nofun
      | some q => exact D.steps _ q _ (i.node hn) (hq q rfl))).app (List.forall_mem_map.2 fun y hy => by
    obtain ⟨_, _, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨_, _, hy⟩ := List.mem_filterMap.1 hy
    exact g0 _ (D.store _ (i.node hn)) _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hy)))
  cases h
  refine (Sealed.save ?_ p (D.absorb _ _ _ _ (i.disk D p d).1 (i.node hn) gt) (gt.app (i.disk D p d).2)).emit _ cl_nil
  refine { i with packs := some_snoc i.packs fun k hk => ?_ }
  obtain ⟨k', a, hk⟩ := Option.bind_eq_some_iff.1 hk
  obtain ⟨cl, re, rfl⟩ := Option.map_eq_some_iff.1 hk
  cases q with
  | none => cases a
  | some q => exact Sealed.claims D (D.serve _ q _ _ (i.node hn) (hq q rfl) a) re

theorem sealed_reveal (D : Seal c E P O) (j : Inv E w G) (i : Sealed P w) {x} (h : step E w (.reveal x) = some v)
    (hb : ∀ p ∈ v.bad, P (E.seed p))
    (ho : ∀ r x, w.plan? r = some x → x.closed = true → opened E v r = true → Shown E P x) : Sealed P v := by
  replace h := (ite_none h).2
  cases x with
  | pk a => cases h; exact i.emit _ (cl_w.2 (D.pk a))
  | pak a => cases h; exact Sealed.emit (by exact { i with }) _ (D.pak a)
  | host a => cases h; exact Sealed.emit (by exact { i with }) _ (D.host a)
  | seed p =>
    cases h
    refine Sealed.emit (by exact { i with }) _ (cl_cons.2 ⟨cl_w.2 (hb p List.mem_cons_self), cl_map.2 fun m hm => ?_⟩)
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 hm)
    cases (ite_some e).2; exact i.inbox y hy
  | note k => cases h; exact i.emit _ (cl_getD fun _ => i.note D j)
  | nseed k => cases h; exact i.emit _ (cl_w.2 (D.nseed k))
  | disk p d =>
    cases h
    exact Sealed.emit (by exact { i with }) _ (cl_cons.2 ⟨(i.disk D p d).1, cl_map.2 fun y hy => (i.disk D p d).2 _ (List.mem_map_of_mem hy)⟩)
  | plan r =>
    dsimp only at h
    split at h <;> cases h
    · exact i.emit _ cl_n
    · obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 ‹_›
      exact Sealed.emit (by exact { i with }) _ (cl_cons.2 ⟨cl_n, cl_cons.2 ⟨(ho r _ a b (by simp [opened, World.emit])).1,
        cl_cons.2 ⟨cl_sigs (i.plan a).2, cl_nil⟩⟩⟩)

theorem step_sealed (D : Seal c E P O) (j : Inv E w G) (i : Sealed P w) {m} (h : step E w m = some v)
    (hb : ∀ p ∈ v.bad, P (E.seed p))
    (ho : ∀ r x, w.plan? r = some x → x.closed = true → opened E v r = true → Shown E P x) :
    Sealed P v := by
  cases m with
  | plan => exact sealed_plan D j i h
  | prove => exact sealed_prove D j i h
  | serve => exact sealed_serve D i h
  | reveal => exact sealed_reveal D j i h hb ho
  | nop => cases h; exact i.emit _ cl_nil
  | part => cases (ite_none h).2; exact i.emit _ (cl_shown (cl_getD fun _ a => (i.made D j a).1))
  | join r hon hos =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true, List.all_eq_true] at g
    have hh : ∀ a ∈ hos, (c.docPart a).Cl P := fun a ha => i.can D (g.1.2 a ha)
    dsimp only at h
    generalize hw : List.foldl _ w _ = w1 at h
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ w
    cases h
    refine Sealed.emit ?_ _ (cl_map.2 hh)
    refine { i with plans := some_set i.plans fun y hy => ?_ }
    replace hy := bind_some hy; obtain ⟨x, hx, hy⟩ := hy
    replace hy := bind_some hy; obtain ⟨_, -, hy⟩ := hy
    replace hy := bind_some hy; obtain ⟨_, -, hy⟩ := hy
    cases hy
    exact (i.plan hx :)
  | press r to =>
    replace h := (ite_none h).2
    split at h
    · cases h; exact i.emit _ (cl_shown cl_n)
    rename_i x hx
    obtain ⟨hx, g⟩ := Option.filter_eq_some_iff.1 hx
    dsimp only at h
    split at h <;> cases h
    · exact i.emit _ (cl_shown' fun s => (ho r x hx g (by simp [opened, World.emit, s])).2.1)
    · refine Sealed.emit ?_ _ (cl_shown' fun s => (ho r x hx g (by simp [opened, World.emit, s])).2.1)
      refine { i with plans := some_set i.plans fun y hy => ?_ }
      cases hy; exact ⟨(i.plan hx).1, D.device ‹_›⟩
  | pressX p s =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have g := guard_some.1 g
    rw [Bool.and_eq_true] at g
    have s := i.can D g.1
    split at h <;> cases h
    · exact i.emit _ (cl_cons.2 ⟨s, cl_n⟩)
    · exact Sealed.emit (by exact { i with }) _ (cl_cons.2 ⟨s, cl_sigs (D.device ‹_›)⟩)
  | job r tip fee depth to =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    refine (Sealed.ite (by exact { i with }) i).emit _ (cl_shown' fun s => ?_)
    replace ho := fun x a b => ho r x a b (by simp [opened, World.emit, s])
    cases e : (w.plan? r).filter (·.closed) with
    | none => exact cl_cons.2 ⟨cl_n, cl_nil⟩
    | some x =>
      obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 e
      exact cl_cons.2 (((ho x a b).2.2 _ fee depth (i.node hn)).imp id cl_sigs)
  | send u to =>
    cases ite_none' h
    generalize (if sees E to then [u] else []) ++ w.sent = l
    have i1 : Sealed P { w with sent := l } := { i with }
    split
    · exact i1.emit _ (cl_shown cl_n)
    · exact (Sealed.ite (by exact { i with }) i1).emit _ (cl_shown (cl_cons.2 ⟨cl_n, cl_cons.2 ⟨D.rel _,
        cl_cons.2 ⟨(i1.packs _ (pack?_mem ‹_›)).1, cl_cons.2 ⟨(i.owed D j _ :), cl_nil⟩⟩⟩⟩))
  | agg a tip op args =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    refine Sealed.emit ?_ _ cl_nil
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
      exact Sealed.claims D (D.agg _ _ _ _ _ (i.node hn) (i.helpers hh).1 pr) re
  | ask a u d tip pol to =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    dsimp only at h
    generalize e : Option.bind (Option.filter _ _) _ = res at h
    have k : ∀ z, res = some z → (c.docAsk z.1).Cl P ∧ (c.docDisk z.2).Cl P := by
      intro z hz
      obtain ⟨m, p, q⟩ := Option.bind_eq_some_iff.1 (e.trans hz)
      refine D.ask _ _ _ (a, m) _ _ _ _ (i.disk D _ d).1 (i.node hn) (i.note D j (Option.filter_eq_some_iff.1 p).1)
        (fun q' hq => ?_) q
      obtain ⟨_, _, hq⟩ := Option.bind_eq_some_iff.1 hq
      obtain ⟨y, hy, hq⟩ := Option.bind_eq_some_iff.1 hq
      exact i.asks y (List.mem_of_getElem? hy) _ hq
    cases h
    refine (Sealed.save ?_ _ ?_ (i.disk D _ d).2).emit _
      (cl_shown (cl_getD fun z hz => (k z hz).1))
    · refine { i with asks := all_app i.asks (all_one fun q hq => ?_) }
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hq; exact (k z hz).1
    · cases res with
      | none => exact (i.disk D _ d).1
      | some z => exact (k z rfl).2
  | answer t d tip st fs =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨⟨p, q⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨tb, e, h⟩ := h
    obtain ⟨tb', -, re⟩ := Option.bind_eq_some_iff.1 e
    have f : ClFacts P fs := fun f hf => i.can D (List.all_eq_true.1 (guard_some.1 g) f hf)
    cases h
    exact (i.save _ (D.absorb _ _ _ _ (i.disk D p d).1 (i.node hn) f)
      (ClFacts.app (restrict_fst re ▸ f) (i.disk D p d).2)).emit _ (cl_map.2 f)
  | mine =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    split at h <;> cases h
    · exact i.emit _ cl_n
    · exact i.block D j (D.mkBlk _ _ (i.node hn) (i.helpers ‹_›).1)
  | forge =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    exact i.block D j (i.can D (guard_some.1 g))
  | offer =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨cl, e, h⟩ := h
    obtain ⟨tb', -, re⟩ := Option.bind_eq_some_iff.1 e
    have g := guard_some.1 g
    rw [Bool.and_eq_true] at g
    cases h
    refine Sealed.emit ?_ _ (cl_cons.2 ⟨D.rel _, i.can D g.1⟩)
    refine { i with packs := some_snoc i.packs fun k e => ?_ }
    cases e; exact Sealed.claims D (i.can D g.1) re
  | deliver =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true] at g
    have k := i.can D g.1.1
    obtain ⟨ns, e⟩ := nameChg_eq w [sv ‹c.Note›]
    rw [e] at h
    cases h
    exact Sealed.emit (by exact { i with inbox := all_app i.inbox (all_one k), got := all_app i.got (all_one k) }) _ k
  | credit a u d tip =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    cases h
    refine ((Sealed.ite (by exact { i with }) i).save _ ?_ (i.disk D _ d).2).emit _ (cl_ite cl_n cl_nil)
    generalize e : Option.filter _ _ = o
    cases o with
    | none => exact (i.disk D _ d).1
    | some m =>
      refine D.accept _ _ _ _ (a, m) (i.disk D _ d).1 (i.node hn) (List.forall_mem_map.2 fun y hy => ?_)
        (i.note D j (Option.filter_eq_some_iff.1 e).1)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact i.inbox z (List.mem_filter.1 hz).1

theorem opened_mono (le : Le w v) {r} (h : opened E w r = true) : opened E v r = true :=
  let ⟨e, a, b⟩ := List.any_eq_true.1 h; List.any_eq_true.2 ⟨e, le.ev.subset a, b⟩

theorem sealed_from (D : Seal c E P O) (hb : ∀ p ∈ v.bad, P (E.seed p)) : ∀ {ms : List (Move c)} {w G}, Inv E w G →
    (∀ b ∈ (G.run E w ms).B, ∀ x, v.plan? b.r = some x → x.closed = true → opened E v b.r = true → O x.plan b.τ) →
    Sealed P w → run E w ms = some v → Sealed P v
  | [], _, _, _, _, i, h => by cases h; exact i
  | m :: ms, w, G, j, ho, i, h => by
    obtain ⟨u, a, b⟩ := run_cons h
    have s := step_ok j a
    obtain ⟨t, gl⟩ := run_ok s.inv b
    rw [Ghost.run, a] at ho
    refine sealed_from D hb s.inv ho (step_sealed D j i a (fun p hp => hb p (t.le.bad.subset hp)) fun r x p q o => ?_) b
    obtain ⟨z, mz, rfl, mk⟩ := j.made p
    obtain ⟨_, _, p'⟩ := (s.le.trans t.le).closed _ x p q
    exact D.shown x _ mk (i.plan p).1 q (ho z (gl.B.subset ((step_gle ..).B.subset mz)) _ p' q (opened_mono t.le o) :)

/-- every word of the coalition meets P, if revealed seeds do and each opened plan meets O -/
theorem run_sealed (D : Seal c E P O) {ms : List (Move c)} (h : run E (World.start c) ms = some w)
    (hb : ∀ p ∈ w.bad, P (E.seed p)) (ho : ∀ b ∈ (ghost E ms).B, ∀ x, w.plan? b.r = some x → x.closed = true →
      opened E w b.r = true → O x.plan b.τ) : Sealed P w :=
  sealed_from D hb inv_start ho ⟨nofun, all_one nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩ h
end LedgerRules
