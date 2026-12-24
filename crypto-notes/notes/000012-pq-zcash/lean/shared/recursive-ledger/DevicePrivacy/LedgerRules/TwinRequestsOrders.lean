import DevicePrivacy.LedgerRules.TwoOrderRuns
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Twins: passive runs of the same requests under any two orders. Chains differ in the order of bodies and in anchors. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Criterion.TwoOrders
open List
variable {W : Type} [DecidableEq W] {c : Core W}
def CR (ch ch' : List c.Blk) : Prop := F2 (fun b b' => c.txs b ~ c.txs b') ch ch'
def OwnAlt (F F' : Alt c) (s s' : Step c.Fact c.Wit c.Op) : Prop := ∃ f x f' x', s = .own f x ∧ s' = .own f' x' ∧ F'.R f' x' = F.R f x
structure Blind2 (F F' : Alt c) (Ok Ok' : List c.Blk → Prop) : Prop where
  law : PostLaw (alt c F) ∧ PostLaw (alt c F')
  same : ∀ {ch ch'}, Ok ch → Ok' ch' → CR ch ch' → (∀ ks d d', (∀ b b', F'.accept ks d' ch' b' = F.accept ks d ch b) ∧
    F'.part ks d' ch' = F.part ks d ch ∧ F'.ask ks d' ch' = F.ask ks d ch) ∧ ∀ ks, F'.job ks ch' = F.job ks ch
  prove : ∀ {ch ch'}, Ok ch → Ok' ch' → CR ch ch' → ∀ ks d d' pl ss hs hs' f dp co,
    OR (fun z z' => c.packTxs z'.1 = c.packTxs z.1 ∧ F2 (OwnAlt F F') z.2.1 z'.2.1) (F.prove ks d ch pl ss hs f dp co) (F'.prove ks d' ch' pl ss hs' f dp co)
  claims : ∀ k, (c.claims k).2 = []
  serve : ∀ ch q co, c.serve ch q co = ([], none)
  agg : ∀ {ch ch' op ks ks' co z z'}, F2 (fun k k' => c.packTxs k ~ c.packTxs k') ks ks' → F.agg ch op ks co = some z → F'.agg ch' op ks' co = some z' →
    c.packTxs z.1 ~ c.packTxs z'.1
  apply : (∀ {st b z}, F.apply st b = some z → z.2.2 = []) ∧ ∀ {st b z}, F'.apply st b = some z → z.2.2 = []
  blk : ∀ ch ks, c.txs (F.mkBlk ch ks) ~ ks.flatMap c.packTxs ∧ c.txs (F'.mkBlk ch ks) ~ ks.flatMap c.packTxs
  tag : ∀ ch ch' b b' t, c.tagOf ch' b' t = c.tagOf ch b t
variable {F F' : Alt c}
structure N2 (n : Node (alt c F)) (n' : Node (alt c F')) : Prop where
  path : n'.path = n.path
  cr : CR (c := c) n.chain n'.chain
  ids : n.exec.map (·.head.txid) ~ n'.exec.map (·.head.txid)
structure Kpair (k : PackRec (alt c F)) (k' : PackRec (alt c F')) : Prop where
  txs : c.packTxs k.pack ~ c.packTxs k'.pack
  plan : k'.plan = k.plan
  eq : k.plan.isSome = true → c.packTxs k'.pack = c.packTxs k.pack
  hon : k.hon = true
/-- events whose entry shows packs, blocks or a bag of mail -/
def wide : Ev → Bool | .send .. | .block .. | .reveal (.seed _) => true | _ => false
inductive VR : List Ev → List (Doc W) → List (Doc W) → Prop
  | nil : VR [] [] []
  | cons {e d d' x a b} : (wide e = false → d' = d) → (∀ p, e = .reveal (.seed p) → ∃ y s s', d = .cons (.w y) (.set s) ∧ d' = .cons (.w y) (.set s')) →
      VR x a b → VR (e :: x) (d :: a) (d' :: b)
structure Lo (w : World (alt c F)) (X : Loose (alt c F')) : Prop where
  nodes : F2 N2 w.nodes X.nodes
  packs : F2 (OR Kpair) w.packs X.packs
  inbox : w.inbox ~ X.inbox
  view : VR w.ev w.view X.view
def SimPut (w : World (alt c F)) (w' : World (alt c F')) : Prop := ∃ X, w' = put w X ∧ Lo w X
/-- the verdicts that read anchors -/
def vd : Ev → Bool | .agg _ _ _ _ _ k => k | .block _ _ _ _ _ _ k => k | _ => false
def PostSim (v : World (alt c F)) (v' : World (alt c F')) : Prop := v'.ev.head?.map vd = v.ev.head?.map vd → SimPut v v'
variable {w : World (alt c F)} {X : Loose (alt c F')} {E : Env W} {l : W → W → Bool} {Ok Ok' : List c.Blk → Prop}
theorem SimPut.of {u : World (alt c F)} {w' : World (alt c F')} (e : w' = put u ⟨w'.nodes, w'.K, w'.KF, w'.view, w'.packs, w'.KC, w'.disks, w'.inbox, w'.names⟩)
    (a : F2 N2 u.nodes w'.nodes) (b : F2 (OR Kpair) u.packs w'.packs) (d : u.inbox ~ w'.inbox) (f : VR u.ev u.view w'.view) : SimPut u w' := ⟨_, e, a, b, d, f⟩
theorem SimPut.emit {w'} (h : SimPut (F' := F') w w') {e e' d d'} (a : e' = e := by rfl) (b : wide e = false → d' = d := by exact fun _ => rfl)
    (g : ∀ p, e = .reveal (.seed p) → ∃ y s s', d = .cons (.w y) (.set s) ∧ d' = .cons (.w y) (.set s') := by exact nofun) :
    PostSim (w.emit e d) (w'.emit e' d') := fun _ => by
  obtain ⟨X, rfl, t⟩ := h; subst a; exact .of rfl t.nodes t.packs t.inbox (.cons b g t.view)
theorem SimPut.names {w'} (h : SimPut (F' := F') w w') (a b) : SimPut { w with names := a } { w' with names := b } := by
  obtain ⟨X, rfl, t⟩ := h; exact .of rfl t.nodes t.packs t.inbox t.view
theorem SimPut.plans {w'} (h : SimPut (F' := F') w w') {pl pl'} (e : pl' = pl.map (·.map (reP F'))) (rf a b s s') :
    SimPut { w with plans := pl, refused := rf, names := a, disks := s } { w' with plans := pl', refused := rf, names := b, disks := s' } := by
  obtain ⟨X, rfl, t⟩ := h; subst e; exact .of rfl t.nodes t.packs t.inbox t.view
theorem N2.len {n : Node (alt c F)} {n' : Node (alt c F')} (r : N2 n n') : n'.chain.length = n.chain.length := r.cr.len
theorem zip_snd {α β γ δ} {o o' : List (α × γ)} (h : F2 (fun x x' => x'.2 = x.2) o o') (u : List β) (g : β → δ) :
    ((u.zip o').map fun x => (g x.1, x.2.2)) = (u.zip o).map fun x => (g x.1, x.2.2) := by
  induction h generalizing u with
  | nil => rfl
  | cons a _ ih => cases u with | nil => rfl | cons => simp only [zip_cons_cons, map_cons, a, ih]
abbrev GoalAlt (E : Env W) (l : W → W → Bool) (w : World (alt c F)) (X : Loose (alt c F')) (m : Move (alt c F)) : Prop :=
  OR PostSim (step E w m) (step (reE E l) (put w X) (reM F' m))
macro "lo" t:term : term => `(by exact SimPut.of rfl ($t).nodes ($t).packs ($t).inbox ($t).view)
variable (t : Lo w X)
include t
theorem Lo.sim : SimPut w (put w X) := ⟨X, rfl, t⟩
theorem Lo.node (i : Nat) : OR N2 w.nodes[i]? (put w X).nodes[i]? := OR.get t.nodes i
theorem Lo.plen : (put w X).packs.length = w.packs.length := t.packs.len
theorem Lo.nlen : (put w X).nodes.length = w.nodes.length := t.nodes.len
theorem Lo.fair (mde) : fair mde (put w X) = fair mde w := fair_put (t.nodes.imp fun _ _ _ _ r => ⟨r.len, r.ids⟩) mde
theorem Lo.pack (v) : OR Kpair (w.pack? v) ((put w X).pack? v) := by
  have := OR.get t.packs v
  unfold World.pack?; show OR _ _ (X.packs[v]?).join
  generalize w.packs[v]? = a at this; generalize X.packs[v]? = b at this
  cases this with | none => exact .none | some r => exact r
theorem Lo.packs? (vs : List Nat) : OR (F2 Kpair) (vs.mapM w.pack?) (vs.mapM (put w X).pack?) :=
  OR.mapM (T := fun a b => b = a) (F2.refl fun _ _ => rfl) fun v _ _ e => e ▸ t.pack v
omit t in
theorem cred2 {n n'} (r : N2 n n') : credited (put w X) n' = credited w n := by funext a m; unfold credited; rw [r.path]; rfl
theorem t_part (r to) : GoalAlt E l w X (.part r to) := OR.ite rfl fun _ => .some (by rw [put_plan]; cases w.plan? r <;> exact t.sim.emit)
theorem t_nop : GoalAlt E l w X .nop := .some t.sim.emit
theorem t_press (r to) : GoalAlt E l w X (.press r to) := OR.ite (by rw [put_len]; rfl) fun _ => .some (by
  rw [put_closed]
  generalize (w.plan? r).filter (·.closed) = x; rcases x with _ | x
  · exact t.sim.emit
  · dsimp only [Option.map_some]
    rw [show device (alt c F') (reE E l) x.p (c.sreq x.plan x.p) = device (alt c F) E x.p (c.sreq x.plan x.p) from rfl]
    generalize device (alt c F) E x.p (c.sreq x.plan x.p) = y; rcases y with _ | ⟨D, ss⟩
    · exact t.sim.emit
    · exact SimPut.emit (by exact .of (by simp only [put, map_set]; rfl) t.nodes t.packs t.inbox t.view))
theorem t_reveal (x) (nd : ∀ p d, x ≠ .disk p d) : GoalAlt E l w X (.reveal x) := OR.ite rfl fun _ => by
  cases x with
  | pk a => exact .some t.sim.emit
  | nseed a => exact .some t.sim.emit
  | pak a => exact .some (SimPut.emit (lo t))
  | host a => exact .some (SimPut.emit (lo t))
  | seed a => exact .some (SimPut.emit (lo t) rfl nofun fun _ _ => ⟨_, _, _, rfl, rfl⟩)
  | note i => exact .some (by rw [put_note]; exact t.sim.emit)
  | disk p d => exact absurd rfl (nd p d)
  | plan r =>
    refine .some ?_
    rw [put_closed]
    generalize (w.plan? r).filter (·.closed) = x; rcases x with _ | x
    · exact t.sim.emit
    · exact SimPut.emit (lo t)
theorem t_join (r hon hos od) (z : hos = []) : GoalAlt E l w X (.join r hon hos od) := OR.guard (by rw [put_len, z]; rfl) fun _ => by
  have a : (fun i => ((put w X).plan? i).map (·.part)) = fun i => (w.plan? i).map (·.part) := funext fun i => by
    rw [put_plan]; cases w.plan? i <;> rfl
  refine .some ?_
  rw [a, put_plan]
  generalize hy : (w.plan? r >>= _ : Option (PlanRec (alt c F))) = y
  generalize hz : ((w.plan? r).map (reP F') >>= _ : Option (PlanRec (alt c F'))) = z
  obtain rfl : z = y.map (reP F') := by
    subst hy hz
    cases w.plan? r with
    | none => rfl
    | some x =>
      show (_ >>= _) = Option.map _ (_ >>= _)
      cases hon.mapM fun i => (w.plan? i).map (·.part) with
      | none => rfl
      | some ps =>
        show (c.join x.plan (ps ++ hos) (if od.isEmpty then range (acts w (r :: hon)) else od) >>= _) =
          Option.map _ (c.join x.plan (ps ++ hos) (if od.isEmpty then range (acts w (r :: hon)) else od) >>= _)
        cases c.join x.plan (ps ++ hos) (if od.isEmpty then range (acts w (r :: hon)) else od) <;> rfl
  clear hy hz
  obtain ⟨s, e⟩ := fold_name (c := alt c F) (fun x : Option c.Note × Nat => x.1.toList) (fun _ => some r) (fun x => some (.out r x.2)) (y.toList.flatMap (·.outs.zipIdx)) w
  obtain ⟨s', e'⟩ := fold_name (c := alt c F') (fun x : Option c.Note × Nat => x.1.toList) (fun _ => some r) (fun x => some (.out r x.2))
    ((y.map (reP F')).toList.flatMap (·.outs.zipIdx)) (put w X)
  erw [e, e', put_plan (w := w) (X := X)]
  refine SimPut.emit ?_ (by cases y <;> rfl)
  rw [show (((w.plan? r).map (reP F')).toList.map fun x => (x.tip, x.req)) = (w.plan? r).toList.map fun x => (x.tip, x.req) by cases w.plan? r <;> rfl,
    show (y.map (reP F')).isNone = y.isNone by cases y <;> rfl]
  exact t.sim.plans (map_set ..).symm ..
variable (h : Blind2 F F' Ok Ok') (ok : ∀ n ∈ w.nodes, Ok n.chain) (ok' : ∀ n ∈ X.nodes, Ok' n.chain)
include h
theorem t_send (v to) : GoalAlt E l w X (.send v to) := by
  show OR _ (ite (v ≥ w.packs.length) _ _) (ite (v ≥ (put w X).packs.length) _ _)
  rw [t.plen]; split; exact .none
  have r := t.pack v
  refine .some ?_
  generalize e : World.pack? (c := alt c F) _ v = a; generalize e' : World.pack? (c := alt c F') _ v = b
  replace e : w.pack? v = a := e; replace e' : (put w X).pack? v = b := e'
  rw [e, e'] at r; rw [show sees (reE E l) to = sees E to from rfl]
  cases r with
  | none => exact SimPut.emit (lo t)
  | @some k k' r => dsimp only; rw [h.claims, h.claims]; cases sees E to <;> exact SimPut.emit (lo t) rfl nofun
theorem t_serve (s d tip) : GoalAlt E l w X (.serve s d tip) := OR.same fun ⟨p, q⟩ _ => (t.node tip).bind fun n n' _ _ _ => by
  have z : ∀ ch co, (q.map fun q => c.serve ch q co).getD ([], none) = ([], none) := fun _ _ => by cases q; rfl; exact h.serve ..
  dsimp only; rw [z, z]
  exact .some (SimPut.emit (by exact .of rfl t.nodes (t.packs.snoc .none) t.inbox t.view) (by rw [t.plen]))
include ok ok'
theorem Lo.same {i : Nat} {n n'} (e : w.nodes[i]? = some n) (e' : (put w X).nodes[i]? = some n') (r : N2 n n') :
    (∀ ks d d', (∀ b b', (alt c F').accept ks d' n'.chain b' = (alt c F).accept ks d n.chain b) ∧ (alt c F').part ks d' n'.chain = (alt c F).part ks d n.chain ∧
      (alt c F').ask ks d' n'.chain = (alt c F).ask ks d n.chain) ∧ ∀ ks, (alt c F').job ks n'.chain = (alt c F).job ks n.chain :=
  h.same (ok n (mem_of_getElem? e)) (ok' n' (mem_of_getElem? e')) r.cr
theorem t_job (r tip fee dp to) : GoalAlt E l w X (.job r tip fee dp to) := (t.node tip).bind fun n n' e e' q => by
  rw [q.path]; refine OR.same fun an _ => ?_
  have j : ∀ o : Option (PlanRec (alt c F)), ((o.map (reP F')).map fun x => (alt c F').job (keys (alt c F') (reE E l) x.p) n'.chain x.plan x.sigs fee dp) =
      o.map fun x => (alt c F).job (keys (alt c F) E x.p) n.chain x.plan x.sigs fee dp := by
    rintro (_ | x); rfl; exact congrArg (fun f => some (f x.plan x.sigs fee dp)) ((t.same h ok ok' e e' q).2 _)
  rw [put_closed, j]
  refine .some (SimPut.emit ?_); show SimPut (ite (sees E to = true) _ _) (ite (sees E to = true) _ _)
  split
  · generalize (w.plan? r).filter (·.closed) = x
    cases x <;> exact lo t
  · exact t.sim
theorem t_ask (a i d tip pol to) : GoalAlt E l w X (.ask a i d tip pol to) := (t.node tip).bind fun n n' e e' q => OR.guard .rfl fun _ => by
  generalize diskOf w a.1 d = x; generalize diskOf (put w _) a.1 d = y
  obtain ⟨x, tab⟩ := x; obtain ⟨y, tab'⟩ := y
  dsimp only; rw [put_note, cred2 q]; erw [((h.same (ok n (mem_of_getElem? e)) (ok' n' (mem_of_getElem? e')) q.cr).1 _ x y).2.2]
  exact .some (SimPut.emit (lo t))
theorem t_credit (a i d tip) : GoalAlt E l w X (.credit a i d tip) := (t.node tip).bind fun n n' e e' q => by
  generalize diskOf w a.1 d = x; generalize diskOf (put w _) a.1 d = y
  obtain ⟨x, tab⟩ := x; obtain ⟨y, tab'⟩ := y
  have b : (inboxAt (put w X) a.1 n').contains = (inboxAt w a.1 n).contains := funext fun z => by
    unfold inboxAt; rw [q.path]; exact ((t.inbox.symm.filter _).map _).contains_eq
  dsimp only; rw [put_note, cred2 q, ((h.same (ok n (mem_of_getElem? e)) (ok' n' (mem_of_getElem? e')) q.cr).1 _ x y).1 (inboxAt (c := alt c F) w a.1 n)]; erw [b]
  generalize Option.filter _ (noteAt w i) = m
  rcases m with _ | m; exact .some (SimPut.emit (lo t))
  refine .some (SimPut.emit ?_)
  exact (fun (b : Bool) z s s' => by cases b <;> exact lo t : ∀ (b : Bool) z s s',
    SimPut ((if b then { w with credits := z } else w).save a.1 s tab) ((if b then { put w X with credits := z } else put w X).save a.1 s' tab')) _ _ _ _
theorem t_plan (p d d' tip) (q : IReq W) (tape o' ch') (hp : F2 (fun x x' => payee (reE E l) (put w X) x'.1 = payee E w x.1 ∧ x'.2 = x.2) q.outs o')
    (hc : payee (reE E l) (put w X) ch' = payee E w q.chg) : OR PostSim (step E w (.plan p d tip q tape))
      (step (reE E l) (put w X) (.plan p d' tip { q with outs := o', chg := ch' } tape)) := (t.node tip).bind fun n n' e e' r => OR.guard .rfl fun _ => by
  refine OR.bind (R := fun a b => b = a) ((OR.mapM (hp.zipIdx 0) fun x _ x' ⟨⟨a, b⟩, e⟩ => ?_).imp fun _ _ _ _ z => z.eq) fun _ outs _ _ z => ?_
  · dsimp only; rw [a, b, e]; cases payee E w _; exact .none; exact .some rfl
  subst z; rw [hc]; refine OR.same fun chg _ => ?_
  have s := fun a b => ((t.same h ok ok' e e' r).1 (keys c E p) a b).2.1
  dsimp only
  rw [zip_snd (hp.imp fun _ _ _ _ a => a.2) outs fun x => acctOf (alt c F') (reE E l) x.1, hp.map_eq (g := (·.2.2)) (f := (·.2.2)) fun _ _ _ _ a => by rw [a.2]]
  generalize hk : List.eraseDups (w.hkeys ++ _) = hks
  erw [hk]
  have t' : Lo { w with hkeys := hks } X := { t with }
  erw [show noteAt (put { w with hkeys := hks } X) = noteAt { w with hkeys := hks } from funext put_note, put_len, cred2 (w := { w with hkeys := hks }) (X := X) r]
  generalize hi : mapM (m := Option) _ q.ins = ins
  rcases ins with _ | ins
  · exact .some (SimPut.emit (t'.sim.plans (map_append ..).symm ..))
  · dsimp only
    generalize hz : F.part _ _ _ _ _ = z
    generalize hy : F'.part _ _ _ _ _ = y
    obtain rfl : y = z := by rw [← hz, ← hy]; exact congrFun (congrFun (s _ _) _) _
    rcases y with _ | ⟨pl, pt, dk'⟩
    · exact .some (SimPut.emit (t'.sim.plans (map_append ..).symm ..))
    · refine .some ?_
      rw [show align (c := alt c F') (c.made pl 0).1 outs = align (c := alt c F) (c.made pl 0).1 outs by krfl]
      obtain ⟨s, a⟩ := fold_name (c := alt c F) (fun x : Option c.Note × Nat => x.1.toList) (fun _ => some w.plans.length) (fun x => some (.out w.plans.length x.2))
        (align (c := alt c F) (c.made pl 0).1 outs).zipIdx { w with hkeys := hks }
      obtain ⟨s', a'⟩ := fold_name (c := alt c F') (fun x : Option c.Note × Nat => x.1.toList) (fun _ => some w.plans.length) (fun x => some (.out w.plans.length x.2))
        (align (c := alt c F) (c.made pl 0).1 outs).zipIdx (put { w with hkeys := hks } X)
      erw [a, a']
      exact SimPut.emit (t'.sim.plans (map_append ..).symm ..)
end DevicePrivacy.LedgerRules.Criterion.TwoOrders
