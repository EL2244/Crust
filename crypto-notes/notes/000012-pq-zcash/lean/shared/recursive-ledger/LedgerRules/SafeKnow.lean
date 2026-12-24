import LedgerRules.SafeRun
/-! What the coalition can know. P: words that may be public. If every function of the recursive design maps P-clean inputs to
P-clean outputs (Duty) and only seeds that meet P are revealed, every word of the coalition meets P (run_clean). -/
set_option linter.unusedSectionVars false
namespace LedgerRules
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c} {P : W → Prop}

/-- more words, more knowledge -/
def Mono (E : Env W) : Prop := ∀ K K' x, K ⊆ K' → E.knows K x = true → E.knows K' x = true
theorem can_iff {K} {d : Doc W} : can E K d = true ↔ ∀ x ∈ d.words, E.knows K x = true := List.all_eq_true
theorem can_mono (m : Mono E) {K K'} {d d' : Doc W} (s : K ⊆ K') (t : d'.words ⊆ d.words) (h : can E K d = true) :
    can E K' d' = true := can_iff.2 fun x hx => m K K' x s (can_iff.1 h x (t hx))
theorem Term.built_mono {f g : Term → Bool} (h : ∀ x, f x = true → g x = true) :
    ∀ (t : Term) (b : Bool), Term.built f b t = true → Term.built g b t = true := by
  intro t
  induction t with
  | cons a r iha ihr => intro b; cases b <;> simp only [Term.built, Bool.and_eq_true]; exact id; exact And.imp (iha _) (ihr _)
  | h t a ih => intro b; cases b <;> simp only [Term.built, Bool.or_eq_true]; exact Or.imp (h _) (ih _); exact id
  | _ => intro b; cases b <;> first | exact id | exact h _
theorem mono_sym {accts roles lt} : Mono (symEnv accts roles lt) := fun _ _ x s =>
  Term.built_mono (fun y hy => by simp only [List.contains_eq_mem, decide_eq_true_eq] at hy ⊢; exact s hy) x false

def Doc.Cl (P : W → Prop) (d : Doc W) : Prop := ∀ x ∈ d.words, P x
theorem cl_nil : Doc.Cl P .nil := nofun
theorem cl_n {k} : Doc.Cl P (.n k) := nofun
theorem cl_ite {b : Bool} {a d : Doc W} (x : a.Cl P) (y : d.Cl P) : (if b then a else d).Cl P := by cases b <;> assumption
theorem cl_w {x} : Doc.Cl P (.w x) ↔ P x := by simp [Doc.Cl, Doc.words]
theorem cl_set {d} : Doc.Cl P (.set d) ↔ d.Cl P := Iff.rfl
theorem cl_cons {a b} : Doc.Cl P (.cons a b) ↔ a.Cl P ∧ b.Cl P := by
  simp only [Doc.Cl, Doc.words, List.mem_append, or_imp, forall_and]
theorem cl_list : ∀ {l : List (Doc W)}, Doc.Cl P (.list l) ↔ ∀ d ∈ l, d.Cl P
  | [] => ⟨fun _ => nofun, fun _ => cl_nil⟩
  | a :: l => by rw [Doc.list, cl_cons, cl_list, List.forall_mem_cons]
theorem cl_map {α} {f : α → Doc W} {l : List α} : Doc.Cl P (.list (l.map f)) ↔ ∀ a ∈ l, (f a).Cl P := by
  rw [cl_list, List.forall_mem_map]
theorem cl_ws {l : List W} : Doc.Cl P (.ws l) ↔ ∀ x ∈ l, P x := by simp only [Doc.ws, cl_map, cl_w]
theorem cl_tup {t l} : Doc.Cl P (.tup t l) ↔ ∀ d ∈ l, d.Cl P := by
  rw [Doc.tup, cl_cons, cl_list]; exact and_iff_right cl_n

section
variable (P)
def ClSigs (ss : List (W × W)) : Prop := ∀ s ∈ ss, P s.1 ∧ P s.2
def ClNotes (l : List c.Note) : Prop := ∀ m ∈ l, (c.docNote m).Cl P
def ClChain (ch : List c.Blk) : Prop := ∀ b ∈ ch, (c.docBlk b).Cl P
def ClPacks (l : List c.Pack) : Prop := ∀ k ∈ l, (c.docPack k).Cl P
def ClFacts (l : List c.Fact) : Prop := ∀ f ∈ l, (c.docFact f).Cl P
def ClReq (q : Req c.Note W) : Prop :=
  ClNotes P (q.ins.map (·.2)) ∧ (∀ o ∈ q.outs, P o.1 ∧ P o.2.2) ∧ P q.chg ∧ ∀ x ∈ q.memo, P x
def ClSteps (st : Steps c) : Prop :=
  ∀ s ∈ st, match s with | .own f _ => (c.docFact f).Cl P | .via op _ => (c.docOp op).Cl P
end

structure Duty (c : Core W) (E : Env W) (P : W → Prop) : Prop where
  knows : ∀ K x, (∀ k ∈ K, P k) → E.knows K x = true → P x
  coin : ∀ t i, P (E.coin t i)
  memo : ∀ t i, P (E.memo t i)
  nseed : ∀ k, P (E.nseed k)
  pk : ∀ a, P (pkOf c E a)
  pak : ∀ a : Acct, (c.docPak (keys c E a.1 a)).Cl P
  host : ∀ a : Acct, (c.docPK (keys c E a.1 a)).Cl P
  disk0 : (c.docDisk c.disk0).Cl P
  part : ∀ p dk ch q co z, (c.docDisk dk).Cl P → ClChain P ch → ClReq P q → (∀ i, P (co i)) →
    c.part (keys c E p) dk ch q co = some z → (c.docPlan z.1).Cl P ∧ (c.docPart z.2.1).Cl P ∧ (c.docDisk z.2.2).Cl P
  join : ∀ pl ps od pl', (c.docPlan pl).Cl P → (∀ a ∈ ps, (c.docPart a).Cl P) → c.join pl ps od = some pl' →
    (c.docPlan pl').Cl P
  close : ∀ pl m, (c.docPlan pl).Cl P → (c.docNote m).Cl P → (c.docNote (c.closeOut pl m)).Cl P
  sreq : ∀ pl p, (c.docPlan pl).Cl P → (c.docSReq (c.sreq pl p)).Cl P
  sign : ∀ p s z, (c.docSReq s).Cl P → c.sign (E.seed p) s = some z → ClSigs P z.2
  made : ∀ pl f, (c.docPlan pl).Cl P → ClNotes P (madeAll c pl f)
  prove : ∀ p dk ch pl ss hs f d t z, (c.docDisk dk).Cl P → ClChain P ch → (c.docPlan pl).Cl P → ClSigs P ss → ClPacks P hs →
    c.prove (keys c E p) dk ch pl ss hs f d (E.coin t) = some z → (c.docPack z.1).Cl P ∧ ClSteps P z.2.1 ∧ (c.docDisk z.2.2).Cl P
  post : ∀ op ps f, (c.docOp op).Cl P → ClFacts P ps → c.postF op ps = some f → (c.docFact f).Cl P
  claims : ∀ k, (c.docPack k).Cl P → ClFacts P (c.claims k).1
  job : ∀ p ch pl ss f d, ClChain P ch → (c.docPlan pl).Cl P → ClSigs P ss →
    (c.job (keys c E p) ch pl ss f d).1.Cl P ∧ ClSigs P (c.job (keys c E p) ch pl ss f d).2
  agg : ∀ ch op ks t z, ClChain P ch → ClPacks P ks → c.agg ch op ks (E.coin t) = some z → (c.docPack z.1).Cl P
  mkBlk : ∀ ch ks, ClChain P ch → ClPacks P ks → (c.docBlk (c.mkBlk ch ks)).Cl P
  ask : ∀ p dk ch y pol o t z, (c.docDisk dk).Cl P → ClChain P ch → (c.docNote y.2).Cl P →
    (∀ q, o = some q → (c.docAsk q).Cl P) → c.ask (keys c E p) dk ch y pol o (E.coin t) = some z →
    (c.docAsk z.1).Cl P ∧ (c.docDisk z.2).Cl P
  serve : ∀ ch q t k, ClChain P ch → (c.docAsk q).Cl P → (c.serve ch q (E.coin t)).2 = some k → (c.docPack k).Cl P
  absorb : ∀ p dk ch fs, (c.docDisk dk).Cl P → ClChain P ch → ClFacts P fs → (c.docDisk (c.absorb (keys c E p) dk ch fs)).Cl P
  accept : ∀ p dk ch box y, (c.docDisk dk).Cl P → ClChain P ch → ClNotes P (box.map (·.2)) → (c.docNote y.2).Cl P →
    (c.docDisk (c.accept (keys c E p) dk ch box y).2).Cl P

structure ClPlan (P : W → Prop) (x : PlanRec c) : Prop where
  plan : (c.docPlan x.plan).Cl P
  part : (c.docPart x.part).Cl P
  sigs : ClSigs P x.sigs
  outs : ∀ m, some m ∈ x.outs → (c.docNote m).Cl P

structure Clean (P : W → Prop) (w : World c) : Prop where
  K : ∀ x ∈ w.K, P x
  nodes : ∀ n ∈ w.nodes, ClChain P n.chain
  plans : ∀ x, some x ∈ w.plans → ClPlan P x
  packs : ∀ k, some k ∈ w.packs → (c.docPack k.pack).Cl P ∧ ClFacts P (k.tab.map (·.1))
  asks : ∀ y ∈ w.asks, ∀ q, y.2 = some q → (c.docAsk q).Cl P
  got : ClNotes P w.got
  disks : ∀ y ∈ w.disks, (c.docDisk y.2.1).Cl P ∧ ClFacts P (y.2.2.map (·.1))
  inbox : ∀ y ∈ w.inbox, (c.docNote y.2.1).Cl P

theorem all_app {α} {Q : α → Prop} {a b : List α} (x : ∀ y ∈ a, Q y) (z : ∀ y ∈ b, Q y) : ∀ y ∈ a ++ b, Q y :=
  fun y hy => (List.mem_append.1 hy).elim (x y) (z y)
theorem all_one {α} {Q : α → Prop} {a : α} (x : Q a) : ∀ y ∈ [a], Q y := fun _ hy => List.mem_singleton.1 hy ▸ x
theorem some_snoc {α} {Q : α → Prop} {l : List (Option α)} {o} (x : ∀ y, some y ∈ l → Q y) (z : ∀ y, o = some y → Q y) :
    ∀ y, some y ∈ l ++ [o] → Q y := fun y hy => (List.mem_append.1 hy).elim (x y) fun a => z y (List.mem_singleton.1 a).symm
theorem some_set {α} {Q : α → Prop} {l : List (Option α)} {o r} (x : ∀ y, some y ∈ l → Q y) (z : ∀ y, o = some y → Q y) :
    ∀ y, some y ∈ l.set r o → Q y := fun y hy => (List.mem_or_eq_of_mem_set hy).elim (x y) fun a => z y a.symm
theorem ClFacts.app {a b : Tab c} (x : ClFacts P (a.map (·.1))) (z : ClFacts P (b.map (·.1))) : ClFacts P ((a ++ b).map (·.1)) := by
  rw [List.map_append]; exact all_app x z
theorem cl_sigs {ss} (h : ClSigs P ss) : (docSigs ss).Cl P :=
  cl_map.2 fun s hs => cl_ws.2 (by simpa using h s hs)
theorem cl_shown {to d} (h : Doc.Cl P d) : (shown E to d).Cl P := by
  unfold shown; split
  · exact cl_cons.2 ⟨cl_map.2 fun r _ => by cases r <;> exact nofun, h⟩
  · exact cl_nil
theorem cl_getD {α} {o : Option α} {f : α → Doc W} {k} (h : ∀ a, o = some a → (f a).Cl P) : ((o.map f).getD (.n k)).Cl P := by
  cases o with
  | none => exact cl_n
  | some a => exact h a rfl

namespace Clean
variable (h : Clean P w)
include h
theorem emit (e) {d} (g : d.Cl P) : Clean P (w.emit e d) :=
  { h with K := fold_inv (P := fun l => ∀ x ∈ l, P x) _ _ (fun l x hx a => by
      split; exact a; exact List.forall_mem_cons.2 ⟨g x hx, a⟩) h.K }
theorem save (p) {d tab} (a : (c.docDisk d).Cl P) (b : ClFacts P (tab.map (·.1))) : Clean P (w.save p d tab) :=
  { h with disks := all_app h.disks (all_one ⟨a, b⟩) }
theorem plan {r x} (a : w.plan? r = some x) : ClPlan P x := h.plans x (mem_plans.2 ⟨r, a⟩)
theorem node {t : Nat} {n} (a : w.nodes[t]? = some n) : ClChain P n.chain := h.nodes n (List.mem_of_getElem? a)
theorem can (D : Duty c E P) {d} (a : can E w.K d = true) : d.Cl P := fun x hx => D.knows _ x h.K (can_iff.1 a x hx)
theorem disk (D : Duty c E P) (p d) : (c.docDisk (diskOf w p d).1).Cl P ∧ ClFacts P ((diskOf w p d).2.map (·.1)) := by
  unfold diskOf
  split
  · exact ⟨D.disk0, nofun⟩
  · cases g : (w.disks.filter (·.1 == p))[d - 1]? with
    | none => exact ⟨D.disk0, nofun⟩
    | some z => exact h.disks z (List.mem_filter.1 (List.mem_of_getElem? g)).1
theorem note (D : Duty c E P) {j m} (a : noteAt w j = some m) : (c.docNote m).Cl P := by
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
theorem madeBy (D : Duty c E P) {y m} (a : m ∈ madeBy w y) : (c.docNote m).Cl P :=
  let ⟨_, _, p, _, q⟩ := mem_madeBy.1 a; D.made _ _ (h.plan p).plan m q
theorem owed (D : Duty c E P) (ts) : (Doc.bag ((owed E w ts).map c.docNote)).Cl P :=
  cl_map.2 fun _ hm => let ⟨_, _, hm⟩ := List.mem_flatMap.1 hm; h.madeBy D (List.mem_filter.1 hm).1
theorem payee (D : Duty c E P) {y k} (a : payee E w y = some k) : P k := by
  cases y <;> (unfold LedgerRules.payee at a; dsimp only at a; split at a <;> cases a)
  · exact D.pk _
  · exact D.knows _ _ h.K ‹_›
theorem helpers {is : List Nat} {ks} (a : is.mapM w.pack? = some ks) :
    ClPacks P (ks.map (·.pack)) ∧ ClFacts P ((ks.flatMap (·.tab)).map (·.1)) := by
  refine ⟨List.forall_mem_map.2 fun k hk => (h.packs k (mapM_pack a k hk)).1, List.forall_mem_map.2 fun y hy => ?_⟩
  obtain ⟨k, hk, hy⟩ := List.mem_flatMap.1 hy
  exact (h.packs k (mapM_pack a k hk)).2 _ (List.mem_map_of_mem hy)
end Clean

/-- facts entered by clean honest steps, or by a writer who knows clean words only, are clean -/
theorem runSteps_clean (D : Duty c E P) {Kn held} : ∀ {st : Steps c} {tab tb : Tab c},
    (ClSteps P st ∨ ∃ k, Kn = some k ∧ ∀ x ∈ k, P x) → runSteps E w Kn held tab st = some tb →
    ClFacts P (tab.map (·.1)) → ClFacts P (tb.map (·.1))
  | [], tab, tb, _, h, g => by cases h; exact g
  | .own f x :: r, tab, tb, s, h, g => by
    rw [runSteps] at h
    replace h := bind_some h; obtain ⟨_, a, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    refine runSteps_clean D (s.imp_left fun s y hy => s y (List.mem_cons_of_mem _ hy)) h (List.forall_mem_cons.2 ⟨?_, g⟩)
    rcases s with s | ⟨k, rfl, s⟩
    · exact s _ List.mem_cons_self
    · have a := guard_some.1 a
      rw [Option.all_some, Bool.and_eq_true] at a
      exact fun y hy => D.knows _ y s (can_iff.1 a.2 y hy)
  | .via op ps :: r, tab, tb, s, h, g => by
    rw [runSteps] at h
    replace h := bind_some h; obtain ⟨_, a, h⟩ := h
    replace h := bind_some h; obtain ⟨prem, hp, h⟩ := h
    replace h := bind_some h; obtain ⟨⟨f, x⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, po, h⟩ := h
    refine runSteps_clean D (s.imp_left fun s y hy => s y (List.mem_cons_of_mem _ hy)) h (List.forall_mem_cons.2 ⟨?_, g⟩)
    refine D.post op ps f ?_ (restrict_fst hp ▸ List.forall_mem_map.2 fun y hy => g _ (List.mem_map_of_mem (restrict_sub hp y hy)))
      (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (guard_some.1 po)).1)
    rcases s with s | ⟨k, rfl, s⟩
    · exact s _ List.mem_cons_self
    · exact fun y hy => D.knows _ y s (can_iff.1 (Bool.and_eq_true_iff.1 (guard_some.1 a)).1 y hy)

theorem Clean.claims (D : Duty c E P) {k : c.Pack} {tb cl : Tab c} (a : (c.docPack k).Cl P)
    (re : restrict tb (c.claims k).1 = some cl) : (c.docPack k).Cl P ∧ ClFacts P (cl.map (·.1)) :=
  ⟨a, restrict_fst re ▸ D.claims k a⟩

theorem Duty.rel (D : Duty c E P) (t) : (relW E t).Cl P := cl_w.2 (D.memo ..)

theorem Clean.block (h : Clean P w) (D : Duty c E P) {tip b tab held packs hon} (g : (c.docBlk b).Cl P) :
    Clean P (addBlock E w tip b tab held packs hon) := by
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
    exact h.madeBy D hm
  have h4 : Clean P w4 := { h with nodes := all_app h.nodes (all_one hn), inbox := all_app h.inbox hm }
  refine h4.emit _ (cl_cons.2 ⟨cl_n, cl_cons.2 ⟨cl_list.2 fun d hd => ?_, cl_cons.2 ⟨g, cl_cons.2 ⟨h4.owed D _, cl_nil⟩⟩⟩⟩)
  obtain ⟨_, _, e⟩ := List.mem_filterMap.1 hd
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
  exact D.rel _

theorem Clean.ite {b : Bool} (h : Clean P w) (g : Clean P v) : Clean P (if b then w else v) := by cases b <;> assumption

theorem Duty.device (D : Duty c E P) {p s d ss} (a : (c.docSReq s).Cl P) (e : device c E p s = some (d, ss)) : ClSigs P ss :=
  let ⟨_, p, q⟩ := device_some e; fun y hy => D.sign _ _ _ a p y ((q y).1 hy).1

theorem clean_plan (D : Duty c E P) (i : Clean P w) {p d tip q tape} (h : step E w (.plan p d tip q tape) = some v) :
    Clean P v := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, hc, h⟩ := h
  have no : ∀ k l, Clean P { w with plans := w.plans ++ [none], hkeys := k, refused := l } :=
    fun _ _ => { i with plans := some_snoc i.plans nofun }
  dsimp only at h
  split at h
  · cases h; exact (no _ _).emit _ cl_nil
  rename_i ins hi
  split at h
  · cases h; exact (no _ _).emit _ cl_nil
  rename_i pl pt dk hp
  obtain ⟨a, b, e⟩ := D.part _ _ _ _ _ _ (i.disk D p d).1 (i.node hn) ⟨List.forall_mem_map.2 fun y hy => by
      obtain ⟨z, _, b⟩ := mapM_mem hi y hy
      obtain ⟨m, b', rfl⟩ := Option.map_eq_some_iff.1 b
      exact Clean.note (by exact { i with }) D (Option.filter_eq_some_iff.1 b').1, fun o hy => by
      obtain ⟨z, _, b⟩ := mapM_mem ho o hy
      obtain ⟨m, b', rfl⟩ := Option.map_eq_some_iff.1 b
      exact ⟨i.payee D b', by dsimp only; split; exact D.coin ..; exact D.nseed _⟩, i.payee D hc,
      List.forall_mem_map.2 fun _ _ => D.memo ..⟩ (fun _ => D.coin ..) hp
  generalize List.eraseDups (w.hkeys ++ _) = hks at h
  generalize hw : List.foldl _ _ (List.zipIdx _) = w1 at h
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns, hkeys := hks } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
  cases h
  refine Clean.emit ?_ _ cl_nil
  refine { i.save p e (i.disk D p d).2 with plans := some_snoc i.plans fun y hy => ?_ }
  cases hy; exact ⟨a, b, nofun, fun m hm => D.made _ 0 a m (List.mem_append_left _ (align_mem hm))⟩

theorem clean_prove (D : Duty c E P) (i : Clean P w) {r d tip fee depth help}
    (h : step E w (.prove r d tip fee depth help) = some v) : Clean P v := by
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
    obtain ⟨a, b, e⟩ := D.prove _ _ _ _ _ _ _ _ _ _ (i.disk D _ d).1 (i.node hn) px.plan px.sigs (i.helpers hh).1 pr
    exact { i.save x.p e (runSteps_clean D (.inl b) rs ((i.disk D _ d).2.app (i.helpers hh).2)) with
      packs := some_snoc i.packs fun k e => by cases e; exact Clean.claims D a re }

theorem clean_serve (D : Duty c E P) (i : Clean P w) {s d tip} (h : step E w (.serve s d tip) = some v) : Clean P v := by
  replace h := bind_some h; obtain ⟨⟨p, q⟩, hq, h⟩ := h
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  have hq := i.asks _ (List.mem_of_getElem? hq)
  dsimp only at h hq
  generalize ep : List.flatMap _ n.chain ++ _ ++ _ = pub at h
  have hp : ∀ x ∈ pub, P x := by
    subst ep
    refine all_app (all_app (fun x hx => ?_) fun x hx => ?_) (List.forall_mem_map.2 fun _ _ => D.coin ..)
    · obtain ⟨b, p, q⟩ := List.mem_flatMap.1 hx; exact i.node hn b p x q
    · obtain ⟨b, p, q⟩ := List.mem_flatMap.1 hx; exact hq b (Option.mem_toList.1 p) x q
  have g0 : ∀ st, ClFacts P (((runSteps E w (some pub) [] [] st).getD []).map (·.1)) := fun st => by
    cases e : runSteps E w (some pub) [] [] st with
    | none => nofun
    | some tb => exact runSteps_clean D (.inr ⟨_, rfl, hp⟩) e nofun
  generalize e : Option.getD (runSteps E w _ _ _ _) [] ++ List.flatMap _ _ = tb at h
  have gt : ClFacts P (tb.map (·.1)) := e ▸ (g0 _).app (List.forall_mem_map.2 fun y hy => by
    obtain ⟨_, _, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨_, _, hy⟩ := List.mem_filterMap.1 hy
    exact g0 _ _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hy)))
  cases h
  refine (Clean.save ?_ p (D.absorb _ _ _ _ (i.disk D p d).1 (i.node hn) gt) (gt.app (i.disk D p d).2)).emit _ cl_nil
  refine { i with packs := some_snoc i.packs fun k hk => ?_ }
  obtain ⟨k', a, hk⟩ := Option.bind_eq_some_iff.1 hk
  obtain ⟨cl, re, rfl⟩ := Option.map_eq_some_iff.1 hk
  cases q with
  | none => cases a
  | some q => exact Clean.claims D (D.serve _ q _ _ (i.node hn) (hq q rfl) a) re

theorem clean_reveal (D : Duty c E P) (i : Clean P w) {x} (h : step E w (.reveal x) = some v)
    (hb : ∀ p ∈ v.bad, P (E.seed p)) : Clean P v := by
  replace h := (ite_none h).2
  cases x with
  | pk a => cases h; exact i.emit _ (cl_w.2 (D.pk a))
  | pak a => cases h; exact Clean.emit (by exact { i with }) _ (D.pak a)
  | host a => cases h; exact Clean.emit (by exact { i with }) _ (D.host a)
  | seed p =>
    cases h
    refine Clean.emit (by exact { i with }) _ (cl_cons.2 ⟨cl_w.2 (hb p List.mem_cons_self), cl_map.2 fun m hm => ?_⟩)
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 hm)
    cases (ite_some e).2; exact i.inbox y hy
  | note j => cases h; exact i.emit _ (cl_getD fun _ => i.note D)
  | nseed k => cases h; exact i.emit _ (cl_w.2 (D.nseed k))
  | disk p d =>
    cases h
    exact Clean.emit (by exact { i with }) _ (cl_cons.2 ⟨(i.disk D p d).1, cl_map.2 fun y hy => (i.disk D p d).2 _ (List.mem_map_of_mem hy)⟩)
  | plan r =>
    cases h
    split
    · exact i.emit _ cl_n
    · have p := i.plan (Option.filter_eq_some_iff.1 ‹_›).1
      exact Clean.emit (by exact { i with }) _ (cl_cons.2 ⟨cl_n, cl_cons.2 ⟨p.plan, cl_cons.2 ⟨cl_sigs p.sigs, cl_nil⟩⟩⟩)

theorem step_clean (D : Duty c E P) (i : Clean P w) {m} (h : step E w m = some v) (hb : ∀ p ∈ v.bad, P (E.seed p)) :
    Clean P v := by
  cases m with
  | plan => exact clean_plan D i h
  | prove => exact clean_prove D i h
  | serve => exact clean_serve D i h
  | reveal => exact clean_reveal D i h hb
  | nop => cases h; exact i.emit _ cl_nil
  | part => cases (ite_none h).2; exact i.emit _ (cl_shown (cl_getD fun _ a => (i.plan a).part))
  | join r hon hos =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true, List.all_eq_true] at g
    have hh : ∀ a ∈ hos, (c.docPart a).Cl P := fun a ha => i.can D (g.1.2 a ha)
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
    suffices cp : (c.docPlan pl).Cl P by
      refine { i.plan hx with plan := cp, outs := fun m hm => ?_ }
      obtain ⟨z, a, b⟩ := List.mem_map.1 hm
      obtain ⟨m', rfl, rfl⟩ := Option.map_eq_some_iff.1 b
      exact D.close _ _ cp ((i.plan hx).outs m' a)
    refine D.join _ _ _ _ (i.plan hx).plan (all_app (fun a ha => ?_) hh) hj
    obtain ⟨j, _, e⟩ := mapM_mem hp a ha
    obtain ⟨z, e1, e2⟩ := Option.map_eq_some_iff.1 e
    exact e2 ▸ (i.plan e1).part
  | press r to =>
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
    have g := guard_some.1 g
    rw [Bool.and_eq_true] at g
    have s := i.can D g.1
    split at h <;> cases h
    · exact i.emit _ (cl_cons.2 ⟨s, cl_n⟩)
    · exact Clean.emit (by exact { i with }) _ (cl_cons.2 ⟨s, cl_sigs (D.device s ‹_›)⟩)
  | job r tip fee depth to =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    refine (Clean.ite (by exact { i with }) i).emit _ (cl_shown ?_)
    cases e : (w.plan? r).filter (·.closed) with
    | none => exact cl_cons.2 ⟨cl_n, cl_nil⟩
    | some x =>
      have px := i.plan (Option.filter_eq_some_iff.1 e).1
      exact cl_cons.2 ((D.job _ _ _ _ fee depth (i.node hn) px.plan px.sigs).imp id cl_sigs)
  | send j to =>
    cases ite_none' h
    generalize (if sees E to then [j] else []) ++ w.sent = l
    have i1 : Clean P { w with sent := l } := { i with }
    split
    · exact i1.emit _ (cl_shown cl_n)
    · exact (Clean.ite (by exact { i with }) i1).emit _ (cl_shown (cl_cons.2 ⟨cl_n, cl_cons.2 ⟨D.rel _,
        cl_cons.2 ⟨(i1.packs _ (pack?_mem ‹_›)).1, cl_cons.2 ⟨i1.owed D _, cl_nil⟩⟩⟩⟩))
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
      exact Clean.claims D (D.agg _ _ _ _ _ (i.node hn) (i.helpers hh).1 pr) re
  | ask a j d tip pol to =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    dsimp only at h
    generalize e : Option.bind (Option.filter _ _) _ = res at h
    have k : ∀ z, res = some z → (c.docAsk z.1).Cl P ∧ (c.docDisk z.2).Cl P := by
      intro z hz
      obtain ⟨m, p, q⟩ := Option.bind_eq_some_iff.1 (e.trans hz)
      refine D.ask _ _ _ (a, m) _ _ _ _ (i.disk D _ d).1 (i.node hn) (i.note D (Option.filter_eq_some_iff.1 p).1)
        (fun q' hq => ?_) q
      obtain ⟨_, _, hq⟩ := Option.bind_eq_some_iff.1 hq
      obtain ⟨y, hy, hq⟩ := Option.bind_eq_some_iff.1 hq
      exact i.asks y (List.mem_of_getElem? hy) _ hq
    cases h
    refine (Clean.save ?_ _ ?_ (i.disk D _ d).2).emit _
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
    · exact i.block D (D.mkBlk _ _ (i.node hn) (i.helpers ‹_›).1)
  | forge =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    exact i.block D (i.can D (guard_some.1 g))
  | offer =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨cl, e, h⟩ := h
    obtain ⟨tb', -, re⟩ := Option.bind_eq_some_iff.1 e
    have g := guard_some.1 g
    rw [Bool.and_eq_true] at g
    cases h
    refine Clean.emit ?_ _ (cl_cons.2 ⟨D.rel _, i.can D g.1⟩)
    refine { i with packs := some_snoc i.packs fun k e => ?_ }
    cases e; exact Clean.claims D (i.can D g.1) re
  | deliver =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true] at g
    have k := i.can D g.1.1
    obtain ⟨ns, e⟩ := nameChg_eq w [sv ‹c.Note›]
    rw [e] at h
    cases h
    exact Clean.emit (by exact { i with inbox := all_app i.inbox (all_one k), got := all_app i.got (all_one k) }) _ k
  | credit a j d tip =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    cases h
    refine ((Clean.ite (by exact { i with }) i).save _ ?_ (i.disk D _ d).2).emit _ (cl_ite cl_n cl_nil)
    generalize e : Option.filter _ _ = o
    cases o with
    | none => exact (i.disk D _ d).1
    | some m =>
      refine D.accept _ _ _ _ (a, m) (i.disk D _ d).1 (i.node hn) (List.forall_mem_map.2 fun y hy => ?_)
        (i.note D (Option.filter_eq_some_iff.1 e).1)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact i.inbox z (List.mem_filter.1 hz).1

theorem clean_from (D : Duty c E P) (hb : ∀ p ∈ v.bad, P (E.seed p)) :
    ∀ {ms : List (Move c)} {w G}, Inv E w G → Clean P w → run E w ms = some v → Clean P v
  | [], _, _, _, i, h => by cases h; exact i
  | _ :: _, _, _, j, i, h => by
    obtain ⟨u, a, b⟩ := run_cons h
    have s := (step_ok j a).inv
    exact clean_from D hb s (step_clean D i a fun p hp => hb p ((run_ok s b).1.le.bad.subset hp)) b

/-- every word of the coalition, and of every record of the run, meets P -/
theorem run_clean (D : Duty c E P) {ms : List (Move c)} (h : run E (World.start c) ms = some w)
    (hb : ∀ p ∈ w.bad, P (E.seed p)) : Clean P w :=
  clean_from D hb inv_start ⟨nofun, all_one nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩ h

end LedgerRules
