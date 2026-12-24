import LedgerRules.PlainRunWords
import LedgerRules.AdmissibilityClause
/-! One step of the core read back: nodes, packs with their release words, approvals, hostile notes and keys. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion
open LedgerRules.ChainCircuits
inductive BK | blk | snd | pln | prs
inductive Big {α} : BK → Doc α → Prop
  | pln {t r o} : Big .pln (.cons (.n t) (.cons r (.cons (.set o) .nil)))
  | prs {a b o} : Big .prs (.cons (.cons a b) (.set o))
  | blk {t r b o} : Big .blk (.cons (.n t) (.cons r (.cons b (.cons (.set o) .nil))))
  | snd {r b t k u} : Big .snd (.cons r (.cons (.n b) (.cons (.w t) (.cons (.set k) u))))
theorem DL.big {α β} {R : α → β → Prop} {d d' x} (h : DL R d d') (e : Big x d) : Big x d' := by
  cases e with
  | pln => match h with | .cons (.n _) (.cons _ (.cons (.set ..) .nil)) => exact .pln
  | prs => match h with | .cons (.cons ..) (.set ..) => exact .prs
  | blk => match h with | .cons (.n _) (.cons _ (.cons _ (.cons (.set ..) .nil))) => exact .blk
  | snd => match h with | .cons _ (.cons (.n _) (.cons (.w _) (.cons (.set ..) _))) => exact .snd
/-- no stranger, helper, hostile press or plan file -/
def calmE : Ev → Bool | .agg .. | .pressX _ | .reveal (.plan _) => false | .prove _ _ _ _ _ _ h _ => h.isEmpty | _ => true
def offE (u : Nat) : Ev → Bool | .offer v _ => v == u | _ => false
def quietE : Ev → Bool | .offer .. => false | .block _ _ _ _ _ hon ok => hon && !ok | _ => true
/-- the arguments whose approvals a step hands on -/
def srcE {α} : Ev → List α → List α | .agg _ _ _ op .., hs => if op == .merge then hs else hs.take 1 | _, hs => hs
theorem srcE_sub {α} {e} {hs : List α} : srcE e hs ⊆ hs := by unfold srcE; split; split; exact fun _ => id; exact List.take_subset ..; exact fun _ => id
theorem oksIn_sub {W} [DecidableEq W] {c : Core W} {k : c.Pack} {l} : oksIn k l ⊆ l := List.filter_sublist.subset
theorem src_sub {W} [DecidableEq W] {c : Core W} {k : c.Pack} {e} {hs : List (PackRec c)} : oksIn k ((srcE e hs).flatMap (·.oks)) ⊆ hs.flatMap (·.oks) :=
  fun _ m => let ⟨y, a, b⟩ := List.mem_flatMap.1 (oksIn_sub m); List.mem_flatMap.2 ⟨y, srcE_sub a, b⟩
def wds {W} (l : List (Payee W)) : List W := l.filterMap fun | .word x => some x | _ => none
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low ar} (E : Env W) (w v : World (coreAt o P Hs low ar))
local notation "cK" => coreAt o P Hs low ar
def gotOf : Move cK → List (cK).Note | .deliver _ n _ => [n] | _ => []
def keysOf (m : Move cK) : List W := if mtag m = 0 then m.input.words.filter fun k => (acctOf cK E k).isNone else []
structure Fresh (e : Ev) (k : PackRec cK) : Prop where
  srt : ∃ l, k.pack = Doc.sortOn o.lt (kS o P) l
  rel : k.rel = w.t ∨ ∃ y, some y ∈ w.packs ∧ y.rel = k.rel ∧ y.pack = k.pack
  oks : ∃ hs : List (PackRec cK), (argsE e).mapM w.pack? = some hs ∧ (k.oks = oksIn (c := cK) k.pack ((srcE e hs).flatMap (·.oks)) ∨ (∀ C i, pubE C i e = false) ∧
    ∃ r x y, w.plan? r = some x ∧ x.txid.isSome = true ∧ k.oks = approval x ++ hs.flatMap (·.oks) ∧ k.pack = [y] ∧ y.1.toHd = x.plan.q.hd)
  src : (∃ y, k.pack = [y] ∧ k.hon = true ∧ ∀ C i, pubE C i e = false) ∨ ∃ n ∈ w.nodes, ∃ op l st, ∃ hs : List (PackRec cK), (argsE e).mapM w.pack? = some hs ∧
    agg o P (ar n.chain) op (hs.map (·.pack)) = some (l, st) ∧ k.pack = Doc.sortOn o.lt (kS o P) l ∧ k.hon = hs.all (·.hon) ∧
    ∃ a b c d f g, e = .agg a b c d f g
/-- the bag of notes owed for the bodies k -/
def Owes (k : Pack W) (u : Doc W) : Prop := ∃ ns : List (Note W), u = .list (ns.map dNote) ∧ ∀ m ∈ ns, ∃ y ∈ k, m ∈ madeBy w ((cK).head y.1)
def hostE : Ev → Bool | .pressX _ => true | .absorb _ _ _ h => !h | _ => false
inductive Ec : Move cK → Ev → Doc W → Prop
  | none {m e d} : hostE e = false → mtag m ≠ 1 → mtag m ≠ 2 → Ec m e d
  | press {p s r} : Ec (.pressX p s) (.pressX p) (.cons (dSReq s) r)
  | answer {t k i st fs a b j} : Ec (.answer t k i st fs) (.absorb a b j false) (dl dFact fs)
def ids (b : Pack W) : List W := b.map (·.1.m o P)
/-- block b above tip, checked against approvals oks and proofs tab -/
def Acc (tip : Nat) (b : Blk W) (oks : List W) (tab : Tab cK) (n : Node cK) (s : St W (Hs.S W)) : Prop :=
  w.nodes[tip]? = some n ∧ coinsOk (c := cK) oks (b.flatten.map (·.1)) = true ∧ apply o P Hs n.st b = .ok s ∧
  (restrict tab (b.flatMap (Pack.facts o P))).isSome = true ∧ extOk w n ((b.flatten.map (·.1)).map (cK).head) = true
def Grown (b : Blk W) (n : Node cK) (s : St W (Hs.S W)) : Prop := (∃ x, v.nodes = w.nodes ++ [x] ∧ (x.chain = b :: n.chain ∧ x.path = w.nodes.length :: n.path) ∧ x.st = s ∧
  x.exec.map (·.head) = n.exec.map (·.head) ++ b.flatten.map fun y => (cK).head y.1) ∧ v.KC = ids (o := o) (P := P) b.flatten ++ w.KC ∧ v.packs = w.packs
inductive Kc : Move cK → Doc W → Prop
  | same {m d} : v.KC = w.KC → ¬ Big .pln d → ¬ Big .prs d → Kc m d
  | press {p s D ss} : device cK E p s = some (D, ss) → (p, D) ∈ v.presses → v.KC = (if coinOwner D.ext.coin == p then [D.txid] else []) ++ w.KC →
      Kc (.pressX p s) (.cons (dSReq s) (docSigs ss))
  | plan {r y} : w.plan? r = some y → y.closed = true → v.KC = approval y ++ w.KC →
      Kc (.reveal (.plan r)) (.list [.n (if y.txid.isSome then 1 else 0), dPlan y.plan, docSigs y.sigs])
inductive Cs : Move cK → Ev → Doc W → Prop
  | other {m e d} (k) : v.nodes = w.nodes → Kc E w v m d → (v.packs = w.packs ∨ v.packs = w.packs ++ [k]) →
      (∀ y, k = some y → Fresh w e y) → ¬ Big .blk d ∧ ¬ Big .snd d → mtag m ≠ 3 → mtag m ≠ 4 → quietE e = true →
      (∀ i, pubE E.roles i e = true → v.packs[i]? = some k) → Ec m e d → Cs m e d
  | send {i to k r u} : w.pack? i = some k → v.nodes = w.nodes → v.packs = w.packs →
      v.KC = (ids (o := o) (P := P) k.pack).filter k.oks.contains ++ w.KC → Owes w k.pack u → Cs (.send i to) (.send i to)
        (.cons (rl r) (.list [.n (if coinsOk (c := cK) k.oks (List.map (·.1) k.pack) then 1 else 0), relW E k.rel, dPack k.pack, .set u]))
  | mine {tip vs ep fm u n s tab oks} {ks : List (PackRec cK)} : vs.mapM w.pack? = some ks → Acc w tip (Doc.sortOn o.lt (kP o P) (ks.map (·.pack))) oks tab n s →
      Grown w v (Doc.sortOn o.lt (kP o P) (ks.map (·.pack))) n s → Owes v (List.flatten (Doc.sortOn o.lt (kP o P) (ks.map (·.pack)))) u → Cs (.mine tip vs) (.block w.nodes.length tip ep vs fm true true)
        (.list [.n tip, .list (ks.map fun k => relW E k.rel), dBlk (Doc.sortOn o.lt (kP o P) (ks.map (·.pack))), .set u])
  | forge {tip b st ep fm u n s tab} : runSteps E w (some w.K) w.KS w.KF st = some tab → Acc w tip b w.KC tab n s → Grown w v b n s →
      Owes v (List.flatten b) u → Cs (.forge tip b st) (.block w.nodes.length tip ep [] fm false true) (.list [.n tip, .nil, dBlk b, .set u])
  | fail {tip b st ep tab} : runSteps E w (some w.K) w.KS w.KF st = some tab → (∀ n s, ¬ Acc w tip b w.KC tab n s) →
      v.nodes = w.nodes → v.KC = w.KC → v.packs = w.packs → Cs (.forge tip b st) (.block 0 tip ep [] [] false false) (.list [.n tip, dBlk b])
  | offer {y : PackRec cK} {st l} : v.nodes = w.nodes → v.KC = w.KC → v.packs = w.packs ++ [some y] → y.rel = w.t → y.oks = oksIn (c := cK) y.pack w.KC →
      Cs (.offer y.pack st) (.offer w.packs.length l) (.cons (relW E w.t) (dPack y.pack))
structure Nx (m : Move cK) : Prop where
  cs : ∃ e d, v.ev = e :: w.ev ∧ v.view = d :: w.view ∧ Cs E w v m e d
  t : v.t = w.t + 1 := by rfl
  got : v.got = w.got ++ gotOf m := by exact (List.append_nil _).symm
  hkeys : v.hkeys = (w.hkeys ++ keysOf E m).eraseDups ∨ keysOf E m = [] ∧ v.hkeys = w.hkeys := by exact .inr ⟨rfl, rfl⟩
  inbox : ∀ y ∈ v.inbox, y ∈ w.inbox ∨ can E w.K (dNote y.2.1) = true ∨ ∃ n ∈ v.nodes, ∃ x ∈ n.exec, y.2.1 ∈ madeBy v x.head := by exact fun _ => .inl
variable {E w v}
theorem mem_oksIn {k : Pack W} {l i} : i ∈ oksIn (c := cK) k l ↔ i ∈ l ∧ i ∈ ids (o := o) (P := P) k := by
  refine List.mem_filter.trans (and_congr_right' ?_); erw [List.any_map]; simp only [List.any_eq_true, ids, List.mem_map]
  exact exists_congr fun _ => and_congr_right' beq_iff_eq
theorem owes (u : World cK) (e : u.plans = w.plans) (k : Pack W) : Owes w k (.list ((owed E u (k.map (·.1))).map dNote)) := ⟨_, rfl, fun _ hm =>
  let ⟨_, p, hm⟩ := List.mem_flatMap.1 hm; let ⟨y, p, q⟩ := List.mem_map.1 p
  ⟨y, p, by have := (List.mem_filter.1 hm).1; unfold madeBy plansOf World.planL at this ⊢; rwa [e, ← q] at this⟩⟩
theorem Cs.quiet {m e d} (b : ∀ x, ¬ Big x d) (a : v.nodes = w.nodes := by rfl) (k : v.KC = w.KC := by rfl)
    (p : v.packs = w.packs := by rfl) (t : mtag m ≠ 3 ∧ mtag m ≠ 4 := by exact ⟨nofun, nofun⟩) (q : quietE e = true := by rfl)
    (u : ∀ i, pubE E.roles i e = true → v.packs[i]? = some none := by exact nofun) (ec : Ec m e d := by exact .none rfl nofun nofun) : Cs E w v m e d :=
  .other none a (.same k (b _) (b _)) (.inl p) nofun ⟨b _, b _⟩ t.1 t.2 q u ec
theorem Cs.made {m e k} (f : ∀ y, k = some y → Fresh w e y) (u : ∀ i, pubE E.roles i e = true → v.packs[i]? = some k) (p : v.packs = w.packs ++ [k])
    (a : v.nodes = w.nodes ∧ v.KC = w.KC ∧ mtag m = 0 ∧ quietE e = true ∧ hostE e = false := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) : Cs E w v m e .nil :=
  .other k a.1 (.same a.2.1 nofun nofun) (.inr p) f ⟨nofun, nofun⟩ (by simp [a]) (by simp [a]) a.2.2.2.1 u (.none a.2.2.2.2 (by simp [a]) (by simp [a]))
theorem big_shown {to} {d : Doc W} (h : ∀ b t u, d ≠ .cons (.n b) (.cons (.w t) u)) (g : ∀ s, d ≠ .set s) (x) : ¬ Big x (shown E to d) := by
  unfold shown; split
  · cases List.filter _ to <;> intro q <;> cases q
    · exact h _ _ _ rfl
    · exact g _ rfl
    · exact h _ _ _ rfl
  · exact nofun
theorem block_cases {G} (i : Inv E w G) (tip b tab held packs hon) : let v := addBlock E w tip b tab held packs hon
    let oks := if hon then (packs.filterMap w.pack?).flatMap (·.oks) else w.KC
    (∃ ep, (∀ n s, ¬ Acc w tip b oks tab n s) ∧ v = w.emit (.block 0 tip ep packs [] hon false) (if hon then .n 0 else .list [.n tip, dBlk b])) ∨
    ∃ n s ep fm u, Acc w tip b oks tab n s ∧ Grown w v b n s ∧ v.ev = .block w.nodes.length tip ep packs fm hon true :: w.ev ∧
      v.view = .list [.n tip, .list (packs.filterMap fun v => (w.pack? v).map fun k => relW E k.rel), dBlk b, .set u] :: w.view ∧
      v.t = w.t + 1 ∧ v.got = w.got ∧ v.hkeys = w.hkeys ∧ Owes v (List.flatten b) u ∧
      ∀ y ∈ v.inbox, y ∈ w.inbox ∨ can E w.K (dNote y.2.1) = true ∨ ∃ n ∈ v.nodes, ∃ x ∈ n.exec, y.2.1 ∈ madeBy v x.head := by
  intro v oks
  unfold v addBlock
  split
  · next x =>
    refine .inl ⟨_, fun n s ⟨a1, a2, a3, a4, a5⟩ => ?_, rfl⟩
    obtain ⟨tb, a4⟩ := Option.isSome_iff_exists.1 a4
    have : (extend E w tip b tab held).isSome = true := some_bind n a1 (some_bind (s, _, []) (congrArg (Option.map _ ∘ Except.toOption) a3)
      (some_bind tb a4 (some_bind () (guard_some.2 a5) rfl)))
    erw [a2] at x; exact nomatch this.symm.trans (congrArg Option.isSome x)
  rename_i n tb ss x
  obtain ⟨co, x⟩ := ite_some x
  extract_lets id xs mail w1 w2 fm w3 w4
  obtain ⟨ns, e⟩ : ∃ ns, w1 = { w with names := ns } := chg_names w _
  clear_value w1
  subst e
  replace x := bind_some x; obtain ⟨n0, a, x⟩ := x
  replace x := bind_some x; obtain ⟨⟨st, fs, ss'⟩, ap, x⟩ := x
  replace x := bind_some x; obtain ⟨_, re, x⟩ := x
  replace x := bind_some x; obtain ⟨_, g, x⟩ := x
  cases x
  obtain ⟨s, ap0, e⟩ := Option.map_eq_some_iff.1 ap
  cases e
  refine .inr ⟨n0, _, _, _, _, ⟨a, co, ?_, congrArg Option.isSome re, guard_some.1 g⟩, ⟨⟨_, rfl, ⟨rfl, rfl⟩, rfl, ?_⟩, congrArg (· ++ w.KC) ?_, rfl⟩, rfl, rfl, rfl, rfl, rfl,
    owes w4 rfl _, fun y hy => (List.mem_append.1 hy).imp_right fun hy => .inr ?_⟩
  · exact (fun | .ok _, rfl => rfl : ∀ x : Except Ck _, x.toOption = some st → x = .ok st) _ ap0
  · simp only [List.map_append, List.map_map]; exact congrArg _ List.map_map
  · obtain ⟨ls, wc⟩ := i.node tip n0 a
    have := (List.getElem?_eq_some_iff.1 a).1
    simp only [xs, List.filter_append]
    rw [List.filter_eq_nil_iff.2 fun y m => by have := wc.node_le y m; simp only [beq_iff_eq]; omega, List.filter_eq_self.2 (by exact List.forall_mem_map.2 fun _ _ => beq_self_eq_true _),
      List.nil_append, List.map_map]
    exact List.map_map
  · obtain ⟨x, p, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨m, hm, hy⟩ := List.mem_filterMap.1 hy
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨_, List.mem_append_right _ (.head _), x, (List.mem_filter.1 p).1, hm⟩
theorem keys_wds {α β} {f : α → Option (W × β)} {g : α → Payee W} (h : ∀ x y, f x = some y → payee E w (g x) = some y.1) :
    ∀ {l : List α} {r : List (W × β)}, l.mapM f = some r → (r.map Prod.fst).filter (fun k => (acctOf cK E k).isNone) = (wds (l.map g)).filter fun k => (acctOf cK E k).isNone
  | [], _, e => by cases e; rfl
  | a :: l, _, e => by
    rw [List.mapM_cons] at e
    replace e := bind_some e; obtain ⟨y, p, e⟩ := e
    replace e := bind_some e; obtain ⟨r, q, e⟩ := e
    cases e
    have := h _ _ p; have ih := keys_wds h q
    simp only [wds, List.map_cons, List.filterMap_cons] at ih ⊢
    cases k : g a <;> rw [k] at this <;> obtain ⟨m, e⟩ := ite_some this <;> rw [← Option.some.inj e]
    · rw [List.filter_cons_of_neg, ih]
      simp only [acctOf, Option.isNone_iff_eq_none, List.find?_eq_none]; exact fun n => n _ (List.contains_iff_mem.1 m) (beq_self_eq_true _)
    · simp only [List.filter_cons, ih]
theorem words_wds : ∀ l : List (Payee W), (Doc.list (l.filterMap fun | .word x => some (.w x) | _ => none)).words = wds l
  | [] => rfl | .acct _ :: l => words_wds l | .word x :: l => congrArg (x :: ·) (words_wds l)
theorem nx_plan {p d tip q tape} (h : step E w (.plan p d tip q tape) = some v) : Nx E w v (.plan p d tip q tape) := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, hc, h⟩ := h
  have k : (outs.map Prod.fst ++ [chg]).filter (fun k => (acctOf cK E k).isNone) = keysOf E (.plan p d tip q tape : Move cK) := by
    have a := keys_wds (g := fun x => x.1.1) (fun x y e => by obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 e; exact a) ho
    have b := keys_wds (f := fun x => (payee E w x).map (·, ())) (g := id) (l := [q.chg]) (r := [(chg, ())])
      (fun x y e => by obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 e; exact a) (by simp [hc])
    refine Eq.trans ?_ (congrArg (List.filter _) (words_wds _)).symm
    rw [List.filter_append, a, wds, wds, List.filterMap_append, List.filter_append]
    exact congr (congrArg _ (by (conv => rhs; rw [← List.zipIdx_map_fst 0 q.outs, List.map_map]); rfl)) b
  dsimp only at h
  rw [k] at h
  split at h
  · cases h; exact { cs := ⟨_, _, rfl, rfl, .quiet nofun⟩, hkeys := .inl rfl }
  split at h
  · cases h; exact { cs := ⟨_, _, rfl, rfl, .quiet nofun⟩, hkeys := .inl rfl }
  generalize hk : List.eraseDups (w.hkeys ++ _) = hks at h
  generalize hw : List.foldl _ _ (List.zipIdx _) = w1 at h
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns, hkeys := hks } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
  cases h; exact { cs := ⟨_, _, rfl, rfl, .quiet nofun⟩, hkeys := .inl hk.symm }
end LedgerRules.Criterion
