import LedgerRules.LiveDuty
import LedgerRules.LiveBorn
import LedgerRules.LiveLaw
/-! Game deleg, the clauses of prune on what a pruned node can write, and lemmas on wire order. No hash property is used. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {G : W → Prop} {E : Env W} {mde : Mode}
  {w : World (core o P Hs low)} {Gh : Ghost (core o P Hs low)}

theorem can_dq {K} {d : Doc W} : can E K d = true ↔ DQ (E.knows K · = true) d := can_iff
theorem can_gen {K} {d : Doc W} (h : ∀ K', K = K' → DQ (E.knows K' · = true) d) : can E K d = true := can_dq.2 (h _ rfl)
theorem R_vnil {Au x ls v} (h : (R o P Hs Au (.v x) (.v ls v)).isSome = true) : R o P Hs Au (.v x) (.v ls v) = some [] := by
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨_, _, q⟩ := Option.bind_eq_some_iff.1 e
  rw [e, ← Option.some.inj (ite_some q).2]
theorem part_key {p dk ch} {q : Req (Note W) W} {co pl y} (h : (core o P Hs low).part (ksOf o E p) dk ch q co = some (pl, y)) {pl' : Plan W}
    (j : pl' = pl ∨ ∃ l ord, (core o P Hs low).join pl l ord = some pl') {i} (k : pl'.Key i) : ∃ y ∈ q.ins, y.1.2 = i := by
  obtain ⟨d, e, c, _, jn⟩ := part_inv h
  obtain ⟨y, m, s, rfl⟩ : ∃ y, some y ∈ d.acts ∧ y.1.sp = true ∧ y.2.2.2.1 = i := by
    rcases j with rfl | ⟨l, od, j⟩
    · exact close_key c k
    · obtain ⟨x, c, rfl⟩ := Option.map_eq_some_iff.1 (ite_some (jn l od ▸ j)).2
      exact close_key c k
  obtain ⟨t, mt, _, _, e⟩ := draft_key e m s
  exact ⟨t, mt, e.symm⟩
theorem plan_key (i : Inv E w Gh) {r x} (h : w.plan? r = some x) {j} (k : Plan.Key x.plan j) : ∃ y ∈ x.req.ins, y.1.2 = j := by
  obtain ⟨b, mb, _, ok⟩ := i.plan r x h
  obtain ⟨n, _, _, _, _, pt⟩ := (i.born b mb).made
  rw [ok.same.2.2.1]
  refine part_key pt ?_ k
  cases c : x.closed
  · exact .inl (by rw [← ok.opn c])
  · exact let ⟨_, _, _, e, _⟩ := ok.join c; .inr ⟨_, _, e⟩
section
variable (k : Knows o E G) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) (i : Inv E w Gh) (cl : Clean G w)
include k pl vp hP law i cl
/-- V is proved from the job and the chain, before or after the press; S from the plan alone -/
theorem delegable {t : Nat} {n} (hn : w.nodes[t]? = some n) (early) : undelegable E w early false n = false := by
  refine any_eq_false.2 fun ⟨x, r⟩ m => ?_
  have h := mem_planL.1 m
  have gp : DQ G (dPlan x.plan) := (cl.plan h).plan
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, not_or, Bool.not_eq_false, Bool.not_eq_true]
  refine fun _ => ⟨can_dq.2 (jobQ (low := low) (ss := []) (k.cl _) pl vp
    (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q))) fun j q => ?_), ?_⟩
  · obtain ⟨y, my, rfl⟩ := plan_key i h q
    exact k.mem _ _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, .tail _ (.head _)⟩))) (k.keys _ _).2.2.1
  · refine (Option.any_eq_false _ _).2 fun z e0 => any_eq_false.2 fun s ms => ?_
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨an, ws, ea, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
    obtain ⟨v, mv, j, r, mo, rfl | rfl⟩ := st s ms <;> simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
    · refine .inr ⟨can_gen fun K hK => ?_, (Option.any_eq_true _ _).2 ⟨[], R_vnil r, rfl⟩⟩
      have c := k.cl K
      have a := archQ (o := o) (P := P) (Hs := Hs) fun b m => k.dq (K := K) (cl.node hn b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, m, q⟩))
      have jb := k.dq (K := K) (jobQ (low := low) (ss := []) (ks := ksOf o E x.p) (ch := n.chain) (f := x.req.cap) (d := 0) k.good pl vp gp fun j _ => (k.keys x.p j).2.2.1)
        fun x q => hK ▸ mem_append_left _ (mem_append_left _ q)
      exact vwQ c pl vp hw mv ((dq_job c).1 (dq_dl.1 jb (.own (.v _) (.v [] v.1)) (by erw [e]; exact mo))).2 ((archOk hP law _).ancQ c pl a.1 a.2 _ _ ea)
        (fun _ _ _ f => (archOk hP law _).findQ c a.1 f) fun q b => pl.build c (a.2.take _) (fun p m _ => q p m) b
    · exact .inl ⟨trivial, can_dq.2 (((wits_mem hw v mv).2.2.2 (k.cl _) vp (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ q))).1 nofun)⟩
theorem no_deleg : win mde E w .deleg = false := win_false fun _ _ hn => delegable k pl vp hP law i cl hn false
end
/-- prune: a block is its packs -/
theorem prune_can (k : Knows o E G) (cl : Clean G w) (K ch) : can E K ((core o P Hs low).docBlk ((core o P Hs low).mkBlk ch [])) = true ∧
    ∀ y ∈ w.packL, can E (K ++ ((core o P Hs low).docPack y.1.pack).words)
      ((core o P Hs low).docBlk ((core o P Hs low).mkBlk ch [y.1.pack])) = true :=
  ⟨can_dq.2 (dq_dl.2 fun _ q => nomatch mem_sortOn.1 q), fun _ m => can_dq.2 (dq_dl.2 fun _ q => by
    rw [mem_singleton.1 (mem_sortOn.1 q)]; exact k.dq (cl.packs _ (pack?_mem (mem_packL.1 m))).1 (subset_append_right ..))⟩

/-! Wire order. -/
section
variable {lt : W → W → Bool} (h : StrictTotal lt)
include h
theorem dcmp_swap (a b : Doc W) : Doc.cmp lt b a = (Doc.cmp lt a b).swap := by
  induction a generalizing b <;> cases b <;> simp only [Doc.cmp, Ordering.swap_then, Int.compare_swap, Ordering.swap_lt, Ordering.swap_gt, Ordering.swap_eq, *]
  next a b =>
    have := h.2.1 a b a; have := h.1 a
    cases p : lt a b <;> cases q : lt b a <;> simp_all
theorem dcmp_eq {a b : Doc W} (e : Doc.cmp lt a b = .eq) : a = b := by
  induction a generalizing b <;> cases b <;> simp only [Doc.cmp, Ordering.then_eq_eq, Int.compare_eq_eq, reduceCtorEq] at e
  · next a b => have := h.2.2 a b; cases p : lt a b <;> cases q : lt b a <;> simp_all
  · rw [e]
  · rfl
  · next i j _ _ => rw [i e.1, j e.2]
  · next i _ => rw [i e]
theorem dcmp_trans {a b c : Doc W} (x : Doc.cmp lt a b = .lt) (y : Doc.cmp lt b c = .lt) : Doc.cmp lt a c = .lt := by
  induction a generalizing b c <;> cases b <;> cases c <;>
    simp only [Doc.cmp, Ordering.then_eq_lt, Int.compare_eq_lt, reduceCtorEq] at x y ⊢
  · next a b c => have := h.2.1 a b c; cases p : lt a b <;> cases q : lt b c <;> cases r : lt b a <;> cases s : lt c b <;> simp_all
  · omega
  · next i j _ _ _ _ =>
    rcases x with x | ⟨x, x'⟩ <;> rcases y with y | ⟨y, y'⟩
    · exact .inl (i x y)
    · exact .inl (dcmp_eq h y ▸ x)
    · exact .inl (dcmp_eq h x ▸ y)
    · exact .inr ⟨dcmp_eq h y ▸ x, j x' y'⟩
  · next i _ _ => exact i x y
theorem rising_sortOn {α} (f : α → Doc W) (l : List α) : (Doc.list ((Doc.sortOn lt f l).map f)).rising lt = true := by
  have : (Doc.sortOn lt f l).Pairwise fun a b => (Doc.cmp lt (f a) (f b) != .gt) = true := by
    refine pairwise_mergeSort (fun a b c x y => ?_) (fun a b => ?_) l
    · cases p : Doc.cmp lt (f a) (f b) <;> cases q : Doc.cmp lt (f b) (f c) <;> simp only [p, q, reduceCtorEq, bne_self_eq_false] at x y
      · rw [dcmp_trans h p q]; rfl
      · rw [← dcmp_eq h q, p]; rfl
      · rw [dcmp_eq h p, q]; rfl
      · rw [dcmp_eq h p, q]; rfl
    · rw [dcmp_swap h (f a)]; cases Doc.cmp lt (f a) (f b) <;> rfl
  generalize Doc.sortOn lt f l = s at this
  induction s with
  | nil => rfl
  | cons a r ih => cases r with
    | nil => rfl
    | cons b r => exact Bool.and_eq_true_iff.2 ⟨(pairwise_cons.1 this).1 b (.head _), ih (pairwise_cons.1 this).2⟩
end
variable {lt : W → W → Bool}
@[simp] theorem so_list {l : List (Doc W)} : (Doc.list l).sorted lt = true ↔ ∀ d ∈ l, d.sorted lt = true := by
  induction l <;> simp [Doc.list, Doc.sorted, *]
@[simp] theorem so_ws {l : List W} : (Doc.ws l).sorted lt = true := by simp [Doc.ws, Doc.sorted]
@[simp] theorem so_dl {α} {f : α → Doc W} {l} : (dl f l).sorted lt = true ↔ ∀ a ∈ l, (f a).sorted lt = true := by
  rw [dl, so_list, forall_mem_map]
@[simp] theorem so_note {n : Note W} : (dNote n).sorted lt = true := by simp [dNote, dn, Doc.sorted]
@[simp] theorem so_row {n : Row W U Bool} : (dRow n).sorted lt = true := by simp [dRow, dPath, dn, db, Doc.sorted]
@[simp] theorem so_link {n : Link W U Bool} : (dLink n).sorted lt = true := by simp [dLink, dn, db, Doc.sorted]
@[simp] theorem so_hd {n : Hd W} : (dHd n).sorted lt = true := by simp [dHd, dn, Doc.sorted]
@[simp] theorem so_act {n : Act W} : (dAct n).sorted lt = true := by simp [dAct, db, Doc.sorted]
theorem so_req {n : SReq W} : (dSReq n).sorted lt = true := by simp [dSReq, dCell, dn, db, Doc.sorted]
theorem so_plan {n : Plan W} : (dPlan n).sorted lt = true := by simp [dPlan, dDraft, dHX, so_req, dn, db, Doc.sorted]
theorem so_job {x v} : (dJob o x v).sorted lt = true := by simp [dJob, dFact, dVW, dPos, dPath, Doc.tup, dn, db, Doc.sorted]
theorem so_pack {k : Pack W} (h : (Doc.list (k.map dEnt)).rising lt = true) : (dPack k).sorted lt = true := by
  exact Bool.and_eq_true_iff.2 ⟨h, so_dl.2 fun _ _ => by simp [dEnt, dBody, dn, Doc.sorted]⟩
theorem ordOf (h : StrictTotal o.lt) : Gap.Ord o.lt := ⟨h.1, h.2.1, fun a b n => (h.2.2 a b).resolve_left n⟩
variable {two : Bool} {R : Nat}
theorem run_wf (k : Knows o E G) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) {ms}
    (r : LedgerRules.run E (World.start (core o P Hs low)) ms = some w) : Clean G w := run_clean (k.duty pl vp hP law) r fun p _ => k.atom.1 p
theorem meets_deleg (hP : P.Ok) (hl : two = true → P.lag = 0) (hv : P.vt = .empty) :
    MeetsK (design P two R) mde .deleg fun _ _ _ _ _ => [] := fun _ _ o _ _ e k _ _ r _ =>
  have law := hGap_sound o two hP R (ordOf e.ord) e.num hl
  have cl := run_wf k (hGap_pub two R) (virtPub_empty hv) hP law r
  no_deleg k (hGap_pub two R) (virtPub_empty hv) hP law (run_inv r) cl
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.meets_deleg
