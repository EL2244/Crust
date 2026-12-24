import LedgerRules.WordCoding
import LedgerRules.OrderEndsBytes
import LedgerRules.HistorySlotPrograms
import LedgerRules.QuadSlotFurtherDuties
/-! Typed closure and Exp.Hon with the concrete history slot; the all-ones word joins the small constants. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option exponentiation.threshold 300
namespace LedgerRules.ChainCircuits.TypedClosure.ConcreteSlotTyping
open List LedgerRules.Criterion.UnseenMerges LedgerRules.Law.MachineLibrary
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Q : W → Prop} {E : Env W} {two cv : Bool} {d0 m0 R : Nat}
def dQuadP (P : Par) (two cv : Bool) (d m R : Nat) (cap : Option Nat) : Design := fun W _ o => prof o (dQuadS P two cv d m R W o) cap
variable (c : Closed o P Q) (tp : Q (oneQuad (val o))) (hv : P.vt = .empty) (hP : P.Ok) (law : Sound o P (hQuad P two cv d0 m0 R))
include c tp
theorem seqQuadQ {ks} (h : AllQ Q ks) (i) : Q (seqQuad o ks i) := by
  rw [seqQuad, getD_eq_getElem?_getD]
  cases e : (zero o :: ks)[i]? with
  | none => exact tp
  | some y => exact (mem_cons.1 (mem_of_getElem? e)).elim (· ▸ c.zero) (h _)
theorem nodeQuadQ {ks} (h : AllQ Q ks) : ∀ l p, Q (nodeQuad o ks l p)
  | 0, p => by unfold nodeQuad; split; exact c.h4 (seqQuadQ c tp h _) (seqQuadQ c tp h _) (seqQuadQ c tp h _) (seqQuadQ c tp h _); exact c.zero
  | l+1, p => by unfold nodeQuad; split; exact c.h4 (nodeQuadQ h ..) (nodeQuadQ h ..) (nodeQuadQ h ..) (nodeQuadQ h ..); exact c.zero
theorem linkQuadQ {y w v l} (a : Q y) (h : AllQ Q l) : Q (linkQuad (val o) y w v (topQuad o (sortW o l))) :=
  have n := nodeQuadQ c tp (sortQ (o := o) h); c.H _ _ (by decide) (by simp [topQuad, four, aK]) ⟨a, nm_pk .., n .., n .., n .., n .., trivial⟩
theorem getD0Q {y : Option W} (h : AllQ Q y.toList) : Q (y.getD (zero o)) := by cases y; exact c.zero; exact h _ (.head _)
theorem stateY {vs s} (r : Run o P (hQuad P two cv d0 m0 R) vs s) (h : ViewQ Q vs) : AllQ Q ((hQuad P two cv d0 m0 R).doc s).words := by
    induction r with
    | nil => exact stQuadQ.2 (by simp [hQuad])
    | snoc _ _ e ih =>
      simp only [ViewQ, acts, flatMap_append, forall_mem_append, flatMap_cons, flatMap_nil, append_nil] at h
      obtain ⟨w, e1, rfl⟩ := stepQd_inv e
      obtain ⟨i3, b1, b2, b3, i1⟩ := stQuadQ.1 (ih h.1)
      obtain ⟨⟨a0, a1, a2⟩, _⟩ := winQ.1 (fileQ (K := 0) e1 h.2 (winQ.2 ⟨i3, i1⟩))
      have y := fun u v => forall_mem_singleton.2 (linkQuadQ (w := u) (v := v) c tp (getD0Q c tp b1) a0)
      refine stQuadQ.2 ⟨?_, ?_, ?_, ?_, by simp only [Win.roll]; split <;> simp⟩
      · simp only [Win.roll]; split <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> (repeat' split) <;> first | assumption | simp
      all_goals simp only [Ch.step]; (repeat' split) <;> first | assumption | exact y _ _
theorem ancY {a : Arch W ((hQuad P two cv d0 m0 R).S W)} (h : ArchOk o P (hQuad P two cv d0 m0 R) a) (lv : ∀ l ∈ a.leaves, AllQ Q l) (vw : ViewQ Q a.views) (n : Nat) : ∀ an, a.ancs[n]? = some an → AncQ Q an := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro an e
    obtain ⟨_, e1, ⟨sn, r, e2⟩, e3⟩ := h.spec.anc.opn n an e
    have k : ∀ w, w ∈ oldOf o P a.ancs n ∨ w ∈ spOf o P a.ancs n → Q w := fun w m =>
      let ⟨n', l, an', e', q⟩ := mem_sp h.spec.anc m; q ▸ c.word (ih n' l an' e')
    refine ⟨e1 ▸ c.root _ _ ?_, e2 ▸ getD0Q c tp (stQuadQ.1 (stateY c tp r (vw.take n))).2.2.2.1,
      e3 ▸ c.spW (c.root _ _ fun w m => k w (.inl m)) fun w m => k w (.inr m)⟩
    rw [map_take, h.root]; exact fun x m => forall_mem_map.2 (fun l m => c.root _ _ (lv l m)) x (mem_of_mem_take m)
include hv hP law
theorem ancsY {ch : List (Blk W)} (h : ClChain (c := dQuadS P two cv d0 m0 R W o) Q ch) : ∀ an ∈ (arch o P (hQuad P two cv d0 m0 R) ch).ancs, Q (an.word o P) := fun an m =>
  have k := archQ (o := o) (P := P) (Hs := hQuad P two cv d0 m0 R) fun b m => dq_dl.2 fun x u => dq_pack.2 fun y v => (dq_S.1 (dq_dl.1 (h b m) x u) y v).imp_left (·.2)
  have a := archOk hP law ch; c.word (ancY c tp a k.1 k.2 _ an (a.spec.anc.idx m))
variable (co : ∀ t i, Q (E.coin t i)) (me : ∀ t i, Q (E.memo t i)) (ns : ∀ k, Q (E.nseed k)) (sd : ∀ p, Q (E.seed p)) (ac : ∀ a ∈ E.accts, a.2 < 2 ^ 64)
include co me ns sd ac
theorem duty_S : LedgerRules.PlanInvariant.Duty (dQuadS P two cv d0 m0 R W o) E Q (PI Q) where
  coin := co
  memo := me
  nseed := ns
  pk a m := have k := keysY c (sd a.1) (ac a m); c.h2 (c.u (c.h2 k.1 k.2.1)) (c.h1 k.2.2.1)
  pak a m := have k := keysY c (sd a.1) (ac a m); dq_ws.2 (forall_mem_cons.2 ⟨c.h2 k.1 k.2.1, forall_mem_singleton.2 k.2.2.1⟩)
  host a m := dq_ws.2 (by simp only [forall_mem_cons]; exact let ⟨x, y, z, v⟩ := keysY c (sd a.1) (ac a m); ⟨x, y, z, v, nofun⟩)
  disk0 := dq_nil
  part p _ _ q _ _ _ _ r a k e0 := by
    obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨d, e1, e⟩ := Option.bind_eq_some_iff.1 e
    have k0 := keysY c (sd p) (j := 0) (by decide)
    have := c.draft hP e1 (k 0) ⟨k0.1, k0.2.2.2⟩ (fun y m => ⟨r.1 _ (mem_map_of_mem m), (keysY c (sd p) (ac _ (a y m))).2.1, ac _ (a y m)⟩) r.2.1 r.2.2.1 r.2.2.2
    exact ⟨⟨c.close hv hP e this.1 this.2, close_ip hP e this.2⟩, dq_nil, dq_nil⟩
  join _ _ _ _ h _ e0 := by
    obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 (ite_some e0).2
    obtain ⟨d, r, _⟩ := dq_plan.1 h.1; obtain ⟨a, b⟩ := dq_draft.1 d; have a := dq_hd.1 a
    have i := close_ip hP e h.2.1
    obtain ⟨d, r⟩ := dq_plan.1 (c.close hv hP e (dq_draft.2 ⟨dq_hd.2 ⟨a.1, a.2.1, (dq_hd.1 r.req.1).2.2⟩, b⟩) h.2.1); obtain ⟨a, b, e, _⟩ := dq_draft.1 d
    exact ⟨dq_plan.2 ⟨dq_draft.2 ⟨a, forall_mem_cons.2 ⟨c.zero, forall_mem_cons.2 ⟨r.2.1.1, (forall_mem_cons.1 (forall_mem_cons.1 b).2).2⟩⟩, e, nofun⟩, r⟩,
      ⟨Nat.zero_le _, i.1.2.1, nofun⟩, i.2⟩
  close _ _ _ h := h
  sreq _ _ h := (dq_plan.1 h.1).2.1
  sign p s z h e := by
    have g := all_eq_true.1 (ite_some e).1 _ (.tail _ (.head _))
    simp only [hP.on, Bool.false_or, Hd.short, Bool.and_eq_true, decide_eq_true_eq] at g
    cases (ite_some e).2
    intro y m; dsimp only at m; split at m
    · exact mem_singleton.1 m ▸ ⟨c.h1 (c.h1 (sd p)), c.hn (c.m (DQ.req h).1 g.2) (nm_u (nm_pk ..))⟩
    · cases m
  made p f h n m := by
    obtain ⟨d, r, _⟩ := dq_plan.1 h.1
    rcases mem_append.1 m with m | m
    · have m : n ∈ Plan.outs p := m
      unfold Plan.outs at m; split at m
      · obtain ⟨a, q, rfl⟩ := mem_map.1 m
        obtain ⟨x, mx, m⟩ := mem_flatMap.1 (mem_filter.1 q).1
        exact (dq_act.1 ((dq_cell.1 (r.req.2 x mx)).1 a m)).1
      · obtain ⟨a, q, e⟩ := mem_filterMap.1 m
        obtain ⟨y, rfl, e1⟩ := Option.bind_eq_some_iff.1 e
        split at e1 <;> cases e1
        exact (dq_act.1 ((dq_draft.1 d).2.2.2 y q).1).1
    · obtain ⟨k, q, rfl⟩ := mem_map.1 m; exact c.chg r (Option.mem_toList.1 q) f
  prove p _ ch x _ _ f d _ z _ h k _ _ e0 := by
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨an, ws, ea, hw, ek, st⟩ := prove_mem (k := y.1) (st := y.2) e
    have b := bodyY (two := two) (K := R) c hv hP hw k.2 k.1 (fun j u => (keysY c (sd p) (k.2.2.2.2 j u)).2.2.1) (P.x an.n) f
    exact ⟨dq_S.2 (ek ▸ forall_mem_singleton.2 ⟨⟨c.m (dq_body.1 b).1 k.2.2.1, b⟩, ancsY c tp hv hP law h _ (mem_of_getElem? ea)⟩), dq_nil⟩
  shows _ h := h.1
  job q ch p _ f d _ h _ := ⟨dq_dl.2 fun s m => by
    have k := fun j u => (keysY c (sd q) (h.2.2.2.2 j u)).2.2.1
    cases e : prove o P (hQuad P two cv d0 m0 R) (arch o P _ ch) (fun j => (pak o box (E.seed q) j).nk) p [] f (ch.length - d) with
    | none => erw [e] at m; cases m
    | some y =>
      obtain ⟨an, ws, _, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
      obtain ⟨w, mw, i, _, _, rfl | rfl⟩ := st s (by erw [e] at m; exact m)
      · have j : ∀ x w, DQ Q (dFact (.v { x with anc := zero o })) ∧ OwnQ Q w → DQ Q (dJob o x w) := fun x w => by
          simp only [dJob, dq_cons, dq_vw, OwnQ, forall_mem_map, c.zero]; simp [RowsQ]
        exact j _ _ ⟨c.vfact (bodyY (two := two) (K := R) c hv hP hw h.2 h.1 k _ _) c.zero h.2.2.1 i, ((wits_memY hw w mw).2.2.2 c hv hP h.2 h.1).2 k⟩
      · exact dq_nil, nofun⟩
  agg ch op l _ z h k e0 := by
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
    exact dq_S.2 fun t m => dq_S.1 (aggY (ancsY c tp hv hP law h) k e) t (mem_sortOn.1 m)
  mkBlk _ _ _ h := dq_dl.2 fun k m => h k (mem_sortOn.1 m)
  ask _ _ _ _ _ _ _ _ _ _ _ _ _ := ⟨dq_dl.2 fun _ _ => dq_n, dq_nil⟩
  serve _ _ _ _ _ _ e := nomatch e
  absorb _ _ _ _ _ _ := dq_nil
  accept _ _ _ _ _ _ _ _ _ := dq_nil
theorem duty_V {em} : LedgerRules.PlanInvariant.Duty (dQuadV P two cv d0 m0 R em W o) E Q (PI Q) := { duty_S c tp hv hP law co me ns sd ac with }
theorem duty_P (cap) : LedgerRules.PlanInvariant.Duty (dQuadP P two cv d0 m0 R cap W o) E Q (PI Q) :=
  have s := duty_S c tp hv hP law co me ns sd ac
  have pc : ∀ {y : Piece W}, DQ Q y.doc ↔ Q y.word ∧ AllQ Q y.live ∧ AllQ Q y.dead := fun {y} => by
    show DQ Q (.list [.w y.word, .n y.rank, .n y.anc, .ws y.live, .ws y.dead]) ↔ _; simp
  have id : ∀ k : Pack W, DQ Q (dPackS o P k) → AllQ Q (Doc.sortOn o.lt .w ((k.map (·.1)).map (·.m o P))) := fun k h x m => by
    obtain ⟨_, u, rfl⟩ := mem_map.1 (mem_sortOn.1 m); obtain ⟨y, v, rfl⟩ := mem_map.1 u; exact (dq_S.1 h y v).1.1
  have fs : ∀ {l}, ClPacks (c := dQuadP P two cv d0 m0 R cap W o) Q l → ClPacks (c := dQuadS P two cv d0 m0 R W o) Q (l.map (·.1)) := fun h =>
    forall_mem_map.2 fun k m => (dq_cons.1 (h k m)).1
  { s with
    prove := fun p dk ch x ss hs f d t z a b k g h e0 => by
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
      have := s.prove _ _ _ _ _ _ _ _ _ _ a b k g (fs h) e
      exact ⟨dq_cons.2 ⟨this.1, dq_dl.2 (forall_mem_singleton.2 (pc.2 ⟨co .., id _ this.1, nofun⟩))⟩, this.2⟩
    agg := fun ch op l t z h k e0 => by
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
      have := s.agg _ _ _ _ _ h (fs k) e
      refine dq_cons.2 ⟨this, dq_dl.2 fun x m => ?_⟩
      rcases ite_mem m with m | m
      · exact mem_singleton.1 m ▸ pc.2 ⟨co .., id _ this, nofun⟩
      · obtain ⟨u, v, rfl⟩ := mem_map.1 (mem_sortOn.1 m)
        obtain ⟨w, a, b⟩ := mem_flatMap.1 (mem_filter.1 v).1
        have := pc.1 (dq_dl.1 (dq_cons.1 (k w ((ite_mem a).elim (fun a => a) mem_of_mem_take))).2 u b)
        exact pc.2 ⟨this.1, fun x m => this.2.1 x (mem_filter.1 m).1, fun x m => (mem_append.1 (mem_sortOn.1 m)).elim (this.2.2 x) fun m => this.2.1 x (mem_filter.1 m).1⟩
    mkBlk := fun ch l h k => s.mkBlk _ _ h (fs k)
    serve := fun _ _ _ _ _ _ e => nomatch e }
theorem duty_N {em} (cap) : LedgerRules.PlanInvariant.Duty (node P (hQuad P two cv d0 m0 R) em cap W o) E Q (PI Q) := { duty_P c tp hv hP law co me ns sd ac cap with }
end LedgerRules.ChainCircuits.TypedClosure.ConcreteSlotTyping
namespace LedgerRules.Law.EndedOrderLaw
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TypedClosure LedgerRules.Criterion LedgerRules.Criterion.UnseenMerges List
def SmQuad (P : Par) (x : Term) : Prop := SmK P x ∨ x = topT
variable {P : Par} {two cv : Bool} {d m R : Nat} {A : Type} {D : Design} {accts : List Acct} {B : List Ev → Bool} {roles mde Rd lw} {s : Strat W256 A} {w}
theorem smQuad_cst (x) (h : SmQuad P x) : cst x = true := h.elim (smK_cst x) (· ▸ rfl)
def InFamily (P : Par) (two cv : Bool) (d m R : Nat) (D : Design) : Prop := ∃ em, D = MachineLibrary.dQuadV P two cv d m R em ∨ ∃ cap, D = node P (hQuad P two cv d m R) em cap
variable (hP : P.Ok) (hv : P.vt = .empty) (sd : ∀ lt, StrictTotal lt → ChainCircuits.Sound (symOps lt) P (hQuad P two cv d m R)) (ac : ∀ a ∈ accts, a.2 < 2 ^ 64) (nd : ∀ x, B x = true → noDisk x = true) (e : InFamily P two cv d m R D)
include hP hv sd ac nd e
theorem hon_Q : Exp.Hon codeK ⟨D, accts, roles, mde, B, Rd, lw, s, w, SmQuad P⟩ := ⟨fun _ h => nm_wt (h.elim smK_nm (· ▸ nm_pk ..)), fun l n t p r => by
  let X : Exp W256 A := ⟨D, accts, roles, mde, B, Rd, lw, s, w, SmQuad P⟩
  have tp : ∀ {y}, Sub (· = topT) y → y = topT := fun h => by induction h with | base p => exact p | arg _ _ i => cases i
  obtain ⟨a, b⟩ := qy_hon (P := P) (I := fun x => X.ins p x ∨ x = topT) (T := X.outs p) fun x ⟨z, m, u⟩ => by
    obtain ⟨J, k⟩ : ∃ J, LedgerRules.PlanInvariant.Duty (D Term (symOps p.lt)) (symEnv accts roles p.lt) (QY P fun x => X.ins p x ∨ x = topT) J := by
      generalize X.ins p = I; have S := sd _ p.ord; generalize p.lt = lt at S
      rcases e with ⟨_, rfl | ⟨cap, rfl⟩⟩
      · exact ⟨_, ConcreteSlotTyping.duty_V (qy_closed lt) (.base (.inr rfl)) hv hP S (fun _ _ => .coin ..) (fun _ _ => .coin ..) (fun _ => .coin ..) (fun _ => .seed _) ac⟩
      · exact ⟨_, ConcreteSlotTyping.duty_N (qy_closed lt) (.base (.inr rfl)) hv hP S (fun _ _ => .coin ..) (fun _ _ => .coin ..) (fun _ => .coin ..) (fun _ => .seed _) ac cap⟩
    exact (LedgerRules.PlanInvariant.clean_from k (fun _ => .seed _) LedgerRules.PlanInvariant.clean_start (fun m h => ⟨fun x u => .base (.inl ⟨_, mem_map_of_mem h, u⟩),
      no_disk p.ms.reverse (by rw [reverse_reverse]; exact p.ok) (by simpa [noDisk, Play.x] using nd _ (Bool.and_eq_true_iff.1 (gdE_iff.1 r.2).1).2) m (mem_reverse.2 h)⟩) p.ok).view z m x u
  refine ⟨fun y h => (a y h).elim .inl fun h => (Code.sub_or h).elim .inr fun h => .inl (tp h ▸ nm_wt (nm_pk ..)), fun y h k => (b y h k).elim (.inl <| .inl ·) fun h => ?_⟩
  rcases h with (h | h) | ⟨g, x, j, h, z⟩
  · exact .inr (.inl h)
  · exact .inl (.inr h)
  · exact (Code.sub_or h).elim (fun h => .inr (.inr ⟨g, x, j, h, z⟩)) fun h => nomatch tp h⟩
theorem byte_Q {n M N} (b : BAdv W256 A) (hb : ∀ o g ws, b o = .inl (g, ws) → g < 256 ∧ ws.length ≤ aK) :
    let X : Exp W256 A := ⟨D, accts, roles, mde, B, Rd, lw, codeK.strat b, w, SmQuad P⟩
    ({ X with Sm := fun _ => False } : Exp W256 A).Size codeK.c n M N → X.Byte codeK n M (N + (2 ^ 64 + 2)) := by
  intro X h; refine ⟨⟨b, rfl, hb⟩, hon_Q hP hv sd ac nd e, smK_fin.union (Set.finite_singleton _), fun l k j le t p r F f => ?_⟩
  classical
  have o : ∀ x ∈ F, ¬ SmQuad P x → Sub (fun x => x ∈ t.vis ∨ False) x := fun x m n => by
    have : ∀ x, X.tch t x → Sub (fun x => x ∈ t.vis ∨ False) x ∨ SmQuad P x := fun x u => by
      induction u with
      | base p => exact p.imp_left fun p => .base (.inl p)
      | arg _ q i => exact .inl (i.elim (·.arg q) fun s => by cases smQuad_cst _ s)
    exact (this x (f x m)).resolve_right n
  refine ⟨?_, fun c => (h l k j le t p r F fun x m => o x m fun s => by have := c x m; rw [smQuad_cst _ s] at this; cases this).2 c⟩
  obtain ⟨S, s1, s2⟩ := sm_ex (.num (limbs P.branch P.pid P.win P.MAX)) (2 ^ 64)
  rw [← Finset.card_filter_add_card_filter_not (s := F) (SmQuad P), Nat.add_comm]
  exact Nat.add_le_add (h l k j le t p r _ fun x m => o x (Finset.mem_filter.1 m).1 (Finset.mem_filter.1 m).2).1
    ((Finset.card_le_card (t := insert topT S) fun x m => Finset.mem_insert.2 (((Finset.mem_filter (p := SmQuad P)).1 m).2.symm.imp_right (s2 x))).trans
      ((Finset.card_insert_le ..).trans (Nat.succ_le_succ s1)))
end LedgerRules.Law.EndedOrderLaw
#print axioms LedgerRules.Law.EndedOrderLaw.byte_Q
