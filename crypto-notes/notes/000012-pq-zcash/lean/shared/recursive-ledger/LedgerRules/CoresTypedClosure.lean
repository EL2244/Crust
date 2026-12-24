import LedgerRules.TypedClosure
import LedgerRules.TxidOrderCore
import LedgerRules.NoPackSimulation
/-! The sorting and rejecting cores and their pack profiles keep typed closure. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.ChainCircuits.TypedClosure
open List LedgerRules.Criterion.UnseenMerges
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Q : W → Prop} {E : Env W} {two : Bool} {R : Nat}
theorem ite_mem {α} {p} {_ : Decidable p} {x : α} {a b : List α} (m : x ∈ ite p a b) : x ∈ a ∨ x ∈ b := by split at m; exact .inl m; exact .inr m
def PI (Q : W → Prop) (p : Plan W) : Prop := DQ Q (dPlan p) ∧ IP p
theorem dq_S {k : Pack W} : DQ Q (dPackS o P k) ↔ ∀ y ∈ k, (Q (y.1.m o P) ∧ DQ Q (dBody y.1)) ∧ Q y.2.2 := by
  show DQ Q (dl (kS o P) k) ↔ _; simp only [dq_dl, dEnt, dq_cons, dq_list, forall_mem_cons, dq_n, dq_w]; simp [and_assoc]
theorem aggY {X} {a : Arch W X} {op} {l : List (Pack W)} {y} (h : ∀ an ∈ a.ancs, Q (an.word o P)) (k : ∀ x ∈ l, DQ Q (dPackS o P x))
    (e : agg o P a op l = some y) : DQ Q (dPackS o P y.1) := by
  refine dq_S.2 fun t m => ?_
  unfold agg at e; split at e
  · cases (ite_some e).2
    obtain ⟨x, mx, m⟩ := mem_flatten.1 m; exact dq_S.1 (k x mx) t m
  · cases e; exact dq_S.1 (k _ (.head _)) t (mem_filter.1 m).1
  · obtain ⟨an, ea, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨u, q, rfl⟩ := mem_map.1 m
    exact ⟨(dq_S.1 (k _ (.head _)) u q).1, h _ (mem_of_getElem? ea)⟩
  · cases e
variable (c : Closed o P Q) (hv : P.vt = .empty) (hP : P.Ok) (law : Sound o P (hGap P two R))
include c
theorem keysY {sd} (s : Q sd) {j} (l : j < 2 ^ 64) : let k := pak o box sd j; Q k.au ∧ Q k.bl ∧ Q k.nk ∧ Q k.hk :=
  have f := fun {x} (h : Q x) (a b : Nat) u v => c.h3 (t := DomainTagNumber.key) h (c.num a u) (c.num b v)
  have v := f s 4 0 (by decide) (by decide)
  ⟨c.h1 (c.h1 s), f v _ _ (by decide) l, f v _ _ (by decide) l, f v _ _ (by decide) (by decide)⟩
include hv hP law
theorem ancsY {ch : List (Blk W)} (h : ClChain (c := designS P two R W o) Q ch) : ∀ an ∈ (arch o P (hGap P two R) ch).ancs, Q (an.word o P) := fun an m =>
  have k := archQ (o := o) (P := P) (Hs := hGap P two R) fun b m => dq_dl.2 fun x u => dq_pack.2 fun y v => (dq_S.1 (dq_dl.1 (h b m) x u) y v).imp_left (·.2)
  have a := archOk hP law ch; c.word (ancY c a k.1 k.2 _ an (a.spec.anc.idx m))
variable (co : ∀ t i, Q (E.coin t i)) (me : ∀ t i, Q (E.memo t i)) (ns : ∀ k, Q (E.nseed k)) (sd : ∀ p, Q (E.seed p)) (ac : ∀ a ∈ E.accts, a.2 < 2 ^ 64)
include co me ns sd ac
theorem duty_S : LedgerRules.PlanInvariant.Duty (designS P two R W o) E Q (PI Q) where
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
    exact ⟨dq_S.2 (ek ▸ forall_mem_singleton.2 ⟨⟨c.m (dq_body.1 b).1 k.2.2.1, b⟩, ancsY c hv hP law h _ (mem_of_getElem? ea)⟩), dq_nil⟩
  shows _ h := h.1
  job q ch p _ f d _ h _ := ⟨dq_dl.2 fun s m => by
    have k := fun j u => (keysY c (sd q) (h.2.2.2.2 j u)).2.2.1
    cases e : prove o P (hGap P two R) (arch o P _ ch) (fun j => (pak o box (E.seed q) j).nk) p [] f (ch.length - d) with
    | none => erw [e] at m; cases m
    | some y =>
      obtain ⟨an, ws, _, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
      obtain ⟨w, mw, i, _, _, rfl | rfl⟩ := st s (by erw [e] at m; exact m)
      · have j : ∀ x w, DQ Q (dFact (.v { x with anc := zero o })) ∧ OwnQ Q w → DQ Q (dJob o x w) := fun x w => by
          simp only [dJob, dq_cons, dq_vw, OwnQ, forall_mem_map, c.zero]; simp [RowsQ]
        exact j _ _ ⟨c.vfact (bodyY c hv hP hw h.2 h.1 k _ _) c.zero h.2.2.1 i, ((wits_memY hw w mw).2.2.2 c hv hP h.2 h.1).2 k⟩
      · exact dq_nil, nofun⟩
  agg ch op l _ z h k e0 := by
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
    exact dq_S.2 fun t m => dq_S.1 (aggY (ancsY c hv hP law h) k e) t (mem_sortOn.1 m)
  mkBlk _ _ _ h := dq_dl.2 fun k m => h k (mem_sortOn.1 m)
  ask _ _ _ _ _ _ _ _ _ _ _ _ _ := ⟨dq_dl.2 fun _ _ => dq_n, dq_nil⟩
  serve _ _ _ _ _ _ e := nomatch e
  absorb _ _ _ _ _ _ := dq_nil
  accept _ _ _ _ _ _ _ _ _ := dq_nil
theorem duty_V {em} : LedgerRules.PlanInvariant.Duty (designV P two R em W o) E Q (PI Q) := { duty_S c hv hP law co me ns sd ac with }
theorem duty_P (cap) : LedgerRules.PlanInvariant.Duty (PoolPartsShown.designPS P two R cap W o) E Q (PI Q) :=
  have s := duty_S c hv hP law co me ns sd ac
  have pc : ∀ {y : Piece W}, DQ Q y.doc ↔ Q y.word ∧ AllQ Q y.live ∧ AllQ Q y.dead := fun {y} => by
    show DQ Q (.list [.w y.word, .n y.rank, .n y.anc, .ws y.live, .ws y.dead]) ↔ _; simp
  have id : ∀ k : Pack W, DQ Q (dPackS o P k) → AllQ Q (Doc.sortOn o.lt .w ((k.map (·.1)).map (·.m o P))) := fun k h x m => by
    obtain ⟨_, u, rfl⟩ := mem_map.1 (mem_sortOn.1 m); obtain ⟨y, v, rfl⟩ := mem_map.1 u; exact (dq_S.1 h y v).1.1
  have fs : ∀ {l}, ClPacks (c := PoolPartsShown.designPS P two R cap W o) Q l → ClPacks (c := designS P two R W o) Q (l.map (·.1)) := fun h =>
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
theorem duty_N {em} (cap) : LedgerRules.PlanInvariant.Duty (node P (hGap P two R) em cap W o) E Q (PI Q) := { duty_P c hv hP law co me ns sd ac cap with }
end LedgerRules.ChainCircuits.TypedClosure
