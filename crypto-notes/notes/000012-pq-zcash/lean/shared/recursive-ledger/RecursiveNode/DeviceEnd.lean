import RecursiveNode.NodeWithAdvice
/-! The linked-leaf variant, the end for the device theorem: ChainS, Fresh, WitClean on the boxed family with SgX (places by tk = k.2; Row z a k: a record on H_202(a, k) under a label of z's item). -/
set_option autoImplicit false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
def WitE (net : UInt64) (chid : W4) {o : Ops W4} {P Hs} (r d : Nat) (Row : SPub W4 U → W4 → W4 → Prop) (F : Fam o P Hs) {β : Type} (G : β → W4) (enc : Call W4 → β) (X : List UE) (B E : List (Call W4)) (ch : List (Blk W4 × List (Mt W4))) : Prop :=
  let C := stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ E; let D := clear1 F ch ++ C ++ X.flatMap (ce1 r d F)
  (NC o.H (zero o) D → Fresh ch) → OrBreak G enc o.H (zero o) (clear2 F ch) X (ce2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ C) X (ce1 r d F)
    (Fresh ch ∧ WitClean F.boxed (SgX o P D d Row) ch D (clear2 F ch ++ X.flatMap (ce2 F))))
theorem wit_E {net chid} {o : Ops W4} {P Hs r d Row} {F : Fam o P Hs} {β : Type} {G : β → W4} {enc X B E ch dom Ln s} (hP : P.Ok) (ro : Reads o net chid G enc dom) (rl : r ≤ 12) (tg : ∀ t, (F.N t).sc.core.Tg) (hB : Tg B) (hE : Tg E) (d1 : ∀ a ∈ clear2 F ch, dom a) (d2 : ∀ x ∈ X, ∀ a ∈ ce2 F x, dom a)
    (h : NodeO o P Hs F.sch Ln ch s) (tr : ∀ x ∈ X, TrueE r d Row F x) (bt : BuiltE F X B ch) : WitE net chid r d Row F G enc X B E ch := by
  unfold WitE; dsimp only
  generalize eC : stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ E = C
  generalize eD : clear1 F ch ++ C ++ X.flatMap (ce1 r d F) = D
  intro fr
  have sC : C ⊆ D := fun _ q => eD ▸ mem_append_left _ (mem_append_right _ q)
  have sX : ∀ x ∈ X, ce1 r d F x ⊆ D := fun x m _ q => eD ▸ mem_append_right _ (mem_flatMap.2 ⟨x, m, q⟩)
  rw [← eC, append_subset, append_subset] at sC
  refine (node_break (F := F.boxed) (B := C) (Sg := SgX o P D d Row) hP ro (eC ▸ Tg_app.2 ⟨Tg_app.2 ⟨stmtC_tg _ _ _, hB⟩, hE⟩) (fun x _ => ?_) d1 d2 h fun nc => ?_).imp (·.imp fun w => ?_)
  · obtain ⟨t, _ | _⟩ := x; exacts [Tg_app.2 ⟨factC_tg _, witC_tg (tg t) _⟩, EU.tg _ _ _ _ _]
  · replace nc : NC o.H (zero o) D := eD ▸ nc
    have c : Cx o P D := ⟨nc, ro.num, hP⟩
    refine ⟨fr nc, fun l s e y my f mf => ?_⟩
    show ∃ w, _ ∧ _ ⊆ clear1 F ch ++ C ++ _ ∧ _; rw [eD]
    have c' := cx (F := F) c s.length
    obtain ⟨k, mk, m⟩ := mem_flatMap.1 mf
    simp only [c'.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · obtain ⟨a, ls, u, lc, ic, ⟨g, w⟩, m, q⟩ := (bt l s e y my k (mem_range.1 mk)).2
      obtain ⟨⟨_, ⟨⟩⟩, t1⟩ := tr _ m; have t3 := append_subset.1 (sX _ m); obtain ⟨p, mp, mq⟩ := mem_flatten.1 my
      cases lane_cover (b := y.1) (a := a) (f := .v (y.1.vpub o _ a k)) c' t3.1 (cons_subset.2 ⟨sC.1.1 (stmtC_sub e (mem_append_left _ (mem_flatMap.2 ⟨_, .head _, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨_, mem_flatMap.2 ⟨y, mq, mf⟩, .head _⟩⟩⟩))),
        cons_subset.2 ⟨sC.1.2 ic, nil_subset _⟩⟩) q nofun (mem_flatMap.2 ⟨k, mk, by simp [c'.ok.on]⟩)
      cases w with
      | v l0 w =>
        refine ⟨.v (ls ++ l0) w, ⟨?_, nofun⟩, fun z m => ?_, fun _ z => mem_append_right _ (mem_flatMap.2 ⟨_, m, z⟩)⟩
        · simp only [R] at t1 ⊢; rw [show (y.1.vpub o _ y.2.2 k).anc = y.2.2 from rfl, unlift_app u]; exact t1
        · simp only [witC, liftC, flatMap_append, mem_append] at m
          rcases m with (m | m) | m
          exacts [sC.1.2 (lc m), t3.2 (mem_append_left _ m), t3.2 (mem_append_right _ m)]
      | _ => cases t1
    · obtain ⟨w, a, b⟩ := boxX (Hs := upH Hs (F.h s.length)) c' (r := r) (by omega) (h.short l (e.subset (.head _)) y my) (fun j n => let ⟨u, m, q⟩ := (bt l s e y my j n).1
        ⟨_, _, q ▸ EU.Ok.ok c' (tr _ m) (sX _ m)⟩) (mem_range.1 mk)
      exact ⟨_, ⟨a.1, fun x s p q => (a.2 x s p q).up c⟩, b, nil_subset _⟩
  · subst eD; exact ⟨fr w.2.1.1, w⟩
end LedgerRules.Safe
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
section
variable {net : UInt64} {chid : W4} {Row : SPub W4 U → W4 → W4 → Prop}
variable {pk : W4} {Kp : List U → W4} {P : Par} {a r : Nat} {v0 : Nat → Dial} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
def EndBD (net : UInt64) (chid pk : W4) (Kp : List U → W4) (P : Par) (a r : Nat) (v0 : Nat → Dial) (Row : SPub W4 U → W4 → W4 → Prop) (ch : List (Blk W4 × List (Mt W4))) (s : St W4 (Win W4 × Ch W4)) (B D : Cs W4) (vs : List (View W4)) (Fr : EU → Prop)
    {β : Type} (Q : List (Nat × Pack W4 × β)) (us : Nat × Pack W4 × β → List (Step W4)) (R : Nat) (k : DialOk P fun t => { v0 t with R := R }) : Prop :=
  let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let C := B ++ D.filter (ledgerTag ·.1)
  ChainS o P (({ v0 0 with R := R } : Dial).h P) F.sch (ch.map (Fam.mb o)) s ∧ ∃ X : List UE, (∀ u ∈ X, ∃ q ∈ Q, u.1 = q.1 ∧ u.2.elim (fun y => ∃ x w rows, Got o (upP P (v0 q.1).par) (v0 q.1).d (v0 q.1).m vs (us q) R x w rows ∧ y = (.v x, .v [] { w with hist := rows })) Fr) ∧
    ∀ E, Tg E → WitE net chid r a Row F Kp (fun c => lanesQuad pk c.1 c.2) X C E ch
theorem whole_BD {vs as β Fr} {Q : List (Nat × Pack W4 × β)} (us : Nat × Pack W4 × β → List (Step W4)) (cv : ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ y, (r.length, p, y) ∈ Q) (hB : Tg B) (rl : r ≤ 12) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par
    NC o.H (zero o) D → (∀ q ∈ Q, let t := q.1; Ctx o (Pt t) (v0 t).d (v0 t).m dp D vs as ∧ (∀ y ∈ q.2.1, Can o (Pt t) as y.2.2) ∧ OwedE Row o (Pt t) a r (v0 t).d (v0 t).m dp D vs as Fr (us q) q.2.1) →
    ∃ R0, ∀ R ≥ R0, ∀ k, NodeO o P (({ v0 0 with R := R } : Dial).h P) (famQ net chid pk Kp a k).sch Ln ch s → EndBD net chid pk Kp P a r v0 Row ch s B D vs Fr Q us R k := by
  intro o Pt nc g
  let l := Q.flatMap fun q => q.2.1.flatMap fun y => (range y.1.As.length).map (q, y, ·)
  obtain ⟨R0, h⟩ := all_ge (p := fun y R => HeldV o (Pt y.1.1) (v0 y.1.1).d (v0 y.1.1).m vs (quorum (v0 y.1.1).r a) (us y.1) R (y.2.1.1.vpub o (Pt y.1.1) y.2.1.2.2 y.2.2)) l
    (forall_mem_flatMap.2 fun q m => forall_mem_flatMap.2 fun y p => forall_mem_map.2 fun j n => have ⟨g1, g3, g2, g4, g5⟩ := g q m
      held_loose (opsQuad_ord ..) (opsQuad_num _ _ _ _) (opsQuad_ends _ _ _ _) nc g1 g2 g4 (g3 y p) (g5 y p j (mem_range.1 n)).1)
  refine ⟨R0, fun R i k n => ?_⟩
  let F := famQ net chid pk Kp a k
  obtain ⟨X, p, b⟩ := gather (g := fun (u : UE) => (TrueE r a Row F u ∧ ∀ c ∈ ce2 F u, WfQuad c.1 c.2) ∧ ∃ q ∈ Q, u.1 = q.1 ∧ u.2.elim (fun y => ∃ x w rows, Got o (Pt q.1) (v0 q.1).d (v0 q.1).m vs (us q) R x w rows ∧ y = (.v x, .v [] { w with hist := rows })) Fr)
    (p := fun (y : (Nat × Pack W4 × β) × (Body W4 × _ × W4) × Nat) (X : List UE) => (∃ u, (y.1.1, .inr u) ∈ X ∧ u.x = y.2.1.1.spub o (F.at' y.1.1) y.2.2) ∧ Lifted o (F.at' y.1.1) (B ++ D.filter (ledgerTag ·.1)) (fun z => ∃ v, (y.1.1, .inl v) ∈ X ∧ v.1.item o = z.1) y.2.1.1 y.2.1.2.2 y.2.2)
    (fun _ _ _ s ⟨⟨u, x, y⟩, b, ls, p1, p2, p3, v, p4, p5⟩ => ⟨⟨u, s x, y⟩, b, ls, p1, p2, p3, v, s p4, p5⟩) l
    (forall_mem_flatMap.2 fun q m => forall_mem_flatMap.2 fun y p => forall_mem_map.2 fun j n => by
      obtain ⟨g1, g3, g2, g4, g5⟩ := g q m
      obtain ⟨u, u1, u2, u3⟩ := (g5 y p j (mem_range.1 n)).2
      obtain ⟨b, w, ls, rows, z1, z2, z3, z4⟩ := h _ (mem_flatMap.2 ⟨q, m, mem_flatMap.2 ⟨y, p, mem_map_of_mem n⟩⟩) R i
      have z5 := (R_up _ _ _ _ _ (d' := (v0 0).d) (m' := (v0 0).m) (R' := R)).trans z4
      have tr : AllTrue F (fun _ => True) [.inl (q.1, .inr (_, _))] := fun _ _ j => by cases mem_singleton.1 j; exact forall_mem_singleton.2 ⟨[], z5, nofun⟩
      refine ⟨[(q.1, .inl (_, .v [] { w with hist := rows })), (q.1, .inr u)], forall_mem_cons.2 ⟨⟨⟨⟨⟨_, rfl⟩, Option.isSome_of_eq_some z5⟩, rowsWf k tr _ (.head _)⟩, q, m, rfl, _, _, _, z3, rfl⟩,
        forall_mem_singleton.2 ⟨⟨u3, nofun⟩, q, m, rfl, u1⟩⟩, ⟨u, .tail _ (.head _), u2⟩, b, ls, z2, fun c e => mem_append_right _ (mem_filter.2 ⟨?_, ?_⟩), mem_append_right _ (mem_filter.2 ⟨g4 _ z3.1 (.head _), (by decide : decide (ledgerTag DomainTagNumber.it) = true)⟩), _, .head _, rfl⟩
      · obtain ⟨x, e1, e2⟩ := mem_flatMap.1 e; exact g2.1 (mem_flatMap.2 ⟨x, z1 e1, e2⟩)
      · obtain ⟨x, e1, e2⟩ := mem_flatMap.1 e; exact decide_eq_true (tgCl (a := a) k (.inr x) c (mem_flatMap.2 ⟨x, .head _, e2⟩)))
  exact ⟨n.split.1, X, fun u m => (p u m).2, fun E hE => wit_E k.base.1 (Safe.readsQuad ..) rl (scQuad k) (Tg_app.2 ⟨hB, fun _ m => of_decide_eq_true (mem_filter.1 m).2⟩) hE (filesQuad k n) (fun x m => (p x m).1.2) n (fun x m => (p x m).1.1)
    (fun z r j y m w u => let ⟨p, i, m⟩ := mem_flatten.1 m; let ⟨_, i⟩ := cv z r j p i; b (_, y, w) (mem_flatMap.2 ⟨_, i, mem_flatMap.2 ⟨y, m, mem_map_of_mem (mem_range.2 u)⟩⟩))⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
theorem node_BD (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {cv re L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2)
    (adv : Nat → List W4 → List (W4 × W4) → Bytes → Stm) (Lw : List (OIn W4 U Bool)) (Rec : W4 → W4 → Prop)
    (h : AcceptedB (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Lb (fun t x y e => ckB (opsQuadK net chid pk Kp) (g t) (Vf t) (adv t x y e) x y e) xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt (xs.map (·.2.2)) ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let M := fun q : Nat × Pack W4 × Bytes => adv q.1 (q.2.1.stmt o (Pt q.1) (L q.1)) (q.2.1.side o (Pt q.1)) q.2.2
    let Fr := fun u : EU => u.i ∈ Lw ∧ ∃ q ∈ Q, ∃ y ∈ q.2.1, ∃ j < y.1.As.length, u.x = y.1.spub o (Pt q.1) j ∧ y.1.cc.getD j (zero o) = hc o (cC o u.i)
    (∀ t, 16 < (g t).n ∧ (L t).two = true) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t f z, lk t f z → ∃ i ∈ Lw, Link o (Pt t) r a i f z ∧ [gC o i.1, cC o i] ⊆ D) → (∀ t f y, rr t f y → ∃ us, y = o.H 1071 us ∧ (1071, us) ∈ D ∧ ∀ u ∈ us, Rec f u) →
    (∀ q ∈ Q, ∀ z, Vf q.1 (g q.1).top ((g q.1).rk + 2) z q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg (lk t) (rr t) 0 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, cels o (Pt q.1) q.2.1 = (M q).2.flatten.map (·, (M q).1)) ∧
    ((∃ q ∈ Q, LostHeader (g q.1).ka ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndBD net chid pk Kp P a r v0 (RowB o Fr Rec) ch s.1 B D vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) := by
  intro o Pt Q vs as st M Fr hn nc z f hl hr e
  obtain ⟨h, ln, c⟩ := h.split
  have e := fun q m => e q m _ (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (c q m).2).2).2
  have eq : ∀ q ∈ Q, cels o (Pt q.1) q.2.1 = (M q).2.flatten.map (·, (M q).1) := fun q m => ckB_node (k.each q.1).1 (hn q.1).2 (c q m).1 nc (c q m).2
    fun _ i => (e q m).2.2.2.2.2 (mem_append_left _ (.tail _ (mem_append_right _ i)))
  refine ⟨ln, eq, Classical.or_iff_not_imp_left.2 fun n => ?_⟩
  obtain ⟨R0, y⟩ := whole_BD (P := P) (a := a) (v0 := v0) (s := s.1) (Ln := lane_) (dp := dp) (vs := vs) (as := as) (Q := Q) (Row := RowB o Fr Rec) (Fr := Fr) (fun q => (st q).flatMap (·.base)) (cover h) hB rl nc fun q m => by
    have x := node_ctx h.toNode q.1; have f := f q.1
    obtain ⟨l, r', i, j⟩ := stamps_mem m
    refine ⟨⟨(k.each _).1, x.1, f.1, f.2.1, z, f.2.2.1, f.2.2.2, k.base.2⟩, fun b p => x.2 l r' i b (mem_flatten.2 ⟨_, j, p⟩), ?_⟩
    obtain ⟨e1, e2, ⟨y, u, e3⟩, e4, e5, e6⟩ := e q m
    have d := (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by have := (hn q.1).1; omega)]; exact digest_eq.symm.trans e3)).resolve_left fun z => n ⟨q, m, z⟩
    simp only [ownB, cons_append, cons_subset, append_subset] at e6
    obtain ⟨o1, ⟨⟨⟨⟨o2, o3⟩, o4⟩, o5⟩, -⟩, o6⟩ := e6
    obtain ⟨t1, t2, t3⟩ := soundE (k.each q.1).1 (opsQuad_num _ _ _ _) nc d.1 (fun s i _ z => o6 (mem_flatMap.2 ⟨s, i, z⟩)) e4 o1 (by have := d.2; rwa [show Leaf.d4 _ 6 = encW _ from rfl, re.de] at this)
    have bl : ∀ l ∈ wsE o (M q).2, ∀ w ∈ l, Below o D w (trE o (wsE o (M q).2)).1 := fun l i w j => (full_op l (fun _ z => o3 (mem_flatMap.2 ⟨l, i, z⟩)) w j).trans
      ((parts_op _ (by rw [flatten_cons, flatten_nil, append_nil]; exact mem_map_of_mem i)).trans .refl o2) (Subset.refl _)
    refine ⟨e5, fun s i _ z => let ⟨u, i, j⟩ := mem_flatMap.1 i; o6 (mem_flatMap.2 ⟨u, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)⟩), fun y p j lt => ?_⟩
    have my : (cel o (Pt q.1) y j, y.2.2) ∈ cels o (Pt q.1) q.2.1 := mem_flatMap.2 ⟨y, p, mem_map_of_mem (mem_range.2 lt)⟩
    rw [eq q m] at my; obtain ⟨w, my, w1⟩ := mem_map.1 my; obtain ⟨rfl, c1⟩ := Prod.mk.inj w1; obtain ⟨b, mb, mc⟩ := mem_flatten.1 my
    have b1 := fun w i => bl _ (mem_flatMap.2 ⟨_, mb, .head _⟩) w (mem_flatMap.2 ⟨_, mc, i⟩)
    have cs := fun w i => o4 (a := w) (mem_flatMap.2 ⟨_, my, i⟩)
    obtain ⟨i, i1, i2, i3⟩ := hl _ _ _ (t2 _ _ (cs _ (.head _)) (b1 _ (.tail _ (.head _))))
    obtain ⟨w, w1, w2, w3⟩ := hr _ _ _ (t3 _ _ (cs _ (.tail _ (.head _))) (bl _ (mem_flatMap.2 ⟨_, mb, .tail _ (mem_map_of_mem mc)⟩) _ (.head _)))
    refine ⟨?_, ⟨_, i⟩, ⟨i1, q, m, y, p, j, lt, rfl, i2.2.2.2⟩, rfl, jk ⟨i1, q, m, y, p, j, lt, rfl, i2.2.2.2⟩ (opsQuad_num _ _ _ _) nc i2 w1 w3 (cons_subset.2 ⟨o5 (mem_map.2 ⟨.s _, mem_flatMap.2 ⟨y, p, mem_flatMap.2 ⟨j, mem_range.2 lt, mem_append_right _ (by rw [(k.each q.1).1.on]; exact .head _)⟩⟩, rfl⟩), append_subset.2 ⟨i3, cons_subset.2 ⟨w2, nil_subset _⟩⟩⟩)⟩
    have b2 := b1 _ (.head _); rw [c1] at t1
    refine t1 y.1 j (o5 (mem_map.2 ⟨.v _, mem_flatMap.2 ⟨y, p, mem_flatMap.2 ⟨j, mem_range.2 lt, ?_⟩⟩, rfl⟩)) b2
    rw [(k.each q.1).1.on]; exact .head _
  exact ⟨R0, fun R i => y R i _ (node_R h.toNode R)⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.Safe.wit_E
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_BD
