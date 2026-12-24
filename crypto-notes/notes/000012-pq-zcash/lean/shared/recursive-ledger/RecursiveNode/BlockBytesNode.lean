import RecursiveNode.DeviceEnd
/-! The linked-leaf variant, one node: checkNodeB whose back end computes the statement from the block's bytes and the state's anchors. No advice. -/
set_option autoImplicit false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
def ownS (o : Ops W4) (P : Par) (p : Pack W4) : Stm := (anc o p, cellsE o P (fun b j => b.cc.getD j (zero o)) p)
def nodeE (o : Ops W4) (P : Par) (g : Rgy) (Vf : Nat → Nat → Leaf.Dg → Bytes → Bool) (z : Pack W4 × Bytes) : Bool := z.1.all (·.2.2 == anc o z.1) && paidE o g true (ownS o P z.1).1 (ownS o P z.1).2 z.2 Vf
def ckN (o : Ops W4) (P : Par) (g : Rgy) (Vf : Nat → Nat → Leaf.Dg → Bytes → Bool) (as : List (Nat × W4)) (x : Bytes) (_ : List W4) (_ : List (W4 × W4)) (e : Bytes) : Bool :=
  (((blkC P).parse x).bind fun y => y.1.mapM fun w => (res as w.txs w.off).map (·, w.ev)).any (·.all fun z => z.2 != e || nodeE o P g Vf z)
inductive AcceptedE (o : Ops W4) (P : Par) (Hs : Hist) (sch : Sched) (L : Nat → Lim) (Lb : LaneB W4) (g : Nat → Rgy) (Vf : Nat → Nat → Nat → Leaf.Dg → Bytes → Bool) :
    List (((W4 × W4) × W4) × Bytes × Bytes) → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) × Lb.S → Prop
  | nil : AcceptedE o P Hs sch L Lb g Vf [] [] (genesis o P Hs, Lb.init)
  | cons {xs ch s x b s'} : AcceptedE o P Hs sch L Lb g Vf xs ch s → checkNodeB (P.re (sch s.1.n).1) o (Hs.re (sch s.1.n).2) (L s.1.n) Lb
      (ckN o (P.re (sch s.1.n).1) (g s.1.n) (Vf s.1.n) s.1.ancs x.2.2) s x.1 x.2.1 x.2.2 = .ok (s', b) → AcceptedE o P Hs sch L Lb g Vf (x :: xs) (b :: ch) s'
/-- on an accepted block the port's answer is nodeE on each stamp with that evidence -/
theorem ckN_iff {P o Hs L Ln Ck s x y g Vf st sd e} (h : checkBytes P o Hs L Ln Ck s x = .ok y) : ckN o P g Vf s.1.ancs x st sd e = true ↔ ∀ z ∈ y.2.1.zip (evs P x), z.2 = e → nodeE o P g Vf z = true := by
  unfold checkBytes at h
  split at h; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  next ws _ a _ l c z _ _ d _ =>
  cases h
  have m : (l.map (·.1)).zip (evs P x) = l := by simp [evs, a, mapM_res c, ChainCircuits.wire, zip_map', Function.comp_def]
  simp only [ckN, a, Option.bind_some, c, Option.any_some, m, all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, ← Decidable.imp_iff_not_or]
theorem AcceptedE.split {o P Hs L Lb g Vf xs ch s} {F : Fam o P Hs} (h : AcceptedE o P Hs F.sch L Lb g Vf xs ch s) :
    AcceptedO o P Hs F.sch L lane_ (fun _ _ _ => true) (xs.map (·.2.2)) ch s.1 ∧ LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧
    ∀ q ∈ stamps F.at' (xs.map (·.2.2)) ch, (∀ b ∈ q.2.1, b.1.full (F.at' q.1) = true) ∧ nodeE o (F.at' q.1) (g q.1) (Vf q.1) q.2 = true := by
  induction h with
  | nil => exact ⟨.nil, .nil, nofun⟩
  | @cons _ ch s _ _ _ _ a ih =>
    obtain ⟨a, c⟩ := checkNode_inv _ _ _ _ _ a
    have n : s.1.n = ch.length := by simpa using ih.1.toNode.split.1.n F.sch_ok
    obtain ⟨a, u⟩ := port_evs a
    have u := fun z m => (u z m).imp_right fun w => (ckN_iff a).1 w z m rfl
    refine ⟨.cons ih.1 a, .cons ih.2.1 (n ▸ c), forall_mem_append.2 ⟨forall_mem_map.2 ?_, ih.2.2⟩⟩
    rw [n] at u; exact u
theorem own_cels {o P g Vf z} (h : nodeE o P g Vf z = true) : cels o P z.1 = (ownS o P z.1).2.flatten.map (·, (ownS o P z.1).1) := by
  have n : ∀ x ∈ cels o P z.1, x.2 = anc o z.1 := forall_mem_flatMap.2 fun y m => forall_mem_map.2 fun _ _ => eq_of_beq (all_eq_true.1 (Bool.and_eq_true_iff.1 h).1 y m)
  simp only [ownS, ← cels_fst, map_map]; exact (map_id _).symm.trans (map_congr_left fun x m => Prod.ext rfl (n x m))
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
theorem node_E (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {cv re L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2)
    (Lw : List (OIn W4 U Bool)) (Rec : W4 → W4 → Prop)
    (h : AcceptedE (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Lb g Vf xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt (xs.map (·.2.2)) ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let M := fun q : Nat × Pack W4 × Bytes => ownS o (Pt q.1) q.2.1
    let Fr := fun u : EU => u.i ∈ Lw ∧ ∃ q ∈ Q, ∃ y ∈ q.2.1, ∃ j < y.1.As.length, u.x = y.1.spub o (Pt q.1) j ∧ y.1.cc.getD j (zero o) = hc o (cC o u.i)
    (∀ t, 16 < (g t).n) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t f z, lk t f z → ∃ i ∈ Lw, Link o (Pt t) r a i f z ∧ [gC o i.1, cC o i] ⊆ D) → (∀ t f y, rr t f y → ∃ us, y = o.H 1071 us ∧ (1071, us) ∈ D ∧ ∀ u ∈ us, Rec f u) →
    (∀ q ∈ Q, ∀ z, Vf q.1 (g q.1).top ((g q.1).rk + 2) z q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg (lk t) (rr t) 0 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostHeader (g q.1).ka ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndB net chid pk Kp P a r v0 hon (RowB o Fr Rec) ch B D vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) := by
  intro o Pt Q vs as st M Fr hn nc z f hl hr e
  obtain ⟨h, ln, c⟩ := h.split
  have e := fun q m => e q m _ (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (c q m).2).2).2
  have eq : ∀ q ∈ Q, cels o (Pt q.1) q.2.1 = (M q).2.flatten.map (·, (M q).1) := fun q m => own_cels (c q m).2
  refine ⟨ln, fun q m => (c q m).1, Classical.or_iff_not_imp_left.2 fun n => ?_⟩
  obtain ⟨R0, y⟩ := whole_B (P := P) (a := a) (v0 := v0) (s := s.1) (hon := hon) (Ln := lane_) (dp := dp) (vs := vs) (as := as) (Q := Q) (Row := RowB o Fr Rec) (Fr := Fr) (fun q => (st q).flatMap (·.base)) (cover h) hB rl nc fun q m => by
    have x := node_ctx h.toNode q.1; have f := f q.1
    obtain ⟨l, r', i, j⟩ := stamps_mem m
    refine ⟨⟨(k.each _).1, x.1, f.1, f.2.1, z, f.2.2.1, f.2.2.2, k.base.2⟩, fun b p => x.2 l r' i b (mem_flatten.2 ⟨_, j, p⟩), ?_⟩
    obtain ⟨e1, e2, ⟨y, u, e3⟩, e4, e5, e6⟩ := e q m
    have d := (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by have := hn q.1; omega)]; exact digest_eq.symm.trans e3)).resolve_left fun z => n ⟨q, m, z⟩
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
theorem node_ED (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {cv re L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2)
    (Lw : List (OIn W4 U Bool)) (Rec : W4 → W4 → Prop)
    (h : AcceptedE (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Lb g Vf xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt (xs.map (·.2.2)) ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let M := fun q : Nat × Pack W4 × Bytes => ownS o (Pt q.1) q.2.1
    let Fr := fun u : EU => u.i ∈ Lw ∧ ∃ q ∈ Q, ∃ y ∈ q.2.1, ∃ j < y.1.As.length, u.x = y.1.spub o (Pt q.1) j ∧ y.1.cc.getD j (zero o) = hc o (cC o u.i)
    (∀ t, 16 < (g t).n) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t f z, lk t f z → ∃ i ∈ Lw, Link o (Pt t) r a i f z ∧ [gC o i.1, cC o i] ⊆ D) → (∀ t f y, rr t f y → ∃ us, y = o.H 1071 us ∧ (1071, us) ∈ D ∧ ∀ u ∈ us, Rec f u) →
    (∀ q ∈ Q, ∀ z, Vf q.1 (g q.1).top ((g q.1).rk + 2) z q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg (lk t) (rr t) 0 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostHeader (g q.1).ka ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndBD net chid pk Kp P a r v0 (RowB o Fr Rec) ch s.1 B D vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) := by
  intro o Pt Q vs as st M Fr hn nc z f hl hr e
  obtain ⟨h, ln, c⟩ := h.split
  have e := fun q m => e q m _ (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (c q m).2).2).2
  have eq : ∀ q ∈ Q, cels o (Pt q.1) q.2.1 = (M q).2.flatten.map (·, (M q).1) := fun q m => own_cels (c q m).2
  refine ⟨ln, fun q m => (c q m).1, Classical.or_iff_not_imp_left.2 fun n => ?_⟩
  obtain ⟨R0, y⟩ := whole_BD (P := P) (a := a) (v0 := v0) (s := s.1) (Ln := lane_) (dp := dp) (vs := vs) (as := as) (Q := Q) (Row := RowB o Fr Rec) (Fr := Fr) (fun q => (st q).flatMap (·.base)) (cover h) hB rl nc fun q m => by
    have x := node_ctx h.toNode q.1; have f := f q.1
    obtain ⟨l, r', i, j⟩ := stamps_mem m
    refine ⟨⟨(k.each _).1, x.1, f.1, f.2.1, z, f.2.2.1, f.2.2.2, k.base.2⟩, fun b p => x.2 l r' i b (mem_flatten.2 ⟨_, j, p⟩), ?_⟩
    obtain ⟨e1, e2, ⟨y, u, e3⟩, e4, e5, e6⟩ := e q m
    have d := (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by have := hn q.1; omega)]; exact digest_eq.symm.trans e3)).resolve_left fun z => n ⟨q, m, z⟩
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
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_E
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_ED
