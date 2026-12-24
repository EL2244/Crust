import RecursiveNode.TiedNodes
import RecursiveNode.HashSignerHeightEnd
/-! The ends with objects asked at the digest that the node computes, not at every digest that Vf accepts. -/
set_option autoImplicit false
set_option linter.unusedVariables false
namespace LedgerRules.RecursiveRows.RecursiveSoundness.DigestEnds
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
section
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
variable (k : DialOk P v0)
theorem bytes_H (hB : Tg B) (ha : a < 64) {cv re L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (h : AcceptedO (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg lk rr a 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (∃ q ∈ Q, LostHeader (g q.1).ka ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndH net chid pk Kp P a v0 sg hon ch B D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as st r c nc z f e
  refine Classical.or_iff_not_imp_left.2 fun n => bytes_G k hB _ h nc z f fun q m => ?_
  have c := c q m; simp only [nodeR, Bool.and_eq_true, all_eq_true, beq_iff_eq] at c
  obtain ⟨e1, e2, ⟨y, u, e3⟩, e4, e5, e6⟩ := e q m _ rfl
  have d := (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by have := (r q.1).2; omega)]; exact digest_eq.symm.trans e3)).resolve_left fun z => n ⟨q, m, z⟩
  have ok : (evH o (Pt q.1) q.2.1 (st q) (au q)).Ok o (Pt q.1) _ sg lk rr a 1 4094 q.2.1 := ⟨d.1, e4, c.1.1, by have := d.2; rwa [show Leaf.d4 _ 6 = encW _ from rfl, re.de] at this, by
    have w : word2 o (fun _ => none) = word o := by funext f; cases f <;> rfl
    simp only [evH, els2, unit2, opens, w, flatten_cons, flatten_nil, append_nil, map_map, Function.comp_def]; exact Subset.refl _, nofun⟩
  refine ⟨e5, fun s i _ z => let ⟨u, i, j⟩ := mem_flatMap.1 i; e6 (mem_append_right _ (mem_flatMap.2 ⟨u, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)⟩)), fun f i => ?_⟩
  have g := (Ev.sound (k.each q.1).1 (opsQuad_num _ _ _ _) ha ⟨(r q.1).1, (k.each _).2⟩ ok).of_nc (nc.mono e6) f i
  cases f with
  | s y => obtain ⟨w, p, hd, rs, ps, a1, a2, a3, a4⟩ | ⟨_, p, -⟩ := g
           · exact ⟨w, p, hd, rs, ps, a1, a2, e6 a3, List.Subset.trans a4 e6⟩
           · cases p
  | _ => exact g
end
section
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
variable (k : DialOk P v0)
theorem bytes_HD (ha : a < 64) {cv re L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (h : AcceptedO (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg lk rr a 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (∃ q ∈ Q, LostHeader (g q.1).ka ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndD net chid pk Kp P a v0 sg ch s D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as st r c nc z f e
  refine Classical.or_iff_not_imp_left.2 fun n => bytes_GD k _ h nc z f fun q m => ?_
  have c := c q m; simp only [nodeR, Bool.and_eq_true, all_eq_true, beq_iff_eq] at c
  obtain ⟨e1, e2, ⟨y, u, e3⟩, e4, e5, e6⟩ := e q m _ rfl
  have d := (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by have := (r q.1).2; omega)]; exact digest_eq.symm.trans e3)).resolve_left fun z => n ⟨q, m, z⟩
  have ok : (evH o (Pt q.1) q.2.1 (st q) (au q)).Ok o (Pt q.1) _ sg lk rr a 1 4094 q.2.1 := ⟨d.1, e4, c.1.1, by have := d.2; rwa [show Leaf.d4 _ 6 = encW _ from rfl, re.de] at this, by
    have w : word2 o (fun _ => none) = word o := by funext f; cases f <;> rfl
    simp only [evH, els2, unit2, opens, w, flatten_cons, flatten_nil, append_nil, map_map, Function.comp_def]; exact Subset.refl _, nofun⟩
  refine ⟨e5, fun s i _ z => let ⟨u, i, j⟩ := mem_flatMap.1 i; e6 (mem_append_right _ (mem_flatMap.2 ⟨u, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)⟩)), fun f i => ?_⟩
  have g := (Ev.sound (k.each q.1).1 (opsQuad_num _ _ _ _) ha ⟨(r q.1).1, (k.each _).2⟩ ok).of_nc (nc.mono e6) f i
  cases f with
  | s y => obtain ⟨w, p, hd, rs, ps, a1, a2, a3, a4⟩ | ⟨_, p, -⟩ := g
           · exact ⟨w, p, hd, rs, ps, a1, a2, e6 a3, List.Subset.trans a4 e6⟩
           · cases p
  | _ => exact g
end
section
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
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg (lk t) (rr t) 0 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostHeader (g q.1).ka ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndB net chid pk Kp P a r v0 hon (RowB o Fr Rec) ch B D vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) := by
  intro o Pt Q vs as st M Fr hn nc z f hl hr e
  obtain ⟨h, ln, c⟩ := h.split
  have e := fun q m => e q m _ rfl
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
end
section
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
theorem node_ED (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {cv re L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2)
    (Lw : List (OIn W4 U Bool)) (Rec : W4 → W4 → Prop)
    (h : AcceptedE (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Lb g Vf xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt (xs.map (·.2.2)) ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let M := fun q : Nat × Pack W4 × Bytes => ownS o (Pt q.1) q.2.1
    let Fr := fun u : EU => u.i ∈ Lw ∧ ∃ q ∈ Q, ∃ y ∈ q.2.1, ∃ j < y.1.As.length, u.x = y.1.spub o (Pt q.1) j ∧ y.1.cc.getD j (zero o) = hc o (cC o u.i)
    (∀ t, 16 < (g t).n) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t f z, lk t f z → ∃ i ∈ Lw, Link o (Pt t) r a i f z ∧ [gC o i.1, cC o i] ⊆ D) → (∀ t f y, rr t f y → ∃ us, y = o.H 1071 us ∧ (1071, us) ∈ D ∧ ∀ u ∈ us, Rec f u) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg (lk t) (rr t) 0 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostHeader (g q.1).ka ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndBD net chid pk Kp P a r v0 (RowB o Fr Rec) ch s.1 B D vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) := by
  intro o Pt Q vs as st M Fr hn nc z f hl hr e
  obtain ⟨h, ln, c⟩ := h.split
  have e := fun q m => e q m _ rfl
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
end
section
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
variable (k : DialOk P v0)
theorem bytes_HP (hB : Tg B) (ha : a < 64) {cv re L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q))
    (h : AcceptedO (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg lk rr a 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndH net chid pk Kp P a v0 sg hon ch B D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ :=
  fun r c nc z f e => (bytes_H k hB ha ob au h r c nc z f e).imp_left fun ⟨q, m, z⟩ => ⟨q, m, (ti q).lost (tk _) (r _).2 z⟩
end
section
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
variable (k : DialOk P v0)
theorem bytes_HDP (ha : a < 64) {cv re L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q))
    (h : AcceptedO (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg lk rr a 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndD net chid pk Kp P a v0 sg ch s D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ :=
  fun r c nc z f e => (bytes_HD k ha ob au h r c nc z f e).imp_left fun ⟨q, m, z⟩ => ⟨q, m, (ti q).lost (tk _) (r _).2 z⟩
end
section
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
theorem node_EP (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {cv re L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2)
    (Lw : List (OIn W4 U Bool)) (Rec : W4 → W4 → Prop)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q))
    (h : AcceptedE (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Lb g Vf xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt (xs.map (·.2.2)) ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let M := fun q : Nat × Pack W4 × Bytes => ownS o (Pt q.1) q.2.1
    let Fr := fun u : EU => u.i ∈ Lw ∧ ∃ q ∈ Q, ∃ y ∈ q.2.1, ∃ j < y.1.As.length, u.x = y.1.spub o (Pt q.1) j ∧ y.1.cc.getD j (zero o) = hc o (cC o u.i)
    (∀ t, 16 < (g t).n) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t f z, lk t f z → ∃ i ∈ Lw, Link o (Pt t) r a i f z ∧ [gC o i.1, cC o i] ⊆ D) → (∀ t f y, rr t f y → ∃ us, y = o.H 1071 us ∧ (1071, us) ∈ D ∧ ∀ u ∈ us, Rec f u) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg (lk t) (rr t) 0 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndB net chid pk Kp P a r v0 hon (RowB o Fr Rec) ch B D vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) :=
  fun y nc z f hl hr e => (node_E k hB rl ob Lw Rec h y nc z f hl hr e).imp_right (·.imp_right (·.imp_left fun ⟨q, m, z⟩ => ⟨q, m, (ti q).lost (tk _) (y _) z⟩))
end
section
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
theorem node_EDP (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {cv re L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2)
    (Lw : List (OIn W4 U Bool)) (Rec : W4 → W4 → Prop)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q))
    (h : AcceptedE (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Lb g Vf xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt (xs.map (·.2.2)) ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let M := fun q : Nat × Pack W4 × Bytes => ownS o (Pt q.1) q.2.1
    let Fr := fun u : EU => u.i ∈ Lw ∧ ∃ q ∈ Q, ∃ y ∈ q.2.1, ∃ j < y.1.As.length, u.x = y.1.spub o (Pt q.1) j ∧ y.1.cc.getD j (zero o) = hc o (cC o u.i)
    (∀ t, 16 < (g t).n) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t f z, lk t f z → ∃ i ∈ Lw, Link o (Pt t) r a i f z ∧ [gC o i.1, cC o i] ⊆ D) → (∀ t f y, rr t f y → ∃ us, y = o.H 1071 us ∧ (1071, us) ∈ D ∧ ∀ u ∈ us, Rec f u) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg (lk t) (rr t) 0 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndBD net chid pk Kp P a r v0 (RowB o Fr Rec) ch s.1 B D vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) :=
  fun y nc z f hl hr e => (node_ED k hB rl ob Lw Rec h y nc z f hl hr e).imp_right (·.imp_right (·.imp_left fun ⟨q, m, z⟩ => ⟨q, m, (ti q).lost (tk _) (y _) z⟩))
end
section
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : Nat → W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
variable (k : DialOk P v0)
theorem bytes_HY (ha : a < 64) {cv re L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q))
    (h : AcceptedO (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H (sg t) lk rr a 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H (sg t) a 1 (au q) (st q) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndY net chid pk Kp P a v0 sg ch s D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as st r c nc z f e
  refine Classical.or_iff_not_imp_left.2 fun n => bytes_GY k _ h nc z f fun q m => ?_
  have c := c q m; simp only [nodeR, Bool.and_eq_true, all_eq_true, beq_iff_eq] at c
  obtain ⟨e1, e2, ⟨y, u, e3⟩, e4, e5, e6⟩ := e q m _ rfl
  have d := (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by have := (r q.1).2; omega)]; exact digest_eq.symm.trans e3)).resolve_left fun z => n ⟨q, m, (ti q).lost (tk _) (r _).2 z⟩
  have ok : (evH o (Pt q.1) q.2.1 (st q) (au q)).Ok o (Pt q.1) _ (sg q.1) lk rr a 1 4094 q.2.1 := ⟨d.1, e4, c.1.1, by have := d.2; rwa [show Leaf.d4 _ 6 = encW _ from rfl, re.de] at this, by
    have w : word2 o (fun _ => none) = word o := by funext f; cases f <;> rfl
    simp only [evH, els2, unit2, opens, w, flatten_cons, flatten_nil, append_nil, map_map, Function.comp_def]; exact Subset.refl _, nofun⟩
  refine ⟨e5, fun s i _ z => let ⟨u, i, j⟩ := mem_flatMap.1 i; e6 (mem_append_right _ (mem_flatMap.2 ⟨u, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)⟩)), fun f i => ?_⟩
  have g := (Ev.sound (k.each q.1).1 (opsQuad_num _ _ _ _) ha ⟨(r q.1).1, (k.each _).2⟩ ok).of_nc (nc.mono e6) f i
  cases f with
  | s y => obtain ⟨w, p, hd, rs, ps, a1, a2, a3, a4⟩ | ⟨_, p, -⟩ := g
           · exact ⟨w, p, hd, rs, ps, a1, a2, e6 a3, List.Subset.trans a4 e6⟩
           · cases p
  | _ => exact g
end
end LedgerRules.RecursiveRows.RecursiveSoundness.DigestEnds
