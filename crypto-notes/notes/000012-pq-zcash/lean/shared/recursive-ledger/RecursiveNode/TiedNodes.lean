import RecursiveNode.BlockBytesNode
import RecursiveNode.KeyedTies
/-! The ends: the objects are of kinds that carry the computed keys and trap of (network, chain id), all headers have 10 words or more; so the loss is a keyed collision on read words or a preimage of that string. -/
set_option autoImplicit false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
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
    (∀ q ∈ Q, ∀ z, Vf q.1 (g q.1).top ((g q.1).rk + 2) z q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg (lk t) (rr t) 0 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndB net chid pk Kp P a r v0 hon (RowB o Fr Rec) ch B D vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) :=
  fun y nc z f hl hr e => (node_E k hB rl ob Lw Rec h y nc z f hl hr e).imp_right (·.imp_right (·.imp_left fun ⟨q, m, z⟩ => ⟨q, m, (ti q).lost (tk _) (y _) z⟩))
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
    (∀ q ∈ Q, ∀ z, Vf q.1 (g q.1).top ((g q.1).rk + 2) z q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg (lk t) (rr t) 0 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndBD net chid pk Kp P a r v0 (RowB o Fr Rec) ch s.1 B D vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) :=
  fun y nc z f hl hr e => (node_ED k hB rl ob Lw Rec h y nc z f hl hr e).imp_right (·.imp_right (·.imp_left fun ⟨q, m, z⟩ => ⟨q, m, (ti q).lost (tk _) (y _) z⟩))
end
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_EP
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_EDP
