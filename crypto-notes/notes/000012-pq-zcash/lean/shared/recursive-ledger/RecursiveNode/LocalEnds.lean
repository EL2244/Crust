import RecursiveNode.ChildAttests
import RecursiveNode.DigestEnds
/-! The LOCAL ends with cache and service joined: no TwoLoose, no log; an object with a child comes with CachedHistory.Kid. -/
set_option autoImplicit false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
theorem Tied.left {net chid l r} (t : Tied net chid (l ++ r)) : Tied net chid l := ⟨fun x m => t.1 x (mem_append_left _ m), fun x m => t.2 x (by rw [heads2, flatMap_append]; exact mem_append_left _ m)⟩
theorem LostP.more {net chid m l} (r) (t : LostP net chid m l) : LostP net chid m (l ++ r) :=
  have s : m :: heads2 l ⊆ m :: heads2 (l ++ r) := cons_subset_cons _ (by simp only [heads2, flatMap_append]; exact subset_append_left ..)
  t.imp (fun ⟨a, u, b, v, e⟩ => ⟨a, s u, b, s v, e⟩) fun ⟨x, u, e⟩ => ⟨x, mem_append_left _ u, e⟩
section
variable {net : UInt64} {chid : W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HL (k : DialOk P v0) (hB : Tg B) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → NC o.H (zero o) D → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).Wd (ts t) D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayL (ts t) D) sg lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtL (ts t) C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndH net chid chid QuadByteHash.p12 P a v0 sg hon ch B D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as st r c nc z f w e
  by_cases n : ∃ q ∈ Q, LostHeader kA ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)
  · exact .inl (n.imp fun q n => ⟨n.1, (ti q).lost rfl (r _).2 n.2⟩)
  exact (DigestEnds.bytes_HP (dp := 5) (D := D) (cv := (cf 0).cv) (re := (w 0).real) k hB ha ob au tk (fun q => (ti q).left) h r c nc z f fun q m u i => let ⟨e1, e2, e3, e4, e5, e6⟩ := e q m u i; let j := (w q.1).stamp ⟨(k.each _).1, (node_ctx h.toNode q.1).1, (f _).1, (f _).2.1, z, (f _).2.2.1, (f _).2.2.2, k.base.2⟩ e1.1 e1.2.1 e1.2.2 e5 (fun l => n ⟨q, m, l⟩); ⟨tk _ ▸ j.1 _ _, e2, e3, e4, j.2, e6⟩).imp_left fun ⟨q, m, z⟩ => ⟨q, m, z.more _⟩
end
section
variable {net : UInt64} {chid : W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HDL (k : DialOk P v0) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → NC o.H (zero o) D → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).Wd (ts t) D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayL (ts t) D) sg lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtL (ts t) C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndD net chid chid QuadByteHash.p12 P a v0 sg ch s D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as st r c nc z f w e
  by_cases n : ∃ q ∈ Q, LostHeader kA ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)
  · exact .inl (n.imp fun q n => ⟨n.1, (ti q).lost rfl (r _).2 n.2⟩)
  exact (DigestEnds.bytes_HDP (dp := 5) (D := D) (cv := (cf 0).cv) (re := (w 0).real) k ha ob au tk (fun q => (ti q).left) h r c nc z f fun q m u i => let ⟨e1, e2, e3, e4, e5, e6⟩ := e q m u i; let j := (w q.1).stamp ⟨(k.each _).1, (node_ctx h.toNode q.1).1, (f _).1, (f _).2.1, z, (f _).2.2.1, (f _).2.2.2, k.base.2⟩ e1.1 e1.2.1 e1.2.2 e5 (fun l => n ⟨q, m, l⟩); ⟨tk _ ▸ j.1 _ _, e2, e3, e4, j.2, e6⟩).imp_left fun ⟨q, m, z⟩ => ⟨q, m, z.more _⟩
end
section
variable {net : UInt64} {chid : W4} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem node_EL (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2)
    (Lw : List (OIn W4 U Bool)) (Rec : W4 → W4 → Prop)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedE (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Lb g Vf xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt (xs.map (·.2.2)) ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let M := fun q : Nat × Pack W4 × Bytes => ownS o (Pt q.1) q.2.1
    let Fr := fun u : EU => u.i ∈ Lw ∧ ∃ q ∈ Q, ∃ y ∈ q.2.1, ∃ j < y.1.As.length, u.x = y.1.spub o (Pt q.1) j ∧ y.1.cc.getD j (zero o) = hc o (cC o u.i)
    (∀ t, 16 < (g t).n) → NC o.H (zero o) D → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t f z, lk t f z → ∃ i ∈ Lw, Link o (Pt t) r a i f z ∧ [gC o i.1, cC o i] ⊆ D) → (∀ t f y, rr t f y → ∃ us, y = o.H 1071 us ∧ (1071, us) ∈ D ∧ ∀ u ∈ us, Rec f u) →
    (∀ t, (cf t).Wd (ts t) D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2 → let t := q.1
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayL (ts t) D) sg (lk t) (rr t) 0 (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtL (ts t) C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndB net chid chid QuadByteHash.p12 P a r v0 hon (RowB o Fr Rec) ch B D vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) := by
  intro o Pt Q vs as st M Fr y nc z f hl hr w e
  by_cases n : ∃ q ∈ Q, LostHeader kA ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q ++ cl q)
  · exact ⟨h.split.2.1, fun q m => (h.split.2.2 q m).1, .inl (n.imp fun q n => ⟨n.1, (ti q).lost rfl (y _) n.2⟩)⟩
  exact (DigestEnds.node_EP (dp := 5) (D := D) (cv := (cf 0).cv) (re := (w 0).real) k hB rl ob Lw Rec tk (fun q => (ti q).left) h y nc z f hl hr fun q m u i => let ⟨e1, e2, e3, e4, e5, e6⟩ := e q m u i; let j := (w q.1).stamp ⟨(k.each _).1, (node_ctx h.split.1.toNode q.1).1, (f _).1, (f _).2.1, z, (f _).2.2.1, (f _).2.2.2, k.base.2⟩ e1.1 e1.2.1 e1.2.2 e5 (fun l => n ⟨q, m, l⟩); ⟨tk _ ▸ j.1 _ _, e2, e3, e4, j.2, e6⟩).imp_right (·.imp_right (·.imp_left fun ⟨q, m, z⟩ => ⟨q, m, z.more _⟩))
end
section
variable {net : UInt64} {chid : W4} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem node_EDL (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2)
    (Lw : List (OIn W4 U Bool)) (Rec : W4 → W4 → Prop)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedE (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Lb g Vf xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt (xs.map (·.2.2)) ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let M := fun q : Nat × Pack W4 × Bytes => ownS o (Pt q.1) q.2.1
    let Fr := fun u : EU => u.i ∈ Lw ∧ ∃ q ∈ Q, ∃ y ∈ q.2.1, ∃ j < y.1.As.length, u.x = y.1.spub o (Pt q.1) j ∧ y.1.cc.getD j (zero o) = hc o (cC o u.i)
    (∀ t, 16 < (g t).n) → NC o.H (zero o) D → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t f z, lk t f z → ∃ i ∈ Lw, Link o (Pt t) r a i f z ∧ [gC o i.1, cC o i] ⊆ D) → (∀ t f y, rr t f y → ∃ us, y = o.H 1071 us ∧ (1071, us) ∈ D ∧ ∀ u ∈ us, Rec f u) →
    (∀ t, (cf t).Wd (ts t) D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2 → let t := q.1
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayL (ts t) D) sg (lk t) (rr t) 0 (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtL (ts t) C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndBD net chid chid QuadByteHash.p12 P a r v0 (RowB o Fr Rec) ch s.1 B D vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) := by
  intro o Pt Q vs as st M Fr y nc z f hl hr w e
  by_cases n : ∃ q ∈ Q, LostHeader kA ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q ++ cl q)
  · exact ⟨h.split.2.1, fun q m => (h.split.2.2 q m).1, .inl (n.imp fun q n => ⟨n.1, (ti q).lost rfl (y _) n.2⟩)⟩
  exact (DigestEnds.node_EDP (dp := 5) (D := D) (cv := (cf 0).cv) (re := (w 0).real) k hB rl ob Lw Rec tk (fun q => (ti q).left) h y nc z f hl hr fun q m u i => let ⟨e1, e2, e3, e4, e5, e6⟩ := e q m u i; let j := (w q.1).stamp ⟨(k.each _).1, (node_ctx h.split.1.toNode q.1).1, (f _).1, (f _).2.1, z, (f _).2.2.1, (f _).2.2.2, k.base.2⟩ e1.1 e1.2.1 e1.2.2 e5 (fun l => n ⟨q, m, l⟩); ⟨tk _ ▸ j.1 _ _, e2, e3, e4, j.2, e6⟩).imp_right (·.imp_right (·.imp_left fun ⟨q, m, z⟩ => ⟨q, m, z.more _⟩))
end
section
variable {net : UInt64} {chid : W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : Nat → W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HYL (k : DialOk P v0) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → NC o.H (zero o) D → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).Wd (ts t) D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayL (ts t) D) (sg t) lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtL (ts t) C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H (sg t) a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndY net chid chid QuadByteHash.p12 P a v0 sg ch s D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as st r c nc z f w e
  by_cases n : ∃ q ∈ Q, LostHeader kA ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)
  · exact .inl (n.imp fun q n => ⟨n.1, (ti q).lost rfl (r _).2 n.2⟩)
  exact (DigestEnds.bytes_HY (dp := 5) (D := D) (cv := (cf 0).cv) (re := (w 0).real) k ha ob au tk (fun q => (ti q).left) h r c nc z f fun q m u i => let ⟨e1, e2, e3, e4, e5, e6⟩ := e q m u i; let j := (w q.1).stamp ⟨(k.each _).1, (node_ctx h.toNode q.1).1, (f _).1, (f _).2.1, z, (f _).2.2.1, (f _).2.2.2, k.base.2⟩ e1.1 e1.2.1 e1.2.2 e5 (fun l => n ⟨q, m, l⟩); ⟨tk _ ▸ j.1 _ _, e2, e3, e4, j.2, e6⟩).imp_left fun ⟨q, m, z⟩ => ⟨q, m, z.more _⟩
end
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HL
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HDL
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_EL
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_EDL
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HYL
