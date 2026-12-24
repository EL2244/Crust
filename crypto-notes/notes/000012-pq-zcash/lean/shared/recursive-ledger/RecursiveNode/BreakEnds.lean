import RecursiveNode.EncoderDomain
/-! The ends: no collision premise; the loss is a break on distinct encoded inputs (Cfg.Brk). _LW: local kinds; _W: tables tb decoded from the log G; ends_W: the bound. -/
set_option autoImplicit false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
section
variable {net : UInt64} {chid : W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HLW (k : DialOk P v0) (hB : Tg B) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).Fits D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayL (ts t) D) sg lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtW C (ts t)) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndH net chid chid QuadByteHash.p12 P a v0 sg hon ch B (Cfg.wf D) vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ :=
  fun r c z f w e => Classical.or_iff_not_imp_left.2 fun n => bytes_HL k hB ha ob cl au cf ts (Cfg.wf C) tk ti h r c (Cfg.nc_led fun b => n (.inl b)) (fun j l => Cfg.ca_wf (z j l)) (fun t => ⟨Cfg.wf_tg (ancsC_tg _) (f t).1, Cfg.files_wf (k.each t).1 k.base.2 (node_ctx h.toNode t).1 (f t).2.1, (f t).2.2⟩) (fun t => (w t).wdW fun b => n (.inr ⟨t, b⟩)) fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; let ⟨s, e2, e3, e4, e5, e6⟩ := e q m u i
    ⟨⟨fun y l => (s.1 y l).wf.mono fun _ => Cfg.PayL.wf b, fun y l => (s.2.1 y l).wf.mono Cfg.BtW.loc, s.2.2⟩, e2, e3, e4, Cfg.lift_wf e5, Cfg.own_wf own_t2 e6⟩
end
section
variable {net : UInt64} {chid : W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HDLW (k : DialOk P v0) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).Fits D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayL (ts t) D) sg lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtW C (ts t)) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndD net chid chid QuadByteHash.p12 P a v0 sg ch s (Cfg.wf D) vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ :=
  fun r c z f w e => Classical.or_iff_not_imp_left.2 fun n => bytes_HDL k ha ob cl au cf ts (Cfg.wf C) tk ti h r c (Cfg.nc_led fun b => n (.inl b)) (fun j l => Cfg.ca_wf (z j l)) (fun t => ⟨Cfg.wf_tg (ancsC_tg _) (f t).1, Cfg.files_wf (k.each t).1 k.base.2 (node_ctx h.toNode t).1 (f t).2.1, (f t).2.2⟩) (fun t => (w t).wdW fun b => n (.inr ⟨t, b⟩)) fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; let ⟨s, e2, e3, e4, e5, e6⟩ := e q m u i
    ⟨⟨fun y l => (s.1 y l).wf.mono fun _ => Cfg.PayL.wf b, fun y l => (s.2.1 y l).wf.mono Cfg.BtW.loc, s.2.2⟩, e2, e3, e4, Cfg.lift_wf e5, Cfg.own_wf own_t2 e6⟩
end
section
variable {net : UInt64} {chid : W4} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem node_ELW (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2)
    (Lw : List (OIn W4 U Bool)) (Rec : W4 → W4 → Prop)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedE (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Lb g Vf xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt (xs.map (·.2.2)) ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let M := fun q : Nat × Pack W4 × Bytes => ownS o (Pt q.1) q.2.1
    let Fr := fun u : EU => u.i ∈ Lw ∧ ∃ q ∈ Q, ∃ y ∈ q.2.1, ∃ j < y.1.As.length, u.x = y.1.spub o (Pt q.1) j ∧ y.1.cc.getD j (zero o) = hc o (cC o u.i)
    (∀ t, 16 < (g t).n) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t f z, lk t f z → ∃ i ∈ Lw, Link o (Pt t) r a i f z ∧ [gC o i.1, cC o i] ⊆ D) → (∀ t f y, rr t f y → ∃ us, y = o.H 1071 us ∧ (1071, us) ∈ D ∧ ∀ u ∈ us, Rec f u) →
    (∀ t, (cf t).Fits D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2 → let t := q.1
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayL (ts t) D) sg (lk t) (rr t) 0 (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtW C (ts t)) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndB net chid chid QuadByteHash.p12 P a r v0 hon (RowB o Fr Rec) ch B (Cfg.wf D) vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) :=
  fun r z f hl hr w e => Classical.or_iff_not_imp_left.2 fun n => node_EL k hB rl ob cl Lw Rec cf ts (Cfg.wf C) tk ti h r (Cfg.nc_led fun b => n (.inl b)) (fun j l => Cfg.ca_wf (z j l)) (fun t => ⟨Cfg.wf_tg (ancsC_tg _) (f t).1, Cfg.files_wf (k.each t).1 k.base.2 (node_ctx h.split.1.toNode t).1 (f t).2.1, (f t).2.2⟩) (fun t f z u => (hl t f z u).imp fun _ => .imp_right (.imp_right Cfg.gc_wf)) (fun t f z u => (hr t f z u).imp fun _ => .imp_right (.imp_left (Cfg.wf_pl · (by simp [Cfg.Pl])))) (fun t => (w t).wdW fun b => n (.inr ⟨t, b⟩)) fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; let ⟨s, e2, e3, e4, e5, e6⟩ := e q m u i
    ⟨⟨fun y l => (s.1 y l).wf.mono fun _ => Cfg.PayL.wf b, fun y l => (s.2.1 y l).wf.mono Cfg.BtW.loc, s.2.2⟩, e2, e3, e4, Cfg.lift_wf e5, Cfg.own_wf Cfg.ownB_t2 e6⟩
end
section
variable {net : UInt64} {chid : W4} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem node_EDLW (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2)
    (Lw : List (OIn W4 U Bool)) (Rec : W4 → W4 → Prop)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedE (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Lb g Vf xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt (xs.map (·.2.2)) ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let M := fun q : Nat × Pack W4 × Bytes => ownS o (Pt q.1) q.2.1
    let Fr := fun u : EU => u.i ∈ Lw ∧ ∃ q ∈ Q, ∃ y ∈ q.2.1, ∃ j < y.1.As.length, u.x = y.1.spub o (Pt q.1) j ∧ y.1.cc.getD j (zero o) = hc o (cC o u.i)
    (∀ t, 16 < (g t).n) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t f z, lk t f z → ∃ i ∈ Lw, Link o (Pt t) r a i f z ∧ [gC o i.1, cC o i] ⊆ D) → (∀ t f y, rr t f y → ∃ us, y = o.H 1071 us ∧ (1071, us) ∈ D ∧ ∀ u ∈ us, Rec f u) →
    (∀ t, (cf t).Fits D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2 → let t := q.1
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayL (ts t) D) sg (lk t) (rr t) 0 (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtW C (ts t)) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndBD net chid chid QuadByteHash.p12 P a r v0 (RowB o Fr Rec) ch s.1 B (Cfg.wf D) vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) :=
  fun r z f hl hr w e => Classical.or_iff_not_imp_left.2 fun n => node_EDL k hB rl ob cl Lw Rec cf ts (Cfg.wf C) tk ti h r (Cfg.nc_led fun b => n (.inl b)) (fun j l => Cfg.ca_wf (z j l)) (fun t => ⟨Cfg.wf_tg (ancsC_tg _) (f t).1, Cfg.files_wf (k.each t).1 k.base.2 (node_ctx h.split.1.toNode t).1 (f t).2.1, (f t).2.2⟩) (fun t f z u => (hl t f z u).imp fun _ => .imp_right (.imp_right Cfg.gc_wf)) (fun t f z u => (hr t f z u).imp fun _ => .imp_right (.imp_left (Cfg.wf_pl · (by simp [Cfg.Pl])))) (fun t => (w t).wdW fun b => n (.inr ⟨t, b⟩)) fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; let ⟨s, e2, e3, e4, e5, e6⟩ := e q m u i
    ⟨⟨fun y l => (s.1 y l).wf.mono fun _ => Cfg.PayL.wf b, fun y l => (s.2.1 y l).wf.mono Cfg.BtW.loc, s.2.2⟩, e2, e3, e4, Cfg.lift_wf e5, Cfg.own_wf Cfg.ownB_t2 e6⟩
end
section
variable {net : UInt64} {chid : W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : Nat → W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HYLW (k : DialOk P v0) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).Fits D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayL (ts t) D) (sg t) lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtW C (ts t)) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H (sg t) a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndY net chid chid QuadByteHash.p12 P a v0 sg ch s (Cfg.wf D) vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ :=
  fun r c z f w e => Classical.or_iff_not_imp_left.2 fun n => bytes_HYL k ha ob cl au cf ts (Cfg.wf C) tk ti h r c (Cfg.nc_led fun b => n (.inl b)) (fun j l => Cfg.ca_wf (z j l)) (fun t => ⟨Cfg.wf_tg (ancsC_tg _) (f t).1, Cfg.files_wf (k.each t).1 k.base.2 (node_ctx h.toNode t).1 (f t).2.1, (f t).2.2⟩) (fun t => (w t).wdW fun b => n (.inr ⟨t, b⟩)) fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; let ⟨s, e2, e3, e4, e5, e6⟩ := e q m u i
    ⟨⟨fun y l => (s.1 y l).wf.mono fun _ => Cfg.PayL.wf b, fun y l => (s.2.1 y l).wf.mono Cfg.BtW.loc, s.2.2⟩, e2, e3, e4, Cfg.lift_wf e5, Cfg.own_wf own_t2 e6⟩
end
section
variable {chid : W4} {G : CompiledCircuits.Cfg.Lg} {tb : CompiledCircuits.Cfg.Tbs} (lg : Cfg.Tabs chid G tb)
include lg
section
variable {net : UInt64} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HW (k : DialOk P v0) (hB : Tg B) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).Fits D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayJ (ts t) G D tb) sg lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtJ (ts t) G C tb) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndH net chid chid QuadByteHash.p12 P a v0 sg hon ch B (Cfg.wf D) vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ :=
  fun r c z f w e => bytes_HLW k hB ha ob cl au cf ts C tk ti h r c z f w fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; (e q m u i).imp_left fun s => ⟨fun y l => (s.1 y l).mono (Cfg.PayJ.loc lg j.1 j.2.2.1), fun y l => (s.2.1 y l).mono (Cfg.BtJ.wf lg j.1 j.2.2.1 b), s.2.2⟩
end
section
variable {net : UInt64} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HDW (k : DialOk P v0) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).Fits D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayJ (ts t) G D tb) sg lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtJ (ts t) G C tb) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndD net chid chid QuadByteHash.p12 P a v0 sg ch s (Cfg.wf D) vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ :=
  fun r c z f w e => bytes_HDLW k ha ob cl au cf ts C tk ti h r c z f w fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; (e q m u i).imp_left fun s => ⟨fun y l => (s.1 y l).mono (Cfg.PayJ.loc lg j.1 j.2.2.1), fun y l => (s.2.1 y l).mono (Cfg.BtJ.wf lg j.1 j.2.2.1 b), s.2.2⟩
end
section
variable {net : UInt64} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem node_EW (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2)
    (Lw : List (OIn W4 U Bool)) (Rec : W4 → W4 → Prop)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedE (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Lb g Vf xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt (xs.map (·.2.2)) ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let M := fun q : Nat × Pack W4 × Bytes => ownS o (Pt q.1) q.2.1
    let Fr := fun u : EU => u.i ∈ Lw ∧ ∃ q ∈ Q, ∃ y ∈ q.2.1, ∃ j < y.1.As.length, u.x = y.1.spub o (Pt q.1) j ∧ y.1.cc.getD j (zero o) = hc o (cC o u.i)
    (∀ t, 16 < (g t).n) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t f z, lk t f z → ∃ i ∈ Lw, Link o (Pt t) r a i f z ∧ [gC o i.1, cC o i] ⊆ D) → (∀ t f y, rr t f y → ∃ us, y = o.H 1071 us ∧ (1071, us) ∈ D ∧ ∀ u ∈ us, Rec f u) →
    (∀ t, (cf t).Fits D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2 → let t := q.1
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayJ (ts t) G D tb) sg (lk t) (rr t) 0 (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtJ (ts t) G C tb) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndB net chid chid QuadByteHash.p12 P a r v0 hon (RowB o Fr Rec) ch B (Cfg.wf D) vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) :=
  fun r z f hl hr w e => node_ELW k hB rl ob cl Lw Rec cf ts C tk ti h r z f hl hr w fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; (e q m u i).imp_left fun s => ⟨fun y l => (s.1 y l).mono (Cfg.PayJ.loc lg j.1 j.2.2.1), fun y l => (s.2.1 y l).mono (Cfg.BtJ.wf lg j.1 j.2.2.1 b), s.2.2⟩
end
section
variable {net : UInt64} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem node_EDW (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2)
    (Lw : List (OIn W4 U Bool)) (Rec : W4 → W4 → Prop)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedE (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Lb g Vf xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt (xs.map (·.2.2)) ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let M := fun q : Nat × Pack W4 × Bytes => ownS o (Pt q.1) q.2.1
    let Fr := fun u : EU => u.i ∈ Lw ∧ ∃ q ∈ Q, ∃ y ∈ q.2.1, ∃ j < y.1.As.length, u.x = y.1.spub o (Pt q.1) j ∧ y.1.cc.getD j (zero o) = hc o (cC o u.i)
    (∀ t, 16 < (g t).n) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t f z, lk t f z → ∃ i ∈ Lw, Link o (Pt t) r a i f z ∧ [gC o i.1, cC o i] ⊆ D) → (∀ t f y, rr t f y → ∃ us, y = o.H 1071 us ∧ (1071, us) ∈ D ∧ ∀ u ∈ us, Rec f u) →
    (∀ t, (cf t).Fits D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2 → let t := q.1
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayJ (ts t) G D tb) sg (lk t) (rr t) 0 (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtJ (ts t) G C tb) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndBD net chid chid QuadByteHash.p12 P a r v0 (RowB o Fr Rec) ch s.1 B (Cfg.wf D) vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) :=
  fun r z f hl hr w e => node_EDLW k hB rl ob cl Lw Rec cf ts C tk ti h r z f hl hr w fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; (e q m u i).imp_left fun s => ⟨fun y l => (s.1 y l).mono (Cfg.PayJ.loc lg j.1 j.2.2.1), fun y l => (s.2.1 y l).mono (Cfg.BtJ.wf lg j.1 j.2.2.1 b), s.2.2⟩
end
section
variable {net : UInt64} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : Nat → W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HYW (k : DialOk P v0) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).Fits D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayJ (ts t) G D tb) (sg t) lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtJ (ts t) G C tb) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H (sg t) a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndY net chid chid QuadByteHash.p12 P a v0 sg ch s (Cfg.wf D) vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ :=
  fun r c z f w e => bytes_HYLW k ha ob cl au cf ts C tk ti h r c z f w fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; (e q m u i).imp_left fun s => ⟨fun y l => (s.1 y l).mono (Cfg.PayJ.loc lg j.1 j.2.2.1), fun y l => (s.2.1 y l).mono (Cfg.BtJ.wf lg j.1 j.2.2.1 b), s.2.2⟩
end
end
open TowerProofs in
/-- With one ideal cipher on both slices and any adversary of Q calls, the log is good except with the stated probability (Cfg.both). This theorem restates that bound: on a good log, the five lemmas named under type_of% apply. Each keeps its own hypotheses and its own alternatives, such as a hash collision, which are not bounded here. -/
theorem ends_W (chid : W4) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ ∃ tb, ∃ lg : Cfg.Tabs chid (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) tb, type_of% (@bytes_HW _ _ _ lg) ∧ type_of% (@bytes_HDW _ _ _ lg) ∧ type_of% (@node_EW _ _ _ lg) ∧ type_of% (@node_EDW _ _ _ lg) ∧ type_of% (@bytes_HYW _ _ _ lg)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140 + 1 / 2 ^ 160) + Q ^ 2 / 2 ^ 256) :=
  (Ideal.Pr_mono _ fun _ => mt fun b => b.tabs.imp fun _ lg => ⟨lg, @bytes_HW _ _ _ lg, @bytes_HDW _ _ _ lg, @node_EW _ _ _ lg, @node_EDW _ _ _ lg, @bytes_HYW _ _ _ lg⟩).trans (Cfg.both chid q A hQ)
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HLW
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HDLW
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_ELW
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_EDLW
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HYLW
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HW
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HDW
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_EW
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_EDW
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HYW
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.ends_W
