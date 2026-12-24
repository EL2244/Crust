import RecursiveNode.BreakEnds
import RecursiveNode.OwnRunDecode
/-! The ends: as ends_W, each table being the decode of the object's own run (Cfg.dec_one, met). -/
set_option autoImplicit false
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.RecursiveRows CompiledCircuits.FrameRows List TowerProofs
attribute [local irreducible] ServiceTables.checkAsk ServiceTables.okAll ServicePolyTest.omOk HiddenChild.checkAsk HiddenChild.okAll CompiledPolyTest.omOk Rel.checkCL
theorem BtK.wf {c : Cfg} {h pk G G' C x} (t : GoodQ pk G) (t' : GoodS pk G') (e : c.chid = pk) (tw : c.two = 0) (hP : c.P.Ok) : c.BtK h G G' C x → c.BtW C h x
  | .inl ⟨p, L, ⟨o, _, _, _, _, k, u⟩, b⟩ => have ⟨T, z, _, i⟩ := t.2 c h e _ _ _ _ _ _ _ _ _ (h_nat false) k _ o.1 o.2.1 o.2.2; have i := (CkQ.cut tw ⟨_, _, _, _, k⟩).2.2.1 _ _ _ i
    ⟨t.1.fill o, false, p, L, ⟨_, _, _, _, k⟩, b, _, (inn_x i).2 _ _ rfl rfl, rows_rt (wf_Q (by rw [rows_x]; exact rows_wf ((innerQuad_iff _ true 13 hP ..).1 (i.2 _ _ rfl rfl)).1.1) (u T z))⟩
  | .inr ⟨p, L, ⟨o, _, _, _, _, k, u⟩, b⟩ => have ⟨T, z, i⟩ := t'.2 c h e _ _ _ _ _ _ _ _ _ (h_nat true) k _ o.1 o.2.1 o.2.2
    ⟨t'.1.fill o, true, p, L, ⟨_, _, _, _, k⟩, b, i.kid (rt_rt fun _ m => mem_filter.2 ⟨u T z m, (mem_filter.1 (calls_s _ (rt_sub m))).2⟩)⟩
variable (pk : W4) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q)
include q hQ
/-- the two bounds add, each at all Q calls -/
theorem bothK : TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ (GoodQ pk (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) ∧ GoodS pk (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅))) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140 + 1 / 2 ^ 160) + Q ^ 2 / 2 ^ 256) :=
  (Ideal.Pr_mono _ fun _ => not_and_or.1).trans ((Ideal.Pr_or ..).trans ((add_le_add (goodQ pk q A hQ) (goodS pk q A hQ)).trans (le_of_eq (by ring))))
/-- the same on the raw events -/
theorem allKRaw (k : HiddenChild.okAll (HiddenChild.chid pk) = true ∧ CompiledPolyTest.omOk (HiddenChild.SP pk) = true) (s : ServiceTables.okAll (ServiceTables.chid pk) = true ∧ ServicePolyTest.omOk (ServiceTables.SP pk) = true) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ (AllK pk (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) ∧ AllSK pk (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅))) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140 + 1 / 2 ^ 160) + Q ^ 2 / 2 ^ 256) :=
  (Ideal.Pr_mono _ fun _ => not_and_or.1).trans ((Ideal.Pr_or ..).trans ((add_le_add (HiddenChild.child_know k.1 ((CompiledPolyTest.omOk_eq _).symm.trans k.2) q A hQ) (ServiceTables.child_know s.1 ((ServicePolyTest.omOk_eq _).symm.trans s.2) q A hQ)).trans (le_of_eq (by ring))))
end CompiledCircuits.Cfg
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
section
variable {chid : W4} {G : CompiledCircuits.Cfg.Lg} (lg : Cfg.GoodQ chid G ∧ Cfg.GoodS chid G)
include lg
section
variable {net : UInt64} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HX (k : DialOk P v0) (hB : Tg B) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).Fits D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayK (ts t) G D) sg lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtK (ts t) G G C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndH net chid chid QuadByteHash.p12 P a v0 sg hon ch B (Cfg.wf D) vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ :=
  fun r c z f w e => bytes_HLW k hB ha ob cl au cf ts C tk ti h r c z f w fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; (e q m u i).imp_left fun s => ⟨fun y l => (s.1 y l).mono (Cfg.PayK.loc lg.1 j.1 j.2.2.1), fun y l => (s.2.1 y l).mono (Cfg.BtK.wf lg.1 lg.2 j.1 j.2.2.1 b), s.2.2⟩
end
section
variable {net : UInt64} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HDX (k : DialOk P v0) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).Fits D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayK (ts t) G D) sg lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtK (ts t) G G C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndD net chid chid QuadByteHash.p12 P a v0 sg ch s (Cfg.wf D) vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ :=
  fun r c z f w e => bytes_HDLW k ha ob cl au cf ts C tk ti h r c z f w fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; (e q m u i).imp_left fun s => ⟨fun y l => (s.1 y l).mono (Cfg.PayK.loc lg.1 j.1 j.2.2.1), fun y l => (s.2.1 y l).mono (Cfg.BtK.wf lg.1 lg.2 j.1 j.2.2.1 b), s.2.2⟩
end
section
variable {net : UInt64} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem node_EX (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2)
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
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayK (ts t) G D) sg (lk t) (rr t) 0 (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtK (ts t) G G C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndB net chid chid QuadByteHash.p12 P a r v0 hon (RowB o Fr Rec) ch B (Cfg.wf D) vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) :=
  fun r z f hl hr w e => node_ELW k hB rl ob cl Lw Rec cf ts C tk ti h r z f hl hr w fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; (e q m u i).imp_left fun s => ⟨fun y l => (s.1 y l).mono (Cfg.PayK.loc lg.1 j.1 j.2.2.1), fun y l => (s.2.1 y l).mono (Cfg.BtK.wf lg.1 lg.2 j.1 j.2.2.1 b), s.2.2⟩
end
section
variable {net : UInt64} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem node_EDX (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2)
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
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayK (ts t) G D) sg (lk t) (rr t) 0 (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtK (ts t) G G C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndBD net chid chid QuadByteHash.p12 P a r v0 (RowB o Fr Rec) ch s.1 B (Cfg.wf D) vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) :=
  fun r z f hl hr w e => node_EDLW k hB rl ob cl Lw Rec cf ts C tk ti h r z f hl hr w fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; (e q m u i).imp_left fun s => ⟨fun y l => (s.1 y l).mono (Cfg.PayK.loc lg.1 j.1 j.2.2.1), fun y l => (s.2.1 y l).mono (Cfg.BtK.wf lg.1 lg.2 j.1 j.2.2.1 b), s.2.2⟩
end
section
variable {net : UInt64} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : Nat → W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HYX (k : DialOk P v0) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).Fits D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayK (ts t) G D) (sg t) lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtK (ts t) G G C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H (sg t) a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkC C (ts t)) ∨
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndY net chid chid QuadByteHash.p12 P a v0 sg ch s (Cfg.wf D) vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ :=
  fun r c z f w e => bytes_HYLW k ha ob cl au cf ts C tk ti h r c z f w fun q m u i => have j := (w q.1).fit.2; have b : (cf q.1).P.Ok := j.2.1 ▸ (k.each q.1).1; (e q m u i).imp_left fun s => ⟨fun y l => (s.1 y l).mono (Cfg.PayK.loc lg.1 j.1 j.2.2.1), fun y l => (s.2.1 y l).mono (Cfg.BtK.wf lg.1 lg.2 j.1 j.2.2.1 b), s.2.2⟩
end
end
open TowerProofs in
/-- With one ideal cipher on both slices and any adversary of Q calls, the log is good except with the stated probability (Cfg.bothK). This theorem restates that bound: on a good log, the five lemmas named under type_of% apply. Each keeps its own hypotheses and its own alternatives, such as a hash collision, which are not bounded here. -/
theorem ends_X (chid : W4) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ ∃ lg, type_of% (@bytes_HX chid (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) lg) ∧ type_of% (@bytes_HDX chid (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) lg) ∧ type_of% (@node_EX chid (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) lg) ∧ type_of% (@node_EDX chid (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) lg) ∧ type_of% (@bytes_HYX chid (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) lg)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140 + 1 / 2 ^ 160) + Q ^ 2 / 2 ^ 256) :=
  (Ideal.Pr_mono _ fun _ => mt fun lg => ⟨lg, @bytes_HX _ _ lg, @bytes_HDX _ _ lg, @node_EX _ _ lg, @node_EDX _ _ lg, @bytes_HYX _ _ lg⟩).trans (Cfg.bothK chid q A hQ)
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms CompiledCircuits.Cfg.allKRaw
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HX
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HDX
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_EX
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_EDX
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HYX
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.ends_X
