import RecursiveNode.DecodedEnds
/-! The ends of ends_X for any chain id: chains are rooted at Eb 9 = H_1043(0); only an object of hv asks Eb 9 = KA0. -/
set_option autoImplicit false
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness CompiledCircuits.FrameRows List
variable (c : Cfg) (h : c.ts = 1) (G : Lg) (D C : Cs W4)
def BtY (x : Ob) : Prop := c.HsK h G C x ∨ c.Eb 9 = ChildRows.KA0 ∧ c.HvK h G C x
def FitY (net : UInt64) (chid : W4) (P : LedgerRules.ChainCircuits.Par) (v : Dial) : Prop := (c.nt = net ∧ c.chid = chid ∧ c.P = P ∧ c.two = 0 ∧ 13 = v.d ∧ 8 = v.m) ∧ D ⊆ C
def BrkY : Prop := Brk c.nt c.chid true (c.IQ h).x.o.H (rtc (c.IQ h).x.o (·.a) (c.Eb 9) (wf C))
variable {c h G D C}
attribute [local irreducible] ServiceTables.checkAsk ServiceTables.okAll ServicePolyTest.omOk HiddenChild.checkAsk HiddenChild.okAll CompiledPolyTest.omOk Rel.checkCL
theorem ncY (n : ¬ c.BrkY h C) : NC (c.IQ h).x.o.H (zero (c.IQ h).o) (rt (c.IQ h).x.o (c.Eb 9) (wf C)) := by
  rw [BrkY, rtc_eq (o := (c.IQ h).x.o) fun w => congrArg (·.a) (n2_quad c.nt c.chid c.chid QuadByteHash.p12 w 0)] at n
  refine (show zero (c.IQ h).o = .z from pk_eq c.nt c.chid 0 0 0 0) ▸ brk_of (fun _ m => mem_filter.2 ⟨m, (mem_filter.1 (rt_sub m)).2⟩) (fun _ y m t => ?_) (fun _ _ z => x_other _ (fun e => z ⟨rfl, e⟩) _) n
  obtain ⟨x, r, -, rfl⟩ := rt_key m t
  exact ⟨_, x.1, x.2, congrArg (fun z => [_, _, z]) (n2_quad c.nt c.chid c.chid QuadByteHash.p12 _ 0), dg_ok h ..⟩
variable {net : UInt64} {chid : W4} {P : LedgerRules.ChainCircuits.Par} {v : Dial} (w : c.FitY D C net chid P v)
include w h
theorem FitY.real : RealOn (opsQuadK net chid chid QuadByteHash.p12) realC c.cv decW encW := by obtain ⟨rfl, rfl, -⟩ := w.1; exact (c.IQ h).real
theorem FitY.stamp (lg : GoodQ chid G ∧ GoodS chid G) (n : ¬ c.BrkY h C) {sg lk rr a vs as m} {ob cl : List O2} : let o := opsQuadK net chid chid QuadByteHash.p12; Ctx o P v.d v.m 5 (wf D) vs as → (∀ y ∈ ob, c.Obj h C (c.PayK h G D) sg lk rr a cl y) →
    (∀ y ∈ cl, c.CObj h C c.Eb (c.BtY h G C) y) → Links (cl.map (·.1)) → liftC o (lifts ((ob.flatMap (·.2.2)).flatMap (·.base))) ⊆ wf D → ¬ LostHeader kA m (ob ++ cl) →
    (∀ cv re, ∀ y ∈ ob, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ P (outQuad P true v.d v.m) sg lk rr a 1 kA y) ∧ TwoLoose o P v.d v.m 5 (wf D) vs as ((ob.flatMap (·.2.2)).flatMap (·.base)) := by
  obtain ⟨⟨rfl, rfl, rfl, t, d, e⟩, sb⟩ := w; rw [← d, ← e]
  intro o x g k l f z; have y := (x.mono (wf_mono sb)).rt (o := (c.IQ h).x.o) (k0 := c.Eb 9); have nc := ncY n
  refine (Cfg.stamp (Hv := c.BtY h G C) t x.1 nc (empQuad c h) (fun u b => ?_) y (fun _ m => y.2.2.2.1 (files_px (o := (c.IQ h).o) _ _ _ ▸ m))
    (fun y m => ((g y m).wf.mono fun f p => (PayK.loc lg.1 rfl t f p).wf x.1).rt) (fun y m => (k y m).wf.rt (cwQuad 9)) l f z).imp_left fun z _ _ => z
  obtain ⟨p, L, ⟨o, _, _, _, _, k, r⟩, b⟩ | ⟨ka, b⟩ := b
  · obtain ⟨T, a, -, i⟩ := lg.1.2 c h rfl _ _ _ _ _ _ _ _ _ (h_nat false) k _ o.1 o.2.1 o.2.2
    obtain ⟨-, -, e3, _, _, _, q⟩ := CkQ.cut t ⟨_, _, _, _, k⟩; have i := e3 _ _ _ i; have s := lg.1.1.fill o
    exact ⟨s, fun _ f => (bot_rt (bot_wf b)).hs s (freeQuad ..) f (empQuad c h) x.1 nc q i (rows_rt (wf_Q (by rw [rows_x]; exact rows_wf ((innerQuad_iff _ true 13 x.1 ..).1 (i.2 _ _ rfl rfl)).1.1) (r T a)))⟩
  · rw [ka] at nc ⊢; exact Wd.bt ⟨⟨⟨rfl, rfl, rfl, t, d, e⟩, ka, Subset.refl _⟩, nc⟩ x.1 u (BtK.wf lg.1 lg.2 rfl t x.1 (.inr b)).loc
end CompiledCircuits.Cfg
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
section
variable {chid : W4} {G : CompiledCircuits.Cfg.Lg} (lg : Cfg.GoodQ chid G ∧ Cfg.GoodS chid G)
include lg
section
variable {net : UInt64} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HA (k : DialOk P v0) (hB : Tg B) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).FitY D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayK (ts t) G D) sg lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtY (ts t) G C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkY (ts t) C) ∨
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndH net chid chid QuadByteHash.p12 P a v0 sg hon ch B (Cfg.wf D) vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as st r c z f w e
  refine Classical.or_iff_not_imp_left.2 fun b => ?_
  replace z := fun j l => Cfg.ca_wf (z j l)
  replace f := fun t => And.intro (Cfg.wf_tg (ancsC_tg _) (f t).1) (And.intro (Cfg.files_wf (k.each t).1 k.base.2 (node_ctx h.toNode t).1 (f t).2.1) (f t).2.2)
  by_cases n : ∃ q ∈ Q, LostHeader kA ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)
  · exact .inl (n.imp fun q n => ⟨n.1, (ti q).lost rfl (r _).2 n.2⟩)
  exact (DigestEnds.bytes_HP (dp := 5) (D := Cfg.wf D) (cv := (cf 0).cv) (re := (w 0).real (h := ts 0)) k hB ha ob au tk (fun q => (ti q).left) h r c (Cfg.nc_led fun u => b (.inl u)) z f fun q m u i => let ⟨e1, e2, e3, e4, e5, e6⟩ := e q m u i; let j := (w q.1).stamp lg (fun u => b (.inr ⟨_, u⟩)) ⟨(k.each _).1, (node_ctx h.toNode q.1).1, (f _).1, (f _).2.1, z, (f _).2.2.1, (f _).2.2.2, k.base.2⟩ e1.1 e1.2.1 e1.2.2 (Cfg.lift_wf e5) (fun l => n ⟨q, m, l⟩); ⟨tk _ ▸ j.1 _ _, e2, e3, e4, j.2, Cfg.own_wf own_t2 e6⟩).imp_left fun ⟨q, m, z⟩ => ⟨q, m, z.more _⟩
end
section
variable {net : UInt64} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HDA (k : DialOk P v0) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).FitY D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayK (ts t) G D) sg lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtY (ts t) G C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkY (ts t) C) ∨
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndD net chid chid QuadByteHash.p12 P a v0 sg ch s (Cfg.wf D) vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as st r c z f w e
  refine Classical.or_iff_not_imp_left.2 fun b => ?_
  replace z := fun j l => Cfg.ca_wf (z j l)
  replace f := fun t => And.intro (Cfg.wf_tg (ancsC_tg _) (f t).1) (And.intro (Cfg.files_wf (k.each t).1 k.base.2 (node_ctx h.toNode t).1 (f t).2.1) (f t).2.2)
  by_cases n : ∃ q ∈ Q, LostHeader kA ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)
  · exact .inl (n.imp fun q n => ⟨n.1, (ti q).lost rfl (r _).2 n.2⟩)
  exact (DigestEnds.bytes_HDP (dp := 5) (D := Cfg.wf D) (cv := (cf 0).cv) (re := (w 0).real (h := ts 0)) k ha ob au tk (fun q => (ti q).left) h r c (Cfg.nc_led fun u => b (.inl u)) z f fun q m u i => let ⟨e1, e2, e3, e4, e5, e6⟩ := e q m u i; let j := (w q.1).stamp lg (fun u => b (.inr ⟨_, u⟩)) ⟨(k.each _).1, (node_ctx h.toNode q.1).1, (f _).1, (f _).2.1, z, (f _).2.2.1, (f _).2.2.2, k.base.2⟩ e1.1 e1.2.1 e1.2.2 (Cfg.lift_wf e5) (fun l => n ⟨q, m, l⟩); ⟨tk _ ▸ j.1 _ _, e2, e3, e4, j.2, Cfg.own_wf own_t2 e6⟩).imp_left fun ⟨q, m, z⟩ => ⟨q, m, z.more _⟩
end
section
variable {net : UInt64} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem node_EA (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2)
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
    (∀ t, (cf t).FitY D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2 → let t := q.1
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayK (ts t) G D) sg (lk t) (rr t) 0 (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtY (ts t) G C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkY (ts t) C) ∨
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndB net chid chid QuadByteHash.p12 P a r v0 hon (RowB o Fr Rec) ch B (Cfg.wf D) vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) := by
  intro o Pt Q vs as st M Fr r z f hl hr w e
  refine Classical.or_iff_not_imp_left.2 fun b => ?_
  replace z := fun j l => Cfg.ca_wf (z j l)
  replace f := fun t => And.intro (Cfg.wf_tg (ancsC_tg _) (f t).1) (And.intro (Cfg.files_wf (k.each t).1 k.base.2 (node_ctx h.split.1.toNode t).1 (f t).2.1) (f t).2.2)
  by_cases n : ∃ q ∈ Q, LostHeader kA ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q ++ cl q)
  · exact ⟨h.split.2.1, fun q m => (h.split.2.2 q m).1, .inl (n.imp fun q n => ⟨n.1, (ti q).lost rfl (r _) n.2⟩)⟩
  exact (DigestEnds.node_EP (dp := 5) (D := Cfg.wf D) (cv := (cf 0).cv) (re := (w 0).real (h := ts 0)) k hB rl ob Lw Rec tk (fun q => (ti q).left) h r (Cfg.nc_led fun u => b (.inl u)) z f (fun t f z u => (hl t f z u).imp fun _ => .imp_right (.imp_right Cfg.gc_wf)) (fun t f z u => (hr t f z u).imp fun _ => .imp_right (.imp_left (Cfg.wf_pl · (by simp [Cfg.Pl])))) fun q m u i => let ⟨e1, e2, e3, e4, e5, e6⟩ := e q m u i; let j := (w q.1).stamp lg (fun u => b (.inr ⟨_, u⟩)) ⟨(k.each _).1, (node_ctx h.split.1.toNode q.1).1, (f _).1, (f _).2.1, z, (f _).2.2.1, (f _).2.2.2, k.base.2⟩ e1.1 e1.2.1 e1.2.2 (Cfg.lift_wf e5) (fun l => n ⟨q, m, l⟩); ⟨tk _ ▸ j.1 _ _, e2, e3, e4, j.2, Cfg.own_wf Cfg.ownB_t2 e6⟩).imp_right (·.imp_right (·.imp_left fun ⟨q, m, z⟩ => ⟨q, m, z.more _⟩))
end
section
variable {net : UInt64} {P : Par} {a r : Nat} {v0 : Nat → Dial} {hon : Hon W4} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem node_EDA (k : DialOk P v0) (hB : Tg B) (rl : r ≤ 12) {L xs sg} {lk rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2)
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
    (∀ t, (cf t).FitY D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2 → let t := q.1
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayK (ts t) G D) sg (lk t) (rr t) 0 (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtY (ts t) G C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ y w, .s y w ∉ (st q).flatMap (·.base)) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ ownB o (Pt t) (M q) q.2.1 ++ (st q).flatMap (·.calls o 0 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkY (ts t) C) ∨
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ b ∈ q.2.1, b.1.full (Pt q.1) = true) ∧
    ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndBD net chid chid QuadByteHash.p12 P a r v0 (RowB o Fr Rec) ch s.1 B (Cfg.wf D) vs Fr Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) := by
  intro o Pt Q vs as st M Fr r z f hl hr w e
  refine Classical.or_iff_not_imp_left.2 fun b => ?_
  replace z := fun j l => Cfg.ca_wf (z j l)
  replace f := fun t => And.intro (Cfg.wf_tg (ancsC_tg _) (f t).1) (And.intro (Cfg.files_wf (k.each t).1 k.base.2 (node_ctx h.split.1.toNode t).1 (f t).2.1) (f t).2.2)
  by_cases n : ∃ q ∈ Q, LostHeader kA ((g q.1).n, hdr o (g q.1) true (M q).1 [[(trE o (wsE o (M q).2)).1]] q.2.2) (ob q ++ cl q)
  · exact ⟨h.split.2.1, fun q m => (h.split.2.2 q m).1, .inl (n.imp fun q n => ⟨n.1, (ti q).lost rfl (r _) n.2⟩)⟩
  exact (DigestEnds.node_EDP (dp := 5) (D := Cfg.wf D) (cv := (cf 0).cv) (re := (w 0).real (h := ts 0)) k hB rl ob Lw Rec tk (fun q => (ti q).left) h r (Cfg.nc_led fun u => b (.inl u)) z f (fun t f z u => (hl t f z u).imp fun _ => .imp_right (.imp_right Cfg.gc_wf)) (fun t f z u => (hr t f z u).imp fun _ => .imp_right (.imp_left (Cfg.wf_pl · (by simp [Cfg.Pl])))) fun q m u i => let ⟨e1, e2, e3, e4, e5, e6⟩ := e q m u i; let j := (w q.1).stamp lg (fun u => b (.inr ⟨_, u⟩)) ⟨(k.each _).1, (node_ctx h.split.1.toNode q.1).1, (f _).1, (f _).2.1, z, (f _).2.2.1, (f _).2.2.2, k.base.2⟩ e1.1 e1.2.1 e1.2.2 (Cfg.lift_wf e5) (fun l => n ⟨q, m, l⟩); ⟨tk _ ▸ j.1 _ _, e2, e3, e4, j.2, Cfg.own_wf Cfg.ownB_t2 e6⟩).imp_right (·.imp_right (·.imp_left fun ⟨q, m, z⟩ => ⟨q, m, z.more _⟩))
end
section
variable {net : UInt64} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : Nat → W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {D : Cs W4}
theorem bytes_HYA (k : DialOk P v0) (ha : a < 64) {L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob cl : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (cf : Nat → CompiledCircuits.Cfg) (ts : ∀ t, (cf t).ts = 1) (C : Cs W4)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q ++ cl q))
    (h : AcceptedO (opsQuadK net chid chid QuadByteHash.p12) P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid chid QuadByteHash.p12; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid chid QuadByteHash.p12 a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → (∀ j < 3 + 5, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ t, (cf t).FitY D C net chid (Pt t) (v0 t)) →
    (∀ q ∈ Q, ∀ z, z = digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      ((∀ x ∈ ob q, (cf t).Obj (ts t) C ((cf t).PayK (ts t) G D) (sg t) lk rr a (cl q) x) ∧ (∀ x ∈ cl q, (cf t).CObj (ts t) C (cf t).Eb ((cf t).BtY (ts t) G C) x) ∧ Links ((cl q).map (·.1))) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H (sg t) a 1 (au q) (st q) ∧
      liftC o (lifts ((st q).flatMap (·.base))) ⊆ D ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (Cfg.Brk net chid false o.H (Cfg.wf D) ∨ ∃ t, (cf t).BrkY (ts t) C) ∨
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)) ∨
    ∃ R0, ∀ R ≥ R0, EndY net chid chid QuadByteHash.p12 P a v0 sg ch s (Cfg.wf D) vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as st r c z f w e
  refine Classical.or_iff_not_imp_left.2 fun b => ?_
  replace z := fun j l => Cfg.ca_wf (z j l)
  replace f := fun t => And.intro (Cfg.wf_tg (ancsC_tg _) (f t).1) (And.intro (Cfg.files_wf (k.each t).1 k.base.2 (node_ctx h.toNode t).1 (f t).2.1) (f t).2.2)
  by_cases n : ∃ q ∈ Q, LostHeader kA ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q ++ cl q)
  · exact .inl (n.imp fun q n => ⟨n.1, (ti q).lost rfl (r _).2 n.2⟩)
  exact (DigestEnds.bytes_HY (dp := 5) (D := Cfg.wf D) (cv := (cf 0).cv) (re := (w 0).real (h := ts 0)) k ha ob au tk (fun q => (ti q).left) h r c (Cfg.nc_led fun u => b (.inl u)) z f fun q m u i => let ⟨e1, e2, e3, e4, e5, e6⟩ := e q m u i; let j := (w q.1).stamp lg (fun u => b (.inr ⟨_, u⟩)) ⟨(k.each _).1, (node_ctx h.toNode q.1).1, (f _).1, (f _).2.1, z, (f _).2.2.1, (f _).2.2.2, k.base.2⟩ e1.1 e1.2.1 e1.2.2 (Cfg.lift_wf e5) (fun l => n ⟨q, m, l⟩); ⟨tk _ ▸ j.1 _ _, e2, e3, e4, j.2, Cfg.own_wf own_t2 e6⟩).imp_left fun ⟨q, m, z⟩ => ⟨q, m, z.more _⟩
end
end
open TowerProofs in
/-- With one ideal cipher on both slices and any adversary of Q calls, the log is good except with the stated probability (Cfg.bothK). This theorem restates that bound: on a good log, the five lemmas named under type_of% apply. Each keeps its own hypotheses and its own alternatives, such as a hash collision, which are not bounded here. -/
theorem ends_A (chid : W4) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ ∃ lg, type_of% (@bytes_HA chid (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) lg) ∧ type_of% (@bytes_HDA chid (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) lg) ∧ type_of% (@node_EA chid (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) lg) ∧ type_of% (@node_EDA chid (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) lg) ∧ type_of% (@bytes_HYA chid (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) lg)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140 + 1 / 2 ^ 160) + Q ^ 2 / 2 ^ 256) :=
  (Ideal.Pr_mono _ fun _ => mt fun lg => ⟨lg, @bytes_HA _ _ lg, @bytes_HDA _ _ lg, @node_EA _ _ lg, @node_EDA _ _ lg, @bytes_HYA _ _ lg⟩).trans (Cfg.bothK chid q A hQ)
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HA
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HDA
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_EA
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.node_EDA
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HYA
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.ends_A
