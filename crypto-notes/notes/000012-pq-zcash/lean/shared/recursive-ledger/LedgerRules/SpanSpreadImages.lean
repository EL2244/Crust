import LedgerRules.SpanBranchTable
import LedgerRules.SpanSpreadTests
/-! SafeT for tables of images with the S file of the spread quorum (imageSpread), from AccS (floorX): policies of any t, r by row. Classical steps; no joined probability. -/
set_option maxRecDepth 20000
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes LedgerRules.ChainCircuits.TransparentLane
section
variable {I : Inst} {P : Par} {Hs : Hist} {ch : List (Blk W4 × List (Mt W4))} (F : Fam I.o P Hs) {s : St W4 (Hs.S W4)} (r : ℕ → ℕ) (d : ℕ)
def cs1 (x : ℕ × Fact W4 × Wit W4) : List (Call W4) := laneC (F.N x.1).sc.core x.2 ++ spU I.o (F.at' x.1) (r x.1) d x.2
def cs2 (x : ℕ × Fact W4 × Wit W4) : List (Call W4) := slotC (F.N x.1).sc x.2
variable {F r d}
theorem rs_bare {o : LedgerRules.Ops W4} {r f w l} (z : RS o P Hs r d 1 f w = some l) : ∃ l, LedgerRules.ChainCircuits.R o P Hs (spreadBare P.C r d) f w = some l := by
  obtain _ | _ | _ := f <;> obtain _ | _ | _ := w <;> first | exact ⟨_, z⟩ | exact ⟨_, (RS_s.1 z).1⟩
theorem NodeS.coverS {X : List (ℕ × Fact W4 × Wit W4)} {V : ℕ → W4 × W4 → Prop} (rl : ∀ t, r t < 2 ^ 32) (h : NodeS F (fun t => HasTop I fun _ y => ∃ v, (t, v) ∈ X ∧ v.1.item I.o = decW y) ch s)
    (tr : ∀ x ∈ X, (∀ i l, x.2.1 ≠ .d i l) ∧ ∃ l, RS I.o (F.at' x.1) (upH Hs (F.h x.1)) (r x.1) d 1 x.2.1 x.2.2 = some l ∧ ∀ y ∈ l, V x.1 y) : ∃ B ⊆ liftS F ch, B.length ≤ (P.lgE + 4) * cellsN ch ∧
    ∀ C C2, B ⊆ C → stmtC (o := I.o) F.at' (fun _ => {}) ch ⊆ C → let D := C ++ X.flatMap (cs1 F r d); NC I.o.H (zero I.o) D →
      Cover2 F.boxed (SgT I.o P ch D fun t => SgQ I.o d 1 (V t) D) ch D (C2 ++ X.flatMap (cs2 F)) := by
  obtain ⟨B, b1, b2, b3⟩ := h.led
  refine ⟨B, b1, b2, fun C C2 x z => ?_⟩; intro D nc l t e y my g mg
  have c : Cx I.o (F.at' t.length) D := ⟨nc, I.num, F.ok _⟩
  have sX : ∀ u ∈ X, _ ⊆ D ∧ _ ⊆ D := fun u m => append_subset.1 fun _ q => mem_append_right _ (mem_flatMap.2 ⟨u, m, q⟩)
  have cf : ∀ f ∈ y.1.facts I.o (F.at' t.length) y.2.2, factC I.o f ⊆ D := fun f m _ q => have ⟨p, mp, mq⟩ := mem_flatten.1 my
    mem_append_left _ (z (stmtC_sub e (mem_append_left _ (mem_flatMap.2 ⟨_, .head _, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨f, mem_flatMap.2 ⟨y, mq, m⟩, q⟩⟩⟩))))
  replace b3 := b3 D (fun _ q => mem_append_left _ (x q)) l t e y my
  replace mg : g ∈ y.1.facts I.o (F.at' t.length) y.2.2 := mg
  obtain ⟨j, mj, m⟩ := mem_flatMap.1 mg
  simp only [c.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · obtain ⟨w, a, b⟩ := lift_two (Hs := upH Hs (F.h t.length)) (Au := spreadBare (F.at' t.length).C (r t.length) d) (Sg := fun _ => True) (N := (F.N t.length).sc) (D2 := C2 ++ X.flatMap (cs2 F))
      (e := fun y => ∃ v, (t.length, v) ∈ X ∧ v.1.item I.o = y) c (fun _ ⟨v, m, q⟩ => have ⟨n, _, u, _⟩ := tr _ m
        ⟨v, q, ⟨Option.isSome_iff_exists.2 (rs_bare u), fun _ _ _ _ => trivial⟩, n, (sX _ m).1, fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩)⟩) b3 mg (cf _ mg)
    exact ⟨w, ⟨by have := a.1; cases w <;> exact this, nofun⟩, b⟩
  · have : Nonempty (SWit W4 UInt64 Bool) := ⟨⟨.z, .z, .z, [], 0, 0, []⟩⟩
    have ex : ∀ k < y.1.As.length, ∃ w, SpOk I.o (F.at' t.length) (upH Hs (F.h t.length)) D (r t.length) d 1 (V t.length) (y.1.spub I.o (F.at' t.length) k) w := fun k n => by
      obtain ⟨_, _, -, -, -, -, ⟨f, w⟩, m, q⟩ := b3 k n; obtain ⟨nd, s, u, v⟩ := tr _ m; have k1 := append_subset.1 (sX _ m).1; have mf := (mem_facts (o := I.o) (a := y.2.2) c.ok n).2
      cases lane_cover c k1.1 (cf _ mf) q nd mf
      cases w with
      | s w => exact ⟨w, ⟨s, u, v⟩, k1.2, (sX _ m).2⟩
      | _ => cases u
    choose! sw hs using ex
    have n := mem_range.1 mj; have k := hs j n; have i := k.inv c; have sh := NodeO.short (F := F) h.toO l (e.subset (.head _)) y my
    refine ⟨.s { sw j with auth := [] }, ⟨R_box i.1 rfl ⟨i.2.1.opn, i.2.1.rng, rfl⟩, ?_⟩, k.2.1, nil_subset _⟩
    rintro _ _ ⟨⟩ ⟨⟩
    exact ⟨_, _, _, k.2.1 (.tail _ (.tail _ (.head _))), rfl, l, t, e, ⟨y, my, rfl⟩, spread_sound c (rl _) (by simp [Hd.short] at sh; omega) hs n⟩
end
namespace Cfg
open CompiledCircuits.MaskedVerifierText
abbrev Ut := List ((Fact W4 × Wit W4) × List Asg)
section
variable (c : Cfg) (n : c.ts = 1)
def UnitsS (A : List Ask) (Z : Ut) : Prop := let I := c.instQ n c.chid QuadByteHash.p12
  (∀ z ∈ Z, ∃ y, UOkS I c.P c.Hs c.G c.r c.d y z.1 z.2) ∧ ∀ q ∈ A, HasTop I (fun _ y => ∃ z ∈ Z, UOkS I c.P c.Hs c.G c.r c.d (decW y) z.1 z.2) q.1
def rdS (d : AdTop) (tb : Asg → ℕ → ℕ → UInt64) (w : Bool × Asg) : (Fact W4 × Wit W4) × List Asg :=
  (unit2 c.P (spreadAu c.P.C c.r c.d) d.L' (unitP c.cut d.L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (tb w)).rows) w, sigs d.gs w.2)
/-- the child's link, for towers and seals: AllK is one event for all files of the pool; each V unit has the erasure decode of its own run -/
def Down4S (m : ByteArray) (d : AdTop) (μ : HiddenVerifierText.Map) (Ψ : Ut → Prop) (W : List (Bool × Asg)) : Prop := ∀ D, (∀ w, (true, w) ∈ W → ∀ b < (parse (sec m 7)).NB,
  Leaf.Gate Leaf.RealLg (RowChecker.blk w b) → Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w b)) → AllK c.chid D →
  ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ X ⊆ W, (∀ w, (true, w) ∈ X → c.DecK D (w ∘ μ.c) (tb w)) ∧ Ψ (X.map (c.rdS d tb))
end
variable {cs : ℕ → Cfg} (h : ∀ t, (cs 0).next (cs t) = true)
/-- SafeS with the spread rows' calls; the family's authority is the box, met under SgQ -/
def SafeT (Fr : Prop) (ch : List (Blk W4 × List (Mt W4))) (Z : ℕ → Ut) : Prop := let b := cs 0; let o := (I0 h).o; let F := fam h QuadByteHash.p12; let J := b.P.x ch.length + 2
  let X := (range ch.length).flatMap fun t => (Z t).map (t, ·.1); let f := cs1 (I := I0 h) F (fun t => (cs t).r) b.d; let g := cs2 (I := I0 h) F
  ((∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, y.1.branch = (cs r.length).P.branch) ∧ (∀ c ∈ clear2 F ch, WfQuad c.1 c.2) ∧ ∀ x ∈ X, ∀ c ∈ g x, WfQuad c.1 c.2) ∧
  ∃ B ⊆ liftS (I := I0 h) F ch, B.length ≤ (b.lgE + 4) * cellsN ch ∧ ∀ B' (hon : Hon W4), B ⊆ B' → Tg B' → hon.Ok b.d F → (NC o.H (zero o) B' → Fr) →
    let C := clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => {}) ch ++ B' ++ hon.calls b.d F J); let D := C ++ X.flatMap f; let V := fun t y => ∃ z ∈ Z t, ∃ σ ∈ z.2, (cs t).Ver σ y
    OrBreak QuadByteHash.p12 (fun c => lanesQuad b.chid c.1 c.2) o.H (zero o) (clear2 F ch) X g (OrBreak ByteBridge.hash (b3in b.nt b.chid) o.H (zero o) C X f
      (WitClean F.boxed (SgT o b.P ch D fun t => SgQ o b.d 1 (V t) D) ch D (clear2 F ch ++ X.flatMap g) ∧ hon.Safe o b.P (H0 cs) b.d (fun y => ∃ t < ch.length, V t y) J ch ∧ Own o b.P (H0 cs) ch hon V J))
theorem unitS {t y e sg} (a : UOkS ((cs t).instQ (next_el h t).2.1 (cs t).chid QuadByteHash.p12) (cs t).P (cs t).Hs (cs t).G (cs t).r (cs t).d y e sg) : let F := fam h QuadByteHash.p12
    e.1.item (I0 h).o = y ∧ (∀ i l, e.1 ≠ .d i l) ∧ ∃ l, RS (I0 h).o (F.at' t) (upH (H0 cs) (F.h t)) (cs t).r (cs 0).d 1 e.1 e.2 = some l ∧ ∀ s ∈ l, ∃ σ ∈ sg, (cs t).Ver σ s := by
  obtain ⟨-, -, e1, e2, -, e3, e4, -⟩ := next_el h t
  have d : (cs t).d = (cs 0).d := by have := h t; simp only [next, Bool.and_eq_true, decide_eq_true_eq, cons.injEq, and_true] at this; exact this.2.2.2.2.2.2.2.2
  have o : ((cs t).instQ (next_el h t).2.1 (cs t).chid QuadByteHash.p12).o = (I0 h).o := by show opsQuadK _ _ _ _ = opsQuadK _ _ _ _; rw [e4, e3]
  obtain ⟨p, q, l, u, v⟩ := a; rw [o] at p u
  refine ⟨p, q, l, ?_, fun s m => ver (forall_mem_singleton.2 (v s m))⟩
  show RS _ (upP _ (cs t).dial.par) (upH _ (Dial.h _ (upP _ (cs t).dial.par))) _ _ _ _ _ = _
  rw [e1, ← d]; rw [e2] at u; exact u
attribute [local irreducible] UOkS HasTop Hon.Safe OrBreak Cover2 Own WitClean RS Ver in
theorem floorX {L Lb Ck ls ch s A} {Z : ℕ → Ut} {As : ℕ → List Ask} (a : AccS (I0 h) (cs 0).P (H0 cs) (schC cs) L Lb Ck ls ch s A) (i : ∀ q ∈ A, q.2 ∈ As q.1)
    (u : ∀ t < ch.length, (cs t).UnitsS (next_el h t).2.1 (As t) (Z t)) {Fr} (fr : Fr → Fresh ch) : SafeT h Fr ch Z := by
  have ⟨a1, a2, _⟩ := AccS.node (I := I0 h) (F := fam h QuadByteHash.p12) a
  have tr : ∀ x ∈ (range ch.length).flatMap fun t => (Z t).map (t, ·.1), (∀ i l, x.2.1 ≠ .d i l) ∧ ∃ l, RS (I0 h).o ((fam h QuadByteHash.p12).at' x.1) (upH (H0 cs) ((fam h QuadByteHash.p12).h x.1)) (cs x.1).r (cs 0).d 1 x.2.1 x.2.2 = some l ∧
      ∀ y ∈ l, ∃ z ∈ Z x.1, ∃ σ ∈ z.2, (cs x.1).Ver σ y := forall_mem_flatMap.2 fun t m => forall_mem_map.2 fun z v =>
    have ⟨_, k⟩ := (u t (mem_range.1 m)).1 z v; have ⟨_, p, l, q, w⟩ := unitS h k; ⟨p, l, q, fun y n => ⟨z, v, w y n⟩⟩
  have a3 := a2.mono (d := fun t => HasTop (I0 h) fun _ y => ∃ v, (t, v) ∈ ((range ch.length).flatMap fun t => (Z t).map (t, ·.1)) ∧ v.1.item (I0 h).o = decW y) fun t q ⟨e, m⟩ =>
    (((u t (a1 _ m).2).2 _ (i _ m)).mono fun _ _ ⟨z, v, k⟩ => ⟨z.1, mem_flatMap.2 ⟨t, mem_range.2 (a1 _ m).2, mem_map_of_mem v⟩, (unitS h k).1⟩).ops (by
      have e := (next_el h t).2.2.2.2.2; show opsQuadK _ _ _ _ = opsQuadK _ _ _ _; rw [e.2.1, e.1])
  obtain ⟨B, b1, b2, b3⟩ := a3.coverS (r := fun t => (cs t).r) (V := fun t y => ∃ z ∈ Z t, ∃ σ ∈ z.2, (cs t).Ver σ y) (fun t => (next_el h t).2.2.2.2.2.2.2.1.trans (by decide)) tr
  have w6 : ∀ x ∈ (range ch.length).flatMap fun t => (Z t).map (t, ·.1), ∀ c ∈ cs2 (I := I0 h) (fam h QuadByteHash.p12) x, WfQuad c.1 c.2 := fun x m c q => by
    obtain ⟨-, _, g, -⟩ := tr x m; obtain ⟨_, g⟩ := rs_bare g
    obtain ⟨hr, e, ps, rs, ok, q⟩ := slot_ok ((fam h QuadByteHash.p12).ok x.1) g q
    exact rows_wf (P := upP _ (cs x.1).dial.par) (d := (cs x.1).dial.d) (m := (cs x.1).dial.m) (hr := hr) (x := e) (ps := ps) (rs := rs) ((dials h).each x.1).1 ok c q
  exact ⟨⟨a3.branch, filesQuad (dials h) a3.toO, w6⟩, B, b1, b2, fun B' hon x y z f => (node_break (F := (fam h QuadByteHash.p12).boxed) (dials h).base.1 (LedgerRules.Safe.readsQuad ..)
    (Tg_app.2 ⟨Tg_app.2 ⟨stmtC_tg _ _ _, y⟩, Hon.tg (scQuad (dials h)) _ _⟩) (fun x _ => Tg_app.2 ⟨Tg_app.2 ⟨factC_tg _, witC_tg (scQuad (dials h) x.1) _⟩, spTg _⟩) (filesQuad (dials h) a3.toO) w6 a3.toO fun nc =>
    ⟨fr (f (nc.mono fun _ q => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_right _ q))))), b3 _ _ (fun _ q => mem_append_right _ (mem_append_left _ (mem_append_right _ (x q))))
      (fun _ q => mem_append_right _ (mem_append_left _ (mem_append_left _ q))) nc⟩).imp (·.imp (safe_own (F := (fam h QuadByteHash.p12).boxed) z (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ q))) (by omega)))⟩
#print axioms floorX
end Cfg
end CompiledCircuits
