import WordProgramProof.WitnessLedger
/-! Without the rows, L still links ITS cell (L shows c_0): the ledger laws stand, and a spend needs an L witness that opens a cell of the txid on the note's policy word, with members' leaves. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam TowerProofs.SlotPrograms
variable [δ : DialE] {net : UInt64} {chid : W4} {o : Ops W4} {P : Par} {Hs : Hist} {r d : Nat} {D : List (Call W4)} (F : Fam o P Hs) (cl : Nat → EU → List (Call W4))
def cg1 (x : UE) : List (Call W4) := x.2.elim (laneC (F.N x.1).sc.core) (cl x.1)
variable {F cl} {β : Type} {G : β → W4} {enc : Call W4 → β} {X : List UE} {B : List (Call W4)} {ch : List (Blk W4 × List (Mt W4))}
/-- the body of main_E, for any calls cl of an S unit and any reading M of its head -/
theorem supply_body {dom Ln s C} {M : List (Call W4) → Nat → EU → W4 → Prop} (hP : P.Ok) (ro : Reads o net chid G enc dom) (tg : ∀ t, (F.N t).sc.core.Tg) (hC : Tg C) (hl : ∀ t u, Tg (cl t u)) (d1 : ∀ a ∈ clear2 F ch, dom a) (d2 : ∀ x ∈ X, ∀ a ∈ ce2 F x, dom a)
    (h : NodeO o P Hs F.sch Ln ch s) (sC : stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ⊆ C) (tv : ∀ t y, (t, .inl y) ∈ X → (∃ v, y.1 = .v v) ∧ (R o (F.at' t) (upH Hs (F.h t)) box y.1 y.2).isSome)
    (ts : ∀ t u D, (t, .inr u) ∈ X → Cx o (F.at' t) D → NC (H3 net chid) .z (u.sha net chid o) → cl t u ⊆ D → EOk o (F.at' t) (fun au _ => M D t u au) D u.x u.i.2.1)
    (bt : BuiltE F X B ch) (fr : NC o.H (zero o) B → Fresh ch) : let D := clear1 F ch ++ C ++ X.flatMap (cg1 F cl)
    OrBreak (fun l => decW (sha l)) (shaL net chid) (H3 net chid) .z [] X (ce3 net chid o) (OrBreak G enc o.H (zero o) (clear2 F ch) X (ce2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ C) X (cg1 F cl)
      (WitClean F.boxed (ViaE o P (fun au z => ∃ t u, (t, .inr u) ∈ X ∧ u.x = z ∧ M D t u au) D) ch D (clear2 F ch ++ X.flatMap (ce2 F))))) := by
  refine OrBad.enc (orBad fun c3 => ?_) (fun a => a.1 = Ts ∧ a.2.length = 2) (fun _ _ => rfl) (fun _ _ => shaL_inj) nofun
    (by rintro ⟨_, _ | _⟩ - _ m; cases m; rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> exact ⟨rfl, rfl⟩)
  refine node_break (F := F.boxed) (B := C) hP ro hC (fun x _ => ?_) d1 d2 h fun nc => ?_
  · obtain ⟨t, _ | _⟩ := x; exacts [Tg_app.2 ⟨factC_tg _, witC_tg (tg t) _⟩, hl _ _]
  generalize eD : clear1 F ch ++ C ++ X.flatMap (cg1 F cl) = D
  obtain ⟨sS, sB⟩ := append_subset.1 fun _ q => (eD ▸ mem_append_left _ (mem_append_right _ (sC q)) : _ ∈ D)
  have sX : ∀ x ∈ X, cg1 F cl x ⊆ D := fun x m _ q => eD ▸ mem_append_right _ (mem_flatMap.2 ⟨x, m, q⟩)
  replace nc : NC o.H (zero o) D := eD ▸ nc
  have c : Cx o P D := ⟨nc, ro.num, hP⟩
  refine ⟨fr (nc.mono sB), fun l s e y my f mf => ?_⟩
  show ∃ w, _ ∧ _ ⊆ clear1 F ch ++ C ++ _ ∧ _; rw [eD]
  have c' := cx (F := F) c s.length
  obtain ⟨k, mk, m⟩ := mem_flatMap.1 mf
  simp only [c'.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · obtain ⟨a, ls, u, lc, ic, ⟨g, w⟩, m, q⟩ := (bt l s e y my k (mem_range.1 mk)).2
    obtain ⟨⟨_, ⟨⟩⟩, t1⟩ := tv _ _ m; have t3 := append_subset.1 (sX _ m); obtain ⟨p, mp, mq⟩ := mem_flatten.1 my
    cases lane_cover (b := y.1) (a := a) (f := .v (y.1.vpub o _ a k)) c' t3.1 (cons_subset.2 ⟨sS (stmtC_sub e (mem_append_left _ (mem_flatMap.2 ⟨_, .head _, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨_, mem_flatMap.2 ⟨y, mq, mf⟩, .head _⟩⟩⟩))),
      cons_subset.2 ⟨sB ic, nil_subset _⟩⟩) q nofun (mem_flatMap.2 ⟨k, mk, by simp [c'.ok.on]⟩)
    cases w with
    | v l0 w =>
      refine ⟨.v (ls ++ l0) w, ⟨?_, nofun⟩, fun z m => ?_, fun _ z => mem_append_right _ (mem_flatMap.2 ⟨_, m, z⟩)⟩
      · simp only [R] at t1 ⊢; rw [show (y.1.vpub o _ y.2.2 k).anc = y.2.2 from rfl, unlift_app u]; exact t1
      · simp only [witC, liftC, flatMap_append, mem_append] at m
        rcases m with (m | m) | m
        exacts [sB (lc m), t3.2 (mem_append_left _ m), t3.2 (mem_append_right _ m)]
    | _ => cases t1
  · obtain ⟨w, a, b⟩ := boxE (Hs := upH Hs (F.h s.length)) (Sw := fun au z => ∃ t u, (t, .inr u) ∈ X ∧ u.x = z ∧ M D t u au) c' (b := y.1.toHd) (fun j n => by
      obtain ⟨u, m, q⟩ := (bt l s e y my j n).1
      have := ts _ _ _ m c' (c3.mono fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩)) (sX _ m)
      rw [← q]; exact ⟨_, this.1, fun g => ⟨_, u, m, rfl, this.2.1 g⟩, this.2.2⟩) (mem_range.1 mk)
    exact ⟨_, ⟨a.1, fun x s p q => (a.2 x s p q).up c⟩, b, nil_subset _⟩
namespace EU
variable (net chid o P r d D) (u : EU)
/-- L, the wire on which L shows c_0, and the SHA3 call; no row -/
structure OkL : Prop where
  sh : Tr.oin.map unit u.i = OIn.blank P r d
  ck : P.ok (u.i.cksE (val o) P d) = true
  c0 : u.c 0 = cvOf net chid (u.i.1.head (val o) u.i.1.m)
  s : sOf net chid o u.x = H3 net chid Ts [u.c 0, u.tx]
def callsL : List (Call W4) := callsE o P u.x u.i.2.1 ++ (rows o d u.i.2.2 ++ [blC (u.i.1.head (val o) u.i.1.m), blC (hd0 o u.x)])
/-- L's witness opens the cell on au as a head (if b, for this txid) -/
def Opens (au : W4) : Prop := okL o P u.x u.i.2.1 = true ∧ u.i.2.1.hd = true ∧ u.i.2.1.au = au ∧ u.i.1.m = if δ.b then u.x.m else .z
def Lists (k : W4) : Prop := ∃ y ∈ u.i.2.2.tail, y.tk (val o) = k
variable {net chid o P r d D u}
theorem OkL.ok (b3 : ∀ t xs, ledgerTag t → o.H t xs = hashT net chid t xs) (c : Cx o P D) (c3 : NC (H3 net chid) .z (u.sha net chid o)) (h : u.OkL net chid o P r d) (rl : r < 2 ^ 64) (k : u.callsL o P d ⊆ D) :
    EOk o P (fun au _ => u.Opens o P au ∧ ∀ p : Quo W4, polQ o d 1 p ⊆ D → p.au o d = au → MetE p (u.Lists o)) D u.x u.i.2.1 := by
  obtain ⟨x, ⟨y, w, rs⟩, ch, tx, a⟩ := u
  obtain ⟨sh, ck, c0, s⟩ := h; dsimp only at ck c0 s
  simp only [callsL, append_subset, cons_subset] at k
  have sh : (y.map unit, w.map unit, rs.map (Row.map unit)) = OIn.blank P r d := sh
  have sr := congrArg (·.2.2.map Row.shape) sh
  simp [OIn.blank, Function.comp_def, Row.shape, Row.map, Row.blank, blankP, mapP] at sr
  obtain _ | ⟨hd, l⟩ := rs; · cases sr
  have e := cv_inj b3 c (by simp [SPub.head]) (by simp [hd0, SPub.head]) k.2.2.1 k.2.2.2.1 (c0.symm.trans (cons.inj (c3.args (.head _) (.tail _ (.head _)) s).2).1.symm)
  simp only [hd0, SPub.head, cons.injEq, Prod.mk.injEq] at e
  simp only [OIn.cksE, ok_app, Bool.and_eq_true] at ck
  refine (fun z => ⟨z, fun g => ⟨⟨z, g, rfl, e.1.2⟩, fun p pc au => ?_⟩, k.1⟩) ?_
  · have l1 : w.blinds.length = P.C := by simpa [LW.map, OIn.blank] using congrArg (·.2.1.blinds.length) sh
    have l2 : w.blindsP.length = P.C := by simpa [LW.map, OIn.blank] using congrArg (·.2.1.blindsP.length) sh
    simpa [okL, l1, l2, Lcore, ← e.1.1, ← c.num.n e.2.1.1, ← e.2.1.2] using ck.1.1
  have mt := ck.2
  simp only [polQ, cons_subset, append_subset] at pc g au
  rw [g, ← au] at mt
  obtain ⟨n, n1, n2, t, u, f⟩ := e_sound c.num c.nc rl sr (fun y m => by simpa [c.ok.on] using all_eq_true.1 mt y m) pc.1 pc.2.1
    (fun _ q => pc.2.2 (mem_map_of_mem q)) (k.2.1 (.head _)) fun _ m => k.2.1 (.tail _ m)
  have ln : ((l.take n).map fun y => AppendTrees.idx y.path).length = n := by simp; omega
  exact ⟨_, u, length_pos_iff.1 (ln.symm ▸ n2), ln.symm ▸ t, forall_mem_map.2 fun y m => (f y m).imp fun _ z => ⟨z.1, y, mem_of_mem_take m, z.2⟩⟩
end EU
variable (net chid r d F) in
def TrueL (x : UE) : Prop := x.2.elim (fun y => (∃ v, y.1 = .v v) ∧ (R o (F.at' x.1) (upH Hs (F.h x.1)) box y.1 y.2).isSome) (·.OkL net chid o (F.at' x.1) r d)
variable (net chid d F G enc X B ch) in
def EndL (h : Hon W4) : Prop := let J := P.x ch.length + 2; let C := clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ h.calls d F J); let f := cg1 F fun t u => u.callsL o (F.at' t) d
  OrBreak (fun l => decW (sha l)) (shaL net chid) (H3 net chid) .z [] X (ce3 net chid o) (OrBreak G enc o.H (zero o) (clear2 F ch) X (ce2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X f
    ((∃ Sg, WitClean F.boxed Sg ch (C ++ X.flatMap f) (clear2 F ch ++ X.flatMap (ce2 F))) ∧ Words o P Hs (fun _ => True) J ch (h.notes.map (·.1)) (h.runs.map (·.2)) ∧
      ∀ x ∈ h.notes, x.1.2.cm o ∈ leafs o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true →
        ∃ t u, (t, .inr u) ∈ X ∧ u.x.m = b.m o P ∧ u.Opens o (F.at' t) x.1.1.au ∧ MetE x.2 (u.Lists o))))
/-- THE WHOLE STATEMENT without rows -/
theorem whole_L {dom Ln s hon} (hP : P.Ok) (ro : Reads o net chid G enc dom) (rl : r < 2 ^ 64) (tg : ∀ t, (F.N t).sc.core.Tg) (hB : Tg B) (d1 : ∀ a ∈ clear2 F ch, dom a) (d2 : ∀ x ∈ X, ∀ a ∈ ce2 F x, dom a)
    (h : NodeO o P Hs F.sch Ln ch s) (tr : ∀ x ∈ X, TrueL net chid r d F x) (bt : BuiltE F X B ch) (fr : NC o.H (zero o) B → Fresh ch) (ho : hon.Ok d F) : EndL net chid d F G enc X B ch hon := by
  unfold EndL; intro J; dsimp only
  refine (supply_body hP ro tg (Tg_app.2 ⟨Tg_app.2 ⟨stmtC_tg _ _ _, hB⟩, Hon.tg tg _ _⟩) (fun t u => Tg_app.2 ⟨by unfold callsE oaC rkC; tg, Tg_app.2 ⟨(Tg_app.1 (Tg_app.1 (u.tg net chid o P r d)).2).1, by unfold blC; tg⟩⟩) d1 d2 h (subset_append_left ..) (fun _ _ => tr _)
    (fun _ _ _ m c c3 => (tr _ m).ok ro.b3 c c3 rl) bt fr).imp (·.imp (·.imp fun w => ⟨⟨_, w⟩, ?_⟩))
  obtain ⟨_, w⟩ := w
  generalize eD : clear1 F ch ++ _ ++ _ = D at w
  have sC : hon.calls d F J ⊆ D := fun _ q => eD ▸ mem_append_left _ (mem_append_right _ (mem_append_right _ q))
  have c : Cx o P D := w.1
  have n := fun x m => append_subset.1 fun _ q => sC (mem_append_left _ (mem_flatMap.2 ⟨x, m, q⟩))
  have v := w.wordsE (J := J) (Hn := hon.notes.map (·.1)) (Lg := hon.runs.map (·.2)) (forall_mem_map.2 fun x m => by exact ⟨(ho.1 x m).1, (n x m).1⟩) (forall_mem_map.2 fun r m => by
    obtain ⟨_, _, _, _, s, e⟩ := ho.2 r m
    have := c.ran (N := F.N r.1.1) (cx c r.1.1) s fun _ q => sC (mem_append_right _ (mem_flatMap.2 ⟨r, m, e ▸ q⟩))
    exact ⟨by rwa [e] at this, sign_some (F.ok _) s⟩) (by omega)
  exact ⟨v.1, fun x m l b mb g mg e => have ⟨_, p, ⟨t, u, mu, q, s⟩, _⟩ := v.2 _ (mem_map_of_mem m) l b mb g mg e; ⟨t, u, mu, q ▸ p, s.1, s.2 _ (n x m).2 (ho.1 x m).2⟩⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.whole_L
