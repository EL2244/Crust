import RecursiveNode.SpreadQuorumSound
import LedgerRules.LiftingBackEnds
/-! On witnesses: L of each cell, with a record Row on each (al, tk) that it opens => the statement on words, or a break of the file hash or of BLAKE3. Row is abstract: no row is decoded. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {net : UInt64} {chid : W4} {o : Ops W4}
/-- a cell x of the chain and L's input -/
structure EU where
  x : SPub W4 U
  i : OIn W4 U Bool
namespace EU
variable (o) (Row : SPub W4 U → W4 → W4 → Prop) (P : Par) (r d : Nat) (u : EU)
structure Ok : Prop where
  sh : Tr.oin.map unit u.i = OIn.blankX P r d
  ck : P.ok (u.i.cksX (val o) P r d) = true
  hd : u.i.1.A = u.x.A ∧ u.i.1.k = u.x.k ∧ u.i.1.Ap = u.x.Ap
  rw : ∀ y ∈ u.i.2.2.tail, Row u.x (y.al (val o)) (y.tk (val o))
def calls : List (Call W4) := callsE o P u.x u.i.2.1 ++ xC o r d u.x.k u.i.2.1.hi u.i.2.2 ++ factC o (.s u.x)
theorem tg : Tg (u.calls o P r d) := by
  refine Tg_app.2 ⟨Tg_app.2 ⟨by unfold callsE oaC rkC; tg, ?_⟩, factC_tg _⟩
  unfold xC; split
  · unfold sqC rowCE; tg
  · tg
end EU
variable {P : Par} {Hs : Hist} {r d : Nat} {D : List (Call W4)} {Row : SPub W4 U → W4 → W4 → Prop}
section
/-- One cell -/
theorem EU.Ok.ok (c : Cx o P D) {u : EU} (h : u.Ok o Row P r d) (k : u.calls o P r d ⊆ D) : XOk o P D r d Row u.x u.i.2.1 u.i.2.2 := by
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, w, rs⟩ := u
  obtain ⟨sh, ck, ⟨⟨⟩, ⟨⟩, ⟨⟩⟩, rw⟩ := h
  have sh : (SPub.map unit _, w.map unit, rs.map (ChainCircuits.Row.map unit)) = OIn.blankX P r d := sh
  have sr := congrArg (·.2.2.tail.map ChainCircuits.Row.shape) sh
  simp only [OIn.cksX, ok_app, Bool.and_eq_true] at ck
  have l1 : w.blinds.length = P.C := by simpa [LW.map, OIn.blankX, OIn.blank] using congrArg (·.2.1.blinds.length) sh
  have l2 : w.blindsP.length = P.C := by simpa [LW.map, OIn.blankX, OIn.blank] using congrArg (·.2.1.blindsP.length) sh
  refine ⟨by simpa [okL, l1, l2, Lcore] using ck.1.1, fun g => by have := all_eq_true.1 ck.1.2 _ (.head _); simpa [c.ok.on, Chk.ok, show w.hd = true from g] using this, ?_, fun y m => by simpa [c.ok.on] using all_eq_true.1 ck.2 y m, rw, append_subset.1 (append_subset.1 k).1, (append_subset.1 k).2⟩
  unfold ChainCircuits.Row.shape; cases rs <;> simpa [OIn.blankX, Function.comp_def, ChainCircuits.Row.shape, ChainCircuits.Row.map, ChainCircuits.Row.blank, blankP, mapP] using sr
end
variable (F : Fam o P Hs)
/-- extracted units, with the height whose rules they meet: a V fact, or a cell's S -/
abbrev UE := Nat × (Fact W4 × Wit W4 ⊕ EU)
variable (r d) in
def ce1 (x : UE) : List (Call W4) := x.2.elim (laneC (F.N x.1).sc.core) (·.calls o (F.at' x.1) r d)
def ce2 (x : UE) : List (Call W4) := x.2.elim (slotC (F.N x.1).sc) fun _ => []
variable (Row r d) in
def TrueE (x : UE) : Prop := x.2.elim (fun y => (∃ v, y.1 = .v v) ∧ (R o (F.at' x.1) (upH Hs (F.h x.1)) box y.1 y.2).isSome) (·.Ok o Row (F.at' x.1) r d)
/-- the back end's duty, typed by lane: each cell has its S unit, and a V unit at its anchor or below it by lifts with calls in B -/
def BuiltE (X : List UE) (B : List (Call W4)) (ch : List (Blk W4 × List (Mt W4))) : Prop := ∀ l s, l :: s <:+ ch → ∀ y ∈ l.1.flatten, ∀ k < y.1.As.length, let t := s.length
  (∃ u, (t, .inr u) ∈ X ∧ u.x = y.1.spub o (F.at' t) k) ∧ Lifted o (F.at' t) B (fun z => ∃ v, (t, .inl v) ∈ X ∧ v.1.item o = z.1) y.1 y.2.2 k
variable (o P Hs Row) in
/-- No event on words; and under each shown nullifier max(1, t) places have a record on a cell z with the txid under a blind of the member's tk, each from a run of that device
    that agrees and lists the note, or whose item is that of no cell in a range that the device signed (lost key, or a win of EUF). -/
def Hon.SafeE (h : Hon W4) (J : Nat) (ch : List (Blk W4 × List (Mt W4))) : Prop :=
  Words o P Hs (fun _ => True) J ch (h.notes.map (·.1)) (h.runs.map (·.2)) ∧
  ∀ x ∈ h.notes, x.1.2.cm o ∈ leafs o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true →
    MetE x.2 fun k => ∃ z a, z.m = b.m o P ∧ Row z a k ∧ ((∃ r ∈ h.runs, r.1.2 = k ∧ r.2.1 = x.1.1.au ∧ Agree o P b r.2.2 ∧ x.1.2 ∈ r.2.2.acts true) ∨ ∀ r ∈ h.runs, r.1.2 = k → r.2.2.tau = none → ∀ y ∈ cov o P r.2.2, itemS (val o) y ≠ itemS (val o) z)
variable {β : Type} (G : β → W4) (enc : Call W4 → β) (X : List UE) (B : List (Call W4)) (ch : List (Blk W4 × List (Mt W4)))
variable (o P Row d) in
/-- a cell word that an honest run rebuilt is mined only beside records of its policy on the mined txid -/
def Hon.BindE (h : Hon W4) : Prop := ∀ r ∈ h.runs, ∀ p : Quo W4, polQ o d 1 p ⊆ B → p.au o d = r.2.2.tau.getD r.2.1 → ∀ l ∈ ch, ∀ y ∈ l.1.flatten, ∀ x ∈ cov o P r.2.2, x.A ∈ y.1.As → MetE p fun k => ∃ z a, z.m = y.1.m o P ∧ Row z a k
variable (net chid Row r d) in
def EndE (hon : Hon W4) : Prop := let J := P.x ch.length + 2
  OrBreak G enc o.H (zero o) (clear2 F ch) X (ce2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ (hon.calls d F J ++ hon.runs.flatMap fun r => (cov o P r.2.2).flatMap fun y => factC o (.s y)))) X (ce1 r d F) (hon.SafeE o P Hs Row J ch ∧ hon.BindE o P d Row B ch))
variable {F G enc X B ch}
/-- The end, at the node; any schedule. The back end owes BuiltE, the lane Fresh. -/
theorem whole_E {dom Ln s hon} (hP : P.Ok) (ro : Reads o net chid G enc dom) (rl : r ≤ 12) (tg : ∀ t, (F.N t).sc.core.Tg) (hB : Tg B) (d1 : ∀ a ∈ clear2 F ch, dom a) (d2 : ∀ x ∈ X, ∀ a ∈ ce2 F x, dom a)
    (h : NodeO o P Hs F.sch Ln ch s) (tr : ∀ x ∈ X, TrueE r d Row F x) (bt : BuiltE F X B ch) (fr : NC o.H (zero o) B → Fresh ch) (ho : hon.Ok d F) : EndE net chid r d Row F G enc X B ch hon := by
  unfold EndE; intro J
  generalize eC : stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ (hon.calls d F J ++ hon.runs.flatMap fun r => (cov o P r.2.2).flatMap fun y => factC o (.s y)) = C
  generalize eD : clear1 F ch ++ C ++ X.flatMap (ce1 r d F) = D
  have sC : C ⊆ D := fun _ q => eD ▸ mem_append_left _ (mem_append_right _ q)
  have sX : ∀ x ∈ X, ce1 r d F x ⊆ D := fun x m _ q => eD ▸ mem_append_right _ (mem_flatMap.2 ⟨x, m, q⟩)
  rw [← eC, append_subset, append_subset, append_subset (l₁ := hon.calls d F J)] at sC
  refine (node_break (F := F.boxed) (B := C) (Sg := SgX o P D d Row) hP ro
    (eC ▸ Tg_app.2 ⟨Tg_app.2 ⟨stmtC_tg _ _ _, hB⟩, Tg_app.2 ⟨Hon.tg tg _ _, forall_mem_flatMap.2 fun _ _ => forall_mem_flatMap.2 fun _ _ => factC_tg _⟩⟩) (fun x _ => ?_) d1 d2 h fun nc => ?_).imp (·.imp fun w => ?_)
  · obtain ⟨t, _ | _⟩ := x; exacts [Tg_app.2 ⟨factC_tg _, witC_tg (tg t) _⟩, EU.tg _ _ _ _ _]
  · replace nc : NC o.H (zero o) D := eD ▸ nc
    have c : Cx o P D := ⟨nc, ro.num, hP⟩
    refine ⟨fr (nc.mono sC.1.2), fun l s e y my f mf => ?_⟩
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
  obtain ⟨_, w⟩ := w
  change WitS _ _ (clear1 F ch ++ C ++ _) _ at w; rw [eD] at w
  have c : Cx o P D := w.1
  have n := fun x m => append_subset.1 fun _ q => sC.2.1 (mem_append_left _ (mem_flatMap.2 ⟨x, m, q⟩))
  have lg : ∀ r ∈ hon.runs, Ran o P D r.2 ∧ r.2.2.cells ≠ [] := fun r m => by
    obtain ⟨_, _, _, _, s, e⟩ := ho.2 r m
    have := c.ran (N := F.N r.1.1) (cx c r.1.1) s fun _ q => sC.2.1 (mem_append_right _ (mem_flatMap.2 ⟨r, m, e ▸ q⟩))
    exact ⟨by rwa [e] at this, sign_some (F.ok _) s⟩
  have v := w.wordsX (J := J) (Hn := hon.notes.map (·.1)) (Lg := hon.runs.map (·.2)) (forall_mem_map.2 fun x m => by exact ⟨(ho.1 x m).1, (n x m).1⟩) (forall_mem_map.2 fun r m => (lg r m).1) (by omega)
  refine ⟨⟨v.1, fun x m l b mb g mg e => ?_⟩, fun z mz p pc e l ml y my => ?_⟩; swap
  · obtain ⟨u, s, rfl⟩ := append_of_mem ml; obtain ⟨⟨⟨_, dv⟩, _⟩, _⟩ := lg z mz; have c' := cx (F := F) c s.length
    exact bindX c' (r := r) (by omega) (h.short l ml y my) (fun j n => let ⟨u, m, q⟩ := (bt l s (suffix_append ..) y my j n).1; ⟨_, _, q ▸ EU.Ok.ok c' (tr _ m) (sX _ m)⟩) (pc.trans sC.1.2) (c'.dev c (e ▸ dv))
  obtain ⟨_, _, s, q⟩ := v.2 _ (mem_map_of_mem m) l b mb g mg e
  refine (s _ (n x m).2 (ho.1 x m).2).imp fun _ ⟨y, a, e, f, p, u⟩ => ⟨y, a, e, p, Classical.or_iff_not_imp_left.2 fun no z mz kz tz y' my ez => ?_⟩
  have g := (c.nc.args (sC.2.2 (mem_flatMap.2 ⟨z, mz, mem_flatMap.2 ⟨y', my, .head _⟩⟩)) (f (.head _)) ez).2
  simp only [cons.injEq, and_true] at g
  obtain rfl : y' = y := by have := c.num.n g.2.2.1; cases y; cases y'; simp_all
  exact let ⟨⟨⟨k, d⟩, _⟩, i⟩ := lg z mz; no ⟨z, mz, kz, q _ (mem_map_of_mem mz) tz (u _ ⟨⟨_, k, d⟩, i⟩ my).symm⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.EU.Ok.ok
#print axioms LedgerRules.Safe.whole_E
