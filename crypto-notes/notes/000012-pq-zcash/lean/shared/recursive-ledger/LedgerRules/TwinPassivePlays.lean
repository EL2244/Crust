import LedgerRules.TwinWholeRuns
import LedgerRules.TwinArchives
import LedgerRules.CoalitionPaymentKeys
/-! Twins for the core: passive plays of the same requests under any two orders. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders
open List LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {l : W → W → Bool} {P : Par} {two : Bool} {R : Nat}
def OkK (o : Ops W) (P : Par) (two : Bool) (R : Nat) (ch : List (Blk W)) : Prop :=
  (∃ s, Chain o P (hGap P two R) ch s) ∧ ViewQ (· ≠ zero o) (views o P ch)
abbrev BR (ch ch' : List (Blk W)) : Prop := F2 (fun b b' => b.flatten.map (·.1) ~ b'.flatten.map (·.1)) ch ch'
theorem ar_of {ch ch'} (a : OkK o P two R ch) (b : OkK (reO o l) P two R ch') (r : BR ch ch') : AR (arch o P (hGap P two R) ch) (arch (reO o l) P (hGap P two R) ch') := by
  obtain ⟨⟨_, a⟩, _⟩ := a; obtain ⟨⟨_, b⟩, _⟩ := b
  refine ⟨?_, ?_⟩
  · rw [a.arch.2.2, b.arch.2.2]; exact r.rev.map fun _ _ _ _ p => by have := p.flatMap_right Body.leaves; simp only [flatMap_map] at this; exact this
  · rw [a.arch.2.1, b.arch.2.1]; exact r.rev.map fun _ _ _ _ p => by
      have := p.flatMap_right fun y => y.pairs.map fun g => (y.x.toNat, g); simp only [flatMap_map] at this; exact this
theorem at_lo {A A' : Arch W ((H1 P two R).S W)} (h : AR A A') {ch ch' : List (Blk W)} (n : ch'.length = ch.length) (ks) :
    let x := coreAt o (emp P) (H1 P two R) (fun _ => 0) fun _ => A; let y := coreAt (reO o l) (emp P) (H1 P two R) (fun _ => 0) fun _ => A'
    (∀ b b', y.accept ks () ch' b' = x.accept ks () ch b) ∧ y.part ks () ch' = x.part ks () ch ∧ y.ask ks () ch' = x.ask ks () ch := by
  have e : ∀ z, A'.leaves.any (·.contains z) = A.leaves.any (·.contains z) := fun z => by
    have := congrArg (any · id) (h.has z); simp only [any_map] at this; exact this
  dsimp only [coreAt]; unfold accept; simp only [e]; rw [h.live, h.born, n]
  exact ⟨fun _ _ => by krfl, by krfl, by krfl⟩
theorem agg_lo {X X'} {a : Arch W X} {a' : Arch W X'} {o' op} {ks ks' : List (Pack W)} {y y'} (p : F2 (fun k k' => k.map (·.1) ~ k'.map (·.1)) ks ks')
    (e : agg o P a op ks = some y) (e' : agg o' P a' op ks' = some y') : y.1.map (·.1) ~ y'.1.map (·.1) := by
  have fl : ∀ {ks ks' : List (Pack W)}, F2 (fun k k' => k.map (·.1) ~ k'.map (·.1)) ks ks' → ks.flatten.map (·.1) ~ ks'.flatten.map (·.1) := fun p => by
    rw [map_flatten, map_flatten]; exact flat_perm (p.map fun _ _ _ _ r => r)
  cases op with
  | merge => cases (LedgerRules.ite_some e).2; cases (LedgerRules.ite_some e').2; exact fl p
  | cut => cases p with
    | nil => cases e
    | @cons k k' r r' x q =>
      cases e; cases e'
      have z : ∀ (k : Pack W) (r : List (Pack W)), (k.filter fun y => !r.flatten.any (·.1 == y.1)).map (·.1) =
        (k.map (·.1)).filter fun b => !(r.flatten.map (·.1)).any (· == b) := fun k r => by simp only [filter_map, any_map]; rfl
      rw [z, z]; simp only [← (fl q).any_eq]; exact x.filter _
  | lift d => cases p with
    | nil => cases e
    | cons x r => cases r with
      | cons => cases e
      | nil => nx e; nx e; nx e'; nx e'; cases e; cases e'; simp only [map_map]; exact x
variable (hn : Safe.NumInj o) (hP : (emp P).Ok) (hl : two = true → P.lag = 0) (t0 : StrictTotal o.lt) (t : StrictTotal l)
include hn hP hl t0 t
theorem proveRel {ch ch'} (a : OkK o (emp P) two R ch) (b : OkK (reO o l) (emp P) two R ch') (r : BR ch ch') (nk p fee n) :
    OR (fun z z' => z'.1.map (·.1) = z.1.map (·.1) ∧ F2 (SRStep o l P two R) z.2 z'.2) (prove o (emp P) (H1 P two R) (arch o (emp P) (H1 P two R) ch) nk p [] fee n)
    (prove (reO o l) (emp P) (H1 P two R) (arch (reO o l) (emp P) (H1 P two R) ch') nk p [] fee n) := by
  have A := archOk hP (hGap_sound o two hP R (Safe.ord_of t0) hn hl) ch
  have A' := archOk hP (hGap_sound (reO o l) two hP R (Safe.ord_of t) hn hl) ch'
  have ar := ar_of a b r
  obtain ⟨⟨_, a⟩, z⟩ := a; obtain ⟨⟨_, b⟩, z'⟩ := b; rw [← a.arch.2.1] at z; rw [← b.arch.2.1] at z'
  exact .of (fun _ e => prove_lo hP (Safe.ord_of t0) (Safe.ord_of t) hn hl A A' ar z e) fun _ e =>
    let ⟨_, q, _⟩ := prove_lo (o := reO o l) (l := o.lt) hP (Safe.ord_of t) (Safe.ord_of t0) hn hl A' A ar.symm z' e; Option.isSome_iff_exists.2 ⟨_, q⟩
theorem job3 {ch ch'} (a : OkK o (emp P) two R ch) (b : OkK (reO o l) (emp P) two R ch') (r : BR ch ch') (ks) :
    (design (emp P) two R W (reO o l)).job ks ch' = (design (emp P) two R W o).job ks ch := by
  funext p _ fee d
  have := proveRel hn hP hl t0 t a b r (fun j => (ks (0, j)).nk) p fee (ch.length - d)
  dsimp only [design, core, coreAt]; rw [r.len]
  generalize prove o _ _ _ _ p [] fee _ = x at this; generalize prove (reO o l) _ _ _ _ p [] fee _ = y at this
  cases this with
  | none => rfl
  | some r => exact congrArg (fun s => (Doc.list s, [])) (r.2.map_eq fun _ _ _ _ q => by
      rcases q with ⟨_, _, _, _, rfl, rfl, _, _, e⟩ | ⟨_, _, rfl, rfl⟩; exact e; rfl)
theorem blind2_K : Blind2 (self (design (emp P) two R W o)) (altK o l (emp P) two R) (OkK o (emp P) two R) (OkK (reO o l) (emp P) two R) where
  law := ⟨design_post o _ two R, alt_eq o l P two R ▸ design_post (reO o l) _ two R⟩
  same a b r := ⟨fun ks _ _ => at_lo (ar_of a b r) (F2.len r) ks, job3 hn hP hl t0 t a b r⟩
  prove {ch ch'} a b r ks _ _ p _ _ _ fee d _ := by
    have := proveRel hn hP hl t0 t a b r (fun j => (ks (0, j)).nk) p fee (ch.length - d)
    conv at this => arg 3; rw [← F2.len r]
    exact this.map fun _ _ _ _ r => ⟨r.1, r.2.imp fun _ _ _ _ q => by
      rcases q with ⟨_, _, _, _, a, b, x, y, _⟩ | ⟨_, _, a, b⟩
      · exact ⟨_, _, _, _, a, b, y.trans x.symm⟩
      · exact ⟨_, _, _, _, a, b.trans a, rfl⟩⟩
  claims _ := rfl
  serve _ _ _ := rfl
  agg p e e' := by
    obtain ⟨y, u, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y', u', rfl⟩ := Option.map_eq_some_iff.1 e'
    exact (((sortOn_perm ..).map _).trans (agg_lo p u u')).trans ((sortOn_perm ..).map _).symm
  apply := ⟨fun e => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl, fun e => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl⟩
  blk _ ks := ⟨((sortOn_perm ..).flatten.map _).trans (.of_eq map_flatten), ((sortOn_perm ..).flatten.map _).trans (.of_eq map_flatten)⟩
  tag _ _ _ _ _ := rfl
omit hn hP hl t0 t
theorem fineCell_K {lt accts roles} (hP : (emp P).Ok) (hl : two = true → P.lag = 0) (t : StrictTotal lt) (ms w)
    (r : run (symEnv accts roles lt) (World.start (design (emp P) two R Term (symOps lt))) ms = some w) :
    FineReach (symEnv accts roles lt) (OkK (symOps lt) (emp P) two R) w := by
  have i := run_inv r; have f := fine_K (l := lt) (Q := fun _ => True) hP hl t ms w r
  refine ⟨fun n m => ⟨⟨_, f.ok n m⟩, fun g u => ?_⟩, f.pl, f.tn, fun j x _ ch _ fee _ _ z hx e g m => ?_⟩
  · have c : ∀ {D}, Safe.Cx (symOps lt) (emp P) D := ⟨nc_sym lt _, numInj_sym lt, hP⟩
    obtain ⟨Z, _, H, _⟩ := Safe.node_ok (N := .plain (hGap_sound (symOps lt) two hP R (Safe.ord_of t) (numInj_sym lt) hl) rfl) c (Subset.refl _) i m
    have : ∀ d ∈ dated g, d.2 ≠ zero (symOps lt) := fun d q => let ⟨z, mz, _, ma, e⟩ := H.shown c (mem_flatMap.2 ⟨g, u, q⟩); (H.body z mz).1.word_nz c ma e
    exact ⟨this _ (.head _), this _ (.tail _ (.head _))⟩
  · obtain ⟨⟨k, st⟩, pv, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨an, ws, _, hw, _, rfl, rfl⟩ := prove_inv _ _ _ pv
    obtain ⟨_, _, _, _, _, _, _, _, B⟩ := plan_built hP i hx
    obtain ⟨y, my, rfl⟩ := mem_map.1 ((Perm.of_eq (B.ok.facts (Hs := H1 P two R) hP hw _ fee _ _)).subset m)
    exact ⟨y.2, mem_map_of_mem my⟩
section
variable {c c' : Core W} {F' : Alt c} {E : Env W} {Ok Ok' : List c.Blk → Prop} {Ok2 : List c'.Blk → Prop} {A : List Ev → Ev → Prop} {f : List Ev → Ev → Bool}
/-- in class A the verdict on an aggregate or a block is a function of the events before and the request -/
def VerdAt (c : Core W) (E : Env W) (A : List Ev → Ev → Prop) (f : List Ev → Ev → Bool) : Prop := ∀ ms u m v e, run E (World.start c) ms = some u →
  step E u m = some v → v.ev = e :: u.ev → fair .any u = true → A u.ev e.req → vd e = f u.ev e.req
structure Alike (w : World c) (w' : World c') : Prop where
  ev : w'.ev = w.ev
  fair : ∀ mde, fair mde w' = fair mde w
  hk : w'.hkeys = w.hkeys
  view : VR w.ev w.view w'.view
  plan : ∀ r y, w'.plan? r = some y → ∃ x, w.plan? r = some x ∧ x.p = y.p ∧ x.closed = y.closed ∧ HEq x.plan y.plan ∧ HEq x.outs y.outs
theorem twins (e : c' = alt c F') (ho : HEq Ok2 Ok') (b : Blind2 (self c) F' Ok Ok') (j : c.joint = false) (wi : Wire c)
    (fi : ∀ ms w, run E (World.start c) ms = some w → FineReach E Ok w) (fi' : ∀ ms w, run (reE E l) (World.start c') ms = some w → FineReach (reE E l) Ok2 w)
    (v : VerdAt c E A f) (v' : VerdAt c' (reE E l) A f) {ms w} (r : run E (World.start c) ms = some w) (n : InA A w.ev) (fr : fair .any w = true) :
    (∀ ms' w', run (reE E l) (World.start c') ms' = some w' → w'.ev.map Ev.req = w.ev.map Ev.req → ms'.map Move.disk = ms.map Move.disk → Alike w w') ∧
    ((∀ m ms0 u ms' u', m :: ms0 <:+ ms.reverse → run E (World.start c) (reverse ms0) = some u → u.ev <:+ w.ev → u.view <:+ w.view →
      run (reE E l) (World.start c') ms' = some u' → VR u.ev u.view u'.view → ∀ x ∈ m.input.words, E.knows u'.K x = true) →
    ∃ ms' w', run (reE E l) (World.start c') ms' = some w' ∧ ms'.map Move.disk = ms.map Move.disk ∧ ms'.map Move.input = ms.map Move.input ∧ w'.ev = w.ev) := by
  subst e; cases ho
  have T : Twin (self c) F' E l Ok Ok' A := ⟨b, j, wi, fi, fi', fun _ _ _ _ _ _ _ _ _ _ r s a r' s' a' q z z' k n =>
    (v' _ _ _ _ _ r' s' (q ▸ a') z' (q ▸ k ▸ n)).trans (q ▸ k ▸ (v _ _ _ _ _ r s a z n).symm)⟩
  rw [← reverse_reverse ms] at r
  refine ⟨fun ms' w' r' q d => ?_, fun kn => ?_⟩
  · obtain ⟨X, rfl, L⟩ := twin_same T ms.reverse ms'.reverse r (by rw [reverse_reverse]; exact r') q (by rw [map_reverse, map_reverse, d]) n fr
    refine ⟨rfl, L.fair, rfl, L.view, fun r y e => ?_⟩
    obtain ⟨x, a, rfl⟩ := Option.map_eq_some_iff.1 ((put_plan r).symm.trans e); exact ⟨x, a, rfl, rfl, .rfl, .rfl⟩
  · obtain ⟨_, r', X, rfl, _⟩ := twin_run T ms.reverse r n fr kn
    rw [← map_reverse, reverse_reverse] at r'
    exact ⟨_, _, r', by rw [map_map]; exact map_congr_left fun m _ => (reM_same m).1, by rw [map_map]; exact map_congr_left fun m _ => (reM_same m).2, rfl⟩
end
open PaymentKeys in
theorem VR.get {x} {a b : List (Doc W)} (h : VR x a b) : (a.length = x.length ∧ b.length = x.length) ∧ ∀ (j : Nat) e, x.reverse[j]? = some e →
    ∃ d d', a.reverse[j]? = some d ∧ b.reverse[j]? = some d' ∧ (wide e = false → d' = d) ∧ (ordEv e = true → ow d' = ow d) := by
  induction h with
  | nil => exact ⟨⟨rfl, rfl⟩, nofun⟩
  | @cons e d d' x a b p q _ ih =>
    refine ⟨⟨congrArg (· + 1) ih.1.1, congrArg (· + 1) ih.1.2⟩, fun j y u => ?_⟩
    simp only [reverse_cons, getElem?_append, length_reverse, ih.1] at u ⊢
    split at u
    · simp only [‹j < x.length›, ite_true]; exact ih.2 j y u
    · obtain ⟨z, rfl⟩ := List.getElem?_eq_some_iff.1 u
      have z : j - x.length = 0 := by simpa using z
      simp only [*, ite_false]; refine ⟨d, d', rfl, rfl, p, fun k => ?_⟩
      cases g : wide e with
      | false => rw [p g]
      | true => cases e with
        | send => cases k | block => cases k
        | reveal s => cases s with | seed => obtain ⟨_, _, _, rfl, rfl⟩ := q _ rfl; rfl | _ => cases g
        | _ => cases g
end TwoOrders
open TwoOrders LedgerRules.ChainCircuits List PaymentKeys
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {A : List Ev → Ev → Prop} {f : List Ev → Ev → Bool}
def Verd (D : Design) (accts : List Acct) (roles : List Role) (A : List Ev → Ev → Prop) (f : List Ev → Ev → Bool) : Prop :=
  ∀ lt, StrictTotal lt → VerdAt (D Term (symOps lt)) (symEnv accts roles lt) A f
def TwinEq (p r : KP P two R accts roles) : Prop := r.x = p.x ∧ (∀ mde, fair mde r.w = fair mde p.w) ∧ r.w.hkeys = p.w.hkeys ∧
  (∀ k y, r.w.plan? k = some y → ∃ x, p.w.plan? k = some x ∧ x.p = y.p ∧ x.closed = y.closed ∧ (x.plan : Plan Term) = y.plan ∧ (x.outs : List (Option (Note Term))) = y.outs) ∧
  ∀ (j : Nat) e, p.x[j]? = some e → (TwoOrders.wide e = false → ent r j = ent p j) ∧ (ordEv e = true → ow (ent r j) = ow (ent p j))
theorem twin_emp (hP : (emp P).Ok) (hl : two = true → P.lag = 0) (V : Verd (design (emp P) two R) accts roles A f) (p : KP (emp P) two R accts roles)
    (n : InA A p.w.ev) (fr : fair .any p.w = true) : (∀ r, r.act = p.act → TwinEq p r) ∧ ((∀ k, ∀ x ∈ (inp p k).words, Der (OW p k) x) →
      ∀ lt, StrictTotal lt → ∃ r : KP (emp P) two R accts roles, r.lt = lt ∧ r.act = p.act ∧ r.ms.map Move.input = p.ms.map Move.input) := by
  have T := fun lt (t : StrictTotal lt) => twins (l := lt) (alt_eq (symOps p.lt) lt P two R) HEq.rfl (blind2_K (numInj_sym _) hP hl p.ord t) rfl (design_wire _ _ two R)
    (fineCell_K hP hl p.ord) (fineCell_K hP hl t) (V _ p.ord) (V _ t) p.ok n fr
  refine ⟨fun r a => ?_, fun k lt t => ?_⟩
  · have L := (T r.lt r.ord).1 r.ms r.w r.ok (by have := congrArg (reverse ·.1) a; simpa [Play.act, Play.x] using this) (congrArg Prod.snd a)
    refine ⟨congrArg reverse L.ev, L.fair, L.hk, fun k y e => let ⟨x, a, b, c, d, g⟩ := L.plan k y e; ⟨x, a, b, c, eq_of_heq d, eq_of_heq g⟩, fun j e u => ?_⟩
    obtain ⟨d, d', a, b, z⟩ := L.view.get.2 j e u
    simp only [ent, getD_eq_getElem?_getD]; erw [a, b]; exact z
  · obtain ⟨ms, w, r, a, b, e⟩ := (T lt t).2 fun m ms0 u ms' u' s ru ⟨_, s1⟩ ⟨_, s2⟩ r' v x mx => by
      have kn := knows_sym (accts := accts) (roles := roles) (lt := lt)
      have cl := run_clean (kn.duty (hGap_pub two R) (virtPub_empty rfl) hP (hGap_sound _ two hP R (Safe.ord_of t) (numInj_sym _) hl)) r' fun _ _ => trivial
      obtain ⟨z, s⟩ := s; have s := congrArg reverse s; rw [reverse_reverse, reverse_append, reverse_cons, append_assoc] at s
      refine known_of_der (fun a ⟨j, lt, e, h1, h2, h3, _⟩ => ?_) (k ms0.length x (by simpa [inp, ← s] using mx))
      have ln := ev_len ms0 ru
      rw [Play.x, ← s1, reverse_append, getElem?_append_left (by simp; omega)] at h1
      obtain ⟨d, d', a1, a2, _, a3⟩ := v.get.2 j e h1
      rw [ent, ← s2, reverse_append, getD_eq_getElem?_getD, getElem?_append_left (by simp; omega), a1, Option.getD_some, ← a3 h2] at h3
      have := view_K ms'.reverse (by rw [reverse_reverse]; exact r') d' (mem_reverse.1 (mem_of_getElem? a2)) (ow_sub h3)
      exact kn.mem _ a this (cl.K a this)
    exact ⟨⟨lt, t, ms, w, r⟩, rfl, Prod.ext (congrArg (fun e => e.reverse.map Ev.req) e) a, b⟩
theorem twin_K (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (V : Verd (design P two R) accts roles A f) (p : KP P two R accts roles)
    (n : InA A p.w.ev) (fr : fair .any p.w = true) : (∀ r, r.act = p.act → TwinEq p r) ∧ ((∀ k, ∀ x ∈ (inp p k).words, Der (OW p k) x) →
      ∀ lt, StrictTotal lt → ∃ r : KP P two R accts roles, r.lt = lt ∧ r.act = p.act ∧ r.ms.map Move.input = p.ms.map Move.input) := by
  obtain ⟨Q, rfl⟩ : ∃ Q, P = emp Q := ⟨P, by cases P; cases hv; rfl⟩
  exact twin_emp hP hl V p n fr
end LedgerRules.Criterion
#print axioms LedgerRules.Criterion.twin_K
