import LedgerRules.SmallSetOrders
import LedgerRules.RerunOrderFree
import LedgerRules.QuadSlotPrivacy
/-! The core under two orders, for a history slot whose step reads the order of filed tags only; honest witnesses. The concrete slot is one. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders.BlindTight.TagSlotCore
open List LedgerRules.ChainCircuits LedgerRules.PassiveSlot
export LedgerRules.Criterion.TwoOrders.OrderedCore (H1 SR altK alt_eq at_re apply_perm)
structure LLaw (P : Par) (H : Hist) (Ok : OrdC) : Type 1 where
  I : {W : Type} → (W → Prop) → H.S W → Prop
  init : ∀ {W} {Q : W → Prop}, I Q H.init
  keep : ∀ {W} [DecidableEq W] {o : Ops W} {Q s t s'} {v : View W}, I Q s → (∀ g ∈ v.pairs, Q g.2.1 ∧ Q g.2.2) → H.step o s t v = .ok s' → I Q s'
  step : ∀ {W} [DecidableEq W] {o : Ops W} {l Q}, Agree Q o.lt l → ∀ {s t} {v : View W}, I Q s → (∀ g ∈ v.pairs, Q g.2.1 ∧ Q g.2.2) → H.step (reO o l) s t v = H.step o s t v
  build : ∀ {W} [DecidableEq W] {o : Ops W} {l}, Gap.Ord o.lt → Gap.Ord l → Ok (reO o l) → ∀ {vs ps rows}, H.build o vs ps = some rows → ∃ rows', H.build (reO o l) vs ps = some rows'
def llQuad (P two d m R) : LLaw P (nrm P (hQuad P two false d m R)) EndsFree :=
  show LLaw P (hQuad P two false d m R) EndsFree from
  { I Q s := SQ Q s.1
    init := ⟨nofun, nofun, nofun⟩
    keep {_ _ o Q s t s' v} a h e := by
      simp only [hQuad] at e
      cases e1 : v.pairs.foldlM (Win.file P two t) s.1 with
      | error => rw [e1] at e; cases e
      | ok u =>
        rw [e1] at e; cases e; obtain ⟨a0, a1, a2⟩ := fileS e1 h a
        show SQ Q (ite _ _ _); split
        · exact ⟨a1, a2, nofun⟩
        · exact ⟨by show AllQ Q (ite _ _ _); split; exact nofun; exact a0, a1, a2⟩
    step {_ _ o l Q} g s t v a h := by
      simp only [hQuad]
      cases e : v.pairs.foldlM (Win.file P two t) s.1 with
      | error => rfl
      | ok u =>
        have k := topQuad_nat (o := o) (o' := reO o l) (f := id) (by simp) (fun _ => rfl) (sortW o u.s0)
        simp only [map_id] at k
        simp only [Except.map, Ch.step, sort_re g (fileS e h a).1, k]; rfl
    build ho hl' k vs ps rows e := by
      simp only [hQuad, buildQuad, Option.bind_eq_some_iff] at e ⊢
      obtain ⟨rs, a, e⟩ := e
      obtain ⟨rs', a', u⟩ := poolQuad_re ho hl' k _ _ a
      split at e <;> cases e
      exact ⟨_, rs', a', ite_eq_left (by omega)⟩ }
variable {W : Type} [DecidableEq W] {o : Ops W} {l : W → W → Bool} {Q : W → Prop} {P : Par} {Hs : Hist} {Ok : OrdC} {E : Env W}
theorem archS (hP : P.Ok) (lw : LLaw P (nrm P Hs) Ok) {ch : List (Blk W)} (h : ∀ b ∈ ch, BQ Q b) : lw.I Q (arch o P (nrm P Hs) ch).st.hs := by
  induction ch with
  | nil => exact lw.init
  | cons b ch ih =>
    have ih := ih fun b m => h b (.tail _ m)
    rw [show arch o P (nrm P Hs) (b :: ch) = (arch o P (nrm P Hs) ch).push o P (nrm P Hs) b from rfl, Arch.push]; split
    · exact ih
    · rename_i s e0
      obtain ⟨_, _, hs, e, rfl⟩ := (apply_iff hP).1 e0
      exact lw.keep ih (blkS (h b (.head _))) e
theorem apply_re (g : Agree Q o.lt l) (lw : LLaw P (nrm P Hs) Ok) {s : St W (Hs.S W)} {b : Blk W} (a : lw.I Q s.hs) (h : BQ Q b) :
    apply (reO o l) P (nrm P Hs) s b = apply o P (nrm P Hs) s b := by
  have : (nrm P Hs).step (reO o l) s.hs s.n (b.view (reO o l) P) = (nrm P Hs).step o s.hs s.n (b.view o P) :=
    Eq.trans (by krfl) (lw.step g a (blkS h))
  unfold apply; rw [this]; krfl
theorem arch_re (g : Agree Q o.lt l) (hP : P.Ok) (lw : LLaw P (nrm P Hs) Ok) : ∀ {ch : List (Blk W)}, (∀ b ∈ ch, BQ Q b) → arch (reO o l) P (nrm P Hs) ch = arch o P (nrm P Hs) ch
  | [], _ => by krfl
  | b :: ch, h => by
    show Arch.push _ P _ (arch (reO o l) P _ ch) b = Arch.push _ P _ (arch o P _ ch) b
    rw [arch_re g hP lw fun b m => h b (.tail _ m)]; unfold Arch.push
    rw [apply_re g lw (archS hP lw fun b m => h b (.tail _ m)) (h b (.head _))]; krfl
theorem prove_re (lw : LLaw (emp P) (H1 P Hs) Ok) (hP : (emp P).Ok) (ho : Gap.Ord l) (hn : Safe.NumInj o) (hl : PLaw (emp P) Hs Ok)
    {a : Arch W (Hs.S W)} (A : ArchOk (reO o l) (emp P) (H1 P Hs) a) (h0 : Gap.Ord o.lt) (k1 : Ok (reO o l)) (wd : ∀ v ∈ a.views, v.pairs.length ≤ P.room) {nk p fee n z}
    (e : prove o (emp P) (H1 P Hs) a nk p [] fee n = some z) :
    ∃ z', prove (reO o l) (emp P) (H1 P Hs) a nk p [] fee n = some z' ∧ z'.1 = z.1 ∧ F2 (SR o l P Hs) z.2 z'.2 := by
  obtain ⟨an, ea, e⟩ := Option.bind_eq_some_iff.1 e
  rw [proveWith_eq] at e; obtain ⟨ws, e, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨e, q⟩ := Option.filter_eq_some_iff.1 ‹Option.filter _ _ = some ws›
  obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.1 q
  obtain ⟨ws', e', r⟩ := wits_rel (fun _ _ => lw.build h0 ho k1) e
  have e' : p.wits (reO o l) (emp P) nk an (a.find (reO o l) (emp P) n) ((H1 P Hs).build (reO o l) (a.views.take n)) [] = some ws' :=
    Eq.trans (by krfl) e'
  have b : p.body (reO o l) (emp P) (H1 P Hs) ((emp P).x an.n) fee ws' = p.body o (emp P) (H1 P Hs) ((emp P).x an.n) fee ws := by
    unfold Plan.body; simp only [flatMap_def]
    rw [r.map_eq (f := fun w => w.1.pos.map fun y => (y.g0 (val o) (emp P) (H1 P Hs) w.1.rho w.1.e, y.g1 (val o) (emp P) (H1 P Hs) w.1.rho w.1.e))
      fun _ _ _ _ ⟨_, q⟩ => by subst q; rfl]; rfl
  generalize p.body o _ _ _ fee ws = bd at *
  obtain ⟨n1, _, ⟨sn, rn, hr⟩, _⟩ := A.spec.anc.opn n an ea
  have ln : (a.views.take n).length = an.n := by rw [n1, length_take]; exact Nat.min_eq_left (A.spec.anc.le ea)
  have key : ∀ x w t s, ({ w with hist := t }, s) ∈ ws' → ChainCircuits.R o (emp P) (H1 P Hs) box (.v x) (.v [] w) = some [] →
      ChainCircuits.R (reO o l) (emp P) (H1 P Hs) box (.v x) (.v [] { w with hist := t }) = some [] := fun x w t s m a => by
    obtain ⟨⟨m1, _, m2, _⟩, m3, m4, _⟩ := wits_mem e' _ m
    have a := (LedgerRules.ite_some a).1
    simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq] at a
    obtain ⟨⟨a1, ⟨a2, a3⟩, _⟩, a4⟩ := a
    obtain ⟨h1, h2⟩ := hl.build_ok (o := reO o l) ho hn rn (by rw [length_map]; exact a2) (forall_mem_map.2 fun y my _ => by
      show (birth (reO o l) (emp P) y.path).toNat ≤ _
      rcases m4 y my with u | ⟨_, u⟩
      · rw [u, birth_no]; exact Nat.zero_le _
      · rw [ln, n1]; exact ((A.find hP ea _).1 _ u).2.2) m3 fun v m => wd v (mem_of_mem_take m)
    refine ite_eq_left ?_
    simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨a1, ⟨a2, a3⟩, h1⟩, ?_⟩
    unfold V at a4 ⊢; rw [gap_ok_append, Bool.and_eq_true] at a4 ⊢
    rw [← hr, ← m2, ln, ← m1] at h2
    exact ⟨a4.1, hl.chk_mono (on_keys _ _ _ (by simp only [VPub.on, length_map]; exact a1.trans a2.symm)) h2⟩
  have vo := (vOk_iff o (emp P) (H1 P Hs) box).1 q2
  refine ⟨([(bd, an.n, an.word (reO o l) (emp P))], (tabOf (reO o l) (emp P) bd (an.word (reO o l) (emp P)) ws').map fun y => .own y.1 y.2),
    Option.bind_eq_some_iff.2 ⟨an, ea, by
    rw [proveWith_eq, e', Option.filter_some, ite_eq_left, Option.map_some, b]
    rw [b, Bool.and_eq_true]
    refine ⟨Eq.trans (congrArg _ (all_eq r fun _ _ ⟨_, q⟩ => by subst q; rfl)) q1, (vOk_iff _ _ _ box).2 fun k w' u => ?_⟩
    obtain ⟨w, u', t, rfl⟩ := (OR.get r.flip k).left u
    exact key _ _ _ _ (mem_of_getElem? u) (vo k w u')⟩, rfl, ?_⟩
  have := (r.zipIdx 0).imp (S := fun y y' => F2 (SR o l P Hs) [.own (.v (bd.vpub o (emp P) (an.word o (emp P)) y.2)) (.v [] y.1.1), .own (.s (bd.spub o (emp P) y.2)) (.s y.1.2)]
      [.own (.v (bd.vpub o (emp P) (an.word o (emp P)) y'.2)) (.v [] y'.1.1), .own (.s (bd.spub o (emp P) y'.2)) (.s y'.1.2)]) fun ⟨w, k⟩ m ⟨w', _⟩ m' ⟨⟨t, u⟩, u'⟩ => by
    cases u; cases u'
    have := vo k w (mem_zipIdx_iff_getElem?.1 m)
    exact .cons (.inl ⟨_, _, _, rfl, rfl, this, key _ _ _ _ (fst_mem_of_mem_zipIdx m') this⟩) (.cons (.inr ⟨_, _, rfl, rfl⟩) .nil)
  rw [show tabOf (reO o l) (emp P) bd (an.word (reO o l) (emp P)) ws' = tabOf o (emp P) bd (an.word o (emp P)) ws' by krfl]
  simp only [tabOf, map_flatMap]
  generalize ws.zipIdx = s at this; generalize ws'.zipIdx = s' at this
  induction this with | nil => exact .nil | cons x _ ih => exact x.app ih
variable (o l P Hs Q) in
def parK : ParOrders (designH P Hs W o) := ⟨PQ o l P Q, BQ Q, fun _ => False, P.pend = false, PRK o l Q P, fun f => ∃ i ws, f = Fact.d i ws, Chain o P (nrm P Hs)⟩
section
variable (fr : Free o ∧ Ok o ∧ Ok (reO o l)) (hP : (emp P).Ok) (hl : PLaw (emp P) Hs Ok) (lw : LLaw (emp P) (H1 P Hs) Ok) (t0 : StrictTotal o.lt) (t : StrictTotal l) (g : Agree Q o.lt l)
include fr hP hl lw t0 t g
theorem ar_re {ch : List (Blk W)} (h : ∀ b ∈ ch, BQ Q b) : arch (reO o l) (emp P) (H1 P Hs) ch = arch o (emp P) (H1 P Hs) ch :=
  arch_re g hP lw h
theorem proveSound {ch : List (Blk W)} (h : ∀ b ∈ ch, BQ Q b) (nk p fee n) : OR (fun z z' => z'.1 = z.1 ∧ F2 (SR o l P Hs) z.2 z'.2)
    (prove o (emp P) (H1 P Hs) (arch o (emp P) (H1 P Hs) ch) nk p [] fee n)
    (prove (reO o l) (emp P) (H1 P Hs) (arch (reO o l) (emp P) (H1 P Hs) ch) nk p [] fee n) := by
  have A := archOk hP (hl.sound o (Safe.ord_of t0) fr.1.2) ch
  have A' := archOk hP (hl.sound (reO o l) (Safe.ord_of t) fr.1.2) ch
  rw [ar_re fr hP hl lw t0 t g h] at A' ⊢
  exact .of (fun z e => prove_re lw hP (Safe.ord_of t) fr.1.2 hl A' (Safe.ord_of t0) fr.2.2 (arch_wide hP ch) e) fun z e =>
    let ⟨_, q, _⟩ := prove_re (o := reO o l) (l := o.lt) lw hP (Safe.ord_of t0) fr.1.2 hl A (Safe.ord_of t) fr.2.1 (arch_wide hP ch) e; Option.isSome_iff_exists.2 ⟨_, q⟩
theorem same_K {ch : List (Blk W)} (h : ∀ b ∈ ch, BQ Q b) (ks d) : let x := designH (emp P) Hs W o; let y := designH (emp P) Hs W (reO o l)
    y.accept ks d ch = x.accept ks d ch ∧ y.part ks d ch = x.part ks d ch ∧ y.ask ks d ch = x.ask ks d ch := by
  exact at_re (ar_re (Hs := Hs) fr hP hl lw t0 t g h) ks d ch
theorem job_K {ch : List (Blk W)} (h : ∀ b ∈ ch, BQ Q b) (ks) :
    (designH (emp P) Hs W (reO o l)).job ks ch = (designH (emp P) Hs W o).job ks ch := by
  funext p _ fee d
  have := proveSound (Hs := Hs) fr hP hl lw t0 t g h (fun j => (ks (0, j)).nk) p fee (ch.length - d)
  dsimp only [designH, core, coreAt]
  generalize prove o _ _ _ _ p [] fee _ = x at this; generalize prove (reO o l) _ _ _ _ p [] fee _ = y at this
  cases this with
  | none => rfl
  | some r => exact congrArg (fun s => (Doc.list s, [])) (r.2.map_eq fun _ _ _ _ q => by rcases q with ⟨_, _, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl⟩ <;> rfl)
theorem blind_K (mono : Mono E) :
    Blind (self (designH (emp P) Hs W o)) (altK o l (emp P) Hs) E (parK o l Q (emp P) Hs) where
  mono := mono
  disk _ _ := rfl
  law := ⟨core_post o _ _ _ _, alt_eq o l P Hs ▸ core_post (reO o l) _ _ _ _⟩
  same h := ⟨fun ks d => same_K fr hP hl lw t0 t g h ks d, fun _ => job_K fr hP hl lw t0 t g h _⟩
  R f x a := a.elim
  prove h ks _ _ p _ _ _ fee d _ := (proveSound fr hP hl lw t0 t g h _ p fee _).map fun ⟨k, st⟩ _ e _ r => ⟨r.1, by
      obtain ⟨_, _, _, _, _, rfl, _⟩ := prove_inv _ _ _ e
      exact ⟨.refl _, .inl ⟨pairwise_singleton .., pairwise_singleton ..⟩⟩, r.2.imp fun _ _ _ _ q => by
      rcases q with ⟨_, _, _, a, b, x, y⟩ | ⟨_, _, a, b⟩
      · exact ⟨_, _, _, a, b, y.trans x.symm⟩
      · exact ⟨_, _, _, a, b.trans a, rfl⟩⟩
  claims k := ⟨rfl, fun f m ⟨_, _, e⟩ => by
    obtain ⟨y, _, m⟩ := mem_flatMap.1 m; obtain ⟨j, _, m⟩ := mem_flatMap.1 m
    subst e; rcases mem_append.1 m with m | m <;> split at m <;> first | cases mem_singleton.1 m | cases m⟩
  row f h := by cases f with | d => exact ⟨_, _, rfl⟩ | _ => cases h
  serve _ _ _ := rfl
  pr h := ⟨h.1.flatMap_right _, h.1.map _, .bag (h.1.map _), by
      show (Doc.list _).words ~ (Doc.list _).words; rw [words_list, words_list]; exact (h.1.map _).flatMap_right _, by
      show (Doc.list _).size = (Doc.list _).size; rw [size_list, size_list]; exact ((h.1.symm.map _).map _).sum_nat, h.eq g t⟩
  refl k q := ⟨.refl _, .inr ⟨rfl, q⟩⟩
  cancel x y := Bool.eq_iff_iff.2 (by
    rw [beq_iff_eq, beq_iff_eq]
    refine (Laws.pack ..).trans (Iff.trans ⟨?_, ?_⟩ (Laws.pack ..).symm) <;> rintro rfl
    · exact PRK.fn (o := reO o l) g.symm t0 x.symm y.symm
    · exact x.fn g t y)
  agg {ch} h op ks ks' _ p := by
    show OR _ ((agg o _ (arch o _ _ ch) op ks).map _) ((agg (reO o l) _ (arch (reO o l) _ _ ch) op ks').map _)
    rw [ar_re fr hP hl lw t0 t g h, show agg (reO o l) (emp P) (arch o (emp P) (H1 P Hs) ch) op ks' = agg o (emp P) (arch o (emp P) (H1 P Hs) ch) op ks' by krfl]
    exact (agg_perm hP _ op (p.imp fun _ _ _ _ r => r.1)).map fun y y' e _ r => ⟨⟨((sortOn_perm ..).trans r.1).trans (sortOn_perm ..).symm,
      .inl ⟨srt_sortOn t0 .., kS_re (o := o) (l := l) ▸ srt_sortOn t ..⟩⟩, r.2.1, r.2.2, fun T q => (aggS t0 t T q e).sub fun x m => mem_sortOn.1 m⟩
  apply {ch st b} k h q := by
    have a := archS (o := o) hP lw h
    rw [(Chain.arch k).1] at a
    show (apply (reO o l) _ _ st b).toOption.map _ = _
    erw [apply_re g lw a q]; krfl
  applyP _ st ks ks' p := by
    have p : F2 (· ~ ·) ks ks' := p.imp fun _ _ _ _ r => r.1
    have u := sortOn_perm (lt := o.lt) (kP o (emp P)) ks; have u' := sortOn_perm (lt := l) (kP (reO o l) (emp P)) ks'
    have f := (u.flatten.trans (flat_perm p)).trans u'.symm.flatten
    have n := (u'.all_eq.trans (all_eq p fun _ _ => one_perm)).trans (u.all_eq (f := Pack.one)).symm
    refine OR.map (R := fun _ _ => True) (.of (fun s e => ?_) fun s e => ?_) fun _ _ _ _ _ => ⟨⟨u.flatMap_right _, rfl⟩,
      (u'.flatMap_right _).trans (.of_eq (by krfl)), rfl⟩
    · cases a : apply o (emp P) (H1 P Hs) st (Doc.sortOn o.lt (kP o (emp P)) ks) with
      | error => erw [a] at e; cases e
      | ok => obtain ⟨s', b⟩ := apply_perm (l := l) hP hl f n a; exact ⟨s', by erw [b]; rfl, trivial⟩
    · cases a : apply (reO o l) (emp P) (H1 P Hs) st (Doc.sortOn l (kP (reO o l) (emp P)) ks') with
      | error => erw [a] at e; cases e
      | ok => obtain ⟨s', b⟩ := apply_perm (l := o.lt) hP hl f.symm n.symm a; erw [b]; rfl
  blk _ ks := forall_mem_cons.2 ⟨⟨_, sortOn_perm .., map_flatten, rfl⟩, forall_mem_singleton.2 ⟨_, sortOn_perm .., map_flatten, rfl⟩⟩
  mk' _ ks q n := mk_loc g t0 t q n
  cb _ ks h y m := let ⟨k, a, b⟩ := mem_flatten.1 m; (dq_body.1 ((h k ((sortOn_perm ..).subset a)).1 y b).2).2.2
  tag _ _ _ _ := rfl
  moves b x tb tb' v v' e := moves_eq fr.1 hP b x fun x => .of (fun y a => by
      obtain ⟨y', a'⟩ := Option.isSome_iff_exists.1 (look_iff.2 (e ▸ mem_map_of_mem (look_mem a) : .v x ∈ fcts tb'))
      exact ⟨y', a', opens_of hP (v _ (look_mem a)), opens_of (o := reO o l) hP (v' _ (look_mem a'))⟩)
    fun y a => look_iff.2 (e ▸ mem_map_of_mem (look_mem a) : .v x ∈ fcts tb)
end
theorem fine_K {lt l accts roles} {Q : Term → Prop} (hP : (emp P).Ok) (hl : PLaw (emp P) Hs Ok) (t : StrictTotal lt) (ms w)
    (r : run (symEnv accts roles lt) (World.start (designH (emp P) Hs Term (symOps lt))) ms = some w) :
    Fine (F := self _) (parK (symOps lt) l Q (emp P) Hs) w := by
  have i := run_inv r; have S := hl.sound (symOps lt) (Safe.ord_of t) (numInj_sym lt)
  refine ⟨fun n m => let ⟨_, e⟩ := getElem?_of_mem m; node_chain i e, fun k m h x mx => ?_,
    fun n m => (Safe.leds (N := .plain S rfl) ⟨nc_sym lt _, numInj_sym lt, hP⟩ (Subset.refl _) i n m).tN⟩
  obtain ⟨y, my, rfl⟩ := mem_map.1 mx
  obtain ⟨⟨j, z, _, _, _, v⟩, _⟩ := hon_src hP S i ((i.pack k m).hon h) m y my
  obtain ⟨_, _, _, po⟩ := i.plan j z v.get
  exact findIdx?_isSome.trans (any_eq_true.2 ⟨_, mem_plans.2 ⟨j, v.get⟩, beq_iff_eq.2 (po.id_of v.txid)⟩)
theorem rerunQ {accts roles} {Q : Term → Prop} (hP : P.Ok) (hv : P.vt = .empty) (hl : PLaw P Hs Ok) (lw : LLaw P (nrm P Hs) Ok) (p : Play (designH P Hs) accts roles) {lt}
    (nd : noDisk p.x = true) (t : StrictTotal lt) (k0 : Ok (symOps p.lt)) (k1 : Ok (symOps lt)) (g : Agree Q p.lt lt)
    (cl : ∀ y ∈ (p.w.ev.zip p.w.view).tail, CD (parK (symOps p.lt) lt Q P Hs) y.1 y.2) (cm : ∀ m ∈ p.ms, CM (F := self _) (parK (symOps p.lt) lt Q P Hs) m) :
    ∃ q : Play (designH P Hs) accts roles, q.lt = lt ∧ q.act = p.act ∧ q.x = p.x ∧ q.ms.map Move.input = p.ms.map Move.input ∧
      (∀ mde, fair mde q.w = fair mde p.w) ∧ ∀ l, StrictTotal l → q.w.view.map (·.wire l) = p.w.view.map (·.wire l) := by
  obtain ⟨P, rfl⟩ : ∃ P0, P = emp P0 := ⟨P, by cases P; cases hv; rfl⟩
  obtain ⟨ms, w, r, a1, a2, a3, a4, a5, a6⟩ := runsSelf (l := lt) (alt_eq (symOps p.lt) lt P Hs)
    (blind_K ⟨free_sym _, k0, k1⟩ hP hl lw p.ord t g mono_sym) (fine_K hP hl p.ord) p.ok nd cl cm
  exact ⟨⟨lt, t, ms, w, r⟩, rfl, Prod.ext (congrArg (fun e => e.reverse.map Ev.req) a1) a2, congrArg reverse a1, a3, a4,
    fun l h => a6.map_eq fun _ _ _ _ e => e l h⟩
end LedgerRules.Criterion.TwoOrders.BlindTight.TagSlotCore
