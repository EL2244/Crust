import LedgerRules.ExactTwins
import LedgerRules.PublicCorrespondence
import LedgerRules.CountPerCoalition
/-! Honest runs that pay keys of the coalition's own making. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders
open List
variable {W : Type} [DecidableEq W] {c c' : Core W} {F F' : Alt c} {E : Env W} {l : W → W → Bool} {Ok Ok' : List c.Blk → Prop} {Ok2 : List c'.Blk → Prop}
  {A : List Ev → Ev → Prop} {f : List Ev → Ev → Bool}
def InB (A : List Ev → Ev → Prop) (x : List Ev) : Prop := ∀ e y, e :: y <:+ x → calmE e = true ∧ A y e.req
section
variable (T : Twin F F' E l Ok Ok' A)
include T
theorem twin_run2 : ∀ (ms) {w}, run E (World.start (alt c F)) (reverse ms) = some w → InB A w.ev → fair .any w = true →
    (∀ m ms0 u ms' u', m :: ms0 <:+ ms → run E (World.start (alt c F)) (reverse ms0) = some u → u.ev <:+ w.ev → u.view <:+ w.view →
      run (reE E l) (World.start (alt c F')) ms' = some u' → VR u.ev u.view u'.view → ∀ x ∈ m.input.words, E.knows u'.K x = true) →
    ∃ w', run (reE E l) (World.start (alt c F')) (ms.map (reM F')).reverse = some w' ∧ SimPut w w'
  | [], _, r, _, _, _ => by cases r; exact ⟨_, rfl, lo_start⟩
  | m :: ms, v, r, n, fr, kn => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨u, r, s⟩ := bind_some r
    obtain ⟨e, _, a, ⟨b, _⟩, t⟩ := step_said s
    rw [a] at n; rw [a, b] at kn
    have fu := fair_le (step_ok (run_inv r) s).le fr
    obtain ⟨_, r', X, rfl, L⟩ := twin_run2 ms r (fun e y z => n e y (z.trans (suffix_cons ..))) fu fun _ _ _ _ _ x y z k =>
      kn _ _ _ _ _ (x.trans (suffix_cons ..)) y (z.trans (suffix_cons ..)) (k.trans (suffix_cons ..))
    obtain ⟨n1, n3⟩ := n e _ (suffix_refl _)
    obtain ⟨v', s', y⟩ := (step3 T r r' L s t ((req_calm e).1.trans n1) (kn _ _ _ _ _ (suffix_refl _) r (suffix_cons ..) (suffix_cons ..) r' L.view)).left s
    obtain ⟨e', _, a', _, t'⟩ := step_said s'
    refine ⟨v', by rw [map_cons, TwoOrders.run_snoc, r']; exact s', y ?_⟩
    rw [a, a']; refine congrArg some ?_
    exact (tells_two (tells2 L t) t').elim (fun k => T.vd _ _ _ _ _ _ _ _ _ _ r s a r' s' a' rfl fu ((L.fair _).trans fu) k n3) id
end
theorem twins2 (e : c' = alt c F') (ho : HEq Ok2 Ok') (b : Blind2 (self c) F' Ok Ok') (j : c.joint = false) (wi : Wire c)
    (fi : ∀ ms w, run E (World.start c) ms = some w → FineReach E Ok w) (fi' : ∀ ms w, run (reE E l) (World.start c') ms = some w → FineReach (reE E l) Ok2 w)
    (v : VerdAt c E A f) (v' : VerdAt c' (reE E l) A f) {ms w} (r : run E (World.start c) ms = some w) (n : InB A w.ev) (fr : fair .any w = true)
    (kn : ∀ m ∈ ms, ∀ x ∈ m.input.words, ∀ k, E.knows k x = true) :
    ∃ ms' w', run (reE E l) (World.start c') ms' = some w' ∧ ms'.map Move.disk = ms.map Move.disk ∧ ms'.map Move.input = ms.map Move.input ∧ Alike w w' := by
  subst e; cases ho
  have T : Twin (self c) F' E l Ok Ok' A := ⟨b, j, wi, fi, fi', fun _ _ _ _ _ _ _ _ _ _ r s a r' s' a' q z z' k n =>
    (v' _ _ _ _ _ r' s' (q ▸ a') z' (q ▸ k ▸ n)).trans (q ▸ k ▸ (v _ _ _ _ _ r s a z n).symm)⟩
  rw [← reverse_reverse ms] at r
  obtain ⟨_, r', X, rfl, L⟩ := twin_run2 T ms.reverse r n fr fun m _ _ _ _ s _ _ _ _ _ x mx => kn m (mem_reverse.1 (s.subset (.head _))) x mx _
  rw [← map_reverse, reverse_reverse] at r'
  refine ⟨_, _, r', by rw [map_map]; exact map_congr_left fun m _ => (reM_same m).1, by rw [map_map]; exact map_congr_left fun m _ => (reM_same m).2,
    rfl, L.fair, rfl, L.view, fun r y e => ?_⟩
  obtain ⟨x, a, rfl⟩ := Option.map_eq_some_iff.1 ((put_plan r).symm.trans e); exact ⟨x, a, rfl, rfl, .rfl, .rfl⟩
end TwoOrders
open TwoOrders LedgerRules.ChainCircuits List PaymentKeys LedgerRules.Priv LedgerRules.Priv.DeliverySim LedgerRules.Priv.TallyMatch
section
variable {D : Design} {accts : List Acct} {roles : List LedgerRules.Role}
abbrev ins (p : Play D accts roles) : List (Doc Term) := p.ms.map Move.input
/-- all that is written are words of the coalition's own making: closed terms of its atoms and numbers (Gnd), no word of the view -/
def OwnL (i : List (Doc Term)) : Prop := ∀ d ∈ i, ∃ l, d = .ws l ∧ ∀ x ∈ l, Gnd x
variable (D) (mde : Mode) (B : List Ev → Bool) (L : Leak) (accts roles)
/-- PrivAt with one more premise, on the first play -/
def PrivW : Prop := ∀ (p q : Play D accts roles), OwnL (ins p) →
  p.good mde B = true → q.good mde B = true → LeakEq (L roles p.x) (L roles q.x) →
  (OEq p.lt q.lt (p.seen 1) (q.seen 1) → ∃ q' : Play D accts roles, q'.act = q.act ∧ q'.good mde B = true ∧
    LeakEq (L roles p.x) (L roles q'.x) ∧ OEq p.lt q'.lt (p.seen 0) (q'.seen 0)) ∧
  ∀ m0 m1, (m0.input.words ++ m1.input.words).all Term.wf = true → m0.formed (symEnv accts roles p.lt) p.w = true →
    m1.formed (symEnv accts roles q.lt) q.w = true → OEq p.lt q.lt (p.seen 0 [m0.input]) (q.seen 0 [m1.input]) →
    (step (symEnv accts roles p.lt) p.w m0).isSome = (step (symEnv accts roles q.lt) q.w m1).isSome
/-- CountAt with the same premise -/
def CountW : Prop := ∀ (p q : Play D accts roles), OwnL (ins p) →
  p.good mde B = true → q.good mde B = true → LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ f : Doc Term → Doc Term, (∀ d, Fr mde B L p p d → Fr mde B L p q (f d)) ∧ ∀ d e, Fr mde B L p p d → Fr mde B L p p e → f d = f e → d = e
/-- Whole with 'the same own words written' for 'nothing written' -/
def WholeW : Prop := ∀ (p q : Play D accts roles), OwnL (ins p) →
  p.good mde B = true → q.good mde B = true → LeakEq (L roles p.x) (L roles q.x) → ins q = ins p →
  ∃ r : Play D accts roles, r.act = q.act ∧ r.x = q.x ∧ OEq p.lt r.lt (p.seen 0) (r.seen 0)
def AllW : Prop := PrivW D accts roles mde B L ∧ CountW D accts roles mde B L ∧ WholeW D accts roles mde B L
end
variable (g : CoreLeakView.Dial)
/-- inPas, inPool less noHk -/
def inPasK (x : List Ev) : Bool := pasv x && noTwin (CoreLeakView.run g x) && x.zipIdx.all fun (e, i) =>
  noTwin (CoreLeakView.run g (x.take i)) && verdict g (x.take i) (setOk e.req) == verdict g (x.take i) e.req
def inPaid (x : List Ev) : Bool := inPasK g x && onces g x.reverse
theorem pool_paid (x) : inPool g x = (inPaid g x && noHk x) := by
  unfold inPool inPaid inPas inPasK; cases pasv x <;> cases noHk x <;> simp
variable {g} {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List LedgerRules.Role} {A : List Ev → Ev → Prop} {f : List Ev → Ev → Bool}
theorem inB_of {x : List Ev} (h : inPasK g x.reverse = true) : InB (clsA g) x := by
  simp only [inPasK, Bool.and_eq_true, all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, _⟩, h4⟩ := h
  have k : ∀ e y, e :: y <:+ x → noTwin (CoreLeakView.run g y.reverse) = true ∧ verdict g y.reverse (setOk e.req) = verdict g y.reverse e.req := fun e y ⟨z, q⟩ => by
    have := h4 (e, y.length) (mem_zipIdx_iff_getElem?.2 (by simp [← q]))
    rwa [show x.reverse.take y.length = y.reverse by simp [← q]] at this
  intro e y s
  have m := mem_reverse.2 (s.subset (.head _)); have c := pasv_calm h1 e m
  refine ⟨c, all_eq_true.2 fun a n => all_eq_true.1 h1 a (mem_reverse.2 (s.subset (.tail _ n))), fun z ⟨t, q⟩ => ?_,
    (req_calm e).1.trans c, (k e y s).2⟩
  rcases eq_nil_or_concat t with rfl | ⟨t, a, rfl⟩
  · cases q; exact (k e _ s).1
  · exact (k a z (IsSuffix.trans ⟨e :: t, by simp [← q]⟩ s)).1
theorem OwnL.gnd {i d x} (h : OwnL i) (m : d ∈ i) (y : x ∈ d.words) : Gnd x := let ⟨l, e, k⟩ := h d m; k x (ws_words l ▸ e ▸ y)
theorem OwnL.pr {i S} (h : OwnL i) : LR (PR (C2 S)) i i := ⟨rfl, fun k a b u v => by
  cases u.symm.trans v; obtain ⟨l, rfl, z⟩ := h a (mem_of_getElem? u)
  exact pr_ws.2 ⟨rfl, fun j x y s t => by cases s.symm.trans t; exact (z x (mem_of_getElem? s)).mono nofun⟩⟩
theorem own_eq {p q : KP P two R accts roles} {i} (h : OwnL (ins p)) (e : OEq p.lt q.lt (p.seen i) (q.seen i)) : ins q = ins p :=
  (dlist_inj (pr_list.2 ((seen_inp (oeq_pr e)).mono fun a m b _ r => r.mono fun x y z _ s =>
    ((oeq_iff.1 e).2.1 _ _ _ _ ((h.gnd m y).mono nofun) (.base s)).1 rfl)).eq).symm
def TwinK (p r : KP P two R accts roles) : Prop := r.x = p.x ∧ (∀ mde, fair mde r.w = fair mde p.w) ∧ DeliverySim.Same r.w p.w
theorem twinK (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (V : Verd (design P two R) accts roles A f) (p : KP P two R accts roles)
    (n : InB A p.w.ev) (fr : fair .any p.w = true) (o : OwnL (ins p)) : (∀ r, r.act = p.act → ins r = ins p → TwinK p r) ∧
      ∀ lt, StrictTotal lt → ∃ r : KP P two R accts roles, r.lt = lt ∧ r.act = p.act ∧ ins r = ins p := by
  obtain ⟨Q, rfl⟩ : ∃ Q, P = emp Q := ⟨P, by cases P; cases hv; rfl⟩
  have T := fun lt (t : StrictTotal lt) => twins2 (l := lt) (alt_eq (symOps p.lt) lt Q two R) HEq.rfl (blind2_K (numInj_sym _) hP hl p.ord t) rfl (design_wire _ _ two R)
    (fineCell_K hP hl p.ord) (fineCell_K hP hl t) (V _ p.ord) (V _ t) p.ok n fr fun m u x y k => cl_built nofun (o.gnd (mem_map_of_mem u) y)
  refine ⟨fun r a i => ?_, fun lt t => ?_⟩
  · obtain ⟨ms, w, z, d, b, L⟩ := T r.lt r.ord
    obtain rfl : w = r.w := run_det (design_wire _ _ two R) ms.reverse r.ms.reverse (by rw [reverse_reverse]; exact z) (by erw [reverse_reverse]; exact r.ok)
      (by rw [L.ev]; have := congrArg (reverse ·.1) a; simpa [Play.act, Play.x] using this.symm)
      (by erw [map_reverse, map_reverse]; exact congrArg reverse (d.trans (congrArg Prod.snd a).symm)) (by erw [map_reverse, map_reverse]; exact congrArg reverse (b.trans i.symm))
    exact ⟨congrArg reverse L.ev, L.fair, fun k y e => let ⟨x, a, b, c, d, g⟩ := L.plan k y e; ⟨x, a, b, c, eq_of_heq d, eq_of_heq g⟩⟩
  · obtain ⟨ms, w, r, a, b, L⟩ := T lt t
    exact ⟨⟨lt, t, ms, w, r⟩, rfl, Prod.ext (congrArg (fun e => e.reverse.map Ev.req) L.ev) a, b⟩
def hkF (k : Term → Bool) : List (Doc Term) → List Term | [] => [] | d :: r => (hkF k r ++ d.words.filter k).eraseDups
theorem hk_fold {lt} : ∀ (ms : List (Move (KC P two R lt))) {w}, run (symEnv accts roles lt) (World.start _) ms.reverse = some w → OwnL (ms.map Move.input) →
    w.hkeys = hkF (fun k => (acctOf (KC P two R Term.lt) (symEnv accts roles) k).isNone) (ms.map Move.input)
  | [], _, r, _ => by cases r; rfl
  | m :: ms, v, r, o => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨u, r, s⟩ := bind_some r
    have i := hk_fold ms r fun d q => o d (.tail _ q)
    have k : keysOf (symEnv accts roles lt) m = m.input.words.filter fun k => (acctOf (KC P two R Term.lt) (symEnv accts roles) k).isNone := by
      refine if_pos ((tag_eq m).symm.trans ?_); obtain ⟨l, e, _⟩ := o _ (.head _); rw [e]; cases l <;> rfl
    rw [map_cons, hkF, ← i, ← k]
    refine (step_nx (run_inv r) s).hkeys.elim id fun z => ?_
    rw [z.1, z.2, append_nil, i]; cases ms.map Move.input; rfl
    exact (ed_map (f := id) (fun _ _ => id) _ _ (Nat.lt_succ_self _)).2.symm
theorem hkF_mem {k x} : ∀ {i}, x ∈ hkF k i → ∃ d ∈ i, x ∈ d.words
  | d :: _, m => (mem_append.1 (mem_eraseDups.1 m)).elim (fun m => let ⟨e, a, b⟩ := hkF_mem m; ⟨e, .tail _ a, b⟩) fun m => ⟨d, .head _, (mem_filter.1 m).1⟩
theorem hk_eq {p q : KP P two R accts roles} (o : OwnL (ins p)) (e : ins q = ins p) : p.w.hkeys = q.w.hkeys ∧ ∀ k ∈ p.w.hkeys, Gnd k := by
  have z : ∀ p : KP P two R accts roles, OwnL (ins p) → p.w.hkeys = hkF _ (ins p).reverse := fun p o =>
    map_reverse ▸ hk_fold p.ms.reverse (by rw [reverse_reverse]; exact p.ok) fun d m => o d (by rw [map_reverse] at m; exact mem_reverse.1 m)
  exact ⟨by rw [z p o, z q (e ▸ o), e], fun k m => let ⟨_, a, b⟩ := hkF_mem (z p o ▸ m); o.gnd (mem_reverse.1 a) b⟩
theorem paid_K [Lives P two R] (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (hw : P.win.toNat < 2 ^ 63) (mde) {B : List Ev → Bool} {L : Leak}
    (s : ∀ x, B x = true → inPaid (dialOf P two R) x = true)
    (hk : ∀ x y, B x = true → B y = true → x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit → LeakEq (L roles x) (L roles y) → HK (dialOf P two R) roles x y) :
    AllW (design P two R) accts roles mde B L := by
  have d := dial_ok (two := two) hP hv R; have dl := dial_all hl hw R; have an := @Bool.and_eq_true_iff
  have pv : ∀ {x}, B x = true → pasv x = true := fun h => (an.1 (an.1 (an.1 (s _ h)).1).1).1
  have T := fun (p : KP P two R accts roles) (gd : p.good mde B = true) => twinK hP hv hl (verd_Q d dl) p (fun e y z => by
    obtain ⟨a, b⟩ := an.1 (s _ (an.1 gd).2); rw [Play.x, reverse_reverse] at b
    have k := inB_of a e y z; exact ⟨k.1, k.2, by rw [onces, once_req]; exact onces_suf z b⟩) (fairAny (good_fair gd).1)
  have fol : ∀ p : KP P two R accts roles, p.good mde B = true → Fol accts roles (dialOf P two R) p.w := fun p gd => by
    obtain ⟨f, b⟩ := an.1 gd
    have k := pv b; have b := s _ b; simp only [inPaid, inPasK, Bool.and_eq_true, Play.x, reverse_reverse] at b
    exact (tally_gives_verdict d (dl _ p.ord) (.inr b.2) p.ok (by simpa only [pasv, Play.x, all_reverse] using k) (good_fair gd).1 b.1.1.2).fol
  have main : ∀ p q : KP P two R accts roles, OwnL (ins p) → p.good mde B = true → q.good mde B = true → LeakEq (L roles p.x) (L roles q.x) → ins q = ins p →
      ∃ S, BiU S ∧ ∀ r : KP P two R accts roles, r.act = p.act → r.good mde B = true → OEq p.lt r.lt (p.seen 0) (r.seen 0) → ∃ r' : KP P two R accts roles,
        r'.act = q.act ∧ r'.x = q.x ∧ r'.good mde B = true ∧ OEq p.lt r'.lt (p.seen 0) (r'.seen 0) ∧ PR (C2 S) (r.seen 0) (r'.seen 0) := fun p q o a b l e => by
    obtain ⟨S, u, k⟩ := pasF d (fol p a) (fol q b) (hk_eq o e) (hk _ _ (an.1 a).2 (an.1 b).2
      (hbit_pasv (pv (an.1 a).2) (pv (an.1 b).2) (show p.x.length = q.x.length by rw [lens.1, lens.1]; simpa using congrArg length e.symm)) l)
    refine ⟨S, u, fun r x y z => ?_⟩
    obtain ⟨r', e1, e2, e3⟩ := (T q b (e ▸ o)).2 _ (pull_ord r.ord (back S))
    have i := own_eq o z; have t := (T p a o).1 r x i; have t' := (T q b (e ▸ o)).1 r' e2 e3
    have y' : r'.good mde B = true := (good_eq t'.1 (t'.2.1 _) e3).trans b
    have od : OrdPair r.lt r'.lt (C2 S) := e1 ▸ pull_ord2 u
    have m : PR (C2 S) (r.seen 0) (r'.seen 0) := .cons (by rw [append_nil, append_nil]; show PR _ (.list (ins r)) (.list (ins r')); rw [i, e3, e]; exact pr_list.2 o.pr) (pr_list.2 ((lr_all2
      ((k _ _ _ _ (fol r y) (fol r' y') (reverse_inj.1 t.1) (reverse_inj.1 t'.1) t.2.2 t'.2.2).2 r.ord r'.ord od).2).map fun _ _ => wire_pr r'.ord od))
    exact ⟨r', e2, t'.1, y', oeq_trans z (oeq_of u od m), m⟩
  have nd : ∀ {p : KP P two R accts roles}, p.good mde B = true → noDisk p.x = true := fun h => calm_disk (all_eq_true.2 (pasv_calm (pv (an.1 h).2)))
  refine ⟨fun p q o a b l => ⟨fun e => ?_, admit_K hv _ _ p q (nd a) (nd b)⟩, fun p q o a b l e => ?_, fun p q o a b l e => ?_⟩
  · obtain ⟨_, _, k⟩ := main p q o a b l (own_eq o e); obtain ⟨r, x1, x2, x3, x4, _⟩ := k p rfl a oeq_refl
    exact ⟨r, x1, x3, x2 ▸ l, x4⟩
  · obtain ⟨S, u, k⟩ := main p q o a b l (own_eq o e)
    have f : ∀ d, Fr mde B L p p d → Fr mde B L p q (dmap (back (flip S)) d) ∧ d = dmap (back S) (dmap (back (flip S)) d) := by
      rintro _ ⟨r, a, b, _, c, rfl⟩
      obtain ⟨r', x1, x2, x3, x4, m⟩ := k r a b c
      rw [← pr_back u.flip (m.flip.mono fun _ _ _ _ z => Cl.flip z)]; exact ⟨⟨r', x1, x3, congrArg _ x2, x4, rfl⟩, pr_back u m⟩
    exact ⟨_, fun d x => (f d x).1, fun d d' x y e => by rw [(f d x).2, (f d' y).2, e]⟩
  · obtain ⟨_, _, k⟩ := main p q o a b l e; obtain ⟨r, x1, x2, _, x4, _⟩ := k p rfl a oeq_refl
    exact ⟨r, x1, x2, x4⟩
end LedgerRules.Criterion
