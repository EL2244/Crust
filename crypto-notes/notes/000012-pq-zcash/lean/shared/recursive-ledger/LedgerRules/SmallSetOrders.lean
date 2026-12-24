import LedgerRules.BlockUnderOrders
import LedgerRules.PrivacyOrderOblivious
/-! The core under two orders that agree on a small set Q only: tags, txids and bodies of packs shown, words compared by rows written. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders.BlindTight
open List LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {l : W → W → Bool} {Q : W → Prop} {P : Par} {two : Bool} {R : Nat} {E : Env W}
def SQ (Q : W → Prop) (s : Win W) : Prop := AllQ Q s.s0 ∧ AllQ Q s.s1 ∧ AllQ Q s.s2
def BQ (Q : W → Prop) (b : Blk W) : Prop := ∀ y ∈ b.flatten, ∀ g ∈ y.1.pairs, Q g.1 ∧ Q g.2
/-- the tag that a history row compares with its ends -/
def rowNf (o : Ops W) (P : Par) (r : Row W U Bool) : W := nfOf P (val o) (r.ws.getD 2 (zero o)) ((val o).bits ((r.path.drop P.dF).map (·.1)))
def RQ (o : Ops W) (P : Par) (Q : W → Prop) (r : Row W U Bool) : Prop := Q (r.ws.getD 0 (zero o)) ∧ Q (r.ws.getD 1 (zero o)) ∧ Q (rowNf o P r)
def WQ (o : Ops W) (P : Par) (Q : W → Prop) : Wit W → Prop | .v _ w => (∀ r ∈ w.hist, r.ws.length = 3) → ∀ r ∈ w.hist, RQ o P Q r | _ => True
def PQ (o : Ops W) (l : W → W → Bool) (P : Par) (Q : W → Prop) (k : Pack W) : Prop :=
  (∀ y ∈ k, Q (y.1.m o P) ∧ DQ Q (dBody y.1)) ∧ ∀ y ∈ k, ∀ z ∈ k, l y.2.2 z.2.2 = o.lt y.2.2 z.2.2
theorem PQ.sub {k k'} (h : PQ o l P Q k) (s : ∀ y ∈ k', y ∈ k) : PQ o l P Q k' := ⟨fun y m => h.1 y (s y m), fun y m z n => h.2 y (s y m) z (s z n)⟩
theorem fileS {t} {x : List (Nat × W × W)} {s s' : Win W} (e : x.foldlM (Win.file P two t) s = .ok s')
    (h : ∀ g ∈ x, Q g.2.1 ∧ Q g.2.2) (a : SQ Q s) : SQ Q s' := by
  induction x generalizing s with
  | nil => cases e; exact a
  | cons g r ih =>
    rw [foldlM_cons] at e
    obtain ⟨s1, e1, e⟩ := bind_ok.1 e
    refine ih e (fun g m => h g (.tail _ m)) ?_
    have g := h g (.head _); unfold SQ at a ⊢
    unfold Win.file at e1
    split at e1 <;> obtain ⟨_, _, e1⟩ := bind_ok.1 e1 <;> obtain ⟨_, _, e1⟩ := bind_ok.1 e1 <;> cases e1 <;>
      cases two <;> simp only [AllQ, forall_mem_cons, g, true_and, ite_true, Bool.false_eq_true, ite_false] <;> exact a
theorem blkS {b : Blk W} (h : BQ Q b) : ∀ g ∈ (b.view o P).pairs, Q g.2.1 ∧ Q g.2.2 := fun g m => let ⟨y, my, _, e⟩ := mem_view.1 m; h y my _ e
theorem archS (hP : P.Ok) {ch : List (Blk W)} (h : ∀ b ∈ ch, BQ Q b) : ViewQ Q (arch o P (hGap P two R) ch).views ∧ SQ Q (arch o P (hGap P two R) ch).st.hs := by
  induction ch with
  | nil => exact ⟨by simp [arch, Arch.init, ViewQ, ChainCircuits.acts], nofun, nofun, nofun⟩
  | cons b ch ih =>
    have ih := ih fun b m => h b (.tail _ m)
    have k := blkS (o := o) (P := P) (h b (.head _))
    rw [show arch o P (hGap P two R) (b :: ch) = (arch o P (hGap P two R) ch).push o P (hGap P two R) b from rfl, Arch.push]; split
    · exact ih
    · rename_i s e0
      refine ⟨by simp only [ViewQ, ChainCircuits.acts, flatMap_append, forall_mem_append, flatMap_singleton]; exact ⟨ih.1, k⟩, ?_⟩
      obtain ⟨_, _, hs, e, rfl⟩ := (apply_iff hP).1 e0
      obtain ⟨s1, e1, e⟩ := bind_ok.1 e
      obtain ⟨a0, a1, a2⟩ := fileS e1 k ih.2
      cases e; show SQ Q (ite _ _ _); split
      · exact ⟨a1, a2, nofun⟩
      · exact ⟨by show AllQ Q (ite _ _ _); split; exact nofun; exact a0, a1, a2⟩
theorem gapsS {x : List W} (h : AllQ Q x) : ∀ g ∈ gaps o (sortW o x), (g.1 = zero o ∨ Q g.1) ∧ (g.2 = zero o ∨ Q g.2) := fun g m =>
  have s := fun x q => h x ((sortW_perm o _).subset q)
  ⟨(mem_cons.1 (of_mem_zip m).1).imp_right (s _), (mem_append.1 (of_mem_zip m).2).symm.imp mem_singleton.1 (s _)⟩
theorem aggS (t0 : StrictTotal o.lt) (t : StrictTotal l) {X} {a : Arch W X} {op} {ks : List (Pack W)} {y} (T : P.pend = false) (k : ∀ x ∈ ks, PQ o l P Q x)
    (e : agg o P a op ks = some y) : PQ o l P Q y.1 := by
  unfold agg at e; split at e
  · obtain ⟨c, e⟩ := ite_some e; cases e; rw [T, Bool.false_or] at c
    refine ⟨fun z m => let ⟨x, mx, m⟩ := mem_flatten.1 m; (k x mx).1 z m, fun u m v n => ?_⟩
    have a := all_eq_true.1 c u m; have b := all_eq_true.1 c v n
    generalize head? _ = z at a b; cases z; cases a
    rw [← eq_of_beq a, ← eq_of_beq b, t.1, t0.1]
  · cases e; exact (k _ (.head _)).sub fun _ m => (mem_filter.1 m).1
  · obtain ⟨an, ea, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    exact ⟨forall_mem_map.2 (k _ (.head _)).1, forall_mem_map.2 fun _ _ => forall_mem_map.2 fun _ _ => (t.1 _).trans (t0.1 _).symm⟩
  · cases e
section
variable (g : Agree Q o.lt l)
include g
theorem gap_re {x} {y : W × W} (a : Q x) (k : (y.1 = zero o ∨ Q y.1) ∧ (y.2 = zero o ∨ Q y.2)) : inGap (reO o l) x y = inGap o x y := by
  show ((y.1 == zero o || l y.1 x) && (y.2 == zero o || l x y.2)) = ((y.1 == zero o || o.lt y.1 x) && (y.2 == zero o || o.lt x y.2))
  congr 1
  · rcases k.1 with e | e; simp [e]; rw [g _ _ e a]
  · rcases k.2 with e | e; simp [e]; rw [g _ _ a e]
theorem apply_re {s : St W (Win W)} {b : Blk W} (a : SQ Q s.hs) (h : BQ Q b) :
    apply (reO o l) P (hGap P two R) s b = apply o P (hGap P two R) s b := by
  have : (hGap P two R).step (reO o l) s.hs s.n (b.view (reO o l) P) = (hGap P two R).step o s.hs s.n (b.view o P) := by
    show ((b.view o P).pairs.foldlM _ _ >>= _) = ((b.view o P).pairs.foldlM _ _ >>= _)
    cases e : (b.view o P).pairs.foldlM (Win.file P two s.n) s.hs with
    | error => rfl
    | ok u =>
      have := fileS e (blkS h) a
      show Except.ok _ = Except.ok _
      rw [file_re g this.1, file_re g this.2.1]; krfl
  unfold apply; rw [this]; krfl
theorem chk_re (hr x ps) {rs : Rows W} (h : ∀ r ∈ rs, RQ o P Q r) : gapChk P two (val (reO o l)) hr x ps rs = gapChk P two (val o) hr x ps rs := by
  have : ∀ a : List (W × U) × Cks W U Bool, rs.foldl (fun a r => let y := gapRow P two (val (reO o l)) hr a.1 r; (y.1, a.2 ++ y.2)) a =
      rs.foldl (fun a r => let y := gapRow P two (val o) hr a.1 r; (y.1, a.2 ++ y.2)) a := by
    induction rs with
    | nil => intro; rfl
    | cons r rs ih =>
      intro a; rw [foldl_cons, foldl_cons, ih fun r m => h r (.tail _ m)]; congr 1
      have q := h r (.head _)
      unfold gapRow; dsimp only
      erw [show (val (reO o l)).ltW (r.ws.getD 0 (zero o)) _ = (val o).ltW _ _ from g _ _ q.1 q.2.2,
        show (val (reO o l)).ltW _ (r.ws.getD 1 (zero o)) = (val o).ltW _ _ from g _ _ q.2.2 q.2.1]
      rfl
  unfold gapChk; dsimp only; rw [this]; rfl
theorem R_re (f x) (h : WQ o (emp P) Q x) : ChainCircuits.R (reO o l) (emp P) (hGap (emp P) two R) box f x = ChainCircuits.R o (emp P) (hGap (emp P) two R) box f x := by
  cases f <;> cases x <;> try rfl
  rename_i x ls w
  cases s : w.shape (emp P) (hGap (emp P) two R)
  · simp only [ChainCircuits.R, s, Bool.and_false, Bool.false_and]; krfl
  replace h := h fun r m => congrArg (·.1) (eq_of_mem_replicate (beq_iff_eq.1 (Bool.and_eq_true_iff.1 s).2 ▸ mem_map_of_mem (f := Row.shape) m :))
  have : ∀ x, V (val (reO o l)) (emp P) (hGap (emp P) two R) x w = V (val o) (emp P) (hGap (emp P) two R) x w := fun x => by
    unfold V; erw [show (hGap (emp P) two R).chk (val (reO o l)) _ _ _ _ = _ from chk_re g _ _ _ h]; rfl
  simp only [ChainCircuits.R, this]; krfl
theorem build_re (ho : Gap.Ord l) {vs ps rows} (h : ViewQ Q vs) (e : (hGap P two R).build o vs ps = some rows) :
    ∃ rows', (hGap P two R).build (reO o l) vs ps = some rows' := by
  obtain ⟨rs, e1, le, _⟩ := (gapBuild_iff o P two).1 (hGap_build o P two R vs ps ▸ e)
  have fs := (forall_mem_map (P := AllQ Q)).2 fun w (_ : w ∈ range (P.x vs.length - two.toNat)) => setQ (P := P) (two := two) h w
  rw [hGap_build]; generalize map (setOf P two vs) _ = files at *
  obtain ⟨rs', e2, n⟩ := gap_mapM (fun ((i, p, w) : Nat × (W × U) × Nat) => gapRead (reO o l) P two files (files.map (fileRoot (reO o l) P)) i p.1 p.2.toNat w)
    (asks two (P.x vs.length) ps) fun ⟨i, p, w⟩ m => by
      by_cases q : nfAt o P p.1 w ∈ files.getD w []
      · obtain ⟨r, _, a⟩ := mapM_all e1 _ m
        have z := getDQ fs w
        have y : (gaps o (sortW o (files.getD w []))).findIdx? (inGap (reO o l) (nfAt o P p.1 w)) =
            (gaps o (sortW o (files.getD w []))).findIdx? (inGap o (nfAt o P p.1 w)) := by
          have k := gapsS (o := o) z; generalize gaps o _ = gs at k
          induction gs with
          | nil => rfl
          | cons x r ih =>
            rw [findIdx?_cons, findIdx?_cons, ih fun y m => k y (.tail _ m)]
            rw [gap_re g (z _ q) (k x (.head _))]
        obtain ⟨j, a1, a⟩ := bind_some a; obtain ⟨u, a2, _⟩ := bind_some a
        unfold gapRead; dsimp only; rw [sort_re g z]; erw [y, a1]
        show Option.isSome ((gaps o _)[j]? >>= _) = true
        rw [a2]; rfl
      · exact gapRead_some (reO o l) P two ho _ _ q
  exact ⟨_, (gapBuild_iff _ P two).2 ⟨rs', e2, by rw [n, ← mapM_length e1]; exact le, rfl⟩⟩
theorem arch_re (hP : P.Ok) : ∀ {ch : List (Blk W)}, (∀ b ∈ ch, BQ Q b) → arch (reO o l) P (hGap P two R) ch = arch o P (hGap P two R) ch
  | [], _ => by krfl
  | b :: ch, h => by
    show Arch.push _ P _ (arch (reO o l) P _ ch) b = Arch.push _ P _ (arch o P _ ch) b
    rw [arch_re hP fun b m => h b (.tail _ m)]; unfold Arch.push
    rw [apply_re g (archS hP fun b m => h b (.tail _ m)).2 (h b (.head _))]; krfl
theorem PQ.srt {k} (c : PQ o l P Q k) (a : Srt o.lt (kS o P) k) : Srt l (kS o P) k := a.imp_of_mem fun {x y} p q u => by
  have : Doc.cmp l (kS o P x) (kS o P y) = Doc.cmp o.lt (kS o P x) (kS o P y) := by
    simp only [dEnt, Doc.list, Doc.cmp, cmp_congr g (c.1 x p).2 (c.1 y q).2, g _ _ (c.1 x p).1 (c.1 y q).1, g _ _ (c.1 y q).1 (c.1 x p).1, c.2 x p y q, c.2 y q x p]
  rw [this]; exact u
theorem mk_loc (t0 : StrictTotal o.lt) (t : StrictTotal l) {ks : Blk W} (q : ∀ k ∈ ks, PQ o l P Q k)
    (n : (((Doc.sortOn o.lt (kP o P) ks).flatten.map (·.1)).map (·.m o P)).Nodup) : Doc.sortOn l (kP (reO o l) P) ks = Doc.sortOn o.lt (kP o P) ks := by
  rw [kP_re]; rw [map_map] at n
  refine (srt_sortOn t ..).eq t (fun a b e => ?_) ((sortOn_perm ..).trans (sortOn_perm ..).symm)
    (((srt_sortOn t0 (kP o P) ks).and (pairwise_flatten.1 (pairwise_map.1 n)).2).imp_of_mem fun {x y} p r u => ?_)
  · exact (map_inj_right fun x y z => (Laws.ent x y).1 (Doc.cons.inj z).2).1 (dlist_inj (Doc.set.inj e))
  · refine Eq.trans (congrArg (· != _) ?_) u.1
    have p := (q x ((sortOn_perm ..).subset p)).1; have r := (q y ((sortOn_perm ..).subset r)).1
    rcases x with _ | ⟨a, x⟩ <;> rcases y with _ | ⟨b, y⟩ <;> try rfl
    have a1 := (p a (.head _)).1; have b1 := (r b (.head _)).1
    simp only [Doc.bag, map_cons, Doc.list, Doc.cmp, g _ _ a1 b1, g _ _ b1 a1]
    rcases t0.2.2 (a.1.m o P) (b.1.m o P) with e | e | e
    · exact absurd e (u.2 a (.head _) b (.head _))
    · rw [e]; rfl
    · rw [e]; split <;> rfl
end
theorem prove_re (g : Agree Q o.lt l) (hP : (emp P).Ok) (ho : Gap.Ord l) (hn : Safe.NumInj o) (hl : two = true → P.lag = 0)
    {a : Arch W (Win W)} (A : ArchOk (reO o l) (emp P) (H1 P two R) a) (v : ViewQ Q a.views) {nk p fee n z}
    (e : prove o (emp P) (H1 P two R) a nk p [] fee n = some z) :
    ∃ z', prove (reO o l) (emp P) (H1 P two R) a nk p [] fee n = some z' ∧ z'.1 = z.1 ∧ F2 (SR o l P two R) z.2 z'.2 := by
  obtain ⟨an, ea, e⟩ := Option.bind_eq_some_iff.1 e
  rw [proveWith_eq] at e; obtain ⟨ws, e, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨e, q⟩ := Option.filter_eq_some_iff.1 ‹Option.filter _ _ = some ws›
  obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.1 q
  obtain ⟨ws', e', r⟩ := wits_rel (fun _ _ => build_re g ho (v.take n)) e
  have e' : p.wits (reO o l) (emp P) nk an (a.find (reO o l) (emp P) n) ((H1 P two R).build (reO o l) (a.views.take n)) [] = some ws' :=
    Eq.trans (by krfl) e'
  have b : p.body (reO o l) (emp P) (H1 P two R) ((emp P).x an.n) fee ws' = p.body o (emp P) (H1 P two R) ((emp P).x an.n) fee ws := by
    unfold Plan.body; simp only [flatMap_def]
    rw [r.map_eq (f := fun w => w.1.pos.map fun y => (y.g0 (val o) (emp P) (H1 P two R) w.1.rho w.1.e, y.g1 (val o) (emp P) (H1 P two R) w.1.rho w.1.e))
      fun _ _ _ _ ⟨_, q⟩ => by subst q; rfl]; rfl
  generalize p.body o _ _ _ fee ws = bd at *
  obtain ⟨n1, _, ⟨sn, rn, hr⟩, _⟩ := A.spec.anc.opn n an ea
  have ln : (a.views.take n).length = an.n := by rw [n1, length_take]; exact Nat.min_eq_left (A.spec.anc.le ea)
  have key : ∀ x w t s, ({ w with hist := t }, s) ∈ ws' → ChainCircuits.R o (emp P) (H1 P two R) box (.v x) (.v [] w) = some [] →
      ChainCircuits.R (reO o l) (emp P) (H1 P two R) box (.v x) (.v [] { w with hist := t }) = some [] := fun x w t s m a => by
    obtain ⟨⟨m1, _, m2, _⟩, m3, m4, _⟩ := wits_mem e' _ m
    have a := (LedgerRules.ite_some a).1
    simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq] at a
    obtain ⟨⟨a1, ⟨a2, a3⟩, _⟩, a4⟩ := a
    obtain ⟨h1, h2⟩ := (hGap_law (reO o l) two hP R ho hn hl).build_ok rn (by rw [length_map]; exact a2) (forall_mem_map.2 fun y my _ => by
      show (birth (reO o l) (emp P) y.path).toNat ≤ _
      rcases m4 y my with u | ⟨_, u⟩
      · rw [u, birth_no]; exact Nat.zero_le _
      · rw [ln, n1]; exact ((A.find hP ea _).1 _ u).2.2) m3 (run_wide rn)
    refine ite_eq_left ?_
    simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨a1, ⟨a2, a3⟩, h1⟩, ?_⟩
    unfold V at a4 ⊢; rw [gap_ok_append, Bool.and_eq_true] at a4 ⊢
    rw [← hr, ← m2, ln, ← m1] at h2
    exact ⟨a4.1, chk_mono hP (on_keys _ _ _ (by simp only [VPub.on, length_map]; exact a1.trans a2.symm)) h2⟩
  have vo := (vOk_iff o (emp P) (H1 P two R) box).1 q2
  refine ⟨([(bd, an.n, an.word (reO o l) (emp P))], (tabOf (reO o l) (emp P) bd (an.word (reO o l) (emp P)) ws').map fun y => .own y.1 y.2),
    Option.bind_eq_some_iff.2 ⟨an, ea, by
    rw [proveWith_eq, e', Option.filter_some, ite_eq_left, Option.map_some, b]
    rw [b, Bool.and_eq_true]
    refine ⟨Eq.trans (congrArg _ (all_eq r fun _ _ ⟨_, q⟩ => by subst q; rfl)) q1, (vOk_iff _ _ _ box).2 fun k w' u => ?_⟩
    obtain ⟨w, u', t, rfl⟩ := (OR.get r.flip k).left u
    exact key _ _ _ _ (mem_of_getElem? u) (vo k w u')⟩, rfl, ?_⟩
  have := (r.zipIdx 0).imp (S := fun y y' => F2 (SR o l P two R) [.own (.v (bd.vpub o (emp P) (an.word o (emp P)) y.2)) (.v [] y.1.1), .own (.s (bd.spub o (emp P) y.2)) (.s y.1.2)]
      [.own (.v (bd.vpub o (emp P) (an.word o (emp P)) y'.2)) (.v [] y'.1.1), .own (.s (bd.spub o (emp P) y'.2)) (.s y'.1.2)]) fun ⟨w, k⟩ m ⟨w', _⟩ m' ⟨⟨t, u⟩, u'⟩ => by
    cases u; cases u'
    have := vo k w (mem_zipIdx_iff_getElem?.1 m)
    exact .cons (.inl ⟨_, _, _, rfl, rfl, this, key _ _ _ _ (fst_mem_of_mem_zipIdx m') this⟩) (.cons (.inr ⟨_, _, rfl, rfl⟩) .nil)
  rw [show tabOf (reO o l) (emp P) bd (an.word (reO o l) (emp P)) ws' = tabOf o (emp P) bd (an.word o (emp P)) ws' by krfl]
  simp only [tabOf, map_flatMap]
  generalize ws.zipIdx = s at this; generalize ws'.zipIdx = s' at this
  induction this with | nil => exact .nil | cons x _ ih => exact x.app ih
variable (o l P two R Q)
def PRK (k k' : Pack W) : Prop := k ~ k' ∧ (Srt o.lt (kS o P) k ∧ Srt l (kS o P) k' ∨ k' = k ∧ PQ o l P Q k)
def parK : ParOrders (design P two R W o) := ⟨PQ o l P Q, BQ Q, WQ o P Q, P.pend = false, PRK o l Q P, fun f => ∃ i ws, f = Fact.d i ws, Chain o P (hGap P two R)⟩
variable {o l P two R Q}
theorem PRK.eq (g : Agree Q o.lt l) (t : StrictTotal l) {k k'} (h : PRK o l Q P k k') (c : PQ o l P Q k) : k' = k :=
  h.2.elim (fun s => s.2.eq t (fun a b e => (Laws.ent a b).1 (Doc.cons.inj e).2) h.1.symm (c.srt g s.1)) (·.1)
theorem PQ.symm {k} (h : PQ o l P Q k) : PQ (reO o l) o.lt P Q k :=
  ⟨fun y m => ⟨(show y.1.m (reO o l) P = y.1.m o P by krfl) ▸ (h.1 y m).1, (h.1 y m).2⟩, fun y m z n => (h.2 y m z n).symm⟩
theorem PRK.symm {k k'} (h : PRK o l Q P k k') : PRK (reO o l) o.lt Q P k' k := ⟨h.1.symm, h.2.imp (fun a => kS_re (o := o) (l := l) (P := P) ▸ a.symm) fun ⟨a, b⟩ => ⟨a.symm, a ▸ b.symm⟩⟩
theorem PRK.fn (g : Agree Q o.lt l) (t : StrictTotal l) {k a b} (x : PRK o l Q P k a) (y : PRK o l Q P k b) : a = b := by
  rcases x.2 with s | s
  · rcases y.2 with u | u
    · exact s.2.eq t (fun a b e => (Laws.ent a b).1 (Doc.cons.inj e).2) (x.1.symm.trans y.1) u.2
    · rw [x.eq g t u.2, u.1]
  · rw [y.eq g t s.2, s.1]
section
variable (fr : Free o) (hP : (emp P).Ok) (hl : two = true → P.lag = 0) (t0 : StrictTotal o.lt) (t : StrictTotal l) (g : Agree Q o.lt l)
include fr hP hl t0 t g
theorem ar_re {ch : List (Blk W)} (h : ∀ b ∈ ch, BQ Q b) : arch (reO o l) (emp P) (H1 P two R) ch = arch o (emp P) (H1 P two R) ch :=
  arch_re g hP h
theorem proveSound {ch : List (Blk W)} (h : ∀ b ∈ ch, BQ Q b) (nk p fee n) : OR (fun z z' => z'.1 = z.1 ∧ F2 (SR o l P two R) z.2 z'.2)
    (prove o (emp P) (H1 P two R) (arch o (emp P) (H1 P two R) ch) nk p [] fee n)
    (prove (reO o l) (emp P) (H1 P two R) (arch (reO o l) (emp P) (H1 P two R) ch) nk p [] fee n) := by
  have A := archOk hP (hGap_sound o two hP R (Safe.ord_of t0) fr.2 hl) ch
  have A' := archOk hP (hGap_sound (reO o l) two hP R (Safe.ord_of t) fr.2 hl) ch
  rw [ar_re fr hP hl t0 t g h] at A' ⊢
  exact .of (fun z e => prove_re g hP (Safe.ord_of t) fr.2 hl A' (archS hP h).1 e) fun z e =>
    let ⟨_, q, _⟩ := prove_re (o := reO o l) (l := o.lt) g.symm hP (Safe.ord_of t0) fr.2 hl A (archS hP h).1 e; Option.isSome_iff_exists.2 ⟨_, q⟩
theorem same_K {ch : List (Blk W)} (h : ∀ b ∈ ch, BQ Q b) (ks d) : let x := design (emp P) two R W o; let y := design (emp P) two R W (reO o l)
    y.accept ks d ch = x.accept ks d ch ∧ y.part ks d ch = x.part ks d ch ∧ y.ask ks d ch = x.ask ks d ch := by
  exact at_re (ar_re (R := R) fr hP hl t0 t g h) ks d ch
theorem job_K {ch : List (Blk W)} (h : ∀ b ∈ ch, BQ Q b) (ks) :
    (design (emp P) two R W (reO o l)).job ks ch = (design (emp P) two R W o).job ks ch := by
  funext p _ fee d
  have := proveSound (R := R) fr hP hl t0 t g h (fun j => (ks (0, j)).nk) p fee (ch.length - d)
  dsimp only [design, core, coreAt]
  generalize prove o _ _ _ _ p [] fee _ = x at this; generalize prove (reO o l) _ _ _ _ p [] fee _ = y at this
  cases this with
  | none => rfl
  | some r => exact congrArg (fun s => (Doc.list s, [])) (r.2.map_eq fun _ _ _ _ q => by rcases q with ⟨_, _, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl⟩ <;> rfl)
theorem blind_K (mono : Mono E) :
    Blind (self (design (emp P) two R W o)) (altK o l (emp P) two R) E (parK o l Q (emp P) two R) where
  mono := mono
  disk _ _ := rfl
  law := ⟨design_post o _ two R, alt_eq o l P two R ▸ design_post (reO o l) _ two R⟩
  same h := ⟨fun ks d => same_K fr hP hl t0 t g h ks d, fun _ => job_K fr hP hl t0 t g h _⟩
  R f x a := R_re g f x a
  prove h ks _ _ p _ _ _ fee d _ := (proveSound fr hP hl t0 t g h _ p fee _).map fun ⟨k, st⟩ _ e _ r => ⟨r.1, by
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
    rw [ar_re fr hP hl t0 t g h, show agg (reO o l) (emp P) (arch o (emp P) (H1 P two R) ch) op ks' = agg o (emp P) (arch o (emp P) (H1 P two R) ch) op ks' by krfl]
    exact (agg_perm hP _ op (p.imp fun _ _ _ _ r => r.1)).map fun y y' e _ r => ⟨⟨((sortOn_perm ..).trans r.1).trans (sortOn_perm ..).symm,
      .inl ⟨srt_sortOn t0 .., kS_re (o := o) (l := l) ▸ srt_sortOn t ..⟩⟩, r.2.1, r.2.2, fun T q => (aggS t0 t T q e).sub fun x m => mem_sortOn.1 m⟩
  apply {ch st b} k h q := by
    have a := (archS (o := o) (two := two) (R := R) hP h).2
    rw [(Chain.arch k).1] at a
    show (apply (reO o l) _ _ st b).toOption.map _ = _
    erw [apply_re g a q]; krfl
  applyP _ st ks ks' p := by
    have p : F2 (· ~ ·) ks ks' := p.imp fun _ _ _ _ r => r.1
    have u := sortOn_perm (lt := o.lt) (kP o (emp P)) ks; have u' := sortOn_perm (lt := l) (kP (reO o l) (emp P)) ks'
    have f := (u.flatten.trans (flat_perm p)).trans u'.symm.flatten
    have n := (u'.all_eq.trans (all_eq p fun _ _ => one_perm)).trans (u.all_eq (f := Pack.one)).symm
    refine OR.map (R := fun _ _ => True) (.of (fun s e => ?_) fun s e => ?_) fun _ _ _ _ _ => ⟨⟨u.flatMap_right _, rfl⟩,
      (u'.flatMap_right _).trans (.of_eq (by krfl)), rfl⟩
    · cases a : apply o (emp P) (H1 P two R) st (Doc.sortOn o.lt (kP o (emp P)) ks) with
      | error => erw [a] at e; cases e
      | ok => obtain ⟨s', b⟩ := apply_perm (l := l) hP f n a; exact ⟨s', by erw [b]; rfl, trivial⟩
    · cases a : apply (reO o l) (emp P) (H1 P two R) st (Doc.sortOn l (kP (reO o l) (emp P)) ks') with
      | error => erw [a] at e; cases e
      | ok => obtain ⟨s', b⟩ := apply_perm (l := o.lt) hP f.symm n.symm a; erw [b]; rfl
  blk _ ks := forall_mem_cons.2 ⟨⟨_, sortOn_perm .., map_flatten, rfl⟩, forall_mem_singleton.2 ⟨_, sortOn_perm .., map_flatten, rfl⟩⟩
  mk' _ ks q n := mk_loc g t0 t q n
  cb _ ks h y m := let ⟨k, a, b⟩ := mem_flatten.1 m; (dq_body.1 ((h k ((sortOn_perm ..).subset a)).1 y b).2).2.2
  tag _ _ _ _ := rfl
  moves b x tb tb' v v' e := moves_eq fr hP b x fun x => .of (fun y a => by
      obtain ⟨y', a'⟩ := Option.isSome_iff_exists.1 (look_iff.2 (e ▸ mem_map_of_mem (look_mem a) : .v x ∈ fcts tb'))
      exact ⟨y', a', opens_of hP (v _ (look_mem a)), opens_of (o := reO o l) hP (v' _ (look_mem a'))⟩)
    fun y a => look_iff.2 (e ▸ mem_map_of_mem (look_mem a) : .v x ∈ fcts tb)
end
theorem fine_K {lt l accts roles} {Q : Term → Prop} (hP : (emp P).Ok) (hl : two = true → P.lag = 0) (t : StrictTotal lt) (ms w)
    (r : run (symEnv accts roles lt) (World.start (design (emp P) two R Term (symOps lt))) ms = some w) :
    Fine (F := self _) (parK (symOps lt) l Q (emp P) two R) w := by
  have i := run_inv r; have S := hGap_sound (symOps lt) two hP R (Safe.ord_of t) (numInj_sym lt) hl
  refine ⟨fun n m => let ⟨_, e⟩ := getElem?_of_mem m; node_chain i e, fun k m h x mx => ?_,
    fun n m => (Safe.leds (N := .plain S rfl) ⟨nc_sym lt _, numInj_sym lt, hP⟩ (Subset.refl _) i n m).tN⟩
  obtain ⟨y, my, rfl⟩ := mem_map.1 mx
  obtain ⟨⟨j, z, _, _, _, v⟩, _⟩ := hon_src hP S i ((i.pack k m).hon h) m y my
  obtain ⟨_, _, _, po⟩ := i.plan j z v.get
  exact findIdx?_isSome.trans (any_eq_true.2 ⟨_, mem_plans.2 ⟨j, v.get⟩, beq_iff_eq.2 (po.id_of v.txid)⟩)
theorem rerunQ {accts roles} {Q : Term → Prop} (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (p : Play (design P two R) accts roles) {lt}
    (nd : noDisk p.x = true) (t : StrictTotal lt) (g : Agree Q p.lt lt)
    (cl : ∀ y ∈ (p.w.ev.zip p.w.view).tail, CD (parK (symOps p.lt) lt Q P two R) y.1 y.2) (cm : ∀ m ∈ p.ms, CM (F := self _) (parK (symOps p.lt) lt Q P two R) m) :
    ∃ q : Play (design P two R) accts roles, q.lt = lt ∧ q.act = p.act ∧ q.x = p.x ∧ q.ms.map Move.input = p.ms.map Move.input ∧
      (∀ mde, fair mde q.w = fair mde p.w) ∧ ∀ l, StrictTotal l → q.w.view.map (·.wire l) = p.w.view.map (·.wire l) := by
  obtain ⟨P, rfl⟩ : ∃ P0, P = emp P0 := ⟨P, by cases P; cases hv; rfl⟩
  obtain ⟨ms, w, r, a1, a2, a3, a4, a5, a6⟩ := runsSelf (l := lt) (alt_eq (symOps p.lt) lt P two R)
    (blind_K (free_sym _) hP hl p.ord t g mono_sym) (fine_K hP hl p.ord) p.ok nd cl cm
  exact ⟨⟨lt, t, ms, w, r⟩, rfl, Prod.ext (congrArg (fun e => e.reverse.map Ev.req) a1) a2, congrArg reverse a1, a3, a4,
    fun l h => a6.map_eq fun _ _ _ _ e => e l h⟩
end LedgerRules.Criterion.TwoOrders.BlindTight
