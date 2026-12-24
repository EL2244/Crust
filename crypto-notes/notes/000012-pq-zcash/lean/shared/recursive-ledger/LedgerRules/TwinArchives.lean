import LedgerRules.PrivacyOrderOblivious
import LedgerRules.TwinRequestsOrders
/-! The recursive design on two archives that hold the same bodies, block by block, in any order. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders
open List LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {l : W → W → Bool} {P : Par} {two : Bool} {R : Nat}
theorem F2.rev {α β} {S : α → β → Prop} {a b} (h : F2 S a b) : F2 S a.reverse b.reverse := by
  induction h with | nil => exact .nil | cons r _ ih => rw [reverse_cons, reverse_cons]; exact ih.snoc r
theorem F2.take {α β} {S : α → β → Prop} {a b} (h : F2 S a b) (n) : F2 S (a.take n) (b.take n) := by
  induction h generalizing n with
  | nil => rw [take_nil, take_nil]; exact .nil
  | cons r _ ih => cases n with | zero => exact .nil | succ n => exact .cons r (ih n)
theorem F2.zip {α β γ} {S : α → β → Prop} {a b} (h : F2 S a b) (g : List γ) : F2 (fun x y => y.1 = x.1 ∧ S x.2 y.2) (g.zip a) (g.zip b) := by
  induction h generalizing g with
  | nil => rw [zip_nil_right, zip_nil_right]; exact .nil
  | cons r _ ih => cases g with | nil => exact .nil | cons _ g => exact .cons ⟨rfl, r⟩ (ih g)
abbrev VP (vs vs' : List (View W)) : Prop := F2 (fun v v' => v.pairs ~ v'.pairs) vs vs'
structure AR {X} (a a' : Arch W X) : Prop where
  lv : F2 (· ~ ·) a.leaves a'.leaves
  vw : VP a.views a'.views
theorem AR.symm {X} {a a' : Arch W X} (h : AR a a') : AR a' a := ⟨h.lv.flip.imp fun _ _ _ _ r => r.symm, h.vw.flip.imp fun _ _ _ _ r => r.symm⟩
theorem AR.has {X} {a a' : Arch W X} (h : AR a a') (x) : a'.leaves.map (·.contains x) = a.leaves.map (·.contains x) :=
  h.lv.map_eq fun _ _ _ _ r => r.symm.contains_eq
theorem AR.born {X} {a a' : Arch W X} (h : AR a a') : a'.born P = a.born P := funext fun x => by
  have := congrArg (findIdx id) (h.has x); rw [findIdx_map, findIdx_map] at this; exact congrArg (· / P.E) this
theorem AR.live {X} {a a' : Arch W X} (h : AR a a') : a'.live (reO o l) P (hGap P two R) = a.live o P (hGap P two R) := funext fun mk => by
  unfold Arch.live; rw [h.vw.len]; exact all_eq h.vw fun _ _ r => r.symm.all_eq
theorem set_perm {vs vs' : List (View W)} (h : VP vs vs') (w) : setOf P two vs w ~ setOf P two vs' w :=
  (reverse_perm _).trans (((h.zipIdx 0).flat fun ⟨_, _⟩ _ ⟨_, _⟩ _ ⟨a, b⟩ => by cases b; exact a.filterMap _).trans (reverse_perm _).symm)
theorem build_lo (h0 : Gap.Ord o.lt) (ho : Gap.Ord l) {vs vs' ps rows} (h : VP vs vs') (nz : ViewQ (· ≠ zero o) vs) (e : (hGap P two R).build o vs ps = some rows) :
    ∃ rows', (hGap P two R).build (reO o l) vs' ps = some rows' := by
  obtain ⟨rs, e1, le, _⟩ := (gapBuild_iff o P two).1 (hGap_build o P two R vs ps ▸ e)
  have fs := (forall_mem_map (P := AllQ (· ≠ zero o))).2 fun w (_ : w ∈ range (P.x vs.length - two.toNat)) => setQ (P := P) (two := two) nz w
  have fp : ∀ w, ((range (P.x vs.length - two.toNat)).map (setOf P two vs')).getD w [] ~ ((range (P.x vs.length - two.toNat)).map (setOf P two vs)).getD w [] := fun w => by
    simp only [getD_eq_getElem?_getD, getElem?_map]; cases (range _)[w]? with | none => exact .nil | some j => exact (set_perm h j).symm
  rw [hGap_build, h.len]; generalize map (setOf P two vs) _ = files at *; generalize map (setOf P two vs') _ = files' at *
  obtain ⟨rs', e2, n⟩ := gap_mapM (fun ((i, p, w) : Nat × (W × U) × Nat) => gapRead (reO o l) P two files' (files'.map (fileRoot (reO o l) P)) i p.1 p.2.toNat w)
    (asks two (P.x vs.length) ps) fun ⟨i, p, w⟩ m => gapRead_some (reO o l) P two ho _ _ fun q => by
      obtain ⟨r, _, a⟩ := mapM_all e1 _ m
      obtain ⟨j, g, a1, a2, _⟩ := (gapRead_iff o P two).1 a
      obtain ⟨_, i, _⟩ := findIdx?_eq_some_iff_getElem.1 a1
      rw [(List.getElem?_eq_some_iff.1 a2).2] at i
      have z : zero o ∉ sortW o (files.getD w []) := fun m => getDQ fs w _ ((sortW_perm o _).subset m) rfl
      rw [gaps_eq] at a2
      have ⟨e1, e2⟩ := Gap.gaps_ends (a := g.1) (b := g.2) a2
      simp only [inGap, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at i
      exact Gap.gaps_sound h0 (sortW_sorted o h0 _) (a := g.1) (b := g.2) a2
        (i.1.elim (fun b => e1.elim (.inl ·.1) fun m => (z (b ▸ m)).elim) .inr)
        (i.2.elim (fun b => e2.elim (.inl ·.1) fun m => (z (b ▸ m)).elim) .inr) ((sortW_perm o _).symm.subset ((fp w).subset q))
  exact ⟨_, (gapBuild_iff _ P two).2 ⟨rs', e2, by rw [n, ← mapM_length e1]; exact le, rfl⟩⟩
def PS (o : Ops W) (P : Par) (find : W → Option (Path W Bool)) (rho : W) (e : U) (y y' : Pos W U Bool) : Prop := ∃ q, y' = { y with path := q } ∧
  birth o P q = birth o P y.path ∧ (q = y.path ∧ (y.leaf (val o) P rho e).1 = false ∨ find (y.leaf (val o) P rho e).2 = some q)
theorem PS.key {find rho e y y'} (h : PS o P find rho e y y') : y'.key (val o) P = y.key (val o) P := by
  obtain ⟨q, rfl, b, _⟩ := h; funext e; unfold Pos.key; rw [show Pos.b (val o) P { y with path := q } = y.b (val o) P from b]; rfl
def WR (o : Ops W) (P : Par) (find : W → Option (Path W Bool)) (an : Anc W) (w w' : VWit W U Bool × SWit W U Bool) : Prop := ∃ h ps,
  w' = ({ w.1 with rt := an.rt, hr := an.hr, sp := an.sp, hist := h, pos := ps }, w.2) ∧ F2 (PS o P find w.1.rho w.1.e) w.1.pos ps
theorem wits_lo {p : Plan W} {nk an an' find find' hist hist' sig ws} (n : an'.n = an.n)
    (f : ∀ x q, find x = some q → ∃ q', find' x = some q' ∧ birth o P q' = birth o P q) (k : ∀ ps rows, hist ps = some rows → ∃ r, hist' ps = some r)
    (e : p.wits o P nk an find hist sig = some ws) : ∃ ws', p.wits o P nk an' find' hist' sig = some ws' ∧ F2 (WR o P find' an') ws ws' := by
  unfold Plan.wits; rw [n]
  refine mapM_left (fun ⟨⟨c, hx, lk, pv⟩, i⟩ y a => ?_) e
  obtain ⟨ps, a1, a⟩ := bind_some a; obtain ⟨rows, a2, a⟩ := bind_some a; cases a
  obtain ⟨ps', b1, r⟩ : ∃ ps', c.pos o P p.au (.ofNat (P.x an.n)) nk hx find' = some ps' ∧ F2 (PS o P find' c.rho (.ofNat (P.x an.n))) ps ps' := by
    refine mapM_left (fun ⟨bl, j⟩ y a => ?_) a1
    have : ∀ (z : Pos W U Bool) e, (if (z.leaf (val o) P c.rho e).1 then (find (z.leaf (val o) P c.rho e).2).map ({ z with path := · }) else some z) = some y →
        ∃ y', (if (z.leaf (val o) P c.rho e).1 then (find' (z.leaf (val o) P c.rho e).2).map ({ z with path := · }) else some z) = some y' ∧ PS o P find' c.rho e y y' := fun z e a => by
      split at a
      · obtain ⟨q, u, rfl⟩ := Option.map_eq_some_iff.1 a; obtain ⟨q', u', b⟩ := f _ _ u
        exact ⟨_, by rw [ite_eq_left ‹_›, u']; rfl, q', rfl, b, .inr u'⟩
      · cases a; exact ⟨_, ite_eq_right ‹_›, _, rfl, rfl, .inl ⟨rfl, Bool.eq_false_iff.2 ‹_›⟩⟩
    exact this _ _ a
  obtain ⟨t, q⟩ := k _ _ a2
  exact ⟨_, by
    dsimp only; rw [b1]; show (hist' _ >>= _) = _
    rw [r.map_eq (f := (·.key (val o) P (.ofNat (P.x an.n)))) fun _ _ _ _ s => congrFun s.key _, q]; rfl, t, ps', rfl, r⟩
def stp (y : Pos W U Bool) : Pos W U Bool := { y with path := [] }
theorem link_stp (x : VPub W U Bool) (w : VWit W U Bool) : w.link (val o) P x = VWit.link (val o) P x { w with pos := w.pos.map stp } ∧
    w.clr (val o) x = VWit.clr (val o) x { w with pos := w.pos.map stp } := by
  simp only [VWit.link, VWit.clr, zip_map_right, map_map, foldl_map]; exact ⟨rfl, rfl⟩
def SRStep (o : Ops W) (l : W → W → Bool) (P : Par) (two : Bool) (R : Nat) (s s' : Stp W) : Prop := (∃ x w x' w', s = .own (.v x) (.v [] w) ∧ s' = .own (.v x') (.v [] w') ∧
  ChainCircuits.R o (emp P) (H1 P two R) box (.v x) (.v [] w) = some [] ∧ ChainCircuits.R (reO o l) (emp P) (H1 P two R) box (.v x') (.v [] w') = some [] ∧ dJob o x' w' = dJob o x w) ∨
  ∃ x w, s = .own (.s x) (.s w) ∧ s' = s
theorem key_lo (hP : (emp P).Ok) {x w t ps find} {an : Anc W} (s : F2 (PS o (emp P) find w.rho w.e) w.pos ps) (m1 : w.e = .ofNat ((emp P).x an.n))
    (hf : ∀ y q, find y = some q → q.length = P.dI + P.dH ∧ (val o).climb DomainTagNumber.nd y q = an.rt)
    (hh : ps.length = P.C → t.map Row.shape = (H1 P two R).shape ∧ (emp P).ok (gapChk (emp P) two (val (reO o l)) an.hr w.e (ps.map (·.key (val (reO o l)) (emp P) w.e)) t) = true)
    (a : ChainCircuits.R o (emp P) (H1 P two R) box (.v x) (.v [] w) = some []) : let w' := { w with rt := an.rt, hr := an.hr, sp := an.sp, hist := t, pos := ps }
    ChainCircuits.R (reO o l) (emp P) (H1 P two R) box (.v { x with anc := an.word o (emp P) }) (.v [] w') = some [] ∧ dJob o { x with anc := an.word o (emp P) } w' = dJob o x w := by
  have st : ps.map stp = w.pos.map stp := s.map_eq fun _ _ _ _ ⟨_, q, _⟩ => by subst q; rfl
  refine ⟨?_, by unfold dJob; dsimp only; erw [st]; rfl⟩
  have a := (LedgerRules.ite_some a).1
  simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq] at a
  obtain ⟨⟨a1, ⟨a2, a3⟩, _⟩, a4⟩ := a
  obtain ⟨h1, h2⟩ := hh (s.len.trans a2)
  refine ite_eq_left ?_
  simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨a1, ⟨s.len.trans a2, all_eq_true.2 fun y' ny => ?_⟩, h1⟩, ?_⟩
  · obtain ⟨y, my, q, rfl, _, ⟨rfl, _⟩ | u⟩ := s.flip.left ny
    · exact all_eq_true.1 a3 y my
    · exact Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 (hf _ _ u).1, (Bool.and_eq_true_iff.1 (all_eq_true.1 a3 y my)).2⟩
  unfold V at a4 ⊢; rw [gap_ok_append, gap_ok_append, Bool.and_eq_true, Bool.and_eq_true] at a4 ⊢
  refine ⟨⟨?_, ?_⟩, chk_mono hP (on_keys _ _ _ (by simp only [VPub.on, length_map]; exact a1.trans (s.len.trans a2).symm)) h2⟩
  · replace a4 := a4.1.1
    rw [(link_stp ..).1, (link_stp (P := emp P) ..).2] at a4 ⊢; dsimp only at a4 ⊢; rw [st]
    exact Bool.and_eq_true_iff.2 ⟨Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 (congrArg (ancOf (val o) (emp P) · an.rt an.hr an.sp) m1.symm))), (Bool.and_eq_true_iff.1 a4).2⟩
  · replace a4 := a4.1.2
    simp only [Par.ok, all_flatMap] at a4 ⊢
    refine all_eq_true.2 fun ⟨g, y'⟩ ny => ?_
    obtain ⟨⟨g', y⟩, my, z, q, z', _, u⟩ := (s.zip x.g).flip.left ny
    dsimp only at z z' u; subst z z'
    have := all_eq_true.1 a4 _ my
    simp only [Pos.cks, all_append, all_cons, Bool.and_eq_true] at this ⊢
    refine ⟨⟨this.1.1, this.1.2.1, this.1.2.2.1, Bool.or_eq_true_iff.2 (.inr (Bool.or_eq_true_iff.2 ?_)), this.1.2.2.2.2⟩, this.2⟩
    rcases u with ⟨_, u⟩ | u
    · exact .inl (by show (!(g.1 && (y.leaf (val o) (emp P) w.rho w.e).1)) = true; rw [u, Bool.and_false]; rfl)
    · exact .inr (beq_iff_eq.2 (hf _ _ u).2)
theorem prove_lo (hP : (emp P).Ok) (h0 : Gap.Ord o.lt) (ho : Gap.Ord l) (hn : Safe.NumInj o) (hl : two = true → P.lag = 0) {a a' : Arch W (Win W)}
    (A : ArchOk o (emp P) (H1 P two R) a) (A' : ArchOk (reO o l) (emp P) (H1 P two R) a') (ar : AR a a') (nz : ViewQ (· ≠ zero o) a.views) {nk p fee n z}
    (e : prove o (emp P) (H1 P two R) a nk p [] fee n = some z) :
    ∃ z', prove (reO o l) (emp P) (H1 P two R) a' nk p [] fee n = some z' ∧ z'.1.map (·.1) = z.1.map (·.1) ∧ F2 (SRStep o l P two R) z.2 z'.2 := by
  obtain ⟨an, ea, e⟩ := Option.bind_eq_some_iff.1 e
  rw [proveWith_eq] at e; obtain ⟨ws, e, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨e, q⟩ := Option.filter_eq_some_iff.1 ‹Option.filter _ _ = some ws›
  obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.1 q
  have le := A.spec.anc.le ea; have le' : n ≤ a'.views.length := ar.vw.len ▸ le
  obtain ⟨an', ea'⟩ : ∃ y, a'.ancs[n]? = some y := ⟨_, getElem?_eq_getElem (by have := A'.spec.anc.len; omega)⟩
  obtain ⟨n1, _, ⟨sn, rn, hr⟩, _⟩ := A'.spec.anc.opn n an' ea'
  have n0 : an'.n = an.n := n1.trans (A.spec.anc.opn n an ea).1.symm
  obtain ⟨ws', e', r⟩ := wits_lo (find' := a'.find (reO o l) (emp P) n) n0 (fun x q u => by
    obtain ⟨j, u1, _⟩ := bind_some u; obtain ⟨lt, u2, _⟩ := findIdx?_eq_some_iff_getElem.1 u1
    obtain ⟨t, mt, s⟩ := (ar.lv.take n).left (getElem_mem lt)
    obtain ⟨q', u'⟩ := Option.isSome_iff_exists.1 ((A'.find hP ea' x).2 ⟨t, mt, s.subset (contains_iff_mem.1 u2)⟩)
    exact ⟨q', u', UInt64.toNat_inj.1 ((A'.born hP le' u').1.trans (ar.born ▸ (A.born hP le u).1.symm))⟩) (fun _ _ => build_lo h0 ho (ar.vw.take n) (nz.take n)) e
  have e' : p.wits (reO o l) (emp P) nk an' (a'.find (reO o l) (emp P) n) ((H1 P two R).build (reO o l) (a'.views.take n)) [] = some ws' :=
    Eq.trans (by krfl) e'
  have b : p.body (reO o l) (emp P) (H1 P two R) ((emp P).x an'.n) fee ws' = p.body o (emp P) (H1 P two R) ((emp P).x an.n) fee ws := by
    unfold Plan.body; simp only [flatMap_def]
    rw [n0, r.map_eq (f := fun w => w.1.pos.map fun y => (y.g0 (val o) (emp P) (H1 P two R) w.1.rho w.1.e, y.g1 (val o) (emp P) (H1 P two R) w.1.rho w.1.e))
      fun _ _ _ _ ⟨_, _, q, s⟩ => by subst q; exact s.map_eq fun _ _ _ _ ⟨_, q, _⟩ => by subst q; rfl]; rfl
  generalize p.body o _ _ _ fee ws = bd at *
  have ln : (a'.views.take n).length = an'.n := by rw [n1, length_take]; exact Nat.min_eq_left le'
  have key : ∀ x w w', w' ∈ ws' → WR o (emp P) (a'.find (reO o l) (emp P) n) an' w w' → ChainCircuits.R o (emp P) (H1 P two R) box (.v x) (.v [] w.1) = some [] →
      ChainCircuits.R (reO o l) (emp P) (H1 P two R) box (.v { x with anc := an'.word o (emp P) }) (.v [] w'.1) = some [] ∧
      dJob o { x with anc := an'.word o (emp P) } w'.1 = dJob o x w.1 := fun x ⟨w, _⟩ _ m ⟨t, ps, z, s⟩ a => by
    subst z; dsimp only at s
    obtain ⟨⟨m1, _⟩, m3, m4, _⟩ := wits_mem e' _ m
    refine key_lo hP s m1 (fun y q u => ⟨((A'.find hP ea' _).1 _ u).1, ((A'.find hP ea' _).1 _ u).2.1⟩) (fun a2 => ?_) a
    have := (hGap_law (reO o l) two hP R ho hn hl).build_ok rn (by rw [length_map]; exact a2) (forall_mem_map.2 fun y my _ => by
      show (birth (reO o l) (emp P) y.path).toNat ≤ _
      rcases m4 y my with u | ⟨_, u⟩
      · rw [u, birth_no]; exact Nat.zero_le _
      · rw [ln, n1]; exact ((A'.find hP ea' _).1 _ u).2.2) m3 (run_wide rn)
    unfold HistOk at this; rw [← hr, ln, ← m1] at this; exact this
  have vo := (vOk_iff o (emp P) (H1 P two R) box).1 q2
  refine ⟨([(bd, an'.n, an'.word (reO o l) (emp P))], (tabOf (reO o l) (emp P) bd (an'.word (reO o l) (emp P)) ws').map fun y => .own y.1 y.2),
    Option.bind_eq_some_iff.2 ⟨an', ea', by
    rw [proveWith_eq, e', Option.filter_some, ite_eq_left, Option.map_some, b]
    rw [b, Bool.and_eq_true, ar.live, n0]
    refine ⟨Eq.trans (congrArg _ (all_eq r fun _ _ ⟨_, _, q, s⟩ => by subst q; exact all_eq s fun _ _ ⟨_, q, _⟩ => by subst q; rfl)) q1,
      (vOk_iff _ _ _ box).2 fun k w' u => ?_⟩
    obtain ⟨w, u', t⟩ := (OR.get r.flip k).left u
    exact (key _ _ _ (mem_of_getElem? u) t (vo k w u')).1⟩, rfl, ?_⟩
  have := (r.zipIdx 0).imp (S := fun y y' => F2 (SRStep o l P two R) [.own (.v (bd.vpub o (emp P) (an.word o (emp P)) y.2)) (.v [] y.1.1), .own (.s (bd.spub o (emp P) y.2)) (.s y.1.2)]
      [.own (.v (bd.vpub o (emp P) (an'.word o (emp P)) y'.2)) (.v [] y'.1.1), .own (.s (bd.spub o (emp P) y'.2)) (.s y'.1.2)]) fun ⟨w, k⟩ m ⟨w', _⟩ m' ⟨u, u'⟩ => by
    cases u'
    have := vo k w (mem_zipIdx_iff_getElem?.1 m)
    refine .cons (.inl ⟨_, _, { bd.vpub o (emp P) (an.word o (emp P)) k with anc := an'.word o (emp P) }, _, rfl, rfl, this, key _ _ _ (fst_mem_of_mem_zipIdx m') u this⟩) (.cons (.inr ⟨_, _, rfl, ?_⟩) .nil)
    obtain ⟨_, _, rfl, _⟩ := u; rfl
  rw [show tabOf (reO o l) (emp P) bd (an'.word (reO o l) (emp P)) ws' = tabOf o (emp P) bd (an'.word o (emp P)) ws' by krfl]
  simp only [tabOf, map_flatMap]
  generalize ws.zipIdx = s at this; generalize ws'.zipIdx = s' at this
  induction this with | nil => exact .nil | cons x _ ih => exact x.app ih
end LedgerRules.Criterion.TwoOrders
