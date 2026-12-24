import LedgerRules.SlotRequirements
import LedgerRules.QuadSlotGames
import LedgerRules.QuadSlotNaturality
/-! hQuad (cv = false) meets the bundle that the privacy proofs ask of a slot. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Criterion LedgerRules.Criterion.TwoOrders List
variable {P : Par} {two : Bool} {d m R : Nat}
def EndsFree : OrdC := fun o => Ends o ∧ ∀ t xs k, o.H t xs ≠ o.num k
def mapWinCh {A B : Type} (f : A → B) (s : Win A × Ch A) : Win B × Ch B := (mapWin f s.1, ⟨s.2.base.map f, s.2.last.map f, s.2.cur.map f⟩)
section
variable {W W' : Type} [DecidableEq W] [DecidableEq W'] {o : Ops W} {o' : Ops W'} {f : W → W'}
/-- the tree reads H and numbers only -/
theorem topQuad_nat (hH : ∀ t xs, f (o.H t xs) = o'.H t (xs.map f)) (hn : ∀ k, f (o.num k) = o'.num k) (ks : List W) :
    topQuad o' (ks.map f) = (topQuad o ks).map f := by
  have z : zero o' = f (zero o) := (hn _).symm
  have s : ∀ i, seqQuad o' (ks.map f) i = f (seqQuad o ks i) := fun i => by
    rw [seqQuad, seqQuad, z, show oneQuad (val o') = f (oneQuad (val o)) from (hn _).symm, ← map_cons, getD_hom]
  have n : ∀ l p, nodeQuad o' (ks.map f) l p = f (nodeQuad o ks l p) := fun l => by
    induction l with
    | zero => intro p; simp only [nodeQuad, four, s, length_map, z]; split <;> simp [hH]
    | succ l ih => intro p; simp only [nodeQuad, four, ih, length_map, z]; split <;> simp [hH]
  simp [topQuad, four, n, depQuad]
theorem getD_nat (h : OH o o' f) (y : Option W) : (y.map f).getD (zero o') = f (y.getD (zero o)) := by cases y; exact zero_nat h; rfl
theorem fold_nat (h : OH o o' f) (t) (l : List (Nat × W × W)) : ∀ s : Win W, (l.map (Prod.map id (Prod.map f f))).foldlM (Win.file P two t) (mapWin f s) =
    (l.foldlM (Win.file P two t) s).map (mapWin f) := by
  have one : ∀ (s : Win W) g, Win.file P two t (mapWin f s) (Prod.map id (Prod.map f f) g) = (Win.file P two t s g).map (mapWin f) := by
    intro s g
    simp only [Win.file, mapWin, Prod.map, id, mem_nat h, ChainCircuits.need]
    split <;> split <;> (try split) <;> (try rfl) <;> cases two <;> rfl
  induction l with
  | nil => intro s; rfl
  | cons g r ih => intro s; simp only [map_cons, foldlM_cons, one]; cases Win.file P two t s g <;> simp [Except.map, bind, Except.bind, ih]
variable {l : W → W → Bool} {Q : W → Prop}
theorem runsQuad_re (g : Agree Q o.lt l) (c : Closed o Q) (hr) : ∀ {rs : Rows W}, RowsQ Q rs → ∀ lv pv k,
    runsQuad (val (reO o l)) P false d hr lv pv k rs = runsQuad (val o) P false d hr lv pv k rs
  | [], _, _, _, _ => rfl
  | r :: rs, h, lv, pv, k => by
    have q : ∀ i, Q (r.w (val o) i) := fun i => by
      rw [Row.w, getD_eq_getElem?_getD]; cases e : r.ws[i]? with | none => exact c.zero | some y => exact (h r (.head _)).1 y (mem_of_getElem? e)
    have y : ∀ i, Q (r.gap (val o) i) := fun i => by unfold Row.gap; cases r.b (val o) 2 <;> cases r.b (val o) 1 <;> exact q _
    have x : Q (finOf (val o) P false (r.ka (val o) d) (r.n (val o) 1)) := c.h3 (q _) c.zero (c.n _)
    rw [runsQuad, runsQuad, runsQuad_re g c hr fun r m => h r (.tail _ m)]
    unfold rowQuad; dsimp only
    erw [show (val (reO o l)).ltW (r.gap (val o) 0) _ = (val o).ltW _ _ from g _ _ (y 0) x,
      show (val (reO o l)).ltW _ (r.gap (val o) 1) = (val o).ltW _ _ from g _ _ x (y 1)]
    rfl
theorem runQuad_re (ho : Gap.Ord o.lt) (hl : Gap.Ord l) (k : EndsFree (reO o l)) {files ka b j} : ∀ n go rs,
    runQuad o P two false d m files ka b j go n = some rs → ∃ rs', runQuad (reO o l) P two false d m files ka b j go n = some rs' ∧ rs'.length = rs.length := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro go rs e
    cases n with
    | zero => rw [runQuad] at e ⊢; exact ⟨_, e, rfl⟩
    | succ w =>
      rw [runQuad] at e ⊢
      split at e
      · rw [if_pos ‹_›]; exact ⟨_, e, rfl⟩
      · rw [if_neg ‹_›]; simp only at e ⊢
        split at e
        · next q =>
          obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 e
          obtain ⟨t', ht', u⟩ := ih _ (Nat.lt_succ_of_le (nxt_le w)) _ t ht
          have out := seqQuad_excl o ho (sortW_sorted o ho _) q.1 q.2
          rw [if_pos (by exact seqQuad_find (reO o l) hl ((k.1 _).2 (k.2 _ _ _)) _ _ (fun m => out ((sortW_perm o _).mem_iff.2
            ((sortW_perm _ _).mem_iff.1 m))) ((k.1 _).1 (k.2 _ _ _))), ht']
          exact ⟨_, rfl, by simp [u]⟩
        · cases e
theorem poolQuad_re (ho : Gap.Ord o.lt) (hl : Gap.Ord l) (k : EndsFree (reO o l)) {files n} : ∀ ys rs,
    poolQuad o P two false d m files n ys = some rs → ∃ rs', poolQuad (reO o l) P two false d m files n ys = some rs' ∧ rs'.length = rs.length
  | [], _, e => ⟨_, e, rfl⟩
  | y :: ys, rs, e => by
    simp only [poolQuad, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e ⊢
    obtain ⟨a, ha, t, ht, rfl⟩ := e
    obtain ⟨t', ht', u⟩ := poolQuad_re ho hl k ys t ht
    split at ha
    · obtain ⟨a', ha', w⟩ := runQuad_re ho hl k _ _ _ ha
      exact ⟨_, ⟨a', (if_pos ‹_›).trans ha', t', ht', rfl⟩, by simp [u, w]⟩
    · exact ⟨_, ⟨a, (if_neg ‹_›).trans ha, t', ht', rfl⟩, by simp [u]⟩
theorem outerQuad_mono (x) (ports : Rows W) {ps ps' : Ps W} (h : F2 (fun p p' => p'.2 = p.2 ∧ (p'.1 = true → p.1 = true)) ps ps') :
    ∀ rs, P.ok (outerQuad (val o) two false x ports (ps.zip rs)) = true → P.ok (outerQuad (val o) two false x ports (ps'.zip rs)) = true := by
  induction h with
  | nil => exact fun _ => id
  | @cons p p' _ _ r _ ih =>
    intro rs a
    cases rs with
    | nil => rfl
    | cons u rs =>
      obtain ⟨b, y⟩ := p; obtain ⟨b', _⟩ := p'; obtain ⟨rfl, r⟩ := r
      simp only [outerQuad, zip_cons_cons, flatMap_cons, ok_appQ, Bool.and_eq_true] at a ih ⊢
      refine ⟨?_, ih rs a.2⟩
      cases b'
      · have := a.1; simp only [Par.ok, all_cons, Bool.and_eq_true] at this ⊢; exact ⟨by simp [Chk.ok, val], this.2⟩
      · cases r rfl; exact a.1
end
def hQuad_plaw (hP : P.Ok) (st : (hQuad P two false d m R).start = true) : PLaw P (hQuad P two false d m R) EndsFree :=
  have ⟨hl, hm, hw, hr⟩ := hQuad_start st
  show Law1 P (hQuad P two false d m R) EndsFree from
  { sound o ho hn := hQuad_sound o hP hl d m R ho hn (split_plain _ _)
    pub := hQuad_pub ..
    nat := hQuad_nat ..
    doc := fun {W} => by classical exact hQuad_doc
    map := mapWinCh
    map_doc f s := by simp [hQuad, mapWinCh, mapWin, mapFr, Doc.list, Fr.doc, dmap, Doc.ws, dmap_list, Function.comp_def, Option.toList_map]
    map_init _ := rfl
    step_nat {_ _ _ _ o o' f} h s t v := by
      simp only [hQuad, mapWinCh, mapV, fold_nat h]
      cases v.pairs.foldlM (Win.file P two t) s.1 with
      | error => rfl
      | ok w =>
        have k : ∀ c a b (l : List _), linkQuad (val o') (f c) a b (l.map f) = f (linkQuad (val o) c a b l) := fun c a b l =>
          ((h.H ..).trans (by simp only [map_cons]; erw [h.num]; rfl)).symm
        simp only [Except.map, mapWinCh, Ch.step, Win.roll, mapWin, getD_nat h, sort_nat h, topQuad_nat h.H h.num, k]
        congr 2 <;> (repeat' split) <;> rfl
    root_nat h s := getD_nat h _
    step_perm l s t v v' s1 g e := by
      obtain ⟨u, a, _⟩ := stepQd_inv e
      obtain ⟨x, y⟩ := (file_all hP).1 ⟨u, a⟩
      obtain ⟨u', z⟩ := (file_all hP).2 ⟨fun d m => x d (g.symm.subset m), g.pairwise y fun k d n q => k d q.1 ⟨n, q.2⟩⟩
      exact ⟨_, by simp only [hQuad, z]; rfl⟩
    step_re {_ _ o l Q} g s t v a h := by
      simp only [hQuad]
      cases e : v.pairs.foldlM (Win.file P two t) s.1 with
      | error => rfl
      | ok u =>
        have a := stQuadQ.1 a
        have := (winQ.1 (fileQ (K := 0) e h (winQ.2 ⟨a.1, a.2.2.2.2⟩))).1.1
        have k := topQuad_nat (o := o) (o' := reO o l) (f := id) (by simp) (fun _ => rfl) (sortW o u.s0)
        simp only [map_id] at k
        simp only [Except.map, Ch.step, sort_re g this, k]; rfl
    chk_re g c hr x ps rs h := by
      simp only [hQuad, chkQuad, innerQuad]
      rw [runsQuad_re g c hr fun r q => h r (mem_of_mem_drop q)]; rfl
    chk_mono h a := by
      simp only [hQuad, chkQuad, ok_appQ, Bool.and_eq_true] at a ⊢
      exact ⟨outerQuad_mono _ _ h _ a.1, a.2⟩
    build_re _ _ ho hl' _ k vs ps rows _ e := by
      simp only [hQuad, buildQuad, Option.bind_eq_some_iff] at e ⊢
      obtain ⟨rs, a, e⟩ := e
      obtain ⟨rs', a', u⟩ := poolQuad_re ho hl' k _ _ a
      split at e <;> cases e
      exact ⟨_, rs', a', if_pos (by omega)⟩
    build_ok {_ _ o} ho hn _ _ _ _ r l b e h :=
      (hQuad_law o hP hl d m R ho hn (split_plain _ _) hm hw).build_ok r l b e fun v q => Nat.le_trans (h v q) hr }
theorem designH_hQuad : designH P (hQuad P two false d m R) = designQuad P two false d m R := rfl
/-- the class is not empty -/
theorem okQuad_ended {lt : Term → Term → Bool} (t : StrictTotal lt) : EndsFree (symOps (ended lt (zero (symOps lt)) (oneQuad (val (symOps lt))))) :=
  ⟨(ended_ok t).2, fun _ _ _ => nofun⟩
end LedgerRules.PassiveSlot
#print axioms LedgerRules.PassiveSlot.hQuad_plaw
