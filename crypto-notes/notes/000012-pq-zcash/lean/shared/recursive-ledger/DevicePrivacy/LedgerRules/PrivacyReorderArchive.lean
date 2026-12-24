import DevicePrivacy.LedgerRules.TwoOrderRelations
import DevicePrivacy.LedgerRules.LiveChains
import LedgerRules.LiveLaw
import DevicePrivacy.LedgerRules.WalletDerivability
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The core under two orders: node, archive, relation, history rows. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Criterion.TwoOrders
open List LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {l : W → W → Bool} {Q : W → Prop} {P : Par} {two : Bool} {R : Nat}
@[reducible] def reO (o : Ops W) (l : W → W → Bool) : Ops W := { o with lt := l }
@[reducible] def emp (P : Par) : Par := { P with vt := .empty }
theorem cl_re (c : Closed o Q) : Closed (reO o l) Q := ⟨c.H, c.num⟩
/-! The window's verdict does not depend on the order of the pairs. -/
def prb (P : Par) (t : Nat) (g : Nat × W × W) : List (Nat × W) := if g.1 = t / P.E then [(1, g.2.1), (2, g.2.2)] else [(0, g.2.1), (1, g.2.2)]
def memS (s : Win W) (d : Nat × W) : Prop := d.2 ∈ if d.1 = 0 then s.s0 else if d.1 = 1 then s.s1 else s.s2
theorem file_one (hP : P.Ok) {t} {s : Win W} {g} : (∀ s', Win.file P two t s g = .ok s' → (∀ d ∈ prb P t g, ¬ memS s d) ∧
    ∀ g', ∀ d ∈ prb P t g', memS s' d ↔ memS s d ∨ d ∈ prb P t g ∧ (two = true ∨ d.1 = 1)) ∧
    ((∀ d ∈ prb P t g, ¬ memS s d) → ∃ s', Win.file P two t s g = .ok s') := by
  unfold Win.file prb
  split <;> simp only [bind_ok, need_ok hP, pure, Except.pure, Except.ok.injEq, forall_mem_cons] <;>
    refine ⟨fun s' ⟨_, a, _, b, e⟩ => ⟨by simpa [memS] using And.intro a b, fun g' => ?_⟩, fun h => ⟨_, (), ?_, (), ?_, rfl⟩⟩
  · subst e; cases two <;> split <;> simp [memS, or_comm]
  · simpa [memS] using h.1
  · simpa [memS] using h.2.1
  · subst e; cases two <;> split <;> simp [memS, or_comm]
  · simpa [memS] using h.1
  · simpa [memS] using h.2.1
theorem file_all (hP : P.Ok) {t} : ∀ {gs : List (Nat × W × W)} {s : Win W}, (∃ s', gs.foldlM (Win.file P two t) s = .ok s') ↔
    (∀ g ∈ gs, ∀ d ∈ prb P t g, ¬ memS s d) ∧ gs.Pairwise fun g g' => ∀ d ∈ prb P t g', ¬ (d ∈ prb P t g ∧ (two = true ∨ d.1 = 1))
  | [], s => ⟨fun _ => ⟨nofun, .nil⟩, fun _ => ⟨s, rfl⟩⟩
  | g :: r, s => by
    simp only [foldlM_cons, bind_ok, forall_mem_cons, pairwise_cons]
    refine ⟨fun ⟨s', u, a, b⟩ => ?_, fun ⟨⟨a, b⟩, d, e⟩ => ?_⟩
    · obtain ⟨p, q⟩ := (file_one hP).1 u a; obtain ⟨x, y⟩ := (file_all hP).1 ⟨s', b⟩
      exact ⟨⟨p, fun g' m d n k => x g' m d n ((q g' d n).2 (.inl k))⟩, fun g' m d n k => x g' m d n ((q g' d n).2 (.inr k)), y⟩
    · obtain ⟨u, x⟩ := (file_one (two := two) hP).2 a
      obtain ⟨s', y⟩ := (file_all hP (s := u)).2 ⟨fun g' m z n k => ((((file_one hP).1 u x).2 g' z n).1 k).elim (b g' m z n) (d g' m z n), e⟩
      exact ⟨s', u, x, y⟩
theorem one_perm {k k' : Pack W} (p : k ~ k') : k'.one = k.one := by
  have : ∀ k : Pack W, k.one = true ↔ ∀ y ∈ k, ∀ z ∈ k, y.2 = z.2 := fun k => by
    cases k with
    | nil => simp [Pack.one]
    | cons a r =>
      simp only [Pack.one, head?_cons, Option.any_some, all_eq_true, beq_iff_eq]
      exact ⟨fun h y u z v => (h y u).symm.trans (h z v), fun h y u => h a (.head _) y u⟩
  rw [Bool.eq_iff_iff, this, this]; simp only [p.mem_iff]
theorem flat_perm {α} {a b : List (List α)} (p : F2 (· ~ ·) a b) : a.flatten ~ b.flatten := by
  induction p with | nil => exact .nil | cons x _ i => exact x.append i
theorem apply_perm (hP : P.Ok) {s s1} {b b' : Blk W} (f : b.flatten ~ b'.flatten) (p : b'.all Pack.one = b.all Pack.one) (e : apply o P (hGap P two R) s b = .ok s1) :
    ∃ s2, apply (reO o l) P (hGap P two R) s b' = .ok s2 := by
  obtain ⟨⟨a1, a2, a3⟩, a4, hs, a5, _⟩ := (apply_iff hP).1 e
  obtain ⟨u, a5, _⟩ := bind_ok.1 a5
  have g : (b.view o P).pairs ~ (b'.view (reO o l) P).pairs := f.flatMap_right _
  obtain ⟨x, y⟩ := (file_all hP).1 ⟨u, a5⟩
  obtain ⟨u', z⟩ := (file_all hP).2 ⟨fun d m => x d (g.symm.subset m), g.pairwise y fun k d n q => k d q.1 ⟨n, q.2⟩⟩
  exact ⟨_, (apply_iff hP).2 ⟨⟨a1, ((f.flatMap_right _).append_right _).length_eq ▸ a2, by rw [p]; exact a3⟩,
    fun y m => a4 y (f.symm.subset m), _, bind_ok.2 ⟨u', z, rfl⟩, rfl⟩⟩
variable (g : Agree Q o.lt l)
include g
theorem sort_re : ∀ {xs : List W}, AllQ Q xs → sortW (reO o l) xs = sortW o xs := by
  have : ∀ x, Q x → ∀ xs : List W, AllQ Q xs → insW (reO o l) x xs = insW o x xs := fun x a xs h => by
    induction xs with
    | nil => rfl
    | cons y r ih => simp only [insW, g y x (h y (.head _)) a, ih fun z m => h z (.tail _ m)]
  intro xs h
  induction xs with
  | nil => rfl
  | cons y r ih =>
    show insW _ y (sortW _ r) = insW _ y (sortW _ r)
    rw [ih fun z m => h z (.tail _ m), this y (h y (.head _)) _ fun z m => h z (.tail _ ((sortW_perm o _).subset m))]
theorem leaves_re {xs : List W} (h : AllQ Q xs) : gapLeaves (reO o l) xs = gapLeaves o xs := by unfold gapLeaves; rw [sort_re g h]; rfl
theorem file_re {xs : List W} (h : AllQ Q xs) : fileRoot (reO o l) P xs = fileRoot o P xs := by unfold fileRoot; rw [leaves_re g h]; krfl
theorem apply_re {s : St W (Win W)} {b : Blk W} (a : AllQ Q ((hGap P two R).doc s.hs).words) (h : DQ Q (dl dPack b)) :
    apply (reO o l) P (hGap P two R) s b = apply o P (hGap P two R) s b := by
  have : (hGap P two R).step (reO o l) s.hs s.n (b.view (reO o l) P) = (hGap P two R).step o s.hs s.n (b.view o P) := by
    show ((b.view o P).pairs.foldlM _ _ >>= _) = ((b.view o P).pairs.foldlM _ _ >>= _)
    cases e : (b.view o P).pairs.foldlM (Win.file P two s.n) s.hs with
    | error => rfl
    | ok u =>
      have := (winQ.1 (fileQ e (blkQ h).2 a)).1
      show Except.ok _ = Except.ok _
      rw [file_re g this.1, file_re g this.2.1]; krfl
  unfold apply; rw [this]; krfl
variable (c : Closed o Q) (hP : P.Ok) (S : Sound o P (hGap P two R))
include c
theorem chk_re (hr x ps) {rs : Rows W} (h : RowsQ Q rs) : gapChk P two (val (reO o l)) hr x ps rs = gapChk P two (val o) hr x ps rs := by
  have : ∀ a : List (W × U) × Cks W U Bool, rs.foldl (fun a r => let y := gapRow P two (val (reO o l)) hr a.1 r; (y.1, a.2 ++ y.2)) a =
      rs.foldl (fun a r => let y := gapRow P two (val o) hr a.1 r; (y.1, a.2 ++ y.2)) a := by
    induction rs with
    | nil => intro; rfl
    | cons r rs ih =>
      intro a; rw [foldl_cons, foldl_cons, ih fun r m => h r (.tail _ m)]; congr 1
      have q : ∀ i, Q (r.ws.getD i (zero o)) := fun i => by
        rw [getD_eq_getElem?_getD]; cases e : r.ws[i]? with | none => exact c.zero | some y => exact (h r (.head _)).1 y (mem_of_getElem? e)
      have x : ∀ j, Q (nfOf P (val o) (r.ws.getD 2 (zero o)) j) := fun j => c.h3 (q 2) c.zero (c.n _)
      unfold gapRow; dsimp only
      erw [show (val (reO o l)).ltW (r.ws.getD 0 (zero o)) _ = (val o).ltW _ _ from g _ _ (q 0) (x _),
        show (val (reO o l)).ltW _ (r.ws.getD 1 (zero o)) = (val o).ltW _ _ from g _ _ (x _) (q 1)]
      rfl
  unfold gapChk; dsimp only; rw [this]; rfl
theorem R_re (f x) (h : DQ Q (dWit x)) : ChainCircuits.R (reO o l) (emp P) (hGap (emp P) two R) box f x = ChainCircuits.R o (emp P) (hGap (emp P) two R) box f x := by
  cases f <;> cases x <;> try rfl
  rename_i x ls w
  have : ∀ x, V (val (reO o l)) (emp P) (hGap (emp P) two R) x w = V (val o) (emp P) (hGap (emp P) two R) x w := fun x => by
    unfold V; erw [show (hGap (emp P) two R).chk (val (reO o l)) _ _ _ _ = _ from chk_re g c _ _ _ (dq_vw.1 (dq_tup.1 h _ (.tail _ (.head _)))).2.2.2]; rfl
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
          have k := gapsQ c z; generalize gaps o _ = gs at k
          induction gs with
          | nil => rfl
          | cons x r ih =>
            rw [findIdx?_cons, findIdx?_cons, ih fun y m => k y (.tail _ m)]
            simp only [inGap, g _ _ (k x (.head _)).1 (z _ q), g _ _ (z _ q) (k x (.head _)).2]; rfl
        obtain ⟨j, a1, a⟩ := bind_some a; obtain ⟨u, a2, _⟩ := bind_some a
        unfold gapRead; dsimp only; rw [sort_re g z]; erw [y, a1]
        show Option.isSome ((gaps o _)[j]? >>= _) = true
        rw [a2]; rfl
      · exact gapRead_some (reO o l) P two ho _ _ q
  exact ⟨_, (gapBuild_iff _ P two).2 ⟨rs', e2, by rw [n, ← mapM_length e1]; exact le, rfl⟩⟩
include hP S
theorem stateQ {ch : List (Blk W)} (h : ∀ b ∈ ch, DQ Q (dl dPack b)) : AllQ Q ((hGap P two R).doc (arch o P (hGap P two R) ch).st.hs).words :=
  (hGap_pub two R).state c (archOk hP S ch).spec.run (archQ h).2
theorem arch_re : ∀ {ch : List (Blk W)}, (∀ b ∈ ch, DQ Q (dl dPack b)) → arch (reO o l) P (hGap P two R) ch = arch o P (hGap P two R) ch
  | [], _ => by krfl
  | b :: ch, h => by
    show Arch.push _ P _ (arch (reO o l) P _ ch) b = Arch.push _ P _ (arch o P _ ch) b
    rw [arch_re fun b m => h b (.tail _ m)]; unfold Arch.push
    rw [apply_re g (stateQ g c hP S fun b m => h b (.tail _ m)) (h b (.head _))]; krfl
end DevicePrivacy.LedgerRules.Criterion.TwoOrders
