import LedgerRules.HistoryLaw
/-! hGap, the evidence half, over any list of closed files: the rows are sound, complete and unique. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open Safe
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (two : Bool)

def hrOf (files : List (List W)) : W := root o DomainTagNumber.hn (P.dH - P.lgE) (files.map (fileRoot o P))
def nfAt (mk : W) (w : Nat) : W := nfOf P (val o) mk (.ofNat w)
abbrev gapShape : Nat × Nat × Nat × Nat := (3, 0, 3 + P.C, P.dF + (P.dH - P.lgE))
/-- calls of the rows, and of the native map -/
def rowC (r : Row W U Bool) : List (Call W) :=
  (DomainTagNumber.gap, [r.ws.getD 0 (zero o), r.ws.getD 1 (zero o)]) ::
    climbCalls o DomainTagNumber.hn (o.H DomainTagNumber.gap [r.ws.getD 0 (zero o), r.ws.getD 1 (zero o)]) r.path
def gapC (rows : Rows W) : List (Call W) := rows.flatMap (rowC o)
def oneC (l : List W) : List (Call W) := tag DomainTagNumber.gap (gaps o (sortW o l)) ++ rootCalls o DomainTagNumber.hn P.dF (gapLeaves o l)
def filesC (files : List (List W)) : List (Call W) :=
  files.flatMap (oneC o P) ++ rootCalls o DomainTagNumber.hn (P.dH - P.lgE) (files.map (fileRoot o P))
/-- the reads asked: position, (key, birth), file -/
def asks (x : Nat) (ps : Ps W) : List (Nat × (W × U) × Nat) :=
  ps.zipIdx.flatMap fun (p, i) => if p.1 then (reads two p.2.2.toNat x).map fun w => (i, p.2, w) else []
def idleRow : Row W U Bool :=
  ⟨[zero o, zero o, zero o], [], .replicate (3 + P.C) false, .replicate (P.dF + (P.dH - P.lgE)) (false, zero o)⟩
def gapBuild (K : Nat) (files : List (List W)) (x : Nat) (ps : Ps W) : Option (Rows W) := do
  let rs ← (asks two x ps).mapM fun (i, p, w) => gapRead o P two files (files.map (fileRoot o P)) i p.1 p.2.toNat w
  guard (rs.length ≤ K)
  pure (rs ++ .replicate (K - rs.length) (idleRow o P))
theorem hGap_build (K vs ps) : (hGap P two K).build o vs ps =
    gapBuild o P two K ((List.range (P.x vs.length - two.toNat)).map (setOf P two vs)) (P.x vs.length) ps := rfl
/-- capacity: the pooled reads fit the K rows -/
def nReads (x : Nat) (ps : Ps W) : Nat := (ps.map fun p => if p.1 then (reads two p.2.2.toNat x).length else 0).sum

/-! Readable form of the checks. -/
abbrev Cur (W : Type) := List (W × U)
def Row.ix (r : Row W U Bool) : Nat := ofBits ((r.path.drop P.dF).map (·.1))
def Row.next (c : Cur W) (r : Row W U Bool) : Cur W :=
  ((r.bs.drop 3).zip c).map fun q => (q.2.1, if q.1 then .ofNat (r.ix P) + 1 else q.2.2)
/-- what an active row shows -/
structure Row.Reads (hr : W) (r : Row W U Bool) : Prop where
  path : (val o).climb DomainTagNumber.hn (o.H DomainTagNumber.gap [r.ws.getD 0 (zero o), r.ws.getD 1 (zero o)]) r.path = hr
  lo : r.bs.getD 0 false = true ∨ o.lt (r.ws.getD 0 (zero o)) (nfAt o P (r.ws.getD 2 (zero o)) (r.ix P)) = true
  hi : r.bs.getD 1 false = true ∨ o.lt (nfAt o P (r.ws.getD 2 (zero o)) (r.ix P)) (r.ws.getD 1 (zero o)) = true
structure Row.Ok (hr : W) (c : Cur W) (r : Row W U Bool) : Prop where
  lo : r.bs.getD 0 false = true → r.ws.getD 0 (zero o) = zero o
  hi : r.bs.getD 1 false = true → r.ws.getD 1 (zero o) = zero o
  on : ∀ q ∈ (r.bs.drop 3).zip c, q.1 = true → r.Reads o P hr ∧ q.2.1 = r.ws.getD 2 (zero o) ∧
    (.ofNat (r.ix P) : U) = if two then q.2.2 + .ofNat (r.bs.getD 2 false).toNat else q.2.2
def RowsOk (hr : W) : Cur W → Rows W → Prop
  | _, [] => True
  | c, r :: rs => r.Ok o P two hr c ∧ RowsOk hr (r.next P c) rs
theorem gap_or {α : Type} (l : List (Bool × α)) (a : Bool) : l.foldl (fun a q => a || q.1) a = (a || l.any (·.1)) := by
  induction l generalizing a with
  | nil => simp
  | cons q r ih => simp [ih, Bool.or_assoc]
theorem gap_ok_append (l l' : Cks W U Bool) : P.ok (l ++ l') = (P.ok l && P.ok l') := by simp [Par.ok]
theorem gapRow_fst (hr c r) : (gapRow P two (val o) hr c r).1 = r.next P c := rfl
theorem gapRow_ok (hP : P.Ok) (hr c r) : P.ok (gapRow P two (val o) hr c r).2 = true ↔ r.Ok o P two hr c := by
  have e : ∀ l : List (Bool × W × U), l.foldl (fun a q => (val o).or a q.1) ((val o).cB false) = l.any (·.1) :=
    fun l => by simpa [val] using gap_or l false
  have b1 : ∀ b : Bool, (val o).bits [b] = .ofNat b.toNat := fun b => by simp [val, ofBits]
  simp only [gapRow, e, b1, Par.ok, hP.on, Bool.false_or, List.all_append, List.all_cons, List.all_nil, List.all_flatMap,
    Chk.ok, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨a, b, c1, d, e1⟩, f⟩
    refine ⟨fun h => b.resolve_left (ne_false_of_eq_true h), fun h => d.resolve_left (ne_false_of_eq_true h), fun q hq h => ?_⟩
    have on : ¬ ((r.bs.drop 3).zip c).any (·.1) = false := by simpa using ⟨_, _, by rw [← h]; exact hq⟩
    exact ⟨⟨a.resolve_left on, Bool.or_eq_true_iff.1 (c1.resolve_left on), Bool.or_eq_true_iff.1 (e1.resolve_left on)⟩,
      (f q hq).1.resolve_left (by simp [h]), (f q hq).2.resolve_left (by simp [h])⟩
  · rintro ⟨a, b, h⟩
    have on : ((r.bs.drop 3).zip c).any (·.1) = false ∨ r.Reads o P hr := by
      cases k : ((r.bs.drop 3).zip c).any (·.1)
      · exact .inl rfl
      · obtain ⟨q, hq, k⟩ := List.any_eq_true.1 k; exact .inr (h q hq k).1
    refine ⟨⟨on.imp id (·.path), ?_, on.imp id fun k => Bool.or_eq_true_iff.2 k.lo, ?_, on.imp id fun k => Bool.or_eq_true_iff.2 k.hi⟩,
      fun q hq => ?_⟩
    · cases k : r.bs.getD 0 false
      · exact .inl k
      · exact .inr (a k)
    · cases k : r.bs.getD 1 false
      · exact .inl k
      · exact .inr (b k)
    · cases k : q.1
      · exact ⟨.inl rfl, .inl rfl⟩
      · exact ⟨.inr (h q hq k).2.1, .inr (h q hq k).2.2⟩
theorem gapFold (hP : P.Ok) (hr) (rs : Rows W) (c : Cur W) (acc : Cks W U Bool) :
    let y := rs.foldl (fun a r => let y := gapRow P two (val o) hr a.1 r; (y.1, a.2 ++ y.2)) (c, acc)
    y.1 = rs.foldl (Row.next P) c ∧ (P.ok y.2 = true ↔ P.ok acc = true ∧ RowsOk o P two hr c rs) := by
  induction rs generalizing c acc with
  | nil => simp [RowsOk]
  | cons r rs ih =>
    have := ih (r.next P c) (acc ++ (gapRow P two (val o) hr c r).2)
    refine ⟨this.1, this.2.trans ?_⟩
    rw [gap_ok_append, Bool.and_eq_true, gapRow_ok o P two hP, and_assoc]; rfl
theorem gapChk_iff (hP : P.Ok) (hr) (x : U) (ps : Ps W) (rs : Rows W) :
    P.ok (gapChk P two (val o) hr x ps rs) = true ↔ RowsOk o P two hr (ps.map (·.2)) rs ∧
      ∀ q ∈ ps.zip (rs.foldl (Row.next P) (ps.map (·.2))), q.1.1 = true → x ≤ if two then q.2.2 + 1 else q.2.2 := by
  have := gapFold o P two hP hr rs (ps.map (·.2)) []
  simp only [gapChk, gap_ok_append, Bool.and_eq_true, this.1, this.2]
  refine and_congr (by simp [Par.ok]) ?_
  simp only [Par.ok, hP.on, List.all_map, List.all_eq_true, Function.comp, Chk.ok, Bool.false_or]
  refine forall_congr' fun q => forall_congr' fun _ => ?_
  cases q.1.1 <;> cases two <;> simp [val, Alg.le, Alg.inc]

/-! Soundness. -/
theorem length_sortW (l : List W) : (sortW o l).length = l.length := (sortW_perm o l).length_eq
theorem at_lt {r : Row W U Bool} (h : r.path.length = P.dF + (P.dH - P.lgE)) : r.ix P < 2 ^ (P.dH - P.lgE) := by
  have := AppendTrees.idx_lt (r.path.drop P.dF)
  rwa [List.length_drop, h, Nat.add_sub_cancel_left, ← ofBits_eq] at this
theorem climbCalls_append (t x) (p q : Path W Bool) :
    climbCalls o t x (p ++ q) = climbCalls o t x p ++ climbCalls o t ((val o).climb t x p) q := by
  simp only [climbCalls, calls_append, tag, List.map_append, climb_eq]
/-- an active row names a closed file, and its two parts are the paths of a gap of that file and of the file -/
theorem Row.Reads.open {D files} {r : Row W U Bool} (nc : NC o.H (zero o) D) (c1 : rowC o r ⊆ D)
    (c2 : filesC o P files ⊆ D) (hl : r.path.length = P.dF + (P.dH - P.lgE)) (h : r.Reads o P (hrOf o P files)) :
    r.ix P < files.length ∧ ∃ j, (gaps o (sortW o (files.getD (r.ix P) [])))[j]? =
      some (r.ws.getD 0 (zero o), r.ws.getD 1 (zero o)) ∧ r.path = pathOf o DomainTagNumber.hn P.dF (gapLeaves o (files.getD (r.ix P) [])) j ++
        pathOf o DomainTagNumber.hn (P.dH - P.lgE) (files.map (fileRoot o P)) (r.ix P) := by
  have e := h.path
  have cg := c1 (.head _)
  have cc := List.Subset.trans (List.subset_cons_self _ _) c1
  generalize r.ws.getD 0 (zero o) = lo at e cg cc ⊢
  generalize r.ws.getD 1 (zero o) = hi at e cg cc ⊢
  rw [← List.take_append_drop P.dF r.path] at e cc
  rw [climb_app] at e; rw [climbCalls_append, List.append_subset] at cc
  have l1 : (r.path.take P.dF).length = P.dF := by simp [hl]
  obtain ⟨u1, u2⟩ := climb_unique o nc cc.2 (List.Subset.trans (List.subset_append_right _ _) c2) (by simp [hl]) e
  have lt : r.ix P < files.length := by
    refine Nat.lt_of_not_le fun ge => nc.ne cg ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map]; exact ge)] at u1
    exact (climb_unique o (xs := []) nc cc.1 (by simp [rootCalls, tag, tcalls_nil]) l1 (by rw [u1, root_eq]; simp)).1
  have mem : files.getD (r.ix P) [] ∈ files := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]; exact List.getElem_mem lt
  have c3 : oneC o P (files.getD (r.ix P) []) ⊆ D := fun _ m =>
    c2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, mem, m⟩))
  rw [oneC, List.append_subset] at c3
  obtain ⟨v1, v2⟩ := climb_unique o nc cc.1 c3.2 l1 (by
    rw [u1]; show (files.map (fileRoot o P)).getD (r.ix P) (zero o) = fileRoot o P _
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt])
  refine ⟨lt, _, ?_, by rw [← v2]; show _ = _ ++ pathOf o DomainTagNumber.hn _ _ (ofBits _); rw [← u2, List.take_append_drop]⟩
  generalize ofBits ((r.path.take P.dF).map (·.1)) = j at v1
  generalize files.getD (r.ix P) [] = l at v1 c3
  rw [gapLeaves, List.getD_eq_getElem?_getD, List.getElem?_map] at v1
  cases k : (gaps o (sortW o l))[j]? with
  | none => rw [k] at v1; exact (nc.ne cg v1).elim
  | some g =>
    rw [k] at v1
    have := (nc.args cg (c3.1 (List.mem_map_of_mem (List.mem_of_getElem? k))) v1).2
    simp only [List.cons.injEq, and_true] at this
    rw [this.1, this.2]
theorem Row.Ok.absent (ho : Gap.Ord o.lt) {D files c} {r : Row W U Bool} (nc : NC o.H (zero o) D) (c1 : rowC o r ⊆ D)
    (c2 : filesC o P files ⊆ D) (nz : ∀ l ∈ files, zero o ∉ l) (hl : r.path.length = P.dF + (P.dH - P.lgE))
    (k : r.Ok o P two (hrOf o P files) c) (h : r.Reads o P (hrOf o P files)) :
    r.ix P < files.length ∧ nfAt o P (r.ws.getD 2 (zero o)) (r.ix P) ∉ files.getD (r.ix P) [] := by
  obtain ⟨lt, j, e, _⟩ := h.open o P nc c1 c2 hl
  have z : zero o ∉ sortW o (files.getD (r.ix P) []) := fun m => nz _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]; exact List.getElem_mem lt) ((sortW_perm o _).mem_iff.1 m)
  rw [gaps_eq] at e
  have ⟨e1, e2⟩ := Gap.gaps_ends e
  refine ⟨lt, fun m => Gap.gaps_sound ho (sortW_sorted o ho _) e ?_ ?_ ((sortW_perm o _).mem_iff.2 m)⟩
  · exact h.lo.elim (fun b => e1.elim (.inl ·.1) fun m => (z (k.lo b ▸ m)).elim) .inr
  · exact h.hi.elim (fun b => e2.elim (.inl ·.1) fun m => (z (k.hi b ▸ m)).elim) .inr
theorem shape_iff {r : Row W U Bool} : r.shape = gapShape P ↔
    r.ws.length = 3 ∧ r.ns.length = 0 ∧ r.bs.length = 3 + P.C ∧ r.path.length = P.dF + (P.dH - P.lgE) := by
  simp [Row.shape, gapShape]
theorem next_length {c : Cur W} {r : Row W U Bool} (h : r.bs.length = 3 + P.C) (hc : c.length = P.C) :
    (r.next P c).length = P.C := by simp [Row.next, h, hc]
theorem gapChk_sound (hP : P.Ok) (ho : Gap.Ord o.lt) {D files rows ps mk} {b : U} {x j : Nat}
    (nc : NC o.H (zero o) D) (c1 : gapC o rows ⊆ D) (c2 : filesC o P files ⊆ D) (nz : ∀ l ∈ files, zero o ∉ l)
    (sh : ∀ r ∈ rows, r.shape = gapShape P) (hl : ps.length = P.C)
    (ok : P.ok (gapChk P two (val o) (hrOf o P files) (.ofNat x) ps rows) = true) (hm : (true, mk, b) ∈ ps)
    (hx : x < 2 ^ 62) (hb : b.toNat ≤ j) (hj : j + two.toNat < x) :
    (j < files.length ∧ nfAt o P mk j ∉ files.getD j []) ∨
      (two = true ∧ j + 1 < files.length ∧ nfAt o P mk (j + 1) ∉ files.getD (j + 1) []) := by
  obtain ⟨ro, cov⟩ := (gapChk_iff o P two hP _ _ _ _).1 ok
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  have d62 : 2 ^ (P.dH - P.lgE) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by have := hP.d; omega)
  refine Classical.byContradiction fun no => ?_
  have key : ∀ c : Cur W, c.length = P.C → RowsOk o P two (hrOf o P files) c rows → ∀ cu, c[i]? = some (mk, cu) →
      cu.toNat ≤ j → ∃ cu', (rows.foldl (Row.next P) c)[i]? = some (mk, cu') ∧ cu'.toNat ≤ j := by
    clear ro cov ok
    induction rows with
    | nil => exact fun c _ _ cu a b => ⟨cu, a, b⟩
    | cons r rs ih =>
      intro c hc ⟨k, ro⟩ cu a le
      have s := (shape_iff P).1 (sh r (.head _))
      have il : i < c.length := (List.getElem?_eq_some_iff.1 a).1
      obtain ⟨sel, hs⟩ : ∃ sel, (r.bs.drop 3)[i]? = some sel := ⟨_, List.getElem?_eq_getElem (by simp [s.2.2.1]; omega)⟩
      have hz : ((r.bs.drop 3).zip c)[i]? = some (sel, mk, cu) := List.getElem?_zip_eq_some.2 ⟨hs, a⟩
      refine ih (fun _ m => c1 (List.mem_append_right _ m)) (fun r m => sh r (.tail _ m)) _ (next_length P s.2.2.1 hc) ro
        (if sel then .ofNat (r.ix P) + 1 else cu) (by simp only [Row.next, List.getElem?_map, hz]; rfl) ?_
      cases sel
      · exact le
      · obtain ⟨rd, e1, e2⟩ := k.on _ (List.mem_of_getElem? hz) rfl
        have ab := k.absent o P two ho nc (fun _ m => c1 (List.mem_append_left _ m)) c2 nz s.2.2.2 rd
        have lt := at_lt P s.2.2.2
        have e2 := congrArg UInt64.toNat e2
        rw [← show mk = _ from e1] at ab
        have bt := (r.bs.getD 2 false).toNat_le
        generalize (r.bs.getD 2 false).toNat = sk at e2 bt
        generalize r.ix P = w at *
        have n1 : w ≠ j := fun e => no (.inl (e ▸ ab))
        have n2 : two = true → w ≠ j + 1 := fun t e => no (.inr ⟨t, e ▸ ab⟩)
        cases two <;> simp [UInt64.toNat_add] at e2 n2 hj ⊢ <;> omega
  obtain ⟨cu, a, le⟩ := key _ (by simpa using hl) ro b (by simp [hi]) hb
  have := cov _ (List.mem_of_getElem? (List.getElem?_zip_eq_some (z := (_, _)).2 ⟨hi, a⟩)) rfl
  cases two <;> simp [UInt64.le_iff_toNat_le, UInt64.toNat_add] at this hj <;> omega

/-! Completeness. -/
theorem mem_reads {b x w} : w ∈ reads two b x ↔ b ≤ w ∧ w + two.toNat < x ∧ (two = false ∨ w % 2 = 1 ∨ w + 2 = x) := by
  cases two <;> simp [reads] <;> omega
theorem length_reads (b x) :
    (reads two b x).length = if two then (if b + 2 ≤ x then x / 2 - b / 2 else 0) else x - b := by
  have : ∀ n, n ≤ x - two.toNat →
      ((List.range n).filter fun w => b ≤ w ∧ (!two ∨ w % 2 = 1 ∨ w + 2 = x)).length =
        if two then (if n ≤ b then 0 else n / 2 - b / 2 + if n + 1 = x ∧ n % 2 = 1 then 1 else 0) else n - b := by
    intro n; induction n with
    | zero => intro _; cases two <;> simp
    | succ n ih =>
      intro h
      rw [List.range_succ, List.filter_append, List.length_append, ih (by omega), List.filter_cons, List.filter_nil]
      clear ih; cases two <;> simp at h ⊢ <;> (repeat' split) <;> simp <;> omega
  rw [reads, this _ (Nat.le_refl _)]
  cases two <;> simp
  (repeat' split) <;> omega
abbrev Ask (W : Type) := Nat × (W × U) × Nat
def skip (b w : Nat) : Bool := two ∧ b < w ∧ w % 2 = 1
def Ask.next (c : Cur W) (a : Ask W) : Cur W := c.set a.1 (a.2.1.1, .ofNat a.2.2 + 1)
def AsksOk : Cur W → List (Ask W) → Prop
  | _, [] => True
  | c, a :: r => (∃ cu : U, c[a.1]? = some (a.2.1.1, cu) ∧
      (.ofNat a.2.2 : U) = if two then cu + .ofNat (skip two a.2.1.2.toNat a.2.2).toNat else cu) ∧ AsksOk (a.next c) r
theorem AsksOk.append {c : Cur W} {l l'} (h : AsksOk two c l) (g : AsksOk two (l.foldl Ask.next c) l') :
    AsksOk two c (l ++ l') := by
  induction l generalizing c with
  | nil => exact g
  | cons a r ih => exact ⟨h.1, ih h.2 g⟩
theorem RowsOk.append {hr : W} {c l l'} (h : RowsOk o P two hr c l) (g : RowsOk o P two hr (l.foldl (Row.next P) c) l') :
    RowsOk o P two hr c (l ++ l') := by
  induction l generalizing c with
  | nil => exact g
  | cons a r ih => exact ⟨h.1, ih h.2 g⟩
/-- the cursor after the reads below n -/
def curAt (b x n : Nat) : Nat := if n ≤ b then b else if two = false ∨ n % 2 = 0 ∨ n + 1 = x then n else n - 1
theorem curAt_read {b x n} (hn : n + 1 ≤ x - two.toNat) (q : b ≤ n ∧ (!two ∨ n % 2 = 1 ∨ n + 2 = x)) :
    curAt two b x (n + 1) = n + 1 ∧ n = curAt two b x n + (skip two b n).toNat := by
  by_cases s : b < n ∧ n % 2 = 1 <;> cases two <;> simp [curAt, skip, s, -not_and] at q hn ⊢ <;>
    (repeat' split) <;> omega
theorem curAt_skip {b x n} (q : ¬ (b ≤ n ∧ (!two ∨ n % 2 = 1 ∨ n + 2 = x))) : curAt two b x (n + 1) = curAt two b x n := by
  cases two <;> simp [curAt] at q ⊢ <;> (repeat' split) <;> omega
theorem asks_one {c : Cur W} {i} {p : W × U} (h : c[i]? = some p) (x n) (hn : n ≤ x - two.toNat) :
    let l := ((List.range n).filter fun w => p.2.toNat ≤ w ∧ (!two ∨ w % 2 = 1 ∨ w + 2 = x)).map fun w => ((i, p, w) : Ask W)
    AsksOk two c l ∧ l.foldl Ask.next c = c.set i (p.1, .ofNat (curAt two p.2.toNat x n)) := by
  obtain ⟨il, e⟩ := List.getElem?_eq_some_iff.1 h
  induction n with
  | zero => simp [AsksOk, curAt, ← e]; exact (List.set_getElem_self il).symm
  | succ n ih =>
    have ⟨a, b⟩ := ih (by omega)
    simp only [List.range_succ, List.filter_append, List.map_append, List.foldl_append, b, List.filter_cons, List.filter_nil]
    by_cases q : p.2.toNat ≤ n ∧ (!two ∨ n % 2 = 1 ∨ n + 2 = x)
    · have ⟨e1, e2⟩ := curAt_read two hn q
      rw [if_pos (decide_eq_true q)]
      refine ⟨a.append two ⟨⟨.ofNat (curAt two p.2.toNat x n), by rw [b]; simp [il], ?_⟩, trivial⟩,
        by simp [Ask.next, e1, UInt64.ofNat_add]⟩
      show UInt64.ofNat n = if two then _ + .ofNat (skip two p.2.toNat n).toNat else _
      rw [← UInt64.ofNat_add, ← e2]
      cases two
      · exact congrArg _ (by simpa [skip] using e2)
      · rfl
    · have e1 := curAt_skip two q
      rw [if_neg (by simpa only [decide_eq_true_eq] using q)]
      exact ⟨by simpa using a, by simp [e1]⟩
def curEnd (x : Nat) (p : Bool × W × U) : W × U :=
  if p.1 then (p.2.1, .ofNat (curAt two p.2.2.toNat x (x - two.toNat))) else p.2
theorem asks_all (x) (ps : Ps W) (pre : Cur W) :
    let l := (ps.zipIdx pre.length).flatMap fun (p, i) =>
      if p.1 then (reads two p.2.2.toNat x).map fun w => ((i, p.2, w) : Ask W) else []
    AsksOk two (pre ++ ps.map (·.2)) l ∧ l.foldl Ask.next (pre ++ ps.map (·.2)) = pre ++ ps.map (curEnd two x) := by
  induction ps generalizing pre with
  | nil => simp [AsksOk]
  | cons p r ih =>
    have ⟨a, b⟩ := ih (pre ++ [curEnd two x p])
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at a b
    simp only [List.zipIdx_cons, List.flatMap_cons, List.map_cons, List.foldl_append]
    cases q : p.1
    · have : curEnd two x p = p.2 := by simp [curEnd, q]
      rw [this] at a b ⊢; exact ⟨a, b⟩
    · have ⟨a1, b1⟩ := asks_one two (c := pre ++ p.2 :: r.map (·.2)) (i := pre.length) (p := p.2) (by simp) x _ (Nat.le_refl _)
      have e : (pre ++ p.2 :: r.map (·.2)).set pre.length (p.2.1, .ofNat (curAt two p.2.2.toNat x (x - two.toNat))) =
          pre ++ curEnd two x p :: r.map (·.2) := by simp [curEnd, q]
      rw [e] at b1
      exact ⟨a1.append two (b1 ▸ a), (congrArg (List.foldl Ask.next · _) b1).trans b⟩
def rowAt (files : List (List W)) (i : Nat) (mk : W) (b w j : Nat) (g : W × W) : Row W U Bool :=
  ⟨[g.1, g.2, mk], [], [g.1 == zero o, g.2 == zero o, skip two b w] ++ (List.range P.C).map (· == i),
    pathOf o DomainTagNumber.hn P.dF (gapLeaves o (files.getD w [])) j ++ pathOf o DomainTagNumber.hn (P.dH - P.lgE) (files.map (fileRoot o P)) w⟩
theorem gapRead_iff {files i mk b w r} : gapRead o P two files (files.map (fileRoot o P)) i mk b w = some r ↔
    ∃ j g, (gaps o (sortW o (files.getD w []))).findIdx? (inGap o (nfAt o P mk w)) = some j ∧
      (gaps o (sortW o (files.getD w [])))[j]? = some g ∧ rowAt o P two files i mk b w j g = r := by
  simp only [gapRead, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
  exact ⟨fun ⟨j, a, g, b, c⟩ => ⟨j, g, a, b, c⟩, fun ⟨j, g, a, b, c⟩ => ⟨j, a, g, b, c⟩⟩
theorem sel_get {c : Cur W} {i k q} (h : (((List.range P.C).map (· == i)).zip c)[k]? = some q) :
    q.1 = (k == i) ∧ c[k]? = some q.2 := by
  obtain ⟨a, b⟩ := List.getElem?_zip_eq_some.1 h
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 a
  exact ⟨by simpa using e.symm, b⟩
theorem gapRead_ok {files c r} {a : Ask W} (hc : files.length ≤ 2 ^ (P.dH - P.lgE)) (hs : ∀ l ∈ files, l.length < 2 ^ P.dF)
    (hl : c.length = P.C) (hw : a.2.2 < files.length) (k : AsksOk two c [a])
    (h : gapRead o P two files (files.map (fileRoot o P)) a.1 a.2.1.1 a.2.1.2.toNat a.2.2 = some r) :
    r.shape = gapShape P ∧ r.Ok o P two (hrOf o P files) c ∧ r.next P c = a.next c := by
  obtain ⟨i, ⟨mk, b⟩, w⟩ := a
  obtain ⟨⟨cu, hi, e⟩, _⟩ := k
  obtain ⟨j, g, f, hg, rfl⟩ := (gapRead_iff o P two).1 h
  simp only at hi e hw f hg
  have ix : (rowAt o P two files i mk b.toNat w j g).ix P = w := by
    simp only [Row.ix, rowAt]; rw [List.drop_left' (pathOf_length ..), bits_pathOf _ _ _ _ _ (by omega)]
  have bs : (rowAt o P two files i mk b.toNat w j g).bs.drop 3 = (List.range P.C).map (· == i) := rfl
  obtain ⟨jl, ig, _⟩ := List.findIdx?_eq_some_iff_getElem.1 f
  rw [(List.getElem?_eq_some_iff.1 hg).2, inGap, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at ig
  have gw : files.getD w [] = files[w] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw]
  refine ⟨by simp [shape_iff, rowAt]; omega, ⟨fun h => eq_of_beq h, fun h => eq_of_beq h, fun q hq t => ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := List.getElem?_of_mem hq
    obtain ⟨s1, s2⟩ := sel_get P hk
    cases (eq_of_beq (s1.symm.trans t) : k = i)
    rw [show q.2 = (mk, cu) from Option.some.inj (s2.symm.trans hi), ix]
    refine ⟨⟨?_, by rw [ix]; exact ig.1, by rw [ix]; exact ig.2⟩, rfl, e⟩
    have l1 : j < 2 ^ P.dF := by
      have := hs _ (List.getElem_mem hw)
      rw [gaps_eq, Gap.length_gaps, length_sortW, gw] at jl; omega
    have a1 := climb_pathOf o DomainTagNumber.hn P.dF (gapLeaves o (files.getD w [])) j (by simpa [gapLeaves] using jl) l1
    have a2 := climb_pathOf o DomainTagNumber.hn (P.dH - P.lgE) (files.map (fileRoot o P)) w (by simpa using hw) (by omega)
    have a3 : (gapLeaves o (files.getD w [])).getD j (zero o) = o.H DomainTagNumber.gap [g.1, g.2] := by
      generalize files.getD w [] = l at hg
      simp [gapLeaves, List.getD_eq_getElem?_getD, hg]
    have a4 : (files.map (fileRoot o P)).getD w (zero o) = fileRoot o P (files.getD w []) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw]
    rw [a3] at a1; rw [a4] at a2
    exact (climb_app ..).trans ((congrArg ((val o).climb DomainTagNumber.hn · _) a1).trans a2)
  · rw [Row.next, bs, ix]
    refine List.ext_getElem (by simp [Ask.next, hl]) fun k k1 k2 => ?_
    obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 hi
    by_cases q : i = k
    · subst q; simp [Ask.next, e]
    · simp [Ask.next, q, Ne.symm q]
theorem reads_ok {files c rs} {l : List (Ask W)} (hc : files.length ≤ 2 ^ (P.dH - P.lgE))
    (hs : ∀ l ∈ files, l.length < 2 ^ P.dF) (hl : c.length = P.C) (hw : ∀ a ∈ l, a.2.2 < files.length) (k : AsksOk two c l)
    (h : l.mapM (fun (i, p, w) => gapRead o P two files (files.map (fileRoot o P)) i p.1 p.2.toNat w) = some rs) :
    (∀ r ∈ rs, r.shape = gapShape P) ∧ RowsOk o P two (hrOf o P files) c rs ∧ rs.foldl (Row.next P) c = l.foldl Ask.next c := by
  induction l generalizing c rs with
  | nil => cases h; simp [RowsOk]
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨r, hr, t, ht, rfl⟩ := h
    have ⟨a1, a2, a3⟩ := gapRead_ok o P two hc hs hl (hw a (.head _)) ⟨k.1, trivial⟩ hr
    have ⟨b1, b2, b3⟩ := ih (by simp [Ask.next, hl]) (fun a m => hw a (.tail _ m)) k.2 ht
    exact ⟨by simpa [a1] using b1, ⟨a2, a3 ▸ b2⟩, by simp [a3, b3]⟩
theorem idle_ok (hr : W) {c : Cur W} (hl : c.length = P.C) (n) :
    RowsOk o P two hr c (.replicate n (idleRow o P)) ∧ (List.replicate n (idleRow o P)).foldl (Row.next P) c = c := by
  have bs : (idleRow o P).bs.drop 3 = .replicate P.C false := by simp [idleRow]
  have nx : (idleRow o P).next P c = c := by
    rw [Row.next, bs]; exact List.ext_getElem (by simp [hl]) fun k _ _ => by simp
  induction n with
  | zero => exact ⟨trivial, rfl⟩
  | succ n ih =>
    refine ⟨⟨⟨fun _ => rfl, fun _ => rfl, fun q hq t => ?_⟩, nx.symm ▸ ih.1⟩, by simp [List.replicate_succ, nx, ih.2]⟩
    rw [bs] at hq
    rw [List.eq_of_mem_replicate (List.of_mem_zip hq).1] at t; cases t
theorem mem_asks {x} {ps : Ps W} {a} (h : a ∈ asks two x ps) : (true, a.2.1) ∈ ps ∧ a.2.2 ∈ reads two a.2.1.2.toNat x := by
  obtain ⟨⟨p, i⟩, m, h⟩ := List.mem_flatMap.1 h
  have m := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 m)
  obtain ⟨s, p⟩ := p
  cases s
  · cases h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h; exact ⟨m, hw⟩
theorem gapBuild_iff {K files x ps rows} : gapBuild o P two K files x ps = some rows ↔
    ∃ rs, (asks two x ps).mapM (fun (i, p, w) => gapRead o P two files (files.map (fileRoot o P)) i p.1 p.2.toNat w) = some rs ∧ rs.length ≤ K ∧
      rs ++ .replicate (K - rs.length) (idleRow o P) = rows := by
  simp only [gapBuild, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
  refine exists_congr fun rs => and_congr_right fun _ => ?_
  by_cases q : rs.length ≤ K <;> simp [guard, q, pure, failure]
theorem gap_build_ok (hP : P.Ok) {K files ps rows} {x : Nat} (hf : files.length = x - two.toNat)
    (hc : files.length ≤ 2 ^ (P.dH - P.lgE)) (hs : ∀ l ∈ files, l.length < 2 ^ P.dF) (hl : ps.length = P.C)
    (hb : ∀ p ∈ ps, p.1 = true → p.2.2.toNat ≤ x + 1) (h : gapBuild o P two K files x ps = some rows) :
    rows.map Row.shape = .replicate K (gapShape P) ∧
      P.ok (gapChk P two (val o) (hrOf o P files) (.ofNat x) ps rows) = true := by
  obtain ⟨rs, hm, le, rfl⟩ := (gapBuild_iff o P two).1 h
  have ⟨a, b⟩ : AsksOk two (ps.map (·.2)) (asks two x ps) ∧
      (asks two x ps).foldl Ask.next (ps.map (·.2)) = ps.map (curEnd two x) := asks_all two x ps []
  have ⟨s, k, e⟩ := reads_ok o P two (c := ps.map Prod.snd) (l := asks two x ps) hc hs (by simpa using hl)
    (fun a m => by have := (mem_reads two).1 (mem_asks two m).2; omega) a hm
  have e : rs.foldl (Row.next P) (ps.map (·.2)) = ps.map (curEnd two x) := e.trans b
  have i := idle_ok o P two (hrOf o P files) (c := ps.map (curEnd two x)) (by simpa using hl) (K - rs.length)
  have d62 : 2 ^ (P.dH - P.lgE) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by have := hP.d; omega)
  refine ⟨List.eq_replicate_iff.2 ⟨by simp; omega, fun y m => ?_⟩,
    (gapChk_iff o P two hP ..).2 ⟨k.append o P two (e ▸ i.1), fun q m t => ?_⟩⟩
  · obtain ⟨r, m', rfl⟩ := List.mem_map.1 m
    rcases List.mem_append.1 m' with m | m
    · exact s r m
    · rw [List.eq_of_mem_replicate m]; simp [shape_iff, idleRow]
  · rw [List.foldl_append, e, i.2] at m
    obtain ⟨k, hk⟩ := List.getElem?_of_mem m
    obtain ⟨k1, k2⟩ := List.getElem?_zip_eq_some.1 hk
    have q2 : q.2 = curEnd two x q.1 := by simpa [k1] using k2.symm
    have := hb _ (List.mem_of_getElem? k1) t
    rw [q2, curEnd, if_pos t]
    clear a b h hm e i m hk k2 q2
    cases two <;> simp [curAt, UInt64.le_iff_toNat_le, UInt64.toNat_add] at hf ⊢ <;> (repeat' split) <;> omega
theorem gap_mapM {α β : Type} (f : α → Option β) (l : List α) (h : ∀ a ∈ l, (f a).isSome = true) :
    ∃ r, l.mapM f = some r ∧ r.length = l.length := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨r, e, n⟩ := ih fun a m => h a (.tail _ m)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (.head _))
    exact ⟨b :: r, by simp [hb, e], by simp [n]⟩
theorem length_asks (x) (ps : Ps W) : (asks two x ps).length = nReads two x ps := by
  unfold asks
  generalize 0 = k
  induction ps generalizing k with
  | nil => rfl
  | cons p r ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, ih]
    cases q : p.1 <;> simp [q, nReads]
/-- an absent word has a row -/
theorem gapRead_some (ho : Gap.Ord o.lt) {files mk w} (i b) (h : nfAt o P mk w ∉ files.getD w []) :
    (gapRead o P two files (files.map (fileRoot o P)) i mk b w).isSome = true := by
  obtain ⟨lo, hi, e, a1, a2⟩ := Gap.gaps_complete ho (zero o) (zero o) (xs := sortW o (files.getD w []))
    fun m => h ((sortW_perm o _).mem_iff.1 m)
  rw [← gaps_eq] at e
  have : ((gaps o (sortW o (files.getD w []))).findIdx? (inGap o (nfAt o P mk w))).isSome = true := by
    rw [List.findIdx?_isSome]
    exact List.any_eq_true.2 ⟨_, List.mem_of_getElem? e, by simpa [inGap] using ⟨a1, a2⟩⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 this
  exact Option.isSome_iff_exists.2 ⟨_, (gapRead_iff o P two).2
    ⟨j, _, hj, List.getElem?_eq_getElem (List.findIdx?_eq_some_iff_getElem.1 hj).1, rfl⟩⟩
theorem gap_build_some (ho : Gap.Ord o.lt) {K files ps} {x : Nat} (cap : nReads two x ps ≤ K)
    (h : ∀ p ∈ ps, p.1 = true → ∀ w ∈ reads two p.2.2.toNat x, nfAt o P p.2.1 w ∉ files.getD w []) :
    (gapBuild o P two K files x ps).isSome = true := by
  obtain ⟨rs, e, n⟩ := gap_mapM (fun ((i, p, w) : Ask W) => gapRead o P two files (files.map (fileRoot o P)) i p.1 p.2.toNat w) (asks two x ps)
    fun a m => gapRead_some o P two ho _ _ (h _ (mem_asks two m).1 rfl _ (mem_asks two m).2)
  exact Option.isSome_iff_exists.2 ⟨_, (gapBuild_iff o P two).2 ⟨rs, e, by rw [n, length_asks]; exact cap, rfl⟩⟩

/-! Uniqueness. The host fixes the reads, the flags and the idle rows; a service gives (lo, hi, path). -/
theorem gaps_find (ho : Gap.Ord o.lt) {lo hi : W} {xs j a b x} (s : Gap.Sorted o.lt xs)
    (h : (Gap.gaps lo xs hi)[j]? = some (a, b)) (ha : j = 0 ∨ o.lt a x = true) (hb : j = xs.length ∨ o.lt x b = true) :
    j = Gap.find o.lt xs x := by
  induction xs generalizing lo j with
  | nil => cases j <;> simp_all [Gap.gaps, Gap.find]
  | cons y r ih =>
    have s := List.pairwise_cons.1 s
    cases j with
    | zero =>
      obtain ⟨rfl, rfl⟩ : lo = a ∧ y = b := by simpa [Gap.gaps] using h
      simp [Gap.find, ho.asy (show o.lt x y = true by simpa using hb)]
    | succ j =>
      have h : (Gap.gaps y r hi)[j]? = some (a, b) := by simpa [Gap.gaps] using h
      have ha : o.lt a x = true := by simpa using ha
      have hy : o.lt y x = true := by
        rcases (Gap.gaps_ends h).1 with ⟨_, e⟩ | m
        · exact e ▸ ha
        · cases q : o.lt y x
          · rw [ho.neg q (s.1 a m)] at ha; cases ha
          · rfl
      simpa [Gap.find, hy] using ih s.2 h (.inr ha) (by simpa using hb)
/-- one gap holds x (repeats in the file are harmless) -/
theorem inGap_unique (ho : Gap.Ord o.lt) {l : List W} (nz : zero o ∉ l) {j g x}
    (h : (gaps o (sortW o l))[j]? = some g) (i : inGap o x g = true) : j = Gap.find o.lt (sortW o l) x := by
  have z : zero o ∉ sortW o l := fun m => nz ((sortW_perm o _).mem_iff.1 m)
  rw [gaps_eq] at h
  have ⟨e1, e2⟩ := Gap.gaps_ends (a := g.1) (b := g.2) h
  simp only [inGap, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at i
  exact gaps_find o ho (sortW_sorted o ho l) h
    (i.1.elim (fun b => e1.elim (.inl ·.1) fun m => (z (b ▸ m)).elim) .inr)
    (i.2.elim (fun b => e2.elim (.inl ·.1) fun m => (z (b ▸ m)).elim) .inr)
/-- Any active row has the words and the path of the honest read of its key and file. -/
theorem row_unique (ho : Gap.Ord o.lt) {D files} {r : Row W U Bool} (nc : NC o.H (zero o) D) (c1 : rowC o r ⊆ D)
    (c2 : filesC o P files ⊆ D) (nz : ∀ l ∈ files, zero o ∉ l) (hl : r.path.length = P.dF + (P.dH - P.lgE))
    (lo : r.bs.getD 0 false = true → r.ws.getD 0 (zero o) = zero o)
    (hi : r.bs.getD 1 false = true → r.ws.getD 1 (zero o) = zero o) (h : r.Reads o P (hrOf o P files)) (i b) :
    gapRead o P two files (files.map (fileRoot o P)) i (r.ws.getD 2 (zero o)) b (r.ix P) =
      some ⟨[r.ws.getD 0 (zero o), r.ws.getD 1 (zero o), r.ws.getD 2 (zero o)], [],
        [r.ws.getD 0 (zero o) == zero o, r.ws.getD 1 (zero o) == zero o, skip two b (r.ix P)] ++
          (List.range P.C).map (· == i), r.path⟩ := by
  obtain ⟨lt, j, e, pe⟩ := h.open o P nc c1 c2 hl
  have z : zero o ∉ files.getD (r.ix P) [] := nz _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]; exact List.getElem_mem lt)
  have ig : inGap o (nfAt o P (r.ws.getD 2 (zero o)) (r.ix P)) (r.ws.getD 0 (zero o), r.ws.getD 1 (zero o)) = true := by
    simp only [inGap, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; exact ⟨h.lo.imp lo id, h.hi.imp hi id⟩
  obtain ⟨j', hj⟩ := Option.isSome_iff_exists.1 (List.findIdx?_isSome.trans
    (List.any_eq_true.2 ⟨_, List.mem_of_getElem? e, ig⟩))
  obtain ⟨jl, ig', _⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
  cases (inGap_unique o ho z e ig).trans (inGap_unique o ho z (List.getElem?_eq_getElem jl) ig').symm
  exact (gapRead_iff o P two).2 ⟨j, _, hj, e, by rw [rowAt, ← pe]⟩
def advRow (adv : Ask W → W × W × Path W Bool) (a : Ask W) : Row W U Bool :=
  ⟨[(adv a).1, (adv a).2.1, a.2.1.1], [], [(adv a).1 == zero o, (adv a).2.1 == zero o, skip two a.2.1.2.toNat a.2.2] ++
    (List.range P.C).map (· == a.1), (adv a).2.2⟩
/-- rows made from any answers to the host's own asks -/
def advBuild (K x : Nat) (ps : Ps W) (adv : Ask W → W × W × Path W Bool) : Rows W :=
  (asks two x ps).map (advRow o P two adv) ++ .replicate (K - nReads two x ps) (idleRow o P)
/-- Hostile answers: the rows fail the check (visible), or they are the honest rows. -/
theorem adv_unique (hP : P.Ok) (ho : Gap.Ord o.lt) {D files K ps adv} {x : Nat} (nc : NC o.H (zero o) D)
    (c1 : gapC o ((asks two x ps).map (advRow o P two adv)) ⊆ D) (c2 : filesC o P files ⊆ D) (nz : ∀ l ∈ files, zero o ∉ l)
    (hl : ps.length = P.C) (hx : x < 2 ^ 62) (sh : (advBuild o P two K x ps adv).map Row.shape = .replicate K (gapShape P))
    (ok : P.ok (gapChk P two (val o) (hrOf o P files) (.ofNat x) ps (advBuild o P two K x ps adv)) = true) :
    gapBuild o P two K files x ps = some (advBuild o P two K x ps adv) := by
  have d62 : 2 ^ (P.dH - P.lgE) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by have := hP.d; omega)
  have key : ∀ (l : List (Ask W)) (c : Cur W) (t), c.length = P.C → AsksOk two c l → (∀ a ∈ l, a.2.2 < x) →
      gapC o (l.map (advRow o P two adv)) ⊆ D → (∀ a ∈ l, (advRow o P two adv a).shape = gapShape P) →
      RowsOk o P two (hrOf o P files) c (l.map (advRow o P two adv) ++ t) →
      l.mapM (fun (i, p, w) => gapRead o P two files (files.map (fileRoot o P)) i p.1 p.2.toNat w) = some (l.map (advRow o P two adv)) := by
    intro l; induction l with
    | nil => intros; rfl
    | cons a l ih =>
      intro c t hc ⟨⟨cu, hi, e⟩, k⟩ hw cc s ⟨ro, rs⟩
      obtain ⟨il, ci⟩ := List.getElem?_eq_some_iff.1 hi
      have pl := ((shape_iff P).1 (s a (.head _))).2.2.2
      have bs : (advRow o P two adv a).bs.drop 3 = (List.range P.C).map (· == a.1) := rfl
      obtain ⟨rd, _, e2⟩ := ro.on (true, a.2.1.1, cu) (List.mem_of_getElem? (i := a.1)
        (List.getElem?_zip_eq_some.2 ⟨by rw [bs]; simp [← hc, il], hi⟩)) rfl
      have ix : (advRow o P two adv a).ix P = a.2.2 := by
        have := congrArg UInt64.toNat (e2.trans e.symm)
        have := at_lt P pl; have := hw a (.head _)
        simp only [UInt64.toNat_ofNat'] at *; omega
      have u := row_unique o P two ho nc (fun _ m => cc (List.mem_append_left _ m)) c2 nz pl ro.lo ro.hi rd a.1 a.2.1.2.toNat
      rw [ix] at u
      have nx : (advRow o P two adv a).next P c = a.next c := by
        rw [Row.next, bs, ix]
        refine List.ext_getElem (by simp [Ask.next, hc]) fun k k1 k2 => ?_
        by_cases q : a.1 = k
        · subst q; simp [Ask.next, ci]
        · simp [Ask.next, q, Ne.symm q]
      have := ih _ t (by simp [Ask.next, hc]) k (fun a m => hw a (.tail _ m)) (fun _ m => cc (List.mem_append_right _ m))
        (fun a m => s a (.tail _ m)) (nx ▸ rs)
      have u : gapRead o P two files (files.map (fileRoot o P)) a.1 a.2.1.1 a.2.1.2.toNat a.2.2 = some (advRow o P two adv a) := u
      rw [List.mapM_cons, this]; simp only [u]; rfl
  have ⟨n, sh⟩ := List.eq_replicate_iff.1 sh
  refine (gapBuild_iff o P two).2 ⟨_, key _ (ps.map Prod.snd) _ (by simpa using hl) (asks_all two x ps []).1
    (fun a m => by have := (mem_reads two).1 (mem_asks two m).2; omega) c1
    (fun a m => sh _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem m))))
    ((gapChk_iff o P two hP ..).1 ok).1, ?_, by rw [List.length_map, length_asks]; rfl⟩
  simp [advBuild] at n ⊢; omega

/-! Capacity, both ways. -/
theorem nReads_le (x) (ps : Ps W) : nReads two x ps ≤ (ps.filter (·.1)).length * if two then x / 2 else x := by
  induction ps with
  | nil => simp [nReads]
  | cons p r ih =>
    have l := length_reads two p.2.2.toNat x
    have : (reads two p.2.2.toNat x).length ≤ if two then x / 2 else x := by
      cases two <;> simp at l ⊢ <;> (repeat' split at l) <;> omega
    cases q : p.1 <;> simp [nReads, q, Nat.add_mul] at ih ⊢ <;> omega
/-- the declared cap is met: up to the cap the reads fit the K rows (nReads_over shows it is the last such index) -/
theorem nReads_cap {K x} {ps : Ps W} (hl : ps.length = P.C) (h : x ≤ (hGap P two K).cap) : nReads two x ps ≤ K := by
  have a : (if two then x / 2 else x) ≤ K / P.C := by cases two <;> simp [hGap] at h ⊢ <;> omega
  exact Nat.le_trans (nReads_le two x ps) (Nat.le_trans
    (Nat.mul_le_mul (hl ▸ List.length_filter_le _ ps) a) (Nat.mul_div_le K P.C))
theorem nReads_over (hP : P.Ok) (K) (mk : W) : K < nReads two ((hGap P two K).cap + 1) (.replicate P.C (true, mk, 0)) := by
  have a : (reads two 0 ((hGap P two K).cap + 1)).length = K / P.C + 1 := by
    rw [length_reads]; cases two <;> simp [hGap]; omega
  simpa [nReads, a] using Nat.lt_mul_div_succ K hP.C.1
theorem gapBuild_cap {K files x ps rows} (h : gapBuild o P two K files x ps = some rows) : nReads two x ps ≤ K := by
  obtain ⟨rs, hm, le, _⟩ := (gapBuild_iff o P two).1 h
  have : ∀ (l : List (Ask W)) rs, l.mapM (fun (i, p, w) => gapRead o P two files (files.map (fileRoot o P)) i p.1 p.2.toNat w) = some rs →
      rs.length = l.length := by
    intro l; induction l with
    | nil => intro rs h; cases h; rfl
    | cons a l ih =>
      intro rs h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨_, _, t, ht, rfl⟩ := h
      simp [ih t ht]
  rwa [this _ _ hm, length_asks] at le
/-- the age limit: whatever the rows and the hash, a note older than this has no evidence -/
theorem gapChk_age (hP : P.Ok) {hr rows ps mk} {b : U} {x : Nat} (sh : ∀ r ∈ rows, r.shape = gapShape P)
    (hl : ps.length = P.C) (ok : P.ok (gapChk P two (val o) hr (.ofNat x) ps rows) = true) (hm : (true, mk, b) ∈ ps)
    (hx : x < 2 ^ 64) : x ≤ b.toNat + (1 + two.toNat) * rows.length + two.toNat := by
  obtain ⟨ro, cov⟩ := (gapChk_iff o P two hP _ _ _ _).1 ok
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  have key : ∀ c : Cur W, c.length = P.C → RowsOk o P two hr c rows → ∀ cu, c[i]? = some (mk, cu) →
      ∃ cu', (rows.foldl (Row.next P) c)[i]? = some (mk, cu') ∧ cu'.toNat ≤ cu.toNat + (1 + two.toNat) * rows.length := by
    clear ro cov ok
    induction rows with
    | nil => exact fun c _ _ cu a => ⟨cu, a, Nat.le_refl _⟩
    | cons r rs ih =>
      intro c hc ⟨k, ro⟩ cu a
      have s := (shape_iff P).1 (sh r (.head _))
      have il : i < c.length := (List.getElem?_eq_some_iff.1 a).1
      obtain ⟨sel, hs⟩ : ∃ sel, (r.bs.drop 3)[i]? = some sel := ⟨_, List.getElem?_eq_getElem (by simp [s.2.2.1]; omega)⟩
      have hz : ((r.bs.drop 3).zip c)[i]? = some (sel, mk, cu) := List.getElem?_zip_eq_some.2 ⟨hs, a⟩
      obtain ⟨cu', e, le⟩ := ih (fun r m => sh r (.tail _ m)) _ (next_length P s.2.2.1 hc) ro
        (if sel then .ofNat (r.ix P) + 1 else cu) (by simp only [Row.next, List.getElem?_map, hz]; rfl)
      refine ⟨cu', e, Nat.le_trans le ?_⟩
      rw [List.length_cons, Nat.mul_succ]
      cases sel
      · simp
      · rw [if_pos rfl, (k.on _ (List.mem_of_getElem? hz) rfl).2.2]
        have bt := (r.bs.getD 2 false).toNat_le
        generalize (r.bs.getD 2 false).toNat = sk at bt
        cases two <;> simp [UInt64.toNat_add] <;> omega
  obtain ⟨cu, a, le⟩ := key _ (by simpa using hl) ro b (by simp [hi])
  have := cov _ (List.mem_of_getElem? (List.getElem?_zip_eq_some (z := (_, _)).2 ⟨hi, a⟩)) rfl
  cases two <;> simp [UInt64.le_iff_toNat_le, UInt64.toNat_add] at this le ⊢ <;> omega
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.gapChk_sound
#print axioms LedgerRules.ChainCircuits.gap_build_ok
#print axioms LedgerRules.ChainCircuits.gap_build_some
#print axioms LedgerRules.ChainCircuits.length_reads
#print axioms LedgerRules.ChainCircuits.row_unique
#print axioms LedgerRules.ChainCircuits.adv_unique
#print axioms LedgerRules.ChainCircuits.gapChk_age
