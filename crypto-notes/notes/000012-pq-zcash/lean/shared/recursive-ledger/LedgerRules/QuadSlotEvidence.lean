import LedgerRules.QuadHistorySlot
import LedgerRules.LiveLaw
/-! hQuad, the evidence half, over any files. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open Safe PrunedWindows
variable {W : Type} [DecidableEq W] (o : Ops W) {P : Par} (two cv : Bool) (d m : Nat)

theorem ok_appQ (l l' : Cks W U Bool) : P.ok (l ++ l') = (P.ok l && P.ok l') := by simp [Par.ok]
def tagQuad (l : Nat) : Nat := if l = 0 then DomainTagNumber.leaf else DomainTagNumber.quad
def linkC (c : W) (w lo : U) (R : List W) (f : U := 0) : Call W := (DomainTagNumber.record, c :: (val o).pk w lo f 0 :: R)
/-- calls of the rows -/
def rowCQuad (r : Row W U Bool) : List (Call W) :=
  linkC o (r.w (val o) 0) (r.n (val o) 1) (r.n (val o) 0) (r.q (val o) (d+1)) (r.n (val o) 2) ::
    (List.range (d+1)).map fun l => (tagQuad l, r.q (val o) l)
def rowsC (rs : Rows W) : List (Call W) := rs.flatMap (rowCQuad o d)
def blkQuad (ks : List W) : Nat → Nat → List W
  | 0, p => four (seqQuad o ks) (3*p)
  | l+1, p => four (nodeQuad o ks l) (4*p)
def treeCQuad (ks : List W) : List (Call W) := (List.range (depQuad ks + 1)).flatMap fun l =>
  ((List.range (ks.length / 3 + 1)).filter fun p => p * 4^l ≤ ks.length / 3).map fun p => (tagQuad l, blkQuad o ks l p)
def filesCQuad (files : Nat → List W) (n : Nat) : List (Call W) := (List.range n).flatMap fun w =>
  linkC o (chQuad o two files (nxt two w)) (.ofNat w) (.ofNat (nxt two w)) (topQuad o (sortW o (files w))) :: treeCQuad o (sortW o (files w))

theorem nodeQuad_eq (ks : List W) (l p) :
    nodeQuad o ks l p = if p * 4^l ≤ ks.length / 3 then o.H (tagQuad l) (blkQuad o ks l p) else zero o := by
  cases l <;> simp [nodeQuad, tagQuad, blkQuad]
structure Row.OkLink (g c : W) (r : Row W U Bool) : Prop where
  link : c = linkQuad (val o) (r.w (val o) 0) (r.n (val o) 1) (r.n (val o) 0) (r.q (val o) (d+1)) (r.n (val o) 2)
  lo : o.lt (r.gap (val o) 0) g = true
  hi : o.lt g (r.gap (val o) 1) = true
  up : ∀ l, l < d + 1 → r.pass (val o) d l = false → o.H (tagQuad l) (r.q (val o) l) = r.pick (val o) l
def Row.Pass (r : Row W U Bool) : Prop := ∀ l, l < d + 1 → r.pass (val o) d l = true → r.q (val o) (l+1) = r.q (val o) l
theorem rowQuad_ok (hP : P.Ok) (c) (r : Row W U Bool) :
    P.ok (rowQuad (val o) P cv d c r) = true ↔
      (r.b (val o) 0 = true → r.OkLink o d (finOf (val o) P cv (r.ka (val o) d) (r.n (val o) 1)) c) ∧ r.Pass o d := by
  have an : ∀ a b, (val o).and a ((val o).not b) = (a && !b) := fun _ _ => rfl
  have im : ∀ (a : Bool) (p : Prop), (a = false ∨ p) = (a = true → p) := fun a p => by cases a <;> simp
  simp only [rowQuad, Par.ok, hP.on, Bool.false_or, List.all_append, List.all_cons, List.all_nil, List.all_flatMap, Chk.ok,
    List.map_cons, List.map_nil, an, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    List.all_eq_true, List.mem_range, im, Row.Pass, Row.q, List.cons.injEq, and_true]
  exact ⟨fun ⟨⟨a, b, c⟩, e⟩ => ⟨fun t => ⟨a t, b t, c t, fun l h s => (e l h).1 ⟨t, s⟩⟩,
      fun l h s => ⟨(e l h).2.1 s, (e l h).2.2.1 s, (e l h).2.2.2.1 s, (e l h).2.2.2.2 s⟩⟩,
    fun ⟨a, e⟩ => ⟨⟨fun t => (a t).link, fun t => (a t).lo, fun t => (a t).hi⟩, fun l h => ⟨fun t => (a t.1).up l h t.2,
      fun s => (e l h s).1, fun s => (e l h s).2.1, fun s => (e l h s).2.2.1, fun s => (e l h s).2.2.2⟩⟩⟩

theorem pick_four {r : Row W U Bool} {l k} {f : Nat → W} (h : r.q (val o) (l+1) = four f k) : ∃ j, r.pick (val o) l = f j := by
  simp only [Row.q, four, List.cons.injEq, and_true, Nat.mul_add] at h
  simp only [Row.pick, h.1, h.2.1, h.2.2.1, h.2.2.2]
  cases r.b (val o) (2*l+4) <;> cases r.b (val o) (2*l+3) <;> exact ⟨_, rfl⟩
/-- whatever the pass bits, the descent from a true inner block ends at a true leaf -/
theorem downQuad {D ks} {r : Row W U Bool} (nc : NC o.H (zero o) D) (c2 : treeCQuad o ks ⊆ D)
    (c1 : ∀ l, l < d + 1 → (tagQuad l, r.q (val o) l) ∈ D) (ps : r.Pass o d)
    (up : ∀ l, l < d + 1 → r.pass (val o) d l = false → o.H (tagQuad l) (r.q (val o) l) = r.pick (val o) l) :
    ∀ l, l ≤ d → ∀ e p, e ≤ depQuad ks → r.q (val o) (l+1) = blkQuad o ks (e+1) p → ∃ p, r.q (val o) 0 = blkQuad o ks 0 p := by
  have key : ∀ l, l ≤ d → ∀ e p, e ≤ depQuad ks → r.q (val o) (l+1) = blkQuad o ks (e+1) p → r.pass (val o) d l = false →
      (l = 0 ↔ e = 0) ∧ ∃ j, r.q (val o) l = blkQuad o ks e j := by
    intro l le e p ee h s
    obtain ⟨j, q⟩ := pick_four o h
    rw [← up l (by omega) s, nodeQuad_eq] at q
    split at q
    · next u =>
      have : j ≤ j * 4^e := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      have := nc.args (c1 l (by omega)) (c2 (List.mem_flatMap.2 ⟨e, List.mem_range.2 (by omega),
        List.mem_map.2 ⟨j, by simp [u]; omega, rfl⟩⟩)) q
      refine ⟨?_, j, this.2⟩
      have := this.1; unfold tagQuad at this
      split at this <;> split at this <;> simp only [DomainTagNumber.leaf, DomainTagNumber.quad] at this <;> omega
    · exact (nc.ne (c1 l (by omega)) q).elim
  intro l
  induction l with
  | zero => intro le e p ee h; obtain ⟨a, j⟩ := key 0 le e p ee h rfl; cases a.1 rfl; exact j
  | succ l ih =>
    intro le e p ee h
    cases s : r.pass (val o) d (l+1)
    · obtain ⟨a, j, q⟩ := key _ le e p ee h s
      obtain ⟨e, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
      exact ih (by omega) e j (by omega) q
    · exact ih (by omega) e p ee (ps _ (by omega) s ▸ h)
theorem seqQuad_excl (ho : Gap.Ord o.lt) {ks : List W} (s : Gap.Sorted o.lt ks) {i g}
    (a : o.lt (seqQuad o ks i) g = true) (b : o.lt g (seqQuad o ks (i+1)) = true) : g ∉ ks := by
  intro m
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
  have s' : ∀ x y (hx : x < ks.length) (hy : y < ks.length), x ≤ y → o.lt ks[y] ks[x] = false := fun x y hx hy le => by
    rcases Nat.lt_or_eq_of_le le with l | rfl
    · exact List.pairwise_iff_getElem.1 s x y hx hy l
    · exact ho.irr _
  rcases Nat.lt_or_ge j i with l | l
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    by_cases q : i < ks.length
    · simp [seqQuad, q, s' j i hj q (by omega)] at a
    · simp [seqQuad, List.getElem?_eq_none (Nat.le_of_not_lt q), List.getElem?_eq_none (show ks.length ≤ i + 1 by omega)] at a b
      simp [ho.asy a] at b
  · have q : i < ks.length := by omega
    simp [seqQuad, q, s' i j q hj l] at b
theorem gap_four {r : Row W U Bool} {k} {f : Nat → W} (h : r.q (val o) 0 = four f k) :
    ∃ j, r.gap (val o) 0 = f j ∧ r.gap (val o) 1 = f (j+1) := by
  simp only [Row.q, four, List.cons.injEq, and_true, Nat.mul_zero, Nat.zero_add] at h
  simp only [Row.gap, Nat.zero_add, Nat.reduceAdd, h.1, h.2.1, h.2.2.1, h.2.2.2]
  cases r.b (val o) 2 <;> cases r.b (val o) 1 <;> exact ⟨_, rfl, rfl⟩
theorem predQuad (w : Nat) : (UInt64.ofNat (w+1)) - 1 = .ofNat w := by simp [UInt64.ofNat_add]
theorem startBits {x : Nat} (h : x < 2^62) :
    (val o).sub (.ofNat x) ((val o).bits [(val o).lt ((val o).cN 0) (.ofNat x)]) = .ofNat (x - 1) := by
  cases x with
  | zero => simp [val, ofBits]
  | succ x =>
    have : (0 : UInt64) < .ofNat (x+1) := by simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; simp; omega
    simp only [val, this, ofBits]; exact predQuad x
theorem lo0_eq {x : Nat} (h : x < 2^62) : lo0 (val o) two (.ofNat x) = .ofNat (x - two.toNat) := by
  cases two
  · rfl
  · exact startBits o h
theorem anyB_eq (l : List Bool) : anyB (val o) l = true ↔ true ∈ l := by
  induction l with
  | nil => simp [anyB, val]
  | cons a l ih => rw [List.mem_cons, ← ih]; cases a <;> simp [anyB, val]
theorem imp_or (a : Bool) (p : Prop) : (a = false ∨ p) = (a = true → p) := by cases a <;> simp
theorem runsQuad_cons (hP : P.Ok) (hr lv pv k) (r : Row W U Bool) (rs) :
    P.ok (runsQuad (val o) P cv d hr lv pv k (r :: rs)) = true ↔ (r.go (val o) d = true → lv = true ∧ r.ka (val o) d = k) ∧
      P.ok (rowQuad (val o) P cv d (if r.go (val o) d then pv else hr) r) = true ∧
      P.ok (runsQuad (val o) P cv d hr (r.b (val o) 0) (r.w (val o) 0) (r.ka (val o) d) rs) = true := by
  rw [runsQuad, ok_appQ, ok_appQ, Bool.and_eq_true, Bool.and_eq_true, and_assoc]
  refine and_congr_left' ?_
  cases r.go (val o) d <;> simp [Par.ok, hP.on, Chk.ok]
def Row.Wid (r : Row W U Bool) : Prop := (r.n (val o) 1).toNat < 2^24 ∧ (r.n (val o) 0).toNat < 2^24 ∧ (r.n (val o) 2).toNat < 2^8
theorem innerQuad_iff (hP : P.Ok) (hr) (ports rs : Rows W) : P.ok (innerQuad (val o) P cv d hr ports rs) = true ↔
    ((∀ r ∈ rs, r.Wid o) ∧ P.ok (runsQuad (val o) P cv d hr false (zero o) (zero o) rs) = true) ∧ ∀ y ∈ ports.zipIdx,
      (y.1.b (val o) 0 = true → ∃ r ∈ rs, r.ex (val o) d y.2 = true) ∧ ∀ r ∈ rs, r.ex (val o) d y.2 = true →
        r.b (val o) 0 = true ∧ r.ka (val o) d = y.1.w (val o) 0 ∧ r.n (val o) 0 = y.1.n (val o) 0 := by
  rw [innerQuad, ok_appQ, ok_appQ, Bool.and_eq_true, Bool.and_eq_true]
  refine and_congr (and_congr_left' ?_) ?_
  · have b : ∀ u v : U, ((val o).lt u ((val o).cN v) = true) = (u.toNat < v.toNat) := fun u v => by simp [val, UInt64.lt_iff_toNat_lt]
    have t : (val o).tt = true := rfl
    simp [Par.ok, hP.on, widQuad, Chk.ok, Row.Wid, b, t]
  simp only [Par.ok, hP.on, Bool.false_or, List.all_flatMap, List.all_cons, List.all_nil, Chk.ok, Bool.and_true, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true, imp_or, anyB_eq, List.mem_map, imp_and]
theorem outerQuad_iff (hP : P.Ok) {x : Nat} (hx : x < 2^62) (ports : Rows W) (ps) : P.ok (outerQuad (val o) two cv (.ofNat x) ports ps) = true ↔
    ∀ p ∈ ps, (owesQuad (x - two.toNat) p.1 = true → ∃ y ∈ ports.zipIdx, p.2.b (val o) y.2 = true) ∧ ∀ y ∈ ports.zipIdx,
      p.2.b (val o) y.2 = true → y.1.b (val o) 0 = true ∧ y.1.w (val o) 0 = kaOf (val o) cv p.1.2.1 ∧
        (y.1.n (val o) 0).toNat ≤ p.1.2.2.toNat := by
  have a : ∀ p : Bool × W × U, (val o).and p.1 ((val o).lt p.2.2 (.ofNat (x - two.toNat))) = owesQuad (x - two.toNat) p := fun p => by
    simp only [val, owesQuad, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show x - two.toNat < 2^64 by omega)]
  have b : ∀ u v : U, ((val o).le u v = true) = (u.toNat ≤ v.toNat) := fun u v => by simp [val, Alg.le, UInt64.le_iff_toNat_le]
  simp only [outerQuad, lo0_eq o two hx, a, b, Par.ok, hP.on, Bool.false_or, List.all_flatMap, List.all_cons, List.all_nil, Chk.ok,
    Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true, imp_or, anyB_eq,
    List.mem_map, imp_and]

/-- key ka is absent from every file of the chain of n0 at or above cursor n -/
def Good (P : Par) (files : Nat → List W) (n0 : Nat) (ka : W) (n : Nat) : Prop :=
  n ≤ n0 ∧ ∀ w, n ≤ w → w < n0 → (two = false ∨ w % 2 = 1 ∨ w + 1 = n0) → finOf (val o) P cv ka (.ofNat w) ∉ files w
theorem readQuad (ho : Gap.Ord o.lt) (hn : NumInj o) {D files n0 n} {r : Row W U Bool} (nc : NC o.H (zero o) D)
    (c2 : filesCQuad o two files n0 ⊆ D) (c1 : rowCQuad o d r ⊆ D) (ps : r.Pass o d) (g : Good o two cv P files n0 (r.ka (val o) d) n)
    (k : r.OkLink o d (finOf (val o) P cv (r.ka (val o) d) (r.n (val o) 1)) (chQuad o two files n)) :
    ∃ n', r.w (val o) 0 = chQuad o two files n' ∧ r.n (val o) 0 = .ofNat n' ∧ Good o two cv P files n0 (r.ka (val o) d) n' := by
  have l := k.link
  cases n with
  | zero => rw [chQuad] at l; exact (nc.ne (c1 (.head _)) l.symm).elim
  | succ n =>
    have c3 := fun y m' => c2 (List.mem_flatMap.2 ⟨n, List.mem_range.2 g.1, (m' : y ∈ _)⟩)
    rw [chQuad] at l
    have l := (nc.args (c3 _ (.head _)) (c1 (.head _)) l).2
    simp only [List.cons.injEq] at l
    have e := Safe.NumInj.pk hn l.2.1
    have g1 := g.1
    refine ⟨_, l.1.symm, e.2.1.symm, by unfold nxt; split <;> omega, fun w a b c => ?_⟩
    by_cases z : w = n
    · subst z
      obtain ⟨p, h⟩ := downQuad o d nc (fun y m' => c3 y (.tail _ m'))
        (fun l h => c1 (.tail _ (List.mem_map.2 ⟨l, List.mem_range.2 h, rfl⟩))) ps k.up d (Nat.le_refl _) _ 0
        (Nat.le_refl _) l.2.2.symm
      obtain ⟨j, g0, g1⟩ := gap_four o h
      exact fun m' => seqQuad_excl o ho (sortW_sorted o ho _) (g0 ▸ k.lo) (g1 ▸ k.hi) ((sortW_perm o _).mem_iff.2 (e.1 ▸ m'))
    · exact g.2 w (by cases two <;> simp [nxt] at a c <;> omega) b c
theorem runsQuad_sound (hP : P.Ok) (ho : Gap.Ord o.lt) (hn : NumInj o) {D files n0} (nc : NC o.H (zero o) D)
    (c2 : filesCQuad o two files n0 ⊆ D) : ∀ (rs : Rows W) lv pv k, rowsC o d rs ⊆ D →
    (lv = true → ∃ n, pv = chQuad o two files n ∧ Good o two cv P files n0 k n) →
    P.ok (runsQuad (val o) P cv d (chQuad o two files n0) lv pv k rs) = true →
    ∀ r ∈ rs, r.b (val o) 0 = true → ∃ n, r.n (val o) 0 = .ofNat n ∧ Good o two cv P files n0 (r.ka (val o) d) n
  | [], _, _, _, _, _, _ => nofun
  | r :: rs, lv, pv, k, c1, i, ok => by
    obtain ⟨a, b, c⟩ := (runsQuad_cons o cv d hP ..).1 ok
    obtain ⟨b1, b2⟩ := (rowQuad_ok o cv d hP ..).1 b
    simp only [rowsC, List.flatMap_cons, List.append_subset] at c1
    have me : r.b (val o) 0 = true → ∃ n', r.w (val o) 0 = chQuad o two files n' ∧ r.n (val o) 0 = .ofNat n' ∧
        Good o two cv P files n0 (r.ka (val o) d) n' := fun t => by
      have b1 := b1 t
      cases g : r.go (val o) d <;> rw [g] at b1
      · exact readQuad o two cv d ho hn nc c2 c1.1 b2 ⟨Nat.le_refl _, fun w p q => by omega⟩ b1
      · obtain ⟨n, rfl, u⟩ := i (a g).1
        exact readQuad o two cv d ho hn nc c2 c1.1 b2 ((a g).2 ▸ u) b1
    exact List.forall_mem_cons.2 ⟨fun t => (me t).imp fun _ h => h.2,
      runsQuad_sound hP ho hn nc c2 rs _ _ _ c1.2 (fun t => (me t).imp fun _ h => ⟨h.1, h.2.2⟩) c⟩
/-- what the child attests: every port in use is clear from its lo -/
theorem innerQuad_sound (hP : P.Ok) (ho : Gap.Ord o.lt) (hn : NumInj o) {D files n0} (nc : NC o.H (zero o) D)
    (c2 : filesCQuad o two files n0 ⊆ D) {ports rs : Rows W} (c1 : rowsC o d rs ⊆ D)
    (ok : P.ok (innerQuad (val o) P cv d (chQuad o two files n0) ports rs) = true) :
    ∀ y ∈ ports.zipIdx, y.1.b (val o) 0 = true → ∃ n, y.1.n (val o) 0 = .ofNat n ∧ Good o two cv P files n0 (y.1.w (val o) 0) n := by
  obtain ⟨a, b⟩ := (innerQuad_iff o cv d hP ..).1 ok
  intro y m t
  obtain ⟨r, mr, e⟩ := (b y m).1 t
  obtain ⟨u, v, w⟩ := (b y m).2 r mr e
  exact v ▸ w ▸ runsQuad_sound o two cv d hP ho hn nc c2 rs false _ _ c1 nofun a.2 r mr u
theorem chkQuad_sound (hP : P.Ok) (ho : Gap.Ord o.lt) (hn : NumInj o) (sp : Split o P cv) {D files mk x} {b : U}
    (nc : NC o.H (zero o) D) (c2 : filesCQuad o two files (x - two.toNat) ⊆ D) (hx : x < 2^62) {ps : Ps W} {rs : Rows W}
    (mem : (true, mk, b) ∈ ps) (len : m + ps.length ≤ rs.length) (c1 : rowsC o d (rs.drop (m + P.C)) ⊆ D)
    (ok : P.ok (chkQuad (val o) P two cv d m (chQuad o two files (x - two.toNat)) (.ofNat x) ps rs) = true) :
    ∀ w, w < x - two.toNat → b.toNat ≤ w → (two = false ∨ w % 2 = 1 ∨ w + 1 = x - two.toNat) → nfAt o P mk w ∉ files w := by
  intro w a e c
  rw [chkQuad, ok_appQ, Bool.and_eq_true, outerQuad_iff o two cv hP hx] at ok
  obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
  have il := (List.getElem?_eq_some_iff.1 hi).1
  have := ok.1 _ (List.mem_of_getElem? (List.getElem?_zip_eq_some (z := (_, _)).2
    ⟨hi, List.getElem?_eq_getElem (by simp; omega)⟩))
  obtain ⟨y, my, t⟩ := this.1 (by simp [owesQuad]; omega)
  obtain ⟨u1, u2, u3⟩ := this.2 y my t
  obtain ⟨n, v1, v2, v3⟩ := innerQuad_sound o two cv d hP ho hn nc c2 c1 ok.2 y my u1
  rw [v1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at u3
  have := v3 w (Nat.le_trans u3 e) a c
  rwa [u2, sp] at this

/-! Completeness. -/
theorem getD_range {α} (f : Nat → α) {n j} (z) (h : j < n) : ((List.range n).map f).getD j z = f j := by
  simp [List.getD_eq_getElem?_getD, h]
theorem mkRowQuad_ok {g c ka w lo go ex ks i} (hi : i ≤ ks.length) (cap : ks.length / 3 < 4^(d+1))
    (a : o.lt (seqQuad o ks i) g = true) (b : o.lt g (seqQuad o ks (i+1)) = true) :
    let r := mkRowQuad o d m c ka w lo go ex ks i
    r.b (val o) 0 = true ∧ r.w (val o) 0 = c ∧ r.OkLink o d g (linkQuad (val o) c w lo (topQuad o ks)) ∧ r.Pass o d := by
  intro r
  have dl : depQuad ks ≤ d := by
    unfold depQuad
    by_cases z : ks.length / 3 = 0
    · simp [z]
    · have := (Nat.log2_lt z).2 (show _ < 2^(2*(d+1)) by rw [Nat.pow_mul]; exact cap); omega
  have dc : ks.length / 3 < 4^(depQuad ks + 1) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (by
      rw [show 4^(depQuad ks + 1) = 2^(2*(depQuad ks + 1)) from (Nat.pow_mul 2 2 _).symm]
      exact Nat.pow_le_pow_right (by omega) (by unfold depQuad; omega))
  have ps : ∀ l, l < d + 1 → r.pass (val o) d l = decide (depQuad ks < l) := fun l h => by
    unfold Row.pass; split
    · next z => simp [z, val]
    · exact (getD_range _ _ (by omega)).trans (by rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp)
  have w0 : r.w (val o) 0 = c := (getD_range _ _ (by omega)).trans (if_neg (by omega))
  have wl : ∀ j, j < 4 → r.w (val o) (j+1) = seqQuad o ks (3*(i/3) + j) := fun j h =>
    (getD_range _ _ (by omega)).trans (by rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl)
  have wn : ∀ l j, l < d + 1 → j < 4 → r.w (val o) (4*l+(5+j)) =
      nodeQuad o ks (min l (depQuad ks)) (4*(i/3/4^(min l (depQuad ks))/4) + j) := fun l j h k =>
    (getD_range _ _ (by omega)).trans (by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (4*l+(5+j)-5)/4 = l by omega, show (4*l+(5+j)-5)%4 = j by omega])
  have b1 : r.b (val o) 1 = (i % 3 == 1) := (getD_range _ _ (by omega)).trans (if_neg (by omega))
  have b2 : r.b (val o) 2 = (i % 3 == 2) := (getD_range _ _ (by omega)).trans (if_neg (by omega))
  have b3 : ∀ l, l < d + 1 → r.b (val o) (2*l+3) = (i/3/4^l % 2 == 1) := fun l h =>
    (getD_range _ _ (by omega)).trans (by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show (2*l+3-3)/2 = l by omega])
  have b4 : ∀ l, l < d + 1 → r.b (val o) (2*l+4) = (i/3/4^l % 4 / 2 == 1) := fun l h =>
    (getD_range _ _ (by omega)).trans (by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show (2*l+4-3)/2 = l by omega])
  have q : ∀ l, l ≤ d + 1 → r.q (val o) l = blkQuad o ks (min l (depQuad ks + 1)) (i/3/4^(min l (depQuad ks + 1))) := fun l h => by
    cases l with
    | zero => simp [Row.q, blkQuad, four, wl 0, wl 1, wl 2, wl 3]
    | succ l =>
      have e : ∀ l, i/3/4^(l+1) = i/3/4^l/4 := fun l => by rw [Nat.pow_succ, Nat.div_div_eq_div_mul (i/3)]
      rw [show min (l+1) (depQuad ks + 1) = min l (depQuad ks) + 1 by omega]
      simp only [Row.q, blkQuad, four, e, ← wn l 1 h (by omega), ← wn l 2 h (by omega), ← wn l 3 h (by omega)]
      exact congrArg (· :: _) (wn l 0 h (by omega))
  have gp : ∀ k, k < 2 → r.gap (val o) k = seqQuad o ks (i + k) := fun k h => by
    simp only [Row.gap, b1, b2, wl k (by omega), wl (k+1) (by omega), wl (k+2) (by omega)]
    have : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases this with e | e | e <;> simp [e, val] <;> congr 1 <;> omega
  refine ⟨(getD_range _ _ (by omega)).trans (if_neg (by omega)), w0, ⟨?_, gp 0 (by omega) ▸ a, gp 1 (by omega) ▸ b, fun l h s => ?_⟩, fun l h s => ?_⟩
  rotate_right
  · rw [ps l h, decide_eq_true_eq] at s
    rw [q _ h, q l (by omega), Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  · rw [w0, q _ (Nat.le_refl _), Nat.min_eq_right (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  · rw [ps l h, decide_eq_false_iff_not] at s
    have m : min l (depQuad ks) = l := by omega
    have := Nat.div_mul_le_self (i/3) (4^l)
    have n := nodeQuad_eq o ks l (i/3/4^l)
    rw [if_pos (by omega)] at n
    rw [q l (by omega), Nat.min_eq_left (by omega), ← n]
    simp only [Row.pick, b3 l h, b4 l h, wn l 0 h (by omega), wn l 1 h (by omega), wn l 2 h (by omega), wn l 3 h (by omega), m]
    generalize i/3/4^l = y
    have : (y % 4 = 0 ∧ y % 2 = 0) ∨ (y % 4 = 1 ∧ y % 2 = 1) ∨ (y % 4 = 2 ∧ y % 2 = 0) ∨ (y % 4 = 3 ∧ y % 2 = 1) := by omega
    rcases this with e | e | e | e <;> simp [e, val] <;> congr 1 <;> omega
abbrev shapeQuad : Nat × Nat × Nat × Nat := (4*d+10, 3, 3*d+6+m, 0)
theorem mkRowQuad_more {c ka w lo go ex ks i} : let r := mkRowQuad o d m c ka w lo go ex ks i
    r.shape = shapeQuad d m ∧ r.ka (val o) d = ka ∧ r.go (val o) d = go ∧ r.n (val o) 0 = lo ∧ r.n (val o) 1 = w ∧
    ∀ j, j < m → r.ex (val o) d j = (ex == some j) :=
  ⟨by simp [mkRowQuad, Row.shape], (getD_range _ _ (by omega)).trans (if_pos rfl),
   (getD_range _ _ (by omega)).trans (by rw [if_pos (by omega), if_pos rfl]), rfl, rfl, fun j h =>
   (getD_range _ _ (by omega)).trans (by rw [if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel_left])⟩
theorem idleQuad_b (j) : (idleQuad o d m).b (val o) j = false := by
  simp only [idleQuad, Row.b, val, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem idleQuad_wid : (idleQuad o d m).Wid o := by simp [Row.Wid, Row.n, idleQuad]
/-- rows that check after any row -/
def Free (P : Par) (hr : W) (rs : Rows W) : Prop := ∀ lv pv k, P.ok (runsQuad (val o) P cv d hr lv pv k rs) = true
theorem idleQuad_free (hP : P.Ok) (hr) : ∀ k, Free o cv d P hr (.replicate k (idleQuad o d m))
  | 0 => fun _ _ _ => rfl
  | k+1 => fun _ _ _ => (runsQuad_cons o cv d hP ..).2 ⟨by simp [Row.go, idleQuad_b], (rowQuad_ok o cv d hP ..).2 ⟨by simp [idleQuad_b],
      fun l _ s => by unfold Row.pass at s; split at s; cases s; simp [idleQuad_b] at s⟩, idleQuad_free hP hr k ..⟩
theorem runQuad_ok (hP : P.Ok) {files : Nat → List W} (cap : ∀ w, (files w).length / 3 < 4^(d+1)) {hr ka b j tl}
    (f : Free o cv d P hr tl) : ∀ n go rs, runQuad o P two cv d m files ka b j go n = some rs →
      (∀ lv pv k, (go = true → lv = true ∧ ka = k) → (if go then pv else hr) = chQuad o two files n →
        P.ok (runsQuad (val o) P cv d hr lv pv k (rs ++ tl)) = true) ∧
      (∀ r ∈ rs, (r.shape = shapeQuad d m ∧ (n ≤ 2^24 → r.Wid o)) ∧ ∀ i, i < m → r.ex (val o) d i = true → i = j ∧ b < n ∧ r.b (val o) 0 = true ∧
        r.ka (val o) d = ka ∧ r.n (val o) 0 = .ofNat (nxt two b)) ∧
      (b < n → j < m → ∃ r ∈ rs, r.ex (val o) d j = true) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro go rs e
    cases n with
    | zero => rw [runQuad] at e; cases e; exact ⟨fun _ _ _ _ _ => f .., nofun, by omega⟩
    | succ w =>
      rw [runQuad] at e
      split at e
      · cases e; exact ⟨fun _ _ _ _ _ => f .., nofun, by omega⟩
      · simp only at e
        split at e
        · next u q =>
          obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 e
          have le : nxt two w ≤ w := by unfold nxt; split <;> omega
          have ⟨i1, i2, i3⟩ := ih _ (by omega) _ t ht
          generalize hx : (if nxt two w ≤ b then some j else none) = ex
          have ⟨r1, r2, r3, r4⟩ := mkRowQuad_ok o d m (c := chQuad o two files (nxt two w)) (ka := ka) (w := .ofNat w)
            (lo := .ofNat (nxt two w)) (go := go) (ex := ex) (List.takeWhile_sublist _).length_le
            (by rw [length_sortW]; exact cap w) q.1 q.2
          have ⟨s1, s2, s3, s4, s5, s6⟩ := mkRowQuad_more o d m (c := chQuad o two files (nxt two w)) (ka := ka) (w := .ofNat w)
            (lo := .ofNat (nxt two w)) (go := go) (ex := ex) (ks := sortW o (files w))
            (i := ((sortW o (files w)).takeWhile (o.lt · (finOf (val o) P cv ka (.ofNat w)))).length)
          refine ⟨fun lv pv k a c => ?_, List.forall_mem_cons.2 ⟨⟨⟨s1, fun z => ⟨by rw [s5, UInt64.toNat_ofNat']; omega,
            by rw [s4, UInt64.toNat_ofNat']; omega, (by decide : (0 : U).toNat < 2^8)⟩⟩, fun i h v => ?_⟩,
            fun r mr => ⟨⟨(i2 r mr).1.1, fun z => (i2 r mr).1.2 (by omega)⟩, fun i h v => ?_⟩⟩,
            fun _ h => ?_⟩
          · rw [List.cons_append, runsQuad_cons o cv d hP, rowQuad_ok o cv d hP, s2, s3, s5, r1, r2, c, chQuad]
            exact ⟨a, ⟨fun _ => r3, r4⟩, i1 _ _ _ (fun _ => ⟨rfl, rfl⟩) rfl⟩
          · rw [s6 i h, ← hx] at v
            split at v
            · next y =>
              have : nxt two w = nxt two b := by cases two <;> simp [nxt] at y ⊢ <;> omega
              exact ⟨(Option.some.inj (eq_of_beq v)).symm, by omega, r1, s2, this ▸ s4⟩
            · cases v
          · have := (i2 r mr).2 i h v; exact ⟨this.1, by omega, this.2.2⟩
          · by_cases y : nxt two w ≤ b
            · exact ⟨_, .head _, by rw [s6 j h, ← hx, if_pos y]; simp⟩
            · exact (i3 (by omega) h).imp fun _ z => ⟨.tail _ z.1, z.2⟩
        · cases e
theorem poolQuad_ok (hP : P.Ok) {files : Nat → List W} (cap : ∀ w, (files w).length / 3 < 4^(d+1)) {n tl}
    (f : Free o cv d P (chQuad o two files n) tl) : ∀ l rs, poolQuad o P two cv d m files n l = some rs →
      Free o cv d P (chQuad o two files n) (rs ++ tl) ∧
      (∀ r ∈ rs, (r.shape = shapeQuad d m ∧ (n ≤ 2^24 → r.Wid o)) ∧ ∀ i, i < m → r.ex (val o) d i = true → ∃ p, (p, i) ∈ l ∧ owesQuad n p = true ∧
        r.b (val o) 0 = true ∧ r.ka (val o) d = kaOf (val o) cv p.2.1 ∧ r.n (val o) 0 = .ofNat (nxt two p.2.2.toNat)) ∧
      ∀ y ∈ l, owesQuad n y.1 = true → y.2 < m → ∃ r ∈ rs, r.ex (val o) d y.2 = true
  | [], rs, e => by cases e; exact ⟨f, nofun, nofun⟩
  | y :: l, rs, e => by
    simp only [poolQuad, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, t, ht, rfl⟩ := e
    have ⟨b1, b2, b3⟩ := poolQuad_ok hP cap f l t ht
    have b2' := fun r mr => And.intro (b2 r mr).1 fun i h v => ((b2 r mr).2 i h v).imp fun p z => And.intro (List.mem_cons_of_mem y z.1) z.2
    cases s : y.1.1 <;> simp only [s, Bool.false_eq_true, ite_false, ite_true] at ha
    · cases ha
      exact ⟨b1, b2', List.forall_mem_cons.2 ⟨fun z => by simp [owesQuad, s] at z, b3⟩⟩
    · have ⟨a1, a2, a3⟩ := runQuad_ok o two cv d m hP cap b1 _ _ _ ha
      refine ⟨fun _ _ _ => List.append_assoc .. ▸ a1 _ _ _ nofun rfl, fun r mr => (List.mem_append.1 mr).elim (fun mr =>
        ⟨(a2 r mr).1, fun i h v => ?_⟩) (b2' r), List.forall_mem_cons.2 ⟨fun z h => ?_, fun z mz u v => ?_⟩⟩
      · obtain ⟨rfl, u, v⟩ := (a2 r mr).2 i h v
        exact ⟨y.1, .head _, by simp [owesQuad, s, u], v⟩
      · exact (a3 (by simpa [owesQuad, s] using z) h).imp fun _ z => ⟨List.mem_append_left _ z.1, z.2⟩
      · exact (b3 z mz u v).imp fun _ z => ⟨List.mem_append_right _ z.1, z.2⟩
theorem buildQuad_ok (hP : P.Ok) {files : Nat → List W} (cap : ∀ w, (files w).length / 3 < 4^(d+1)) {R x} (h24 : x ≤ 2^24)
    {ps : Ps W} (l : ps.length = P.C) (hm : P.C ≤ m) {rows} (e : buildQuad o P two cv d m R files (x - two.toNat) ps = some rows) :
    rows.map Row.shape = (hQuad P two cv d m R).shape ∧
      P.ok (chkQuad (val o) P two cv d m (chQuad o two files (x - two.toNat)) (.ofNat x) ps rows) = true := by
  have hx : x < 2^62 := by omega
  simp only [buildQuad, Option.bind_eq_some_iff] at e
  obtain ⟨rs, hr, e⟩ := e
  split at e
  case isFalse => cases e
  next le =>
  cases e
  generalize hn : x - two.toNat = n at *
  have ⟨a1, a2, a3⟩ := poolQuad_ok o two cv d m hP cap (idleQuad_free o cv d m hP _ (R - rs.length)) _ _ hr
  have l1 : ((List.range m).map (portQuad o two cv n ps)).length = m := by simp
  have pz : ∀ y, y ∈ ((List.range m).map (portQuad o two cv n ps)).zipIdx ↔ y.2 < m ∧ portQuad o two cv n ps y.2 = y.1 := fun y => by
    rw [List.mem_zipIdx_iff_getElem?]; by_cases h : y.2 < m <;> simp [h]
  have pv : ∀ p i, (p, i) ∈ ps.zipIdx → owesQuad n p = true →
      portQuad o two cv n ps i = ⟨[kaOf (val o) cv p.2.1], [.ofNat (nxt two p.2.2.toNat)], [true], []⟩ := fun p i h z => by
    simp [portQuad, List.mem_zipIdx_iff_getElem?.1 h, z]
  have il : ∀ p i, (p, i) ∈ ps.zipIdx → i < m := fun p i h => by
    have := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 h)).1; simp only at this; omega
  refine ⟨?_, ?_⟩
  · simp only [hQuad, List.map_append]
    congr 1
    · exact List.eq_replicate_iff.2 ⟨by simp, fun s ms => by
        simp only [List.mem_map] at ms; obtain ⟨_, ⟨j, _, rfl⟩, rfl⟩ := ms
        unfold portQuad; (repeat' split) <;> rfl⟩
    congr 1
    · exact List.eq_replicate_iff.2 ⟨by simp [l], fun s ms => by
        simp only [List.mem_map] at ms; obtain ⟨_, ⟨j, _, rfl⟩, rfl⟩ := ms; simp [Row.shape]⟩
    · refine List.eq_replicate_iff.2 ⟨by simp; omega, fun s ms => ?_⟩
      rcases List.mem_append.1 ms with ms | ms <;> obtain ⟨r, mr, rfl⟩ := List.mem_map.1 ms
      · exact (a2 r mr).1.1
      · rw [List.eq_of_mem_replicate mr]; simp [idleQuad, Row.shape]
  rw [chkQuad, ok_appQ, Bool.and_eq_true, outerQuad_iff o two cv hP hx, innerQuad_iff o cv d hP, List.take_left' l1, ← List.drop_drop,
    List.drop_left' l1, List.drop_left' (by simp [l]), hn]
  refine ⟨fun p mp => ?_, ⟨fun r mr => (List.mem_append.1 mr).elim (fun mr => (a2 r mr).1.2 (by omega))
    fun mr => List.eq_of_mem_replicate mr ▸ idleQuad_wid o d m, a1 ..⟩, fun y my => ⟨fun t => ?_, fun r mr v => ?_⟩⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem mp
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hi
    have mi : (p.1, i) ∈ ps.zipIdx := List.mem_zipIdx_iff_getElem?.2 h1
    have pb : ∀ j, j < m → p.2.b (val o) j = (owesQuad n p.1 && j == i) := fun j h => by
      rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 h1).1)] at h2
      simp only [List.getElem?_map, List.getElem?_zipIdx, h1, Option.map_some, Option.some.injEq, Nat.zero_add] at h2
      rw [← h2]; exact getD_range _ _ h
    refine ⟨fun z => ⟨(portQuad o two cv n ps i, i), (pz _).2 ⟨il _ _ mi, rfl⟩, by simp [pb i (il _ _ mi), z]⟩, fun y my t => ?_⟩
    obtain ⟨y1, y2⟩ := (pz y).1 my
    rw [pb _ y1, Bool.and_eq_true, beq_iff_eq] at t
    rw [← y2, t.2, pv _ _ mi t.1]
    refine ⟨rfl, rfl, ?_⟩
    show (UInt64.ofNat _).toNat ≤ _
    rw [UInt64.toNat_ofNat']; refine Nat.le_trans (Nat.mod_le ..) ?_
    unfold nxt; split <;> omega
  · obtain ⟨y1, y2⟩ := (pz y).1 my
    rw [← y2] at t; unfold portQuad at t
    split at t
    · next p hp =>
      split at t
      · next z => exact (a3 (p, y.2) (List.mem_zipIdx_iff_getElem?.2 hp) z y1).imp fun _ z => ⟨List.mem_append_left _ z.1, z.2⟩
      · cases t
    · cases t
  · obtain ⟨y1, y2⟩ := (pz y).1 my
    rcases List.mem_append.1 mr with mr | mr
    · obtain ⟨p, mp, z, u⟩ := (a2 r mr).2 _ y1 v
      rw [← y2, pv _ _ mp z]; exact u
    · rw [List.eq_of_mem_replicate mr, Row.ex, idleQuad_b] at v; cases v
theorem seqQuad_find (ho : Gap.Ord o.lt) {g : W} (h1 : o.lt g (oneQuad (val o)) = true) : ∀ (ks : List W) (z : W), g ∉ ks →
    o.lt z g = true → let i := (ks.takeWhile (o.lt · g)).length
    o.lt ((z :: ks).getD i (oneQuad (val o))) g = true ∧ o.lt g (ks.getD i (oneQuad (val o))) = true
  | [], z, _, a => by simp [a, h1]
  | y :: ks, z, n, a => by
    simp only [List.mem_cons, not_or] at n
    cases q : o.lt y g
    · simpa [q, a] using ho.tot _ _ n.1
    · simpa [q] using seqQuad_find ho h1 ks y n.2 q
def cnt (n b : Nat) : Nat := if two then (if b < n then (n+1) / 2 - b / 2 else 0) else n - b
def Fresh (P : Par) (files : Nat → List W) (ka : W) (n : Nat) : Prop := ∀ w, w < n → let g := finOf (val o) P cv ka (.ofNat w)
  g ∉ files w ∧ o.lt (zero o) g = true ∧ o.lt g (oneQuad (val o)) = true
theorem runQuad_some (ho : Gap.Ord o.lt) {files : Nat → List W} {ka b j} : ∀ n go, Fresh o cv P files ka n →
    ∃ rs, runQuad o P two cv d m files ka b j go n = some rs ∧ rs.length = cnt two n b := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro go h
    cases n with
    | zero => exact ⟨[], by rw [runQuad], by cases two <;> simp [cnt]⟩
    | succ w =>
      rw [runQuad]
      split
      · exact ⟨[], rfl, by cases two <;> simp [cnt] <;> omega⟩
      · have le : nxt two w ≤ w := by unfold nxt; split <;> omega
        obtain ⟨t, ht, l⟩ := ih (nxt two w) (by omega) true fun v l => h v (by omega)
        have ⟨b1, b2, b3⟩ := h w (by omega)
        simp only
        rw [if_pos (by exact seqQuad_find o ho b3 _ _ (fun m => b1 ((sortW_perm o _).mem_iff.1 m)) b2), ht]
        exact ⟨_, rfl, by rw [List.length_cons, l]; cases two <;> simp [cnt, nxt] <;> (repeat' split) <;> omega⟩
theorem poolQuad_some (ho : Gap.Ord o.lt) {files : Nat → List W} {x} : ∀ (ps : Ps W) k,
    (∀ p ∈ ps, p.1 = true → Fresh o cv P files (kaOf (val o) cv p.2.1) (x - two.toNat)) →
    ∃ rs, poolQuad o P two cv d m files (x - two.toNat) (ps.zipIdx k) = some rs ∧ rs.length = nReads two x ps
  | [], _, _ => ⟨[], rfl, rfl⟩
  | p :: ps, k, h => by
    obtain ⟨t, ht, l⟩ := poolQuad_some ho ps (k+1) fun q m => h q (.tail _ m)
    cases s : p.1
    · exact ⟨t, by simp [poolQuad, s, ht], by simpa [nReads, s] using l⟩
    · obtain ⟨a, ha, la⟩ := runQuad_some o two cv d m ho (b := p.2.2.toNat) (j := k) _ false (h p (.head _) s)
      refine ⟨a ++ t, by simp [poolQuad, s, ht, ha], ?_⟩
      have : cnt two (x - two.toNat) p.2.2.toNat = (reads two p.2.2.toNat x).length := by
        rw [length_reads]; cases two <;> simp [cnt]; (repeat' split) <;> omega
      simp [nReads, s, la, l, this]
end LedgerRules.ChainCircuits
