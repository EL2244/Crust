import LedgerRules.WalletDerivability
import LedgerRules.LiveLaw
/-! Light sync: paths and rows at the tip from items read at an earlier block, one word an epoch since, and recent blocks. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Q : W → Prop}

/-- Leaves come in groups of 2^k. The path of i follows from its path in an older tree that has i's group closed, the roots
    of the later groups below e, and the leaves from group e on. -/
theorem Closed.groups (c : Closed o Q) (t k d e) {xs xs' : List W} {i} (kd : k ≤ d)
    (l' : (i / 2 ^ k + 1) * 2 ^ k ≤ xs'.length) (q : xs'.take ((i / 2 ^ k + 1) * 2 ^ k) = xs.take ((i / 2 ^ k + 1) * 2 ^ k))
    (p : PathQ Q (AppendTrees.path (nd o t) (ChainCircuits.zero o) d xs' i))
    (g : ∀ j, i / 2 ^ k < j → j < e → Q (ChainCircuits.root o t k ((xs.drop (j * 2 ^ k)).take (2 ^ k)))) (r : AllQ Q (xs.drop (e * 2 ^ k))) :
    PathQ Q (AppendTrees.path (nd o t) (ChainCircuits.zero o) d xs i) := by
  induction k generalizing d xs xs' i with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one, Nat.mul_one] at *
    have l : i + 1 ≤ xs.length := by have := congrArg length q; simp at this; omega
    have q : xs'.take i = xs.take i := by simpa [take_take] using congrArg (take i) q
    refine c.right t d ((left_iff t d xs i (by omega)).2 (q ▸ (left_iff t d xs' i (by omega)).1 fun s m _ => p s m)) fun x m => ?_
    obtain ⟨j, lj, rfl⟩ := mem_drop_iff_getElem.1 m
    by_cases a : i + 1 + j < e
    · have := g _ (by omega) a; rwa [drop_eq_getElem_cons (by omega)] at this
    · exact r _ (mem_drop_iff_getElem.2 ⟨i + 1 + j - e, by omega, by simp [show e + (i + 1 + j - e) = i + 1 + j by omega]⟩)
  | succ k ih =>
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have h : ∀ j, j * 2 ^ (k + 1) = 2 * (j * 2 ^ k) := fun j => by rw [Nat.pow_succ', Nat.mul_left_comm]
    have v : i / 2 ^ (k + 1) = i / 2 / 2 ^ k := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
    have u := Nat.lt_div_mul_add (a := i / 2) (Nat.two_pow_pos k)
    simp only [h, v] at *
    rw [AppendTrees.path] at p ⊢
    have s : AppendTrees.sib i < 2 * ((i / 2 / 2 ^ k + 1) * 2 ^ k) := by have := AppendTrees.sib_half i; rw [Nat.add_mul]; omega
    refine forall_mem_cons.2 ⟨by rw [← getD_take _ _ _ _ s, ← q, getD_take _ _ _ _ s]; exact p _ (.head _),
      ih d (by omega) (by simp; omega) (by rw [← AppendTrees.up_take, q, AppendTrees.up_take]) (fun s m => p s (.tail _ m)) (fun j a b => ?_)
        (AppendTrees.up_drop .. ▸ c.up t r)⟩
    have := g j a b
    rwa [root_eq, AppendTrees.root_up, Nat.pow_succ', AppendTrees.up_take, AppendTrees.up_drop, ← root_eq] at this

theorem born_pre {a a' : Arch W (Hs.S W)} {n x} (e : a'.leaves = a.leaves.take n) (m : ∃ l ∈ a'.leaves, x ∈ l) :
    a.leaves.findIdx (·.contains x) = a'.leaves.findIdx (·.contains x) := by
  rw [← take_append_drop n a.leaves, ← e, findIdx_append, if_pos (findIdx_lt_length.2 (by simpa using m))]
variable (o P) in
def epRoot (vs : List (View W)) (j : Nat) : W := root o DomainTagNumber.nd P.lgE (((vs.drop (j * P.E)).take P.E).map (·.root))
theorem epRoot_take {vs : List (View W)} {j n} (h : j < P.x n) : epRoot o P (vs.take n) j = epRoot o P vs j := by
  have := P.x_lo n; have := Nat.mul_le_mul_right P.E h
  rw [epRoot, drop_take, take_take, Nat.min_eq_left (by rw [Nat.succ_mul] at this; omega), epRoot]
/-- the upper path follows from block roots, by epochs -/
theorem ArchOk.follow (c : Closed o Q) (hP : P.Ok) {a a' : Arch W (Hs.S W)} (h : ArchOk o P Hs a) (h' : ArchOk o P Hs a')
    (e : a'.leaves = a.leaves.take a'.views.length) {x p p'} (f' : a'.find o P a'.views.length x = some p') (q : PathQ Q p')
    (b : a'.born P x < P.x a'.views.length) (g : ∀ j, a'.born P x < j → j < P.x a.views.length → Q (epRoot o P a.views j))
    (rc : ∀ l ∈ a.leaves.drop (P.x a.views.length * P.E), AllQ Q l) (f : a.find o P a.views.length x = some p) : PathQ Q p := by
  obtain ⟨i, l1, l2, k, rfl⟩ := h'.find_eq f'
  obtain ⟨_, _, _, rfl, rfl⟩ := h.find_eq f
  rw [born_pre e ((findIdx_lt_length.1 (k ▸ l2)).imp fun _ u => ⟨u.1, contains_iff_mem.1 u.2⟩), k]
  have ln : a.views.length = a.leaves.length := by simpa using congrArg length h.root
  have ln' : a'.views.length = a'.leaves.length := by simpa using congrArg length h'.root
  have lt : i < 2 ^ P.dH := by have := h'.spec.room; have := h'.spec.n; omega
  obtain ⟨q1, q2⟩ := forall_mem_append.1 q
  rw [Arch.born, k] at b g
  have := P.x_lo a'.views.length; have u := Nat.mul_le_mul_right P.E b
  refine forall_mem_append.2 ⟨by rwa [e, getD_eq_getElem?_getD, getElem?_take, if_pos l1, ← getD_eq_getElem?_getD] at q1, ?_⟩
  rw [pathOf_eq _ _ _ _ _ lt, take_of_length_le (by omega)] at q2 ⊢
  refine c.groups _ P.lgE _ (P.x a.views.length) hP.d.1 (by rw [length_map]; exact Nat.le_trans u (by omega)) ?_ q2
    (fun j x y => by have := g j x y; rwa [epRoot, map_take, map_drop, h.root] at this)
    (map_drop ▸ forall_mem_map.2 fun l m => c.root _ _ (rc l m))
  rw [e, map_take, take_take, Nat.min_eq_left (by exact Nat.le_trans u (by omega))]

variable (o) in
/-- the machine's test of an item against the word asked -/
def Hit (l : List W) (x : W) : Prop := ∃ a b r, l = a :: b :: r ∧ (a = x ∧ a ≠ zero o ∨ inGap o x (a, b) = true)
variable (o Hs) in
/-- if index j holds an item for the tag of mk, one such item is known -/
def _root_.LedgerRules.Got (Q : W → Prop) (vs : List (View W)) (mk : W) (j : Nat) : Prop :=
  (∃ l, (j, l) ∈ Hs.store o vs ∧ Hit o l (Hs.Nf (val o) mk (.ofNat j))) →
    ∃ l, (j, l) ∈ Hs.store o vs ∧ Hit o l (Hs.Nf (val o) mk (.ofNat j)) ∧ AllQ Q l
variable (o P Hs) in
/-- what the history slot owes to sync: short items, few reads, and rows made of the items of at most two sessions -/
structure SyncLaw : Prop where
  kept : 2 ≤ Hs.kept ∧ Hs.kept ≤ 3
  len : ∀ {vs s}, Run o P Hs vs s → (∀ y ∈ Hs.store o vs, y.2.length ≤ 4 * P.dH + 14) ∧ ∀ j, (Hs.pub o vs j).length ≤ 11
  asks : ∀ lo hi, (Hs.asks lo hi).length ≤ hi - lo ∧ ∀ j ∈ Hs.asks lo hi, j < hi
  rows : ∀ {Q}, Closed o Q → ∀ {vs s ps rows mk} {b : U} {n}, Run o P Hs vs s → (∀ d ∈ shown (acts vs), d.2 ≠ zero o) →
    Hs.build o vs ps = some rows → (∀ p ∈ ps, p.1 = true → p.2 = (mk, b)) → Q mk →
    (b.toNat < P.x vs.length → n ≤ vs.length ∧ (∀ j ∈ Hs.asks b.toNat (P.x n), Got o Hs Q (vs.take n) mk j) ∧
      (P.x n ≠ P.x vs.length → ∀ j ∈ Hs.asks (P.x n + 2 - Hs.kept) (P.x vs.length), Got o Hs Q vs mk j) ∧
      ∀ j, b.toNat ≤ j → j < P.x vs.length → AllQ Q (Hs.pub o (if j < P.x n then vs.take n else vs) j)) → RowsQ Q rows

variable {two : Bool} {K : Nat}
theorem hGap_store {vs : List (View W)} {w l} : (w, l) ∈ (hGap P two K).store o vs ↔ w < P.x vs.length - two.toNat ∧
    ∃ j g, (gaps o (sortW o (setOf P two vs w)))[j]? = some g ∧ l = g.1 :: g.2 :: (pathOf o DomainTagNumber.hn P.dF (gapLeaves o (setOf P two vs w)) j ++
      pathOf o DomainTagNumber.hn (P.dH - P.lgE) ((filesAt P two vs (P.x vs.length)).map (fileRoot o P)) w).map (·.2) := by
  simp only [hGap, mem_flatMap, mem_map, mem_zipIdx_iff_getElem?, Prod.exists, Prod.mk.injEq, getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, _, ⟨v, e, rfl⟩, a, b, j, g, rfl, rfl⟩
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e
    rw [getElem_range] at g ⊢; exact ⟨by simpa using l, j, a, b, g, rfl⟩
  · rintro ⟨l, j, a, b, g, rfl⟩
    exact ⟨_, w, ⟨w, by simp [l], rfl⟩, a, b, j, g, rfl, rfl⟩
/-- one gap of a file answers a word that lies in a gap -/
theorem hit_unique (ho : Gap.Ord o.lt) {l : List W} (nz : zero o ∉ l) {j j' : Nat} {g g' x} (e : (gaps o (sortW o l))[j]? = some g)
    (i : inGap o x g = true) (e' : (gaps o (sortW o l))[j']? = some g') (t : g'.1 = x ∧ g'.1 ≠ zero o ∨ inGap o x g' = true) : j = j' := by
  refine (inGap_unique o ho nz e i).trans (inGap_unique o ho nz e' (t.resolve_left fun t => ?_)).symm
  have z : zero o ∉ sortW o l := fun m => nz ((sortW_perm o _).mem_iff.1 m)
  rw [gaps_eq] at e e'
  have ⟨e1, e2⟩ := Gap.gaps_ends (a := g.1) (b := g.2) e
  simp only [inGap, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at i
  exact Gap.gaps_sound ho (sortW_sorted o ho _) (a := g.1) (b := g.2) e
    (i.1.elim (fun b => e1.elim (.inl ·.1) fun m => (z (b ▸ m)).elim) .inr)
    (i.2.elim (fun b => e2.elim (.inl ·.1) fun m => (z (b ▸ m)).elim) .inr)
    (t.1 ▸ (Gap.gaps_ends (a := g'.1) (b := g'.2) e').1.resolve_left fun u => t.2 u.2)
theorem got_row (ho : Gap.Ord o.lt) {vs : List (View W)} {mk w j g} (l : w < P.x vs.length - two.toNat) (nz : zero o ∉ setOf P two vs w)
    (e : (gaps o (sortW o (setOf P two vs w)))[j]? = some g) (i : inGap o (nfAt o P mk w) g = true) (h : Got o (hGap P two K) Q vs mk w) :
    (Q g.1 ∧ Q g.2) ∧ PathQ Q (pathOf o DomainTagNumber.hn P.dF (gapLeaves o (setOf P two vs w)) j) ∧
    PathQ Q (pathOf o DomainTagNumber.hn (P.dH - P.lgE) ((filesAt P two vs (P.x vs.length)).map (fileRoot o P)) w) := by
  obtain ⟨_, m, ⟨a, b, r, q, t⟩, k⟩ := h ⟨_, hGap_store.2 ⟨l, j, g, e, rfl⟩, _, _, _, rfl, .inr i⟩
  obtain ⟨_, j', g', e', rfl⟩ := hGap_store.1 m
  cases q
  obtain rfl := hit_unique ho nz e i e' t
  cases e.symm.trans e'
  simp only [AllQ, forall_mem_cons, forall_mem_map, forall_mem_append] at k
  exact ⟨⟨k.1, k.2.1⟩, k.2.2⟩
theorem hGap_sync (hP : P.Ok) (ho : Gap.Ord o.lt) (hl : two = true → P.lag = 0) (hd : P.dI ≤ 3 * P.dH + 10) : SyncLaw o P (hGap P two K) where
  kept := by cases two <;> simp [hGap]
  len _ := ⟨fun y m => by
    obtain ⟨_, _, _, _, e⟩ := hGap_store.1 (show (y.1, y.2) ∈ _ from m)
    have := hP.d.1; rw [e]; simp [Par.dF]; omega, fun j => by simp only [hGap]; split <;> simp⟩
  asks lo hi := ⟨by show (reads two lo hi).length ≤ _; rw [length_reads]; (repeat' split) <;> omega,
    fun j m => by have := ((mem_reads two).1 m).2.1; omega⟩
  rows := fun {Q} c vs s ps rows mk b n r nz e k q H => by
    obtain ⟨rs, e1, _, rfl⟩ := (gapBuild_iff o P two).1 (hGap_build o P two K vs ps ▸ e)
    refine forall_mem_append.2 ⟨fun t m => ?_, fun r m => eq_of_mem_replicate m ▸ idleQ c⟩
    obtain ⟨⟨i, y, w⟩, ma, e2⟩ := mapM_mem e1 t m
    obtain ⟨m1, m2⟩ := mem_asks two ma
    cases k _ m1 rfl
    obtain ⟨j, g, f, e3, rfl⟩ := (gapRead_iff o P two).1 e2
    obtain ⟨w1, w2, w3⟩ := (mem_reads two).1 m2
    dsimp only at w1 w2 w3
    obtain ⟨ln, s1, s2, pb⟩ := H (by omega)
    have iv := PrunedWindows.run_inv o two hP r
    have fl : ((range (P.x vs.length - two.toNat)).map (setOf P two vs)).getD w [] = setOf P two vs w :=
      filesAt_getD two (by simp [filesAt]; omega)
    obtain ⟨_, ig, _⟩ := findIdx?_eq_some_iff_getElem.1 f
    rw [(List.getElem?_eq_some_iff.1 e3).2] at ig
    rw [fl] at e3
    have z : zero o ∉ setOf P two vs w := fun m => nz _ (PrunedWindows.setOf_shown P two m) rfl
    have st : ∀ v, v + two.toNat < P.x n → setOf P two (vs.take n) v = setOf P two vs v := fun v l =>
      PrunedWindows.set_stable two hP iv.fit ln (by have := PrunedWindows.x_shut (P := P) two n; omega)
    have xm := P.x_mono ln
    suffices _ ∧ _ ∧ _ from ⟨by simpa [rowAt, q] using this.1, by rw [rowAt, fl]; exact forall_mem_append.2 this.2⟩
    by_cases a : w + two.toNat < P.x n
    · have lt : (vs.take n).length = n := by simp [ln]
      obtain ⟨g1, g2, g3⟩ := got_row (K := K) ho (by rw [lt]; omega) (st w a ▸ z) (st w a ▸ e3) ig
        (s1 w ((mem_reads two).2 ⟨w1, a, by cases two <;> simp at * <;> omega⟩))
      have lw : w < 2 ^ (P.dH - P.lgE) := by have := PrunedWindows.x_lt hP iv.len; omega
      refine ⟨g1, st w a ▸ g2, ?_⟩
      rw [pathOf_eq _ _ _ _ _ lw] at g3 ⊢
      refine c.groups _ 0 _ (P.x vs.length - two.toNat) (Nat.zero_le _) (by simp [filesAt, lt]; omega) ?_ g3 (fun j x y => ?_)
        (by rw [drop_of_length_le (by simp)]; nofun)
      · simp only [filesAt, lt, ← map_take, take_range, Nat.pow_zero, Nat.div_one, Nat.mul_one]
        rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
        exact congrArg _ (map_congr_left fun v m => st v (by have := mem_range.1 m; omega))
      · have := pb (j + two.toNat) (by omega) (by omega) (fileRoot o P (setOf P two vs j)) (by
          simp only [hGap, Nat.le_add_left, ite_true, Nat.add_sub_cancel, mem_singleton]; split
          · rw [st j ‹_›]
          · rfl)
        rw [Nat.pow_zero, Nat.mul_one, drop_eq_getElem_cons (by simpa using y)]; simpa [root] using this
    · exact got_row (K := K) ho (by omega) z e3 ig
        (s2 (by omega) w ((mem_reads two).2 ⟨by show P.x n + 2 - (2 + two.toNat) ≤ w; omega, w2, w3⟩))
end LedgerRules.ChainCircuits
