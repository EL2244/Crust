import LedgerRules.GateAlgebraLemmas
import LedgerRules.AppendOnlyTree
import LedgerRules.SafeBase
/-! Number words, 64-bit sums, paths under NC. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits
variable {W : Type}

/-- the one law asked of Ops: number words below 2^256 are distinct -/
def NumInj (o : Ops W) : Prop := ∀ a b : Nat, a < 2 ^ 256 → b < 2 ^ 256 → o.num a = o.num b → a = b

theorem limbs_lt (a b c d : UInt64) : limbs a b c d < 2 ^ 256 := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  unfold limbs; omega
theorem limbs_inj {a b c d a' b' c' d' : UInt64} (h : limbs a b c d = limbs a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  have := a'.toNat_lt; have := b'.toNat_lt; have := c'.toNat_lt; have := d'.toNat_lt
  unfold limbs at h
  refine ⟨UInt64.toNat_inj.1 ?_, UInt64.toNat_inj.1 ?_, UInt64.toNat_inj.1 ?_, UInt64.toNat_inj.1 ?_⟩ <;> omega
variable {o : Ops W}
theorem NumInj.pk (h : NumInj o) {a b c d a' b' c' d' : UInt64} (e : (val o).pk a b c d = (val o).pk a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := limbs_inj (h _ _ (limbs_lt ..) (limbs_lt ..) e)
theorem NumInj.n2 (h : NumInj o) {a b a' b' : UInt64} (e : (val o).n2 a b = (val o).n2 a' b') : a = a' ∧ b = b' :=
  let x := h.pk e; ⟨x.1, x.2.1⟩
theorem NumInj.n (h : NumInj o) {a a' : UInt64} (e : (val o).n a = (val o).n a') : a = a' := (h.n2 e).1

/-- node function of the tree with tag t -/
def nd (o : Ops W) (t : Nat) (a b : W) : W := o.H t [a, b]
def ndC (t : Nat) (l : List (W × W)) : List (Call W) := l.map fun p => (t, [p.1, p.2])
theorem climb_val (t : Nat) (x : W) (p : List (Bool × W)) : (val o).climb t x p = AppendTrees.climb (nd o t) x p := by
  unfold Alg.climb AppendTrees.climb
  congr 1; funext c s; cases h : s.1 <;> simp [val, AppendTrees.step, nd, h]
def climbC (o : Ops W) (t : Nat) (x : W) (p : List (Bool × W)) : List (Call W) := ndC t (AppendTrees.calls (nd o t) x p)
def treeC (o : Ops W) (z : W) (t d : Nat) (xs : List W) : List (Call W) := ndC t (AppendTrees.tcalls (nd o t) z d xs)
theorem ofBits_idx (p : List (Bool × W)) : ofBits (p.map (·.1)) = AppendTrees.idx p := by
  induction p with
  | nil => rfl
  | cons s r ih => simp only [ofBits, List.map_cons, List.foldr_cons, AppendTrees.idx] at *; omega
theorem idx_drop (p : List (Bool × W)) (k : Nat) : AppendTrees.idx (p.drop k) = AppendTrees.idx p / 2 ^ k := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => cases p with
    | nil => simp [AppendTrees.idx]
    | cons s r =>
      rw [List.drop_succ_cons, ih, AppendTrees.idx, Nat.pow_succ, Nat.mul_comm (2 ^ k), ← Nat.div_div_eq_div_mul]
      congr 1; cases s.1 <;> simp <;> omega

variable {z : W} {D : List (Call W)}
theorem NC.climb (h : NC o.H z D) {t d xs x} {p : List (Bool × W)} (a : climbC o t x p ⊆ D) (b : treeC o z t d xs ⊆ D)
    (l : p.length = d) (e : AppendTrees.climb (nd o t) x p = AppendTrees.root (nd o t) z d xs) : x = xs.getD (AppendTrees.idx p) z := by
  rcases AppendTrees.climb_sound _ _ d xs x p l e with c | ⟨q, hq, c | ⟨r, hr, n, c⟩⟩
  · exact c.1
  · exact (h.ne (a (List.mem_map_of_mem hq)) c).elim
  · have := (h.args (a (List.mem_map_of_mem hq)) (b (List.mem_map_of_mem hr)) c).2
    simp only [List.cons.injEq, and_true] at this
    exact (n (Prod.ext this.1 this.2)).elim
theorem calls_append (f : W → W → W) (x : W) (p q : List (Bool × W)) :
    AppendTrees.calls f x (p ++ q) = AppendTrees.calls f x p ++ AppendTrees.calls f (AppendTrees.climb f x p) q := by
  induction p generalizing x with
  | nil => rfl
  | cons s r ih => simp only [List.cons_append, AppendTrees.calls, ih]; rfl
theorem tcalls_nil (f : W → W → W) (z : W) (d : Nat) : AppendTrees.tcalls f z d [] = [] := by
  induction d with
  | zero => rfl
  | succ d ih => simpa [AppendTrees.tcalls, AppendTrees.pairs, AppendTrees.up] using ih
/-- the last call of each level: what one more leaf changes -/
def edge (f : W → W → W) (z : W) : Nat → List W → List (W × W)
  | 0, _ => []
  | d + 1, xs => (AppendTrees.pairs z xs).getLast?.toList ++ edge f z d (AppendTrees.up f z xs)
theorem up_pairs (f : W → W → W) (z : W) (xs) : AppendTrees.up f z xs = (AppendTrees.pairs z xs).map fun p => f p.1 p.2 := by
  fun_induction AppendTrees.pairs z xs <;> simp_all [AppendTrees.up]
theorem pairs_pre (z : W) (xs ys : List W) (h : xs.dropLast <+: ys) : (AppendTrees.pairs z xs).dropLast <+: AppendTrees.pairs z ys := by
  fun_induction AppendTrees.pairs z xs generalizing ys with
  | case1 => simp
  | case2 => simp
  | case3 a b r ih => match r, ih, h with
    | [], _, _ => simp [AppendTrees.pairs]
    | c :: r, ih, ⟨t, h⟩ =>
      subst h
      have : AppendTrees.pairs z (c :: r) ≠ [] := by cases r <;> simp [AppendTrees.pairs]
      simpa [List.dropLast_cons_of_ne_nil this, AppendTrees.pairs] using ih _ (List.prefix_append _ t)
theorem tcalls_edge (f : W → W → W) (z : W) (d xs ys) (h : xs.dropLast <+: ys) :
    AppendTrees.tcalls f z d xs ⊆ AppendTrees.tcalls f z d ys ++ edge f z d xs := by
  induction d generalizing xs ys with
  | zero => simp [AppendTrees.tcalls]
  | succ d ih =>
    have p := pairs_pre z xs ys h
    have q := ih (AppendTrees.up f z xs) (AppendTrees.up f z ys) (by rw [up_pairs, up_pairs, ← List.map_dropLast]; exact p.map _)
    intro a m
    simp only [AppendTrees.tcalls, edge, List.mem_append] at m ⊢
    rcases m with m | m
    · rw [← List.dropLast_concat_getLast (List.ne_nil_of_mem m), List.mem_append, List.mem_singleton] at m
      exact m.imp (fun m => .inl (p.subset m)) fun m => .inl (by rw [m]; exact Option.mem_toList.2 (List.getLast?_eq_some_getLast _))
    · exact (List.mem_append.1 (q m)).imp .inr .inr
theorem tcalls_take (f : W → W → W) (z : W) (d) (xs : List W) (n) :
    AppendTrees.tcalls f z d (xs.take n) ⊆ (List.range (n + 1)).flatMap fun i => edge f z d (xs.take i) := by
  induction n with
  | zero => simp [tcalls_nil]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine (tcalls_edge f z d _ (xs.take n) ?_).trans (List.append_subset.2
      ⟨ih.trans (List.subset_append_left ..), List.subset_append_right ..⟩)
    rw [List.dropLast_eq_take, List.take_take]; exact List.take_prefix_take_left (by simp; omega)
theorem pairs_inj (z : W) (xs ys : List W) (l : xs.length = ys.length) (e : AppendTrees.pairs z xs = AppendTrees.pairs z ys) : xs = ys := by
  fun_induction AppendTrees.pairs z xs generalizing ys with
  | case1 => exact (List.eq_nil_of_length_eq_zero l.symm).symm
  | case2 a => match ys, l with | [b], _ => simpa [AppendTrees.pairs] using e
  | case3 a b r ih => match ys, l with
    | c :: d :: s, l => simp only [AppendTrees.pairs, List.cons.injEq, Prod.mk.injEq] at e; rw [e.1.1, e.1.2, ih s (by simpa using l) e.2]
theorem NC.map (h : NC o.H z D) {α} {t} {f : α → List W} (i : ∀ a b, f a = f b → a = b) {l m : List α} (a : l.map (t, f ·) ⊆ D)
    (b : m.map (t, f ·) ⊆ D) (e : l.map (o.H t <| f ·) = m.map (o.H t <| f ·)) : l = m := by
  induction l generalizing m with
  | nil => simpa using e
  | cons x l ih => match m, e with
    | y :: m, e =>
      simp only [List.map_cons, List.cons_subset, List.cons.injEq] at a b e
      rw [i _ _ (h.args a.1 b.1 e.1).2, ih a.2 b.2 e.2]
/-- a root fixes a list of known length -/
theorem NC.root (h : NC o.H z D) {t d xs ys} (a : treeC o z t d xs ⊆ D) (b : treeC o z t d ys ⊆ D) (l : xs.length = ys.length)
    (s : xs.length ≤ 2 ^ d) (e : AppendTrees.root (nd o t) z d xs = AppendTrees.root (nd o t) z d ys) : xs = ys := by
  induction d generalizing xs ys with
  | zero => match xs, ys, l, s with
    | [], [], _, _ => rfl
    | [x], [y], _, _ => exact congrArg (fun a => [a]) e
  | succ d ih =>
    simp only [treeC, AppendTrees.tcalls, ndC, List.map_append, List.append_subset] at a b
    rw [AppendTrees.root_up, AppendTrees.root_up] at e
    have := ih a.2 b.2 (by simp [l]) (by simp; omega) e
    rw [up_pairs, up_pairs] at this
    exact pairs_inj z _ _ l (h.map (f := fun p : W × W => [p.1, p.2]) (fun a b e => by simpa [Prod.ext_iff] using e) a.1 b.1 this)
theorem edge_len (f : W → W → W) (z : W) (d xs) : (edge f z d xs).length ≤ d := by
  induction d generalizing xs with
  | zero => simp [edge]
  | succ d ih => have := ih (AppendTrees.up f z xs); have := Option.length_toList_le (o := (AppendTrees.pairs z xs).getLast?); simp only [edge, List.length_append]; omega
theorem tcalls_len (f : W → W → W) (z : W) (d xs) : (AppendTrees.tcalls f z d xs).length ≤ xs.length + d := by
  induction d generalizing xs with
  | zero => simp [AppendTrees.tcalls]
  | succ d ih =>
    have a := ih (AppendTrees.up f z xs); have b := congrArg List.length (up_pairs f z xs)
    simp only [AppendTrees.tcalls, List.length_append, List.length_map, AppendTrees.up_length] at *; omega
theorem calls_len (f : W → W → W) (x p) : (AppendTrees.calls f x p).length = p.length := by
  induction p generalizing x <;> simp_all [AppendTrees.calls]
def tree2C (o : Ops W) (z : W) (t dH dI : Nat) (bs : List (List W)) : List (Call W) :=
  bs.flatMap (treeC o z t dI) ++ treeC o z t dH (bs.map (AppendTrees.root (nd o t) z dI))
/-- a non-zero word that climbs to the two-tier root is a leaf of the block named by the upper bits -/
theorem NC.climb2 (h : NC o.H z D) {t dH dI bs x} {p : List (Bool × W)} (a : climbC o t x p ⊆ D)
    (b : tree2C o z t dH dI bs ⊆ D) (l : p.length = dI + dH) (nz : x ≠ z)
    (e : AppendTrees.climb (nd o t) x p = AppendTrees.root2 (nd o t) z dH dI bs) :
    ∃ ls, bs[AppendTrees.idx (p.drop dI)]? = some ls ∧ x ∈ ls := by
  rw [← List.take_append_drop dI p] at a e
  simp only [climbC, calls_append, ndC, List.map_append, List.append_subset] at a
  rw [AppendTrees.climb_append] at e
  have e1 := h.climb a.2 (fun _ m => b (List.mem_append_right _ m)) (by simp [l]) e
  have lo : ∀ ls, treeC o z t dI ls ⊆ D → AppendTrees.climb (nd o t) x (p.take dI) = AppendTrees.root (nd o t) z dI ls → x ∈ ls := by
    intro ls s e
    have := h.climb a.1 s (by simp [l]) e
    rw [List.getD_eq_getElem?_getD] at this
    cases q : ls[AppendTrees.idx (p.take dI)]? with
    | none => simp [q] at this; exact (nz this).elim
    | some y => simp [q] at this; exact this ▸ List.mem_of_getElem? q
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at e1
  cases q : bs[AppendTrees.idx (p.drop dI)]? with
  | none =>
    have := lo [] (by simp [treeC, tcalls_nil, ndC]) (by simpa [q] using e1)
    cases this
  | some ls =>
    exact ⟨ls, rfl, lo ls (fun _ m => b (List.mem_append_left _ (List.mem_flatMap.2 ⟨ls, List.mem_of_getElem? q, m⟩)))
      (by simpa [q] using e1)⟩
end LedgerRules.Safe
