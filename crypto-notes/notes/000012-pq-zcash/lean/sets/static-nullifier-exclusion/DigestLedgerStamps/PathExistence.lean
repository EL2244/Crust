import LedgerRules.PrunedValidatorRefines
/-! Path existence: an unfiled nonzero value has a path of at most 85 - c levels under the current root and every kept root of its shard. An update item has a witness once its keys are old enough. path_exists and step_exists assume nothing of the hash. -/
set_option linter.deprecated false
namespace ClearedLeafRows
open TowerField Leaf
variable (P : Cell.Par)
theorem nat_lt (x : Dg) : x.nat < 2 ^ 256 := BitVec.isLt _
theorem nat_inj {x y : Dg} (h : x.nat = y.nat) : x = y := by
  rw [D.nat_eq, D.nat_eq] at h
  have := x.a.isLt; have := x.b.isLt; have := x.c.isLt; have := y.a.isLt; have := y.b.isLt; have := y.c.isLt
  exact D.ext (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega))
theorem top_eq {x y : Dg} (h : ∀ i < 85, digit x i = digit y i) : ∀ i ≤ 85, x.nat >>> (256 - 3 * i) = y.nat >>> (256 - 3 * i) := by
  intro i; induction i with
  | zero => intro _; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (nat_lt x), Nat.div_eq_of_lt (nat_lt y)]
  | succ i ih =>
    intro hi; have a := ih (by omega); have b := h i (by omega)
    simp only [digit, if_pos (show i < 85 by omega)] at b
    rw [show 256 - 3 * i = 253 - 3 * i + 3 by omega, Nat.shiftRight_add, Nat.shiftRight_add] at a
    rw [show 256 - 3 * (i + 1) = 253 - 3 * i by omega]
    generalize x.nat >>> (253 - 3 * i) = p at *; generalize y.nat >>> (253 - 3 * i) = q at *
    simp only [Nat.shiftRight_eq_div_pow] at a; omega
theorem sub_dig {c k L} (s : ∀ x ∈ L, ∀ i < c, digit x i = digit k i) (j) : ∀ x ∈ sub c k L j, ∀ i < c + j, digit x i = digit k i := by
  induction j with
  | zero => exact s
  | succ j ih =>
    intro x m i hi; obtain ⟨a, b⟩ := List.mem_filter.1 m
    by_cases z : i = c + j
    · subst z; simpa using b
    · exact ih x a i (by omega)
theorem sub_nd {c k L} (n : List.Nodup L) (j) : (sub c k L j).Nodup := by
  induction j with
  | zero => exact n
  | succ j ih => exact ih.filter _
theorem sub_small {c k L} (hc : c ≤ 85) (n : List.Nodup L) (s : ∀ x ∈ L, ∀ i < c, digit x i = digit k i) (a : k ∉ L) : (sub c k L (85 - c)).length ≤ 3 := by
  have h : ∀ x ∈ sub c k L (85 - c), x.nat / 2 = k.nat / 2 ∧ x.nat ≠ k.nat := fun x m =>
    ⟨by simpa [Nat.shiftRight_eq_div_pow] using top_eq (fun i hi => sub_dig s _ x m i (by omega)) 85 (Nat.le_refl _), fun e => a (nat_inj e ▸ sub_mem _ _ _ _ _ m)⟩
  have nd := sub_nd (c := c) (k := k) n (85 - c)
  generalize sub c k L (85 - c) = S at *
  rcases S with _ | ⟨x, _ | ⟨y, S⟩⟩
  · simp
  · simp
  · have p := h x (by simp); have q := h y (by simp)
    have : x = y := nat_inj (by omega)
    simp [this] at nd
/-- the path that follows the digits of k down the trie of L -/
theorem honest_path {c k L} (hc : c ≤ 85) (n : List.Nodup L) (s : ∀ x ∈ L, ∀ i < c, digit x i = digit k i) (a : k ∉ L) (z : k ≠ Z) :
    ∃ u, X P c (85 - c) (R P (86 - c) c L) k u ∧
      (∀ j < u.n, 3 < (sub c k L j).length ∧ u.p (c + j) = sibs P (kids P (85 - (c + j)) (c + j) (sub c k L j)) (digit k (c + j))) ∧
      (sub c k L u.n).length ≤ 3 ∧ u.leaf = ((sub c k L u.n).getD 0 Z, (sub c k L u.n).getD 1 Z, (sub c k L u.n).getD 2 Z) := by
  have ex : ∃ j, (sub c k L j).length ≤ 3 := ⟨_, sub_small hc n s a⟩
  have le : Nat.find ex ≤ 85 - c := Nat.find_le (sub_small hc n s a)
  have sm := Nat.find_spec ex
  have big := fun j => Nat.find_min ex (m := j)
  generalize Nat.find ex = N at *
  have ne : ∀ i, (sub c k L N).getD i Z ≠ k := fun i e => by
    simp only [List.getD] at e; cases t : (sub c k L N)[i]? with
    | none => rw [t] at e; exact z e.symm
    | some y => rw [t] at e; exact a (sub_mem _ _ _ _ _ ((show y = k from e) ▸ List.mem_of_getElem? t))
  refine ⟨⟨N, ((sub c k L N).getD 0 Z, (sub c k L N).getD 1 Z, (sub c k L N).getD 2 Z), fun i => sibs P (kids P (85 - i) i (sub c k L (i - c))) (digit k i)⟩, ⟨le, ?_, ne 0, ne 1, ne 2⟩,
    fun j hj => ⟨Nat.lt_of_not_le (big j hj), by simp only [Nat.add_sub_cancel_left]⟩, sm, rfl⟩
  have key : ∀ j m, j + m = N → reroot P c N k (fun i => sibs P (kids P (85 - i) i (sub c k L (i - c))) (digit k i))
      (hL P ((sub c k L N).getD 0 Z, (sub c k L N).getD 1 Z, (sub c k L N).getD 2 Z)) j = R P (86 - (c + m)) (c + m) (sub c k L m) := by
    intro j; induction j with
    | zero => intro m e; obtain rfl : m = N := by omega
              rw [Rsm P _ _ _ sm]; rfl
    | succ j ih =>
      intro m e
      rw [reroot, ih (m + 1) (by omega), show c + N - 1 - j = c + m by omega, show 86 - (c + m) = 85 - (c + m) + 1 by omega, R, if_neg (big m (by omega)),
        oct_up P _ _ (dlt k (c + m)), show 86 - (c + (m + 1)) = 85 - (c + m) by omega]
      simp only [Nat.add_sub_cancel_left]; rfl
  exact key N 0 rfl
theorem path_exists {c k L} (hc : c ≤ 85) (n : List.Nodup L) (s : ∀ x ∈ L, ∀ i < c, digit x i = digit k i) (a : k ∉ L) (z : k ≠ Z) :
    ∃ u, X P c (85 - c) (R P (86 - c) c L) k u := (honest_path P hc n s a z).imp fun _ h => h.1
/-- Lemma 5(d): a step on k exists within depth 85 - c, and leads to the root of L + k. -/
theorem step_exists {c k L} (hc : c ≤ 85) (n : List.Nodup L) (s : ∀ x ∈ L, ∀ i < c, digit x i = digit k i) (a : k ∉ L) (z : k ≠ Z) (nz : Z ∉ L) :
    ∃ u, InsW P c (85 - c) (R P (86 - c) c L) k (R P (86 - c) c (L ++ [k])) u ∧
      R P (86 - c) c (L ++ [k]) = reroot P c u.n k u.p (newSub P (c + u.n) u.leaf k) u.n := by
  obtain ⟨u, x, Q, l, e⟩ := honest_path P hc n s a z
  have hn := x.1
  have z : Z ∉ sub c k L u.n := fun a => nz (sub_mem _ _ _ _ _ a)
  have b : newSub P (c + u.n) u.leaf k = R P (86 - (c + u.n)) (c + u.n) (sub c k L u.n ++ [k]) := by
    rw [e]; generalize sub c k L u.n = S at *
    rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨e, _ | _⟩⟩⟩ <;> simp [eq_comm (a := Z)] at l z <;> (try omega) <;> simp [newSub, put, *] <;> rw [Rsm P _ _ _ (by simp)] <;> rfl
  have B : ∀ j ≤ u.n, reroot P c u.n k u.p (newSub P (c + u.n) u.leaf k) j = R P (86 - (c + (u.n - j))) (c + (u.n - j)) (sub c k L (u.n - j) ++ [k]) := by
    intro j hj; induction j with
    | zero => exact b
    | succ j ih =>
      obtain ⟨p1, p2⟩ := Q (u.n - (j + 1)) (by omega)
      rw [reroot, ih (by omega), show c + u.n - 1 - j = c + (u.n - (j + 1)) by omega, p2, show u.n - j = u.n - (j + 1) + 1 by omega, sub, ← Nat.add_assoc]
      have hi : c + (u.n - (j + 1)) < 85 := by omega
      generalize c + (u.n - (j + 1)) = i at *; generalize sub c k L (u.n - (j + 1)) = S at *
      rw [show 86 - i = 85 - i + 1 by omega, show 86 - (i + 1) = 85 - i by omega, R, if_neg (by simp; omega)]
      simp only [oct, List.filter_append, List.filter_cons, List.filter_nil]; have := dlt k i
      generalize digit k i = q at *; interval_cases q <;> simp <;> rfl
  have := B _ (Nat.le_refl _); rw [Nat.sub_self] at this
  exact ⟨u, ⟨x, fun _ => .inr this.symm⟩, this.symm⟩
end ClearedLeafRows
namespace Link
open TowerField Leaf
variable {C : CEnv} {c : Nat}
theorem log_path (hc : c ≤ 85) {f : List Dg} {k} (n : f.Nodup) (F) (a : k ∉ (logOf c (shd c k) f).take F) (z : k ≠ Z) :
    ∃ u, ClearedLeafRows.X C.G c (85 - c) (RR C c ((logOf c (shd c k) f).take F)) k u :=
  ClearedLeafRows.path_exists _ hc ((n.filter _).sublist (List.take_sublist _ _)) (fun x m i hi => by
    have e := of_decide_eq_true (List.mem_filter.1 (List.mem_of_mem_take m)).2
    exact List.map_inj_left.1 e i (List.mem_range.2 hi)) a z
theorem paths_of (hc : c ≤ 68) {f : List Dg} {q : CQ} (n : f.Nodup) (I : ∀ a, SI C c (q a) (logOf c a f)) (nf) (z : nf ≠ Z) (u : nf ∉ f) :
    (∃ u, ClearedLeafRows.X C.G c (85 - c) (q (shd c nf)).root nf u) ∧ (∀ k ∈ (q (shd c nf)).kept, ∃ u, ClearedLeafRows.X C.G c (85 - c) k.1 nf u) ∧ nf ∉ (q (shd c nf)).win.map (·.1) := by
  have p := fun F => log_path (C := C) (c := c) (by omega) n F (fun m => u (List.mem_filter.1 (List.mem_of_mem_take m)).1) z
  refine ⟨?_, fun k m => ?_, fun m => ?_⟩
  · rw [(I _).root.1]; exact p _
  · rw [((I _).kept k m).2.2.1]; exact p _
  · rw [(I _).win] at m; exact u (List.mem_filter.1 (List.mem_of_mem_drop m)).1
/-- No double filing and path existence. The path is the one the clearing test accepts as Hw.raw; the window test passes too. -/
theorem no_double_filing_paths (ok : C.ok) (hc : c ≤ 68) {s q l B} (r : QReach C c s q l B) : B ∨ (s.filed.Nodup ∧ ∀ nf, nf ≠ Z → nf ∉ s.filed →
    (∃ u, ClearedLeafRows.X C.G c (85 - c) (q (shd c nf)).root nf u) ∧ (∀ k ∈ (q (shd c nf)).kept, ∃ u, ClearedLeafRows.X C.G c (85 - c) k.1 nf u) ∧ nf ∉ (q (shd c nf)).win.map (·.1)) :=
  or_iff_not_imp_left.2 fun n => have ⟨a, _, I⟩ := qrefine ok hc r n; ⟨filed_nodup a, paths_of hc (filed_nodup a) I⟩
theorem item_of (hc : c ≤ 68) {f : List Dg} {a x t} (n : f.Nodup) (nz : Z ∉ f) (I : SI C c x (logOf c a f))
    (full : ((x.win.drop (x.F - x.base)).take 256).length = 256) (old : ∀ k ∈ (x.win.drop (x.F - x.base)).take 256, k.2 + 192 ≤ t) :
    RR C c ((logOf c a f).take (x.F + 16)) = Z ∨ ∃ u, ItemOK C c t x ⟨a, 16, RR C c ((logOf c a f).take (x.F + 16)), c, 85 - c, 16, u⟩ := by
  have nd : (logOf c a f).Nodup := n.filter _
  have sh : ∀ y ∈ logOf c a f, shd c y = a ∧ y ≠ Z := fun y m =>
    ⟨of_decide_eq_true (List.mem_filter.1 m).2, fun e => nz (e ▸ (List.mem_filter.1 m).1)⟩
  generalize logOf c a f = L at *
  have le := I.le
  have dr : (x.win.drop (x.F - x.base)).map (·.1) = L.drop x.F := by rw [List.map_drop, I.win, List.drop_drop]; congr 1; omega
  have len : x.F + 256 ≤ L.length := by
    have := congrArg List.length dr; simp only [List.length_map, List.length_take, List.length_drop] at this full; omega
  have st : ∀ i, ∃ w, i < 16 → ClearedLeafRows.InsW C.G c (85 - c) (RR C c (L.take (x.F + i))) (x.key i) (RR C c (L.take (x.F + (i + 1)))) w := fun i => by
    by_cases hi : i < 16
    · have k : x.key i = L[x.F + i]'(by omega) := by
        rw [Shd.key, dr]; simp [List.getD, List.getElem?_eq_getElem (show x.F + i < L.length by omega)]
      have e : L.take (x.F + (i + 1)) = L.take (x.F + i) ++ [x.key i] := by rw [← Nat.add_assoc, List.take_succ_eq_append_getElem (by omega), k]
      have m : x.key i ∈ L := k ▸ List.getElem_mem _
      have d := nd.sublist (List.take_sublist (x.F + (i + 1)) L)
      rw [e] at d ⊢
      obtain ⟨w, h, -⟩ := ClearedLeafRows.step_exists C.G (c := c) (k := x.key i) (by omega) (List.nodup_append.1 d).1
        (fun y p j hj => List.map_inj_left.1 ((sh y (List.mem_of_mem_take p)).1.trans (sh _ m).1.symm) j (List.mem_range.2 hj))
        (fun p => (List.nodup_append.1 d).2.2 _ p _ (.head _) rfl) (sh _ m).2 fun p => (sh _ (List.mem_of_mem_take p)).2 rfl
      exact ⟨w, fun _ => h⟩
    · exact ⟨u00, fun h => absurd h hi⟩
  choose w hw using st
  exact or_iff_not_imp_left.2 fun z => ⟨⟨fun i => RR C c (L.take (x.F + i)), x.key, w⟩, .inl rfl, z, full, old, ⟨by show c + (85 - c) ≤ 85; omega, by show 16 < _; omega⟩,
    by rw [I.root.1]; rfl, hw⟩
/-- Theorem 2(c): once the 256 keys from the pointer on are 192 blocks old, an item with n = 16 has a witness in the circuit of
full depth, unless its new root is zero. -/
theorem item_exists (ok : C.ok) (hc : c ≤ 68) {s q l B} (r : QReach C c s q l B) (n : ¬ B) (a : List Nat)
    (full : (((q a).win.drop ((q a).F - (q a).base)).take 256).length = 256)
    (old : ∀ k ∈ ((q a).win.drop ((q a).F - (q a).base)).take 256, k.2 + 192 ≤ s.ctx.length) :
    RR C c ((logOf c a s.filed).take ((q a).F + 16)) = Z ∨
      ∃ u, ItemOK C c s.ctx.length (q a) ⟨a, 16, RR C c ((logOf c a s.filed).take ((q a).F + 16)), c, 85 - c, 16, u⟩ :=
  have ⟨R, nz, I⟩ := qrefine ok hc r n; item_of hc (filed_nodup R) nz (I a) full old
end Link
#print axioms Link.item_exists
#print axioms ClearedLeafRows.path_exists
#print axioms Link.no_double_filing_paths
