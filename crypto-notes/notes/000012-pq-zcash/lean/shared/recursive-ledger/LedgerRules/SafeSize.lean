import LedgerRules.GameFreeEnd
import LedgerRules.LiveLaw
/-! The finder's lists are short: exact counts for a witness, a linear list for a chain. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
theorem len_flat {α β} {l : List α} {f : α → List β} {g : α → Nat} {k} (h : ∀ a ∈ l, (f a).length ≤ g a + k) :
    (l.flatMap f).length ≤ (l.map g).sum + l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (.head _); have := ih fun b m => h b (.tail _ m)
    simp only [flatMap_cons, length_append, map_cons, sum_cons, length_cons, Nat.succ_mul]; omega
theorem len_flat0 {α β} {l : List α} {f : α → List β} {k} (h : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  simpa using len_flat (g := fun _ => 0) (k := k) (by simpa using h)
theorem edgeC_len (t d) (l : List W) : (ndC t (edge (nd o t) (zero o) d l)).length ≤ d := by rw [ndC, length_map]; exact edge_len ..
theorem treeC_len (t d) (l : List W) : (treeC o (zero o) t d l).length ≤ l.length + d := by rw [treeC, ndC, length_map]; exact tcalls_len ..
/-- a: calls of one Nf; b: calls of one virtual action -/
theorem callsV_len {N : SC o P Hs} {x w a b} (sh : w.shape P Hs = true) (ha : ∀ k j, (N.nfC k j).length ≤ a)
    (hb : ∀ h e r, (N.aC h r).length + (N.gC h e r).length ≤ b) : (callsV N x w).length ≤
    10 + P.C * (6 + 2 * a + b + P.dI + P.dH) + (N.chkC w.hr w.e (hin o P x w) w.hist).length := by
  simp only [VWit.shape, Bool.and_eq_true, all_eq_true, beq_iff_eq] at sh
  simp only [callsV, length_append, linkC, length_cons, length_nil]
  refine Nat.add_le_add_right (Nat.add_le_add_left (sh.1.1 ▸ len_flat0 fun p m => ?_) _) _
  have := ha (p.key (val o) P w.e).2.1 w.e; have := ha (p.key (val o) P w.e).2.1 (w.e + 1); have := hb p.o w.e p.row
  have : (posC o P w.rho p).length ≤ 6 := by unfold posC; split <;> simp
  simp only [length_append, climbC, ndC, length_map, calls_len, (sh.1.2 p m).1]
  split <;> simp only [length_append, length_nil] <;> omega
theorem callsS_len (x) (w : SWit W U Bool) : (callsS o P x w).length = 3 + w.blinds.length := by simp [callsS]; omega

theorem filter_edges {α} (f : W → W → W) (z d) (g : α → W) (p : α → Bool) (l : List α) (n) {y}
    (m : y ∈ AppendTrees.tcalls f z d (((l.take n).filter p).map g)) :
    ∃ i a, l[i]? = some a ∧ p a = true ∧ y ∈ edge f z d (((l.take (i + 1)).filter p).map g) := by
  induction n with
  | zero => simp [tcalls_nil] at m
  | succ n ih =>
    by_cases q : ∃ a, l[n]? = some a ∧ p a = true
    · obtain ⟨a, e, q⟩ := q
      refine (mem_append.1 (tcalls_edge f z d _ (((l.take n).filter p).map g) ?_ m)).elim ih fun m => ⟨n, a, e, q, m⟩
      simp [take_add_one, e, q]
    · refine ih ?_
      rwa [take_add_one, filter_append, filter_eq_nil_iff.2 fun a h r => q ⟨a, Option.mem_toList.1 h, r⟩, append_nil] at m
variable (o P) in
/-- each anchor: its word, its sp word, the edge that it adds to the tree of its index -/
def ancsL (as : List (Anc W)) : List (Call W) := as.zipIdx.flatMap fun y => ancC o (.ofNat (P.x y.1.n)) y.1.rt y.1.hr y.1.sp ::
  (DomainTagNumber.sp, [root o DomainTagNumber.sp (P.lgE + 1) (oldOf o P as y.1.n), root o DomainTagNumber.sp (P.lgE + 1) (spOf o P as y.1.n)]) ::
  ndC DomainTagNumber.sp (edge (nd o DomainTagNumber.sp) (zero o) (P.lgE + 1) (((as.take (y.2 + 1)).filter fun a => P.x a.n = P.x y.1.n).map (·.word o P)))
theorem ancs_sub (as : List (Anc W)) : ancsC o P as ⊆ ancsL o P as := fun y m => by
  obtain ⟨a, ma, m⟩ := mem_flatMap.1 m
  obtain ⟨i, e⟩ := getElem?_of_mem ma
  have k : ∀ {n} {p : Anc W → Bool}, (∀ a b, p a = true → p b = decide (P.x b.n = P.x a.n)) →
      y ∈ rootCalls o DomainTagNumber.sp (P.lgE + 1) (((as.take n).filter p).map (·.word o P)) → y ∈ ancsL o P as := fun h m => by
    obtain ⟨u, mu, rfl⟩ := mem_map.1 m
    obtain ⟨i, a, e, q, r⟩ := filter_edges _ _ _ _ _ _ _ mu
    rw [funext (h a · q)] at r
    exact mem_flatMap.2 ⟨(a, i), mem_zipIdx_iff_getElem?.2 e, .tail _ (.tail _ (mem_map.2 ⟨u, r, rfl⟩))⟩
  simp only [mem_cons, mem_append] at m
  rcases m with rfl | rfl | m | m
  · exact mem_flatMap.2 ⟨(a, i), mem_zipIdx_iff_getElem?.2 e, .head _⟩
  · exact mem_flatMap.2 ⟨(a, i), mem_zipIdx_iff_getElem?.2 e, .tail _ (.head _)⟩
  · exact k (n := as.length) (p := fun y => P.x y.n + 1 = P.x a.n) (fun a b q => by simp at q ⊢; omega) (by rwa [take_length])
  · exact k (fun a b q => by simp at q ⊢; omega) m
theorem ancsL_len (as : List (Anc W)) : (ancsL o P as).length ≤ as.length * (P.lgE + 3) := by
  refine Nat.le_trans (len_flat0 (k := P.lgE + 3) fun y _ => Nat.succ_le_succ (Nat.succ_le_succ (edgeC_len ..))) (by simp)
theorem treesC_len (lv : List (List W)) : (treesC o P lv).length ≤ (lv.map length).sum + lv.length * P.dI + (lv.length + 1) * P.dH := by
  rw [treesC, length_append]
  exact Nat.add_le_add (len_flat fun l _ => treeC_len ..) (Nat.le_trans (len_flat0 fun _ _ => edgeC_len ..) (by simp))
theorem hdC_len (b : Hd W) (s : b.short = true) : (hdC o b).length ≤ b.As.length + b.memo.length + 40 := by
  simp only [Hd.short, Bool.and_eq_true, decide_eq_true_eq] at s
  have lg : ∀ n, n < 65536 → (2 * n - 1).log2 ≤ 17 := fun n h => by
    cases e : 2 * n - 1 with
    | zero => simp
    | succ k => exact Nat.le_of_lt ((Nat.log2_lt (by omega)).2 (by omega))
  have tr : ∀ t (l : List W), l.length < 65536 → (trC o t l).length ≤ l.length + 17 := fun t l h =>
    Nat.le_trans (treeC_len ..) (Nat.add_le_add_left (lg _ h) _)
  have a := tr DomainTagNumber.ta _ s.1.1
  have c := tr DomainTagNumber.tm ((chunks 8 ((b.memo.length + 7) / 8) b.memo).map (o.H DomainTagNumber.mm)) (by simp [chunks_len]; omega)
  simp only [hdC, mC, length_append, length_cons, length_map, chunks_len] at c ⊢
  split <;> simp only [length_cons, length_nil] <;> omega
variable (o P) in
/-- gap files: each file once, then the edges of the tree of file roots -/
def filesL (fs : List (List W)) : List (Call W) := fs.flatMap (oneC o P) ++
  (range (fs.length + 1)).flatMap fun n => ndC DomainTagNumber.hn (edge (nd o DomainTagNumber.hn) (zero o) (P.dH - P.lgE) ((fs.map (fileRoot o P)).take n))
theorem files_sub (two vs X) : ((range (X + 1)).flatMap fun x => filesC o P (filesAt P two vs x)) ⊆ filesL o P (filesAt P two vs X) := fun y m => by
  obtain ⟨x, mx, m⟩ := mem_flatMap.1 m
  have l := mem_range.1 mx
  have e : filesAt P two vs x = (filesAt P two vs X).take (x - two.toNat) := by
    simp only [filesAt, ← map_take, take_range]; rw [Nat.min_eq_left (by omega)]
  rw [e] at m
  rcases mem_append.1 m with m | m
  · obtain ⟨f, a, b⟩ := mem_flatMap.1 m; exact mem_append_left _ (mem_flatMap.2 ⟨f, mem_of_mem_take a, b⟩)
  · rw [map_take] at m
    obtain ⟨u, mu, rfl⟩ := mem_map.1 m
    obtain ⟨i, mi, q⟩ := mem_flatMap.1 (tcalls_take _ _ _ _ _ mu)
    exact mem_append_right _ (mem_flatMap.2 ⟨i, mem_range.2 (by have := mem_range.1 mi; simp [filesAt]; omega), mem_map_of_mem q⟩)
theorem filesL_len (fs : List (List W)) :
    (filesL o P fs).length ≤ (fs.map (2 * ·.length)).sum + fs.length * (P.dF + 2) + (fs.length + 1) * (P.dH - P.lgE) := by
  rw [filesL, length_append]
  refine Nat.add_le_add (len_flat fun l _ => ?_) (Nat.le_trans (len_flat0 fun _ _ => edgeC_len ..) (by simp))
  have a := tcalls_len (ChainCircuits.nd o DomainTagNumber.hn) (zero o) P.dF (gapLeaves o l)
  have := (sortW_perm o l).length_eq
  simp only [oneC, tag, rootCalls, length_append, length_map, gapLeaves, gaps, length_zip, length_cons, length_nil] at a ⊢; omega
end LedgerRules.Safe
