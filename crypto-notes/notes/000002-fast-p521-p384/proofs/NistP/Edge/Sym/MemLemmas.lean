import NistP.Edge.Sym.OpsSound
/-!
# Lemmas on blocks, numbers in memory and lists of elements
-/
set_option linter.deprecated false
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

variable {F : Calls} {σ : Nat → W} {Γ : Ctx} {m m' : Mem} {b : Nat}

/-! ## Blocks -/

theorem lt_of_shape (h : shape m' b = shape m b) (k : b < m.size) : b < m'.size := by
  unfold shape at h
  rw [Array.getElem?_eq_getElem k] at h
  refine Nat.lt_of_not_le fun c => ?_
  rw [Array.getElem?_eq_none c] at h; cases h

theorem shape_facts (h : shape m' b = shape m b) :
    m'.extent b = m.extent b ∧ m'.opened b = m.opened b ∧ ∀ o al, m'.aligned b o al = m.aligned b o al := by
  unfold shape at h
  unfold Mem.extent Mem.opened Mem.aligned
  cases e : m[b]? <;> cases e' : m'[b]? <;> simp only [e, e', Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h ⊢
  · simp
  · obtain ⟨h1, h2, h3, h4⟩ := h
    simp [h1, h2, h3, h4, Block.aligned]

theorem block_eq (h : shape m' b = shape m b) (k : ∀ o, m'.cell b o = m.cell b o) : m'[b]? = m[b]? := by
  unfold shape at h
  unfold Mem.cell at k
  cases e : m[b]? <;> cases e' : m'[b]? <;> simp only [e, e', Option.map, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h k ⊢
  rename_i x y
  obtain ⟨c, _, _, _⟩ := x; obtain ⟨d, _, _, _⟩ := y
  simp only at h k
  obtain ⟨h0, rfl, rfl, rfl⟩ := h
  congr 1
  apply Array.ext h0
  intro i a b
  simpa [a, b] using k i

theorem get_shrink (m : Mem) {k b : Nat} (h : b < k) : (m.shrink k)[b]? = m[b]? := by
  simp only [Array.shrink_eq_take, Array.take_eq_extract, Array.getElem?_extract]
  by_cases c : b < m.size
  · simp [show b < min k m.size by omega]
  · simp [show ¬ b < min k m.size by omega, Array.getElem?_eq_none (Nat.le_of_not_lt c)]

theorem get_push (m : Mem) (x : Block) (h : b < m.size) : (m.push x)[b]? = m[b]? := by
  rw [Array.getElem?_push, if_neg (by omega)]

theorem shape_of (h : m'[b]? = m[b]?) : shape m' b = shape m b := by unfold shape; rw [h]
theorem cell_of (h : m'[b]? = m[b]?) (o : Nat) : m'.cell b o = m.cell b o := by unfold Mem.cell; rw [h]

theorem Ctx.Placed.congr {r : Ref} {o o' : Obj} (h : Γ.Placed m r o) (k : shape m' (Γ.blkOf r) = shape m (Γ.blkOf r))
    (h1 : o'.ew = o.ew) (h2 : o'.len = o.len) (h3 : o'.out = o.out) : Γ.Placed m' r o' := by
  obtain ⟨f1, f2, f3⟩ := shape_facts k
  obtain ⟨a, b, c, d, e, f⟩ := h
  refine ⟨h1 ▸ a, lt_of_shape k b, by rw [f1, h2]; exact c, by rw [f3, h1]; exact d, by rw [f2, h3]; exact e, ?_⟩
  cases r with
  | glob g =>
    simp only [Ctx.blkOf] at f1 f2
    simp only [h2, h3, f1, f2]; exact f
  | obj j st => simp only [h1, h2, h3]; exact f

theorem Has.congr {o ew n : Nat} (h : Has m b o ew n) (k : ∀ i, i < ew → m'.cell b (o + i) = m.cell b (o + i)) : Has m' b o ew n :=
  ⟨h.1, fun i hi => (k i hi).trans (h.2 i hi)⟩

theorem elem_le {i ew len t : Nat} (h : (i + 1) * ew ≤ len) (ht : t < ew) : ew * i + t < len := by
  rw [Nat.add_mul, Nat.mul_comm i] at h; omega

theorem Ctx.Cells.congr {r : Ref} {o : Obj} (h : Γ.Cells σ m r o)
    (k : ∀ x, x < o.len → m'.cell (Γ.blkOf r) (Γ.offOf r + x) = m.cell (Γ.blkOf r) (Γ.offOf r + x)) : Γ.Cells σ m' r o := fun i a e =>
  let ⟨h1, n, h2, h3⟩ := h i a e
  ⟨h1, n, h2, h3.congr fun t ht => by rw [Nat.add_assoc]; exact k _ (elem_le h1 ht)⟩

/-! ## Numbers -/

theorem Has.read {q : Ptr} {n x : Nat} (h : Has m q.blk q.off n x) : m.read q n = bytes (le n x) := by
  simp only [Mem.read_eq, bytes, le, List.map_map]
  exact List.map_congr_left fun i hi => h.2 i (List.mem_range.1 hi)

theorem Has.decode {q : Ptr} {n x : Nat} (h : Has m q.blk q.off n x) : decode (m.read q n) = some (.int x) := by
  rw [h.read, decode_bytes, unle_le, Nat.mod_eq_of_lt h.1]

theorem cell_in {q : Ptr} {l : List Cell} {t : Nat} (h : q.off + l.length ≤ m.extent q.blk) (ht : t < l.length) :
    (m.write q l).cell q.blk (q.off + t) = l.getD t .unset := by
  rw [Mem.cell_write, if_pos ⟨rfl, by omega, by omega, by omega⟩, Nat.add_sub_cancel_left]

theorem cell_out {q : Ptr} {l : List Cell} {o : Nat} (h : b ≠ q.blk ∨ o < q.off ∨ q.off + l.length ≤ o) :
    (m.write q l).cell b o = m.cell b o := by
  rw [Mem.cell_write, if_neg (by omega)]

theorem getD_le {n x t : Nat} (h : t < n) : (bytes (le n x)).getD t .unset = .byte (UInt8.ofNat (x >>> (8 * t))) := by
  simp [bytes, le, List.getD, h]

theorem getD_read {q : Ptr} {n t : Nat} (h : t < n) : (m.read q n).getD t .unset = m.cell q.blk (q.off + t) := by
  simp [Mem.read_eq, List.getD, h]

theorem frame_write {q : Ptr} {l : List Cell} {o len : Nat} (h1 : o ≤ q.off) (h2 : q.off + l.length ≤ o + len) :
    Frame m (m.write q l) fun b x => b = q.blk ∧ o ≤ x ∧ x < o + len := fun b _ =>
  ⟨Mem.shape_write m q l b, fun x hx => cell_out (by omega)⟩

theorem mul_div_of {a k : Nat} (h : a % k = 0) : k * (a / k) = a := by have := Nat.div_add_mod a k; omega

theorem row_index {c k ew i : Nat} (hc : c % ew = 0) (hk : k % ew = 0) : ew * (c / ew + k / ew * i) = k * i + c := by
  rw [Nat.mul_add, ← Nat.mul_assoc, mul_div_of hc, mul_div_of hk, Nat.add_comm]

/-- Different elements don't meet. -/
theorem elem_apart {ew i j t : Nat} (h : i ≠ j) (ht : t < ew) : ew * i + t < ew * j ∨ ew * j + ew ≤ ew * i + t := by
  rcases Nat.lt_or_gt_of_ne h with c | c
  · have := Nat.mul_le_mul_left ew (show i + 1 ≤ j from c); rw [Nat.mul_add] at this; omega
  · have := Nat.mul_le_mul_left ew (show j + 1 ≤ i from c); rw [Nat.mul_add] at this; omega

/-! ## Pointers into objects -/

theorem Ctx.At.ok {r : Ref} {o : Obj} {lo hi off n al : Nat} {ex : Bool} {q : Ptr} (A : Γ.At r lo hi off ex q) (p : Γ.Placed m r o)
    (f : Frame Γ.m0 m Γ.Out) (h1 : lo ≤ off) (h2 : off + n ≤ hi) (h3 : hi ≤ o.len) (h4 : al = 1 ∨ al = o.ew ∧ off % o.ew = 0) :
    m.ok q n al = true := by
  obtain ⟨a1, a2, a3, a4, a5, _⟩ := A
  obtain ⟨_, p2, p3, p4, _⟩ := p
  rw [Mem.ok_iff, a1]
  refine ⟨p2, by omega, by omega, ?_, ?_⟩
  · rcases a5 with c | ⟨_, c, d⟩
    · omega
    · rw [← a1, (shape_facts (f _ c).1).1]; exact d
  · rcases h4 with rfl | ⟨rfl, c⟩
    · exact Mem.aligned_one _ _ _ p2
    · exact Mem.aligned_of m p4 rfl (Nat.mod_self _) (by rw [a2, Nat.add_mod, c]; simp)

theorem Ctx.Placed.opened {r : Ref} {o : Obj} (p : Γ.Placed m r o) (h : o.out = true) : m.opened (Γ.blkOf r) = true := by
  have := p.2.2.2.2.1; rw [h] at this; simpa using this

theorem fits_iff {o : Obj} {lo hi off n : Nat} (h : fits o lo hi off n = true) :
    n = o.ew ∧ off % o.ew = 0 ∧ lo ≤ off ∧ off + n ≤ hi ∧ hi ≤ o.len := by
  simp only [fits, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨rfl, b⟩, c⟩, d⟩, e⟩ := h
  exact ⟨rfl, b, c, d, e⟩

theorem spans_iff {o : Obj} {lo hi off n : Nat} (h : spans o lo hi off n = true) :
    off % o.ew = 0 ∧ n % o.ew = 0 ∧ lo ≤ off ∧ off + n ≤ hi ∧ hi ≤ o.len := by
  simp only [spans, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  exact ⟨a, b, c, d, e⟩

theorem rows_some {o : Obj} {lo hi k c n mm : Nat} {x : Num} {mov : Bool} (h : rows o lo hi x k c n mov = some mm) :
    c % o.ew = 0 ∧ n % o.ew = 0 ∧ k % o.ew = 0 ∧ 0 < k ∧ x.most < mm ∧ mm ≤ top ∧ ∀ j, j < mm →
      (lo + if mov then k * j else 0) ≤ k * j + c ∧ k * j + c + n ≤ (hi + if mov then k * j else 0) ∧
      (hi + if mov then k * j else 0) ≤ o.len := by
  simp only [rows] at h
  generalize e : (_ && _) = t at h
  cases t <;> simp only [cond_true, cond_false, reduceCtorEq, Option.some.injEq] at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, h] at e
  obtain ⟨⟨⟨⟨s, b⟩, c⟩, d⟩, e⟩ := e
  obtain ⟨s1, s2, s3, s4, s5⟩ := spans_iff s
  refine ⟨s1, s2, b, c, d, e, fun j hj => ?_⟩
  have : j < rowCount o hi k _ n mov := Nat.lt_of_lt_of_le hj (h ▸ Nat.min_le_left ..)
  have := (Nat.le_div_iff_mul_le c).1 (Nat.le_of_lt_succ this)
  rw [Nat.mul_comm] at this
  cases mov <;> simp only [cond_true, cond_false, Bool.false_eq_true, if_true, if_false] at this ⊢ <;> omega

/-! ## Lists of elements -/

theorem cellsBy_some {o : Obj} {k : Nat} : ∀ {n i : Nat} {l : List Num}, cellsBy o i k n = some l →
    l.length = n ∧ ∀ t a, l[t]? = some a → o.cells.get (i + k * t) = some a
  | 0, _, _, h => by cases h; simp
  | n + 1, i, l, h => by
    simp only [cellsBy, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a, e1, r, e2, rfl⟩ := h
    obtain ⟨h1, h2⟩ := cellsBy_some e2
    refine ⟨by simp [h1], fun t b e => ?_⟩
    cases t with
    | zero => cases e; simpa using e1
    | succ t => rw [← h2 t b e, Nat.mul_succ]; congr 1; omega

theorem cellsAt_some {o : Obj} {k n i : Nat} {l : List Num} (h : cellsAt o i k n = some l) :
    l.length = n ∧ ∀ t a, l[t]? = some a → o.cells.get (i + k * t) = some a := by
  simp only [cellsAt, cond_eq_ite, Nat.beq_eq] at h
  split at h
  · obtain ⟨y, rfl, e, g⟩ := Cells.list_some h
    subst k
    exact ⟨by simpa using e, by simpa using g⟩
  · obtain ⟨e, g⟩ := cellsBy_some h
    refine ⟨e, fun t a q => ?_⟩
    have := Nat.mul_le_mul_left k (Nat.le_of_lt (e ▸ (List.getElem?_eq_some_iff.1 q).1))
    rw [← g t a q]; exact (Cells.get_part _ (by omega) (by omega)).symm

theorem setBy_get {k : Nat} (hk : 0 < k) : ∀ {l : List Num} {t : Cells} {i x : Nat} {a : Num}, (setBy t i k l).get x = some a →
    (∃ j, x = i + k * j ∧ l[j]? = some a) ∨ (t.get x = some a ∧ ∀ j, j < l.length → x ≠ i + k * j)
  | [], _, _, _, _, h => .inr ⟨h, fun _ c => nomatch c⟩
  | b :: r, t, i, x, a, h => by
    rcases setBy_get hk (l := r) h with ⟨j, e1, e2⟩ | ⟨e1, e2⟩
    · exact .inl ⟨j + 1, by rw [e1, Nat.mul_succ]; omega, by simpa using e2⟩
    · rw [Cells.get_set] at e1
      split at e1
      · cases e1; exact .inl ⟨0, by omega, rfl⟩
      · refine .inr ⟨e1, fun j hj => ?_⟩
        cases j with
        | zero => omega
        | succ j => have := e2 j (by simpa using hj); rw [Nat.mul_succ]; omega

theorem get_setRun (l : List Num) (c : Cells) (i j : Nat) : (setCells c i 1 l).get j = if i ≤ j ∧ j < i + l.length then l[j - i]? else c.get j :=
  Cells.get_setList ..

theorem setCells_get {k : Nat} (hk : 0 < k) {l : List Num} {t : Cells} {i x : Nat} {a : Num} (h : (setCells t i k l).get x = some a) :
    (∃ j, x = i + k * j ∧ l[j]? = some a) ∨ (t.get x = some a ∧ ∀ j, j < l.length → x ≠ i + k * j) := by
  by_cases c : k = 1
  · subst c
    rw [get_setRun] at h
    split at h
    · exact .inl ⟨x - i, by omega, h⟩
    · exact .inr ⟨h, fun j hj => by omega⟩
  · simp only [setCells, cond_eq_ite, Nat.beq_eq, c, if_false] at h
    exact setBy_get hk h

theorem lay_list (c : Cells) (i n a x) : (c.lay i (i + n) (.same a)).get x = (setCells c i 1 (.replicate n a)).get x := by
  rw [get_setRun, Cells.get_lay, List.length_replicate]
  split
  · rw [List.getElem?_replicate, if_pos (by omega)]; rfl
  · rfl

theorem paste_list {s : Cells} {was n} (h : s.full was (was + n) = true) (c : Cells) (to) : ∃ l : List Num,
    (l.length = n ∧ ∀ t a, l[t]? = some a → s.get (was + 1 * t) = some a) ∧ ∀ x, (c.paste to s was n).get x = (setCells c to 1 l).get x := by
  have g (t) (ht : t < n) : ((List.range n).map fun t => (s.get (was + t)).getD default)[t]? = s.get (was + t) := by
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (Cells.full_some h (was + t) (by omega) (by omega))
    simp [ht, e]
  refine ⟨(List.range n).map fun t => (s.get (was + t)).getD default, ⟨by simp, fun t a e => ?_⟩, fun x => ?_⟩
  · rw [Nat.one_mul, ← g t (by simpa using (List.getElem?_eq_some_iff.1 e).1), e]
  · rw [get_setRun, Cells.get_paste, List.length_map, List.length_range]
    split
    · rw [g _ (by omega), Nat.add_comm]
    · rfl

theorem Ctx.Cells.same {r : Ref} {o : Obj} {c d : Sym.Cells} (e : ∀ x, c.get x = d.get x) (h : Γ.Cells σ m r { o with cells := d }) : Γ.Cells σ m r { o with cells := c } :=
  fun x a k => h x a (e x ▸ k)

/-- A write of whole elements from number `i` on. -/
theorem Ctx.Cells.write {r : Ref} {o : Obj} (h : Γ.Cells σ m r o) {q : Ptr} {l : List Cell} {i : Nat} {L : List Num}
    (h2 : q.off = Γ.offOf r + o.ew * i) (h3 : l.length = o.ew * L.length) (h4 : o.ew * i + l.length ≤ o.len)
    (k : ∀ t a, L[t]? = some a → ∃ n, a.Is σ n ∧ Has (m.write q l) (Γ.blkOf r) (q.off + o.ew * t) o.ew n) :
    Γ.Cells σ (m.write q l) r { o with cells := setCells o.cells i 1 L } := fun x a e => by
  rcases setCells_get Nat.one_pos e with ⟨j, rfl, e2⟩ | ⟨e1, e2⟩
  · have hj : j < L.length := (List.getElem?_eq_some_iff.1 e2).1
    have := Nat.mul_le_mul_left o.ew (show j + 1 ≤ L.length from hj)
    obtain ⟨n, a1, a2⟩ := k j a e2
    refine ⟨?_, n, a1, ?_⟩
    · show (i + 1 * j + 1) * o.ew ≤ o.len
      rw [Nat.one_mul, Nat.mul_comm, Nat.add_assoc, Nat.mul_add]; omega
    · show Has _ _ (Γ.offOf r + o.ew * (i + 1 * j)) o.ew n
      rwa [Nat.one_mul, Nat.mul_add, ← Nat.add_assoc, ← h2]
  · obtain ⟨a1, n, a2, a3⟩ := h x a e1
    refine ⟨a1, n, a2, a3.congr fun t ht => cell_out (.inr ?_)⟩
    show _ + o.ew * x + t < _ ∨ _ ≤ _ + o.ew * x + t
    rcases Nat.lt_or_ge x i with c | c
    · have := Nat.mul_le_mul_left o.ew (show x + 1 ≤ i from c); rw [Nat.mul_add] at this; omega
    · have : i + L.length ≤ x := Nat.le_of_not_lt fun d => e2 (x - i) (by omega) (by omega)
      have := Nat.mul_le_mul_left o.ew this; rw [Nat.mul_add] at this; omega

/-- A copy of a number. -/
theorem Has.copy {q q' : Ptr} {k ew t n : Nat} (h : Has m q'.blk (q'.off + ew * t) ew n) (hk : ew * t + ew ≤ k)
    (he : q.off + k ≤ m.extent q.blk) : Has (m.write q (m.read q' k)) q.blk (q.off + ew * t) ew n := ⟨h.1, fun i hi => by
  rw [Nat.add_assoc, cell_in (by simpa using he) (by simp; omega), getD_read (by omega), ← Nat.add_assoc]; exact h.2 i hi⟩

theorem all_before {q' : Ptr} {k ew : Nat} (hk : k % ew = 0) (he : 0 < ew)
    (h : ∀ t, t < k / ew → ∃ n, Has m q'.blk (q'.off + ew * t) ew n) : (m.read q' k).all (·.before b) = true := by
  simp only [Mem.read_eq, List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply]
  intro i hi
  have d : i / ew < k / ew := by
    rw [Nat.div_lt_iff_lt_mul he, Nat.mul_comm, mul_div_of hk]; exact hi
  obtain ⟨n, hn⟩ := h _ d
  have := hn.2 (i % ew) (Nat.mod_lt _ he)
  rw [Nat.add_assoc, Nat.div_add_mod] at this
  rw [this]; rfl

theorem forget_get : ∀ (n : Nat) (t : Trie Obj) (i : Nat),
    (forget t n).get i = (t.get i).map fun o => if i < n ∧ o.out = false then { o with cells := .nil } else o
  | 0, t, i => by simp [forget]
  | n + 1, t, i => by
    unfold forget
    split
    · rename_i o e
      cases c : o.out <;> simp only [cond_true, cond_false] <;> rw [forget_get n]
      · rw [Trie.get_set]
        split
        · subst i; simp [e, c]
        · congr 1; funext p; simp only [show i < n + 1 ↔ i < n by omega]
      · by_cases d : i = n
        · subst i; simp [e, c]
        · congr 1; funext p; simp only [show i < n + 1 ↔ i < n by omega]
    · rename_i e
      rw [forget_get n]
      by_cases d : i = n
      · subst i; simp [e]
      · congr 1; funext p; simp only [show i < n + 1 ↔ i < n by omega]

theorem den_cst_eq (n : Nat) : den σ (cst n) = BitVec.ofNat 64 n := rfl

theorem muxRows_good (x : SV) (a : Num) : ∀ (l : List Num) (j : Nat), Good F σ (muxRows x a j l) fun r => j + l.length ≤ top →
    r.length = l.length ∧ ∀ t c, r[t]? = some c → ∃ d, l[t]? = some d ∧
      ∀ n, (if (den σ x).toNat = j + t then a else d).Is σ n → c.Is σ n
  | [], _ => .pure' fun _ => ⟨rfl, nofun⟩
  | d :: l, j => (op_good _ _ _ _).bind' fun u => (op_good _ _ _ _).bind' fun w => (muxRows_good x a l (j + 1)).bind' fun r =>
    .pure' fun h3 h2 h1 hj => by
      simp only [List.length_cons] at hj
      obtain ⟨h3, h4⟩ := h3 (by omega)
      refine ⟨by simp [h3], fun t c e => ?_⟩
      cases t with
      | succ t => rw [show j + (t + 1) = j + 1 + t by omega]; exact h4 t c e
      | zero =>
        cases e
        refine ⟨d, rfl, fun n hn => ?_⟩
        have hu : den σ u = 0 ↔ (den σ x).toNat = j := by
          rw [h1, den_cst_eq]
          refine BitVec.xor_eq_zero_iff.trans ?_
          rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold top at hj; omega)]
        simp only [Isa.Op.eval, hu] at h2
        simp only [Num.Is, h2, Nat.add_zero] at hn ⊢
        split at hn <;> rename_i c <;> simp only [c, if_true, if_false] <;> exact ⟨hn.1, by omega⟩

theorem sel_row {l : List Num} {x r : SV} {a : Num} (h : den σ r = den σ ((l.map (·.v)).getD (den σ x).toNat (.c 0)))
    (e : l[(den σ x).toNat]? = some a) : den σ r = den σ a.v := by
  rw [h]; simp [List.getD, e]

theorem selRows_good (o : Obj) (x : SV) (k mm : Nat) : ∀ (n i : Nat), Good F σ (selRows o x k mm i n) fun r => (den σ x).toNat < mm →
    r.length = n ∧ ∀ t c, r[t]? = some c → ∃ a, o.cells.get (i + t + k * (den σ x).toNat) = some a ∧ den σ c.v = den σ a.v ∧
      c.most = 256 ^ o.ew - 1
  | 0, _ => .pure' fun _ => ⟨rfl, nofun⟩
  | n + 1, i => .some?' fun l el => (sel_good _ _).bind' fun v => (selRows_good o x k mm n (i + 1)).bind' fun r =>
    .pure' fun h2 h1 hx => by
      obtain ⟨h2, h3⟩ := h2 hx
      obtain ⟨h4, h5⟩ := cellsAt_some el
      refine ⟨by simp [h2], fun t c e => ?_⟩
      cases t with
      | succ t => rw [show i + (t + 1) = i + 1 + t by omega]; exact h3 t c e
      | zero =>
        cases e
        have hl : (den σ x).toNat < l.length := h4 ▸ hx
        exact ⟨_, h5 _ _ (List.getElem?_eq_getElem hl), sel_row h1 (List.getElem?_eq_getElem hl), rfl⟩

theorem mergeT_good {α : Type} {f : α → α → BM α} {Q : α → α → α → Prop} (h : ∀ a b, Good F σ (f a b) (Q a b)) (x y : Trie α) :
    ∀ n, Good F σ (mergeT f x y n) fun t => (∀ i r, t.get i = some r → i < n ∧ ∃ a b, x.get i = some a ∧ y.get i = some b ∧ Q a b r) ∧
      ∀ i, i < n → (x.get i).isSome → (y.get i).isSome → (t.get i).isSome
  | 0 => .pure' ⟨by simp, nofun⟩
  | n + 1 => by
    unfold mergeT
    split
    · rename_i a b ea eb
      refine (h a b).bind' fun r => (mergeT_good h x y n).bind' fun t => .pure' fun h2 h1 => ⟨fun i u e => ?_, fun i hi c d => ?_⟩
      · rw [Trie.get_set] at e
        split at e
        · cases e; subst i; exact ⟨by omega, a, b, ea, eb, h1⟩
        · exact ⟨by have := (h2.1 i u e).1; omega, (h2.1 i u e).2⟩
      · rw [Trie.get_set]; split
        · rfl
        · exact h2.2 i (by omega) c d
    · rename_i no
      refine (mergeT_good h x y n).mono fun t h2 => ⟨fun i u e => ⟨by have := (h2.1 i u e).1; omega, (h2.1 i u e).2⟩, fun i hi c d => ?_⟩
      by_cases e : i = n
      · subst i
        obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 c
        obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1 d
        exact (no a b ea eb).elim
      · exact h2.2 i (by omega) c d

section
variable {c : SV} {Q : Num → Num → Num → Prop} (h : ∀ a b, Good F σ (mergeNum c a b) (Q a b)) (refl : ∀ a, Q a a a)
include h

theorem mergeEach_good (x y : Cells) (lo hi : Nat) : ∀ n r, Good F σ (mergeEach c x y lo hi n r) fun t => ∀ k z, lo ≤ k → k < hi → t.get k = some z →
    r.get k = some z ∨ ∃ a b, x.get k = some a ∧ y.get k = some b ∧ Q a b z
  | 0, _ => .pure' fun _ _ _ _ e => .inl e
  | n + 1, r => by
    unfold mergeEach
    split
    · rename_i a b ea eb
      refine (h a b).bind' fun u => (mergeEach_good x y lo hi n _).mono fun t h2 h1 k z p q e => ?_
      rcases h2 k z p q e with e | e
      · rw [Cells.get_setAt _ _ _ _ p (.inl q)] at e
        split at e
        · cases e; subst k; exact .inr ⟨a, b, ea, eb, h1⟩
        · exact .inl e
      · exact .inr e
    · exact mergeEach_good x y lo hi n r

include refl

theorem mergeLeaf_good (n : Nat) (x : Cells) : ∀ y lo hi, Good F σ (mergeLeaf c n x y lo hi) fun t => ∀ k z, lo ≤ k → k < hi → t.get k = some z →
    ∃ a b, x.get k = some a ∧ y.get k = some b ∧ Q a b z
  | .nil, _, _ => .pure' nofun
  | .same _, lo, hi | .run .., lo, hi => by
    simp only [mergeLeaf, cond_eq_ite]
    split
    · rename_i e
      exact .pure' fun k z _ _ g => ⟨z, z, g, Cells.eq_of_equal e ▸ g, refl z⟩
    · exact (mergeEach_good h _ _ _ _ _ _).mono fun t g k z p q e => (g k z p q e).resolve_left nofun
  | .split p a b, lo, hi => by
    simp only [mergeLeaf, cond_eq_ite, Nat.ble_eq]
    split
    · exact (mergeLeaf_good n x a lo hi).mono fun t g k z p q e => by rw [Cells.get_split, if_neg (by omega)]; exact g k z p q e
    split
    · exact (mergeLeaf_good n x b lo hi).mono fun t g k z p q e => by rw [Cells.get_split, if_pos (by omega)]; exact g k z p q e
    refine (mergeLeaf_good n x b p hi).bind' fun r => (mergeLeaf_good n x a lo p).bind' fun l => .pure' fun g1 g2 k z u v e => ?_
    rw [Cells.get_split] at e ⊢
    split at e <;> rename_i w <;> simp only [w, if_true, if_false]
    · exact g2 k z w v e
    · exact g1 k z u (by omega) e

theorem mergeCells_good (n : Nat) : ∀ x y lo hi, Good F σ (mergeCells c n x y lo hi) fun t => ∀ k z, lo ≤ k → k < hi → t.get k = some z →
    ∃ a b, x.get k = some a ∧ y.get k = some b ∧ Q a b z
  | .nil, _, _, _ => .pure' nofun
  | .same _, _, _, _ | .run .., _, _, _ => mergeLeaf_good h refl n _ _ _ _
  | .split p a b, y, lo, hi => by
    simp only [mergeCells, cond_eq_ite, Nat.ble_eq]
    split
    · exact (mergeCells_good n a y lo hi).mono fun t g k z p q e => by rw [Cells.get_split, if_neg (by omega)]; exact g k z p q e
    split
    · exact (mergeCells_good n b y lo hi).mono fun t g k z p q e => by rw [Cells.get_split, if_pos (by omega)]; exact g k z p q e
    refine (mergeCells_good n b _ p hi).bind' fun r => (mergeCells_good n a _ lo p).bind' fun l => .pure' fun g1 g2 k z u v e => ?_
    rw [Cells.get_split] at e ⊢
    split at e <;> rename_i w <;> simp only [w, if_true, if_false]
    · rw [← Cells.get_part y w v]; exact g2 k z w v e
    · rw [← Cells.get_part y u (show k < p by omega)]; exact g1 k z u (by omega) e
end

theorem allLive_spec {t : Trie Obj} : ∀ {n}, allLive t n = true → ∀ i, i < n → (t.get i).isSome
  | n + 1, h, i, hi => by
    simp only [allLive, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e ▸ h.1
    · exact allLive_spec h.2 i (by omega)

theorem initNums_some {ew : Nat} (h8 : ew ≤ 8) : ∀ {l : List Init} {r : List Num}, initNums ew l = some r →
    (l.flatMap Init.cells).length = ew * r.length ∧ ∀ i a, r[i]? = some a → ∃ x, a.Is σ x ∧ x < 256 ^ ew ∧
      ∀ t, t < ew → (l.flatMap Init.cells)[ew * i + t]? = some (.byte (UInt8.ofNat (x >>> (8 * t))))
  | [], _, h => by cases h; simp
  | .pad _ :: _, _, h | .val _ (.ptr _) :: _, _, h | .val _ (.fn _) :: _, _, h | .val _ .unset :: _, _, h => by simp [initNums] at h
  | .val n (.int x) :: l, r, h => by
    simp only [initNums] at h
    generalize e : (_ && _) = t at h
    cases t <;> simp only [cond_true, cond_false, reduceCtorEq, Option.map_eq_some_iff] at h
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at e
    obtain ⟨rfl, hx⟩ := e
    obtain ⟨r, e, rfl⟩ := h
    obtain ⟨h1, h2⟩ := initNums_some h8 e
    have hc : Init.cells (.val n (.int x)) = bytes (le n x) := by simp [Init.cells, encode_int]
    simp only [List.flatMap_cons, hc, List.length_append, length_bytes, length_le, h1, List.length_cons, Nat.mul_succ]
    refine ⟨by omega, fun i a ea => ?_⟩
    cases i with
    | zero =>
      cases ea
      have : 256 ^ n ≤ 256 ^ 8 := Nat.pow_le_pow_right (by omega) h8
      refine ⟨x, ⟨by simp only [den_cst_eq, BitVec.toNat_ofNat]; omega, Nat.le_refl _⟩, hx, fun t ht => ?_⟩
      rw [List.getElem?_append_left (by simpa using ht)]
      simp [bytes, le, ht]
    | succ i =>
      obtain ⟨y, a1, a2, a3⟩ := h2 i a (by simpa using ea)
      refine ⟨y, a1, a2, fun t ht => ?_⟩
      rw [List.getElem?_append_right (by simp [Nat.mul_succ]; omega), ← a3 t ht]
      congr 1; simp [Nat.mul_succ]; omega

theorem globsOf_get : ∀ {l : List (Nat × List Init)} {k g : Nat} {o : Obj}, (globsOf l k).get g = some o →
    ∃ d, k ≤ g ∧ l[g - k]? = some d ∧ globOf d = some o
  | [], _, _, _, h => by simp [globsOf] at h
  | d :: l, k, g, o, h => by
    have step : (globsOf l (k + 1)).get g = some o → ∃ d', k ≤ g ∧ (d :: l)[g - k]? = some d' ∧ globOf d' = some o := fun h => by
      obtain ⟨d', a, b, c⟩ := globsOf_get h
      exact ⟨d', by omega, by rw [show g - k = g - (k + 1) + 1 by omega]; simpa using b, c⟩
    unfold globsOf at h
    split at h
    · rw [Trie.get_set] at h
      split at h
      · cases h; subst g; exact ⟨d, Nat.le_refl _, by simp, by assumption⟩
      · exact step h
    · exact step h

end NistP.Edge.Sym
