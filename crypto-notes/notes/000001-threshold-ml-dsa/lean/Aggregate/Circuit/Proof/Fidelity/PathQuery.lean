import Aggregate.Circuit.Proof.Fidelity.PathClimb

open Finset

namespace Aggregate.Iop.Fidelity.Paths

open Aggregate.Iop.Fidelity.Transcript

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {lb : R → ℕ → R} {σ : ℕ → K}

def partSum (σ : ℕ → K) (hi : List (Lc R)) (parts : List (ℕ × Lc R)) : R :=
  (parts.map fun p => evs σ hi p.1 * ev σ p.2).sum

theorem le_pow2 (n : ℕ) : n ≤ pow2 n ∧ 0 < pow2 n := by
  unfold pow2; split_ifs with h
  · omega
  · have := Nat.lt_log2_self (n := n - 1)
    exact ⟨by omega, by positivity⟩

theorem spec_slice (w v : List (Lc R)) (a : ℕ) :
    Spec X σ (dot X.O w ((v.drop a).take w.length)) fun d => w.length ≤ v.length - a ∧
      ev σ d = ∑ c ∈ range w.length, evs σ w c * evs σ v (a + c) :=
  (spec_dot _ _).mono fun _ _ ⟨h1, h2⟩ => ⟨by simp at h1; omega, h2.trans (sum_congr rfl fun c hc => by
    rw [evs_take (mem_range.1 hc), evs_drop])⟩

theorem spec_part (lo : List (Lc R)) (p i : ℕ) (w : List (Lc R)) :
    Spec X σ (part X.O lo p i w) fun x => x.1 = p / pow2 lo.length + i ∧
      w.length ≤ lo.length - p % pow2 lo.length ∧
      ev σ x.2 = ∑ c ∈ range w.length, evs σ w c * evs σ lo (p % pow2 lo.length + c) :=
  (spec_slice _ _ _).bind fun _ => .pure fun _ h => ⟨rfl, h⟩

def weightAt (σ : ℕ → K) (words : Bool) (t : Opened R) (lo hi : List (Lc R)) (c : ℕ) : R :=
  if words then match t.weights with
    | some v => evs σ hi 0 * evs σ v c
    | none => evs σ hi ((t.col0 + c) / pow2 lo.length) * evs σ lo ((t.col0 + c) % pow2 lo.length)
  else 0

theorem spec_atCall (words : Bool) (t : Opened R) (lo hi : List (Lc R)) (k : ℕ) (w : List (Lc R))
    (b : List (ℕ × Lc R)) : Spec X σ (atCall X.O words t lo k w b) fun b' => partSum σ hi b' =
      partSum σ hi b + ∑ c ∈ range w.length, evs σ w c * weightAt σ words t lo hi (16 * k + c) := by
  unfold atCall weightAt
  cases words
  · exact .pure fun _ => by simp
  cases t.weights with
  | some v =>
    exact (spec_slice _ _ _).bind fun d => .pure fun _ h => by
      simp only [partSum, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, h.2, mul_sum, if_true]
      exact congrArg _ (sum_congr rfl fun _ _ => by ring)
  | none =>
    exact (spec_part _ _ _ _).bind fun d => .pure fun _ ⟨h1, h2, h3⟩ => by
      simp only [partSum, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, h1, h3, mul_sum, if_true]
      refine congrArg _ (sum_congr rfl fun c hc => ?_)
      obtain ⟨l1, l2⟩ := le_pow2 lo.length
      have hc := mem_range.1 hc
      have e := Nat.div_add_mod (t.col0 + 16 * k) (pow2 lo.length)
      have := (Nat.div_mod_unique l2 (a := t.col0 + (16 * k + c))
        (c := (t.col0 + 16 * k) % pow2 lo.length + c) (d := (t.col0 + 16 * k) / pow2 lo.length)).2
        ⟨by omega, by omega⟩
      rw [this.1, this.2]; ring

theorem after_sum (hi : List (Lc R)) (W : ℕ → R) (n k : ℕ) (ws : List (Lc R)) (b b' : List (ℕ × Lc R))
    (hn : 16 * n ≤ ws.length) (h : After (fun k w b b' => partSum σ hi b' =
      partSum σ hi b + ∑ c ∈ range w.length, evs σ w c * W (16 * k + c)) n k ws b b') :
    partSum σ hi b' = partSum σ hi b + ∑ c ∈ range ws.length, evs σ ws c * W (16 * k + c) := by
  induction n generalizing k ws b with
  | zero => exact h
  | succ n ih =>
    obtain ⟨b₁, h1, h2⟩ := h
    have := ih _ _ _ (by simp; omega) h2
    obtain ⟨m, hm⟩ : ∃ m, ws.length = 16 + m := ⟨ws.length - 16, by omega⟩
    rw [this, h1, hm, sum_range_add, List.length_take, List.length_drop, hm, min_eq_left (by omega),
      Nat.add_sub_cancel_left, add_assoc]
    congr 2
    · exact sum_congr rfl fun c hc => by rw [evs_take (mem_range.1 hc)]
    · exact sum_congr rfl fun c _ => by rw [evs_drop, show 16 * (k + 1) + c = 16 * k + (16 + c) by ring]

theorem evs_words {w : List (Lc R)} (h : ∀ a ∈ w, IsWord σ a) (c : ℕ) :
    evs σ w c = algebraMap K R ((w.map (vk σ)).getD c 0) := by
  rw [getD_vk]
  by_cases hc : c < w.length
  · rw [evs, List.getD_eq_getElem _ _ hc]; exact h _ (List.getElem_mem hc)
  · rw [evs, List.getD_eq_default _ _ (by omega), vk_nil]; simp

theorem sum_blocks (F : ℕ → R) (l A : ℕ) :
    ∑ a ∈ range A, ∑ c ∈ range l, F (a * l + c) = ∑ j ∈ range (A * l), F j := by
  induction A with
  | zero => simp
  | succ A ih => rw [sum_range_succ, ih, add_mul, one_mul, sum_range_add]

theorem sum_forall₂ {α : Type} {f : ℕ → R} {g : α → R} {n : ℕ} {l : List α}
    (h : List.Forall₂ (fun a x => g x = f a) (List.range n) l) :
    (l.map g).sum = ∑ a ∈ range n, f a := by
  have : l.map g = (List.range n).map f := by
    generalize List.range n = r at h
    induction h with
    | nil => rfl
    | cons a _ ih => simp [a, ih]
  rw [this]; rfl

theorem spec_elemParts (t : Opened R) (lo hi row : List (Lc R)) :
    Spec X σ (elemParts X.O t lo row) fun ps => t.col0 = 0 → (∀ a ∈ row, IsWord σ a) →
      partSum σ hi ps = ∑ j ∈ range ((row.length + 3) / 4),
        elem X (((row.map (vk σ)).drop (4 * j)).take 4) *
          (evs σ hi (j / pow2 lo.length) * evs σ lo (j % pow2 lo.length)) := by
  obtain ⟨l1, l2⟩ := le_pow2 lo.length
  obtain ⟨c1, c2⟩ := chunks_spec (n := 4) (by norm_num) row.length row le_rfl
  refine (spec_seq _ (fun w v => ev σ v = ∑ p ∈ range 4, evs σ w p * X.O.y p) _ fun w _ =>
    (spec_join w).mono fun _ _ h => h.2.2).bind fun e => (spec_each _ _ _ fun a _ =>
    (spec_part lo t.col0 a _).mono (Ψ := fun x => t.col0 = 0 → evs σ hi x.1 * ev σ x.2 =
      ∑ c ∈ range (pow2 lo.length), evs σ e (a * pow2 lo.length + c) *
        (evs σ hi ((a * pow2 lo.length + c) / pow2 lo.length) *
          evs σ lo ((a * pow2 lo.length + c) % pow2 lo.length)))
      fun x _ hx h0 => ?_).mono fun ps _ hp he h0 hw => ?_
  · obtain ⟨h1, -, h3⟩ := hx
    rw [h1, h3, h0, Nat.zero_div, Nat.zero_mod, zero_add, mul_sum]
    refine (sum_subset (range_mono (List.length_take_le _ _)) fun c _ hc => by
      rw [evs_past (l := List.take _ _) (Nat.le_of_not_lt fun z => hc (mem_range.2 z))]; simp).trans
      (sum_congr rfl fun c hc => ?_)
    have hc := mem_range.1 hc
    have := (Nat.div_mod_unique l2 (a := a * pow2 lo.length + c) (c := c) (d := a)).2 ⟨by ring, hc⟩
    rw [evs_take hc, evs_drop, this.1, this.2, zero_add]; ring
  · have len : e.length = (row.length + 3) / 4 := by rw [← he.length_eq, c1]; rfl
    rw [partSum, sum_forall₂ (hp.imp fun _ _ h => h h0), sum_blocks
      (fun j => evs σ e j * (evs σ hi (j / pow2 lo.length) * evs σ lo (j % pow2 lo.length))), ← len]
    have cover : e.length ≤ (e.length + pow2 lo.length - 1) / pow2 lo.length * pow2 lo.length := by
      have := Nat.div_add_mod' (e.length + pow2 lo.length - 1) (pow2 lo.length)
      have := Nat.mod_lt (e.length + pow2 lo.length - 1) l2
      omega
    refine (sum_subset (range_mono cover) fun c _ hc => by
      rw [evs_past (by simpa using hc)]; simp).symm.trans (sum_congr rfl fun j hj => ?_)
    have := getD_rel (P := fun w v => ev σ v = ∑ p ∈ range 4, evs σ w p * X.O.y p)
      he (x := []) (y := []) (by simp [evs]) j
    rw [evs, this, c2, elem, ← List.map_drop, ← List.map_take]
    congr 1
    exact sum_congr rfl fun p _ => by
      rw [evs_words fun a ha => hw a (List.mem_of_mem_drop (List.mem_of_mem_take ha))]

def Reaches (X : Model K R) (σ : ℕ → K) (salt : ℕ → Lc R) (s : QuerySet R) (x : ℕ)
    (cur row : List (Lc R)) (kids : List (List (Lc R))) : Prop :=
  PathAt X σ salt s.tag s.dl s.dn s.steps (⟨row, [], [], cur, (), kids⟩ : Path R Unit) x

theorem row_sum (s : QuerySet R) (lo hi : List (Lc R)) (t : Opened R) (b : List (ℕ × Lc R))
    (p : Path R (List (ℕ × Lc R))) : Spec X σ (moreParts X.O s.words t lo p.row)
    fun more => (s.words = false → t.col0 = 0) → PathBase σ t.wd (fun k w b b' => partSum σ hi b' =
      partSum σ hi b + ∑ c ∈ range w.length, evs σ w c * weightAt σ s.words t lo hi (16 * k + c)) b p →
      partSum σ hi (p.out ++ more) =
        partSum σ hi b + rowSum X σ s.words t lo hi (p.row.map (vk σ)) := by
  unfold moreParts
  cases hw : s.words
  · refine (spec_elemParts t lo hi p.row).mono fun more _ h h0 ⟨b1, b2, b3⟩ => ?_
    have := after_sum hi _ _ _ _ _ _ (by omega) b3
    simp only [weightAt, Bool.false_eq_true, if_false, mul_zero, sum_const_zero, add_zero] at this
    have e := h (h0 rfl) b2
    simp only [partSum] at this e
    simp only [partSum, List.map_append, List.sum_append, this, e, rowSum, Bool.false_eq_true,
      if_false, b1]
  · refine .pure fun _ _ ⟨b1, b2, b3⟩ => ?_
    rw [List.append_nil, after_sum hi _ _ _ _ _ _ (by omega) b3, b1]
    simp only [rowSum, weightAt, if_true, mul_zero, zero_add, evs_words b2]
    rfl

theorem spec_openTree (H : Hashes X σ) (L : Laws X lb) (salt : ℕ → Lc R) (s : QuerySet R)
    (lo hi : List (Lc R)) (v : Qv R) (t : Opened R) :
    Spec X σ (openTree X.O salt s lo v t) fun c => s.steps.sum ≤ s.depth →
      (s.words = false → t.col0 = 0) → ∃ cur row kids, c.cur = v.cur ++ [cur] ∧
      c.rows = v.rows ++ [row] ∧ c.kids = v.kids ++ [kids] ∧ row.length = t.wd ∧
      partSum σ hi c.parts = partSum σ hi v.parts + rowSum X σ s.words t lo hi (row.map (vk σ)) ∧
      (v.sels = none → ∃ x < 2 ^ s.depth, Spells σ c.bits s.depth x ∧
        ∃ g, c.sels = some g ∧ Sels σ g s.steps x ∧ Reaches X σ salt s x cur row kids) ∧
      ∀ g, v.sels = some g → c.bits = v.bits ∧ c.sels = some g ∧
        ∀ x, Sels σ g s.steps x → Reaches X σ salt s x cur row kids := by
  unfold openTree topBits
  cases hv : v.sels with
  | none =>
    refine (spec_first H L _ salt _ _ _ _ _ _ _ _ (spec_atCall s.words t lo hi)).bind fun p =>
      Spec.bind (Φ := fun w : Qv R => w.cur = v.cur ∧ w.rows = v.rows ∧ w.kids = v.kids ∧ w.sels = some p.sels ∧
        ∃ top, w.bits = p.bits ++ top ∧ top.length = s.depth - p.bits.length ∧
          ∀ a ∈ top, ev σ a = 0 ∨ ev σ a = 1)
      ((spec_seq _ _ _ fun _ _ => spec_hintK).bind fun top => (spec_allBits top).bind fun _ =>
        .pure fun _ hb hl => ⟨rfl, rfl, rfl, rfl, top, rfl, by simpa using hl.length_eq.symm, hb⟩) fun w =>
      (row_sum s lo hi t v.parts p).bind fun more => .pure
        fun _ hm ⟨w1, w2, w7, w3, top, w4, w5, w6⟩ ⟨pb, x, hx, p1, p2, p3⟩ hs h0 => ?_
    obtain ⟨y, hy, sy, -⟩ := exists_spells L top w6
    have d : s.steps.sum + top.length = s.depth := by rw [w5, p1.1]; omega
    have m := (join_index (x := y) hx).1
    refine ⟨p.cur, p.row, p.kids, by rw [w1], by rw [w2], by rw [w7], pb.1, hm h0 pb, fun _ => ⟨x + 2 ^ s.steps.sum * y,
      d ▸ join_lt hx hy, ?_, p.sels, w3, p2.congr (by rw [m, Nat.mod_eq_of_lt hx]),
      ClimbsBy.congr (fun _ _ => rfl) (by rw [m, Nat.mod_eq_of_lt hx]) (fun _ _ => rfl) p3⟩, by simp⟩
    rw [← d]; simp only [w4]; exact Spells.append p1 hx sy
  | some g =>
    exact (spec_second H _ salt _ _ _ _ _ g _ _ _ (spec_atCall s.words t lo hi)).bind fun p =>
      Spec.bind (Φ := fun w : Qv R => w = v) (.pure fun _ => rfl) fun w =>
      (row_sum s lo hi t v.parts p).bind fun more => .pure fun _ hm hw ⟨pb, p1⟩ _ h0 =>
        ⟨p.cur, p.row, p.kids, by rw [hw], by rw [hw], by rw [hw], pb.1, hm h0 pb, by simp, fun g' e => by
          obtain rfl := Option.some.inj e
          exact ⟨by rw [hw], by rw [hw]; exact hv, p1⟩⟩

def noTree : Opened R := ⟨0, [], 0, none⟩

def Done (X : Model K R) (σ : ℕ → K) (salt : ℕ → Lc R) (s : QuerySet R) (lo hi : List (Lc R))
    (n : ℕ) (v : Qv R) (x : ℕ) : Prop :=
  x < 2 ^ s.depth ∧ Spells σ v.bits s.depth x ∧ (∃ g, v.sels = some g ∧ Sels σ g s.steps x) ∧
    v.cur.length = n ∧ (v.rows.length = n ∧ v.kids.length = n) ∧
    (∀ i < n, (v.rows.getD i []).length = (s.trees.getD i noTree).wd ∧
      Reaches X σ salt s x (v.cur.getD i []) (v.rows.getD i []) (v.kids.getD i [])) ∧
    partSum σ hi v.parts = ∑ i ∈ range n,
      rowSum X σ s.words (s.trees.getD i noTree) lo hi ((v.rows.getD i []).map (vk σ))

theorem getD_snoc {α : Type} (l : List α) (a d : α) : (l ++ [a]).getD l.length d = a := by simp

theorem spec_query (H : Hashes X σ) (L : Laws X lb) (salt : ℕ → Lc R) (s : QuerySet R)
    (lo hi : List (Lc R)) : Spec X σ (turns (openTree X.O salt s lo) s.trees {}) fun v =>
      s.steps.sum ≤ s.depth → (s.words = false → ∀ t ∈ s.trees, t.col0 = 0) → s.trees ≠ [] →
      ∃ x, Done X σ salt s lo hi s.trees.length v x := by
  refine (spec_turns _ (fun done v => s.steps.sum ≤ s.depth →
    (s.words = false → ∀ t ∈ s.trees, t.col0 = 0) →
    (done = [] ∧ v = {}) ∨ ∃ x, Done X σ salt s lo hi done.length v x) s.trees
    (fun done t rest b e => (spec_openTree H L salt s lo hi b t).mono fun c _ h ih hs h0 => ?_)
    s.trees [] {} rfl).mono fun v _ h hs h0 ne =>
      (h (fun _ _ => .inl ⟨rfl, rfl⟩) hs h0).resolve_left fun z => ne z.1
  obtain ⟨cur, row, kids, c1, c2, c7, c3, c4, c5, c6⟩ := h hs fun hw => h0 hw t (by simp [e])
  have et : s.trees.getD done.length noTree = t := by simp [e]
  right
  rcases ih hs h0 with ⟨rfl, rfl⟩ | ⟨x, d1, d2, ⟨g, d3, d4⟩, d5, ⟨d6, d9⟩, d7, d8⟩
  · obtain ⟨x, x1, x2, g, x3, x4, x5⟩ := c5 rfl
    simp only [List.length_nil] at et
    refine ⟨x, x1, x2, ⟨g, x3, x4⟩, by simp [c1], by simp [c2, c7], fun i hi => ?_, ?_⟩
    · obtain rfl : i = 0 := by simpa using hi
      rw [c1, c2, c7, et]; exact ⟨c3, x5⟩
    · rw [c4, c2]; simp only [List.nil_append, List.length_singleton, sum_range_one, et]
      simp [partSum]
  · obtain ⟨x1, x2, x3⟩ := c6 g d3
    have r1 : c.cur.getD done.length [] = cur := by rw [c1, ← d5, getD_snoc]
    have r2 : c.rows.getD done.length [] = row := by rw [c2, ← d6, getD_snoc]
    have r4 : c.kids.getD done.length [] = kids := by rw [c7, ← d9, getD_snoc]
    have r3 : ∀ i < done.length, c.rows.getD i [] = b.rows.getD i [] := fun i hi => by
      rw [c2, List.getD_append _ _ _ _ (by omega)]
    refine ⟨x, d1, x1 ▸ d2, ⟨g, x2, d4⟩, by simp [c1, d5], by simp [c2, d6, c7, d9],
      fun i hi => ?_, ?_⟩
    · rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [r3 i hi, c1, c7, List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
        exact d7 i hi
      · rw [r1, r2, r4, et]; exact ⟨c3, x3 x d4⟩
    · rw [List.length_append, List.length_singleton, sum_range_succ, c4, d8, r2, et]
      exact congrArg (· + _) (sum_congr rfl fun i hi => by rw [r3 i (mem_range.1 hi)])

def CapOk (σ : ℕ → K) (s : QuerySet R) (x : ℕ × ℕ) (v : Qv R) : Prop :=
  ∀ n < 2 ^ s.depth, Spells σ v.bits s.depth n → x.1 ≤ s.capb → s.capb ≤ s.depth →
    n / 2 ^ (s.depth - x.1) = x.2 → ∀ y ∈ s.trees.zip v.cur, y.1.cap.length = 2 ^ s.capb →
    ∀ i < 7, wordAt σ y.2 i = wordAt σ (y.1.cap.getD (n / 2 ^ (s.depth - s.capb)) []) i

theorem spec_capEntry (s : QuerySet R) (x : ℕ × ℕ) (v : Qv R) :
    Spec X σ (capEntry X.O s x v) fun _ => CapOk σ s x v := by
  refine (spec_selectors _).bind fun sel => (spec_seq _ _ _ fun y _ => spec_selected _ sel _ y.2).bind
    fun _ => .pure fun _ hy hs n hn sp h1 h2 h3 y my hc i hi => ?_
  obtain ⟨k, hk⟩ : ∃ k, s.capb = x.1 + k := ⟨s.capb - x.1, by omega⟩
  obtain ⟨h, hh⟩ : ∃ h, s.depth = s.capb + h := ⟨s.depth - s.capb, by omega⟩
  have e1 : s.capb - x.1 = k := by omega
  have e2 : s.depth - s.capb = h := by omega
  have e3 : s.depth - x.1 = h + k := by omega
  simp only [e1, e2, e3] at hy hs h3 ⊢
  have len : ((v.bits.drop h).take k).length = k := by simp [sp.1]; omega
  rw [len] at hs
  have lt : n / 2 ^ h % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have top : x.2 < 2 ^ x.1 := by
    rw [← h3, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; convert hn using 2; omega
  have room : x.2 * 2 ^ k + 2 ^ k ≤ 2 ^ s.capb := by
    rw [hk, pow_add, ← add_one_mul]; exact Nat.mul_le_mul_right _ top
  have := forall_of hy y my _ lt (hs _ lt ⟨len, fun j hj => by
    rw [evs_take hj, evs_drop, sp.2 _ (by omega)]
    simp [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hj, add_comm]⟩)
    (by simp [hc]; omega) i hi
  refine wordAt_of_evs (this.trans ?_)
  have idx : n / 2 ^ h = x.2 * 2 ^ k + n / 2 ^ h % 2 ^ k := by
    rw [← h3, pow_add, ← Nat.div_div_eq_div_mul, Nat.div_add_mod']
  congr 1
  conv_rhs => rw [idx]
  simp [List.getD_eq_getElem?_getD, lt]

theorem spec_caps (s : QuerySet R) (qs : List (Qv R)) : Spec X σ (caps X.O s qs) fun _ =>
    ∀ j < (strata s.fam).length, CapOk σ s ((strata s.fam).getD j (0, 0)) (qs.getD j {}) := by
  refine (spec_eachFold _ (fun done q0 => q0 = (strata done).length ∧
    ∀ j < q0, CapOk σ s ((strata done).getD j (0, 0)) (qs.getD j {})) s.fam 0
    fun done f _ q0 _ => (spec_each _ _ _ fun j _ => spec_capEntry s (f, rev j f) _).bind fun _ =>
      .pure fun _ h ⟨i1, i2⟩ => ?_).mono fun _ _ h => by
    obtain ⟨a, b⟩ := h ⟨rfl, by simp⟩; exact a ▸ b
  have e : strata (done ++ [f]) = strata done ++ (List.range (2 ^ f)).map fun j => (f, rev j f) := by
    simp [strata]
  refine ⟨by simp [e, i1], fun j hj => ?_⟩
  by_cases c : j < q0
  · rw [e, List.getD_append _ _ _ _ (i1 ▸ c)]; exact i2 j c
  · obtain ⟨j, rfl⟩ : ∃ i, j = q0 + i := ⟨j - q0, by omega⟩
    have hj : j < 2 ^ f := by omega
    rw [e, List.getD_append_right _ _ _ _ (by omega), ← i1, Nat.add_sub_cancel_left]
    simpa [List.getD_eq_getElem?_getD, hj] using forall_of h j (by simpa using hj)

theorem spec_factor (L : Laws X lb) (basis : List ℕ) (q bits : List (Lc R)) (b : ℕ) :
    Spec X σ (factor X.O basis q bits b) fun c => ∀ e, ∀ y < 2 ^ e, Spells σ bits e y →
      ev σ c = evs σ q b + algebraMap K R (omega X basis (y >>> b)) := by
  refine (spec_combK _ _).bind fun c => .pure fun _ h e y hy sp => ?_
  rw [ev_add, h.2, comb_eq L, omega, map_sum]
  refine congrArg _ ?_
  have z : ∀ i, evs σ (bits.drop b) i = if (y >>> b).testBit i then 1 else 0 := fun i => by
    rw [evs_drop, Nat.testBit_shiftRight]
    by_cases c : b + i < e
    · exact sp.2 _ c
    · rw [evs_past (by rw [sp.1]; omega), Nat.testBit_lt_two_pow
        (hy.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
  refine (sum_subset (range_mono (Nat.le_add_right _ basis.length)) fun i _ hi => by
    rw [evs_past (by simpa using hi), zero_mul]).trans
    ((sum_subset (range_mono (Nat.le_add_left _ _)) fun i _ hi => by
      rw [List.getD_eq_default _ _ (by simpa using hi), L.wd_zero, map_zero, mul_zero]).symm.trans
      (sum_congr rfl fun i _ => ?_))
  rw [z]; split_ifs <;> simp

theorem spec_batch (L : Laws X lb) (I : IndexClaims X σ) (basis : List ℕ) (n : ℕ)
    (hi q : List (Lc R)) (gamma : Lc R) (x : Lc R × List (List (Lc R))) (v : Qv R) :
    Spec X σ (batch X.O basis n hi q gamma x v) fun r => ∃ fs, r.2 = x.2 ++ [fs] ∧
      ∀ e, ∀ y < 2 ^ e, Spells σ v.bits e y → 1 ≤ n → Fields X σ fs y ∧
        ev σ r.1 = ev σ gamma * ev σ x.1 +
          ∏ b ∈ range n, (evs σ q b + algebraMap K R (omega X basis (y >>> b))) +
          partSum σ hi v.parts := by
  refine (I.indexFields _).bind fun fs => (spec_seq _ _ _ fun b _ => spec_factor L basis q v.bits b).bind
    fun ys => (spec_prod ys).bind fun pr => (spec_factor L basis q v.bits _).bind fun top =>
    (spec_dot _ _).bind fun u => .pure fun _ hu ht hp hy hf => ⟨fs, rfl, fun e y lt sp hn => ?_⟩
  obtain rfl : v.bits.length = e := sp.1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨hf.2 y lt sp, ?_⟩
  have tb := tab_of_range (hy.imp fun _ _ h => h _ y lt sp)
  simp only [Nat.add_sub_cancel] at tb ht
  rw [hu.2, ← zip_sum, prod_range_succ, ← ht _ y lt sp, ← prod_congr rfl fun b hb => tb.2 b (mem_range.1 hb),
    ← tb.1, ← prod_evs, ← hp]
  simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.zip_map', List.map_map, partSum,
    add_assoc]
  rfl

theorem query_claim (H : Hashes X σ) (L : Laws X lb) (I : IndexClaims X σ) : QueryClaim X σ := by
  intro salt basis s lo hi q gamma u
  refine (spec_need _).bind fun _ => (spec_each _ _ _ fun _ _ => spec_query H L salt s lo hi).bind
    fun qs => (spec_caps s qs).bind fun _ => (spec_eachFold _ (fun done x => x.2.length = done.length ∧
      ∀ xs : ℕ → ℕ, 1 ≤ s.n →
        (∀ j < done.length, xs j < 2 ^ s.depth ∧ Spells σ (qs.getD j {}).bits s.depth (xs j)) →
        (∀ j < done.length, Fields X σ (x.2.getD j []) (xs j)) ∧
        ev σ x.1 = (List.range done.length).foldl (fun a j => ev σ gamma * a +
          ∏ b ∈ range s.n, (evs σ q b + algebraMap K R (omega X basis (xs j >>> b))) +
          partSum σ hi (qs.getD j {}).parts) (ev σ u)) qs (u, [])
      fun done v _ x e => (spec_batch L I basis s.n hi q gamma x v).mono
        fun r _ ⟨fs, r1, r2⟩ ⟨i1, i2⟩ => ⟨by simp [r1, i1], fun xs hn hx => ?_⟩).bind fun r =>
      .pure fun _ hr hc hq hs => ?_
  · rw [List.length_append, List.length_singleton] at hx ⊢
    have ev' : qs.getD done.length {} = v := by simp [e]
    obtain ⟨a1, a2⟩ := i2 xs hn fun j hj => hx j (by omega)
    obtain ⟨b1, b2⟩ := r2 _ _ (hx _ (by omega)).1 (ev' ▸ (hx _ (by omega)).2) hn
    refine ⟨fun j hj => ?_, by rw [List.range_succ, List.foldl_append, ← a2, b2, List.foldl_cons,
      List.foldl_nil, ev']⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [r1, List.getD_append _ _ _ _ (by omega)]; exact a1 j hj
    · rw [r1, ← i1, getD_snoc, i1]; exact b1
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨s1, -⟩, s2⟩, -⟩, -⟩, s3⟩, s4⟩, s5⟩ := hs
  have col : s.words = false → ∀ t ∈ s.trees, t.col0 = 0 := fun hw t ht => by
    have := (s5 t ht).2
    cases hx : t.weights <;> simp [hx, hw] at this
    exact this.1
  have len : qs.length = (strata s.fam).length := hq.length_eq.symm
  have all : ∀ j, ∃ x, j < qs.length → Done X σ salt s lo hi s.trees.length (qs.getD j {}) x := fun j => by
    by_cases hj : j < qs.length
    · obtain ⟨x, hx⟩ := forall_right hq _ (List.getElem_mem hj) (by omega) col s3
      exact ⟨x, fun _ => by rwa [List.getD_eq_getElem _ _ hj]⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose xs hxs using all
  obtain ⟨r1, r2⟩ := hr ⟨rfl, fun _ _ _ => ⟨by simp, rfl⟩⟩
  obtain ⟨r3, r4⟩ := r2 xs (by omega) fun j hj => ⟨(hxs j hj).1, (hxs j hj).2.1⟩
  refine ⟨s2, s4, r1.trans len, len, xs, fun j hj => ?_, ?_⟩
  · have hj' := len ▸ hj
    obtain ⟨d1, d2, -, d3, d4, d5, -⟩ := hxs j hj'
    refine ⟨d1, d2, r3 j hj', fun i => ?_⟩
    obtain ⟨e1, e2⟩ := d5 i i.2
    rw [List.getD_eq_getElem _ _ i.2] at e1
    have cap := (s5 _ (List.getElem_mem i.2)).1
    refine ⟨by simpa using e1, cap, fun top => ?_⟩
    have fr : (freeBits s.depth s.fam).getD j 0 = s.depth - ((strata s.fam).getD j (0, 0)).1 := by
      simp [freeBits, List.getD_eq_getElem?_getD, hj]
    have fam : ((strata s.fam).getD j (0, 0)).1 ≤ s.capb := by
      have := List.getElem_mem hj
      rw [← List.getD_eq_getElem _ (0, 0) hj] at this
      simp only [strata, List.mem_flatMap, List.mem_map] at this
      obtain ⟨f, hf, _, _, e⟩ := this
      simp only [strata]; rw [← e]; exact s4 f hf
    have mem : (s.trees[i], (qs.getD j {}).cur.getD i []) ∈ s.trees.zip (qs.getD j {}).cur := by
      generalize (qs.getD j {}).cur = cur at d3
      rw [List.getD_eq_getElem cur _ (i.2.trans_eq d3.symm)]
      exact List.mem_iff_getElem.2 ⟨i, by simp [d3], by simp⟩
    have := hc j hj _ d1 d2 fam (by omega) (fr ▸ top) _ mem cap
    rw [show s.depth - s.capb = s.steps.sum by omega] at this
    refine opens_at e2 ?_ this
    change _ < s.trees[i].cap.length
    rw [show s.trees[i].cap.length = _ from cap, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    convert d1 using 2; omega
  · change ev σ r.1 = _
    rw [r4, len]
    refine List.foldl_ext _ _ _ fun a j hj => ?_
    rw [(hxs j (len ▸ List.mem_range.1 hj)).2.2.2.2.2.2, Finset.sum_range]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [List.getD_eq_getElem _ _ i.2]; rfl)

end Aggregate.Iop.Fidelity.Paths
