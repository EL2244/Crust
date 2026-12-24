import Refine.SeedEngine.Proof.Full.Base
import Refine.SeedEngine.Proof.Program.Finish.Lines
import Refine.SeedEngine.Proof.Program.Finish.Small
/-! # The lines and block counts of a ring -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val snoc_val vec_eq word_eq le_max cuts)
open Build.Code (mem_at empty_eq word_wide snoc_nil)
open Build.Code.Rows (upto_eq upto_le upto_one Alike alike_eq blocksAt SplitsAt eights_at)

theorem sum_among {α : Type} [Inhabited α] (L : List α) (f : α → ℕ) {l : List ℕ} (h1 : l.Nodup) (h2 : ∀ i ∈ l, i < L.length) :
    (l.map fun i => f L[i]!).sum ≤ (L.map f).sum := by
  obtain ⟨l', p, s⟩ := List.subperm_of_subset (l₂ := List.range L.length) h1 fun i hi => List.mem_range.2 (h2 i hi)
  rw [← (p.map _).sum_eq]
  refine ((s.map _).sum_le_sum (by simp)).trans (le_of_eq (congrArg List.sum ?_))
  refine List.ext_getElem (by simp) fun i a b => ?_
  have : i < L.length := by simpa using b
  simp [this]
/-- What a line adds to the size of a program. -/
def weightOf (L : Line) : ℕ := (L.count.val + 1) * (L.form.products.val.length + 1) + joinedOf L
/-- The whole products of the dot of a line. -/
def dottedOf (L : Line) : ℕ := L.dot.elim 0 fun d => d.inner.val * d.outer.val
theorem dotted_le (L : Line) : dottedOf L ≤ joinedOf L := by
  unfold dottedOf joinedOf; cases L.dot <;> simp
theorem linesIn_snoc (P : Plan) (l : List ℕ) (i : ℕ) (ring : Ring) :
    linesIn P (l ++ [i]) ring = linesIn P l ring ++ if (line P i).ring = ring then [i] else [] := by
  unfold linesIn; rw [List.filter_append]; split <;> simp_all
theorem sizes_sum (P : Plan) {R : Ring × Ring × ℕ} (hR : ∀ i, (line P i).ring = R.1 → R.1 ≠ R.2.1 ∧ 0 < R.2.2) (l : List ℕ) :
    groups P l R + singles P l R ≤ (l.map fun i => weightOf (line P i)).sum := by
  induction l using List.reverseRecOn with
  | nil => simp [groups, singles, linesIn]
  | append_singleton l i ih =>
    unfold groups singles at *
    rw [linesIn_snoc, linesIn_snoc]
    have a (u) (hu : u ≤ (line P i).count.val) : u * (line P i).form.products.val.length ≤
      ((line P i).count.val + 1) * ((line P i).form.products.val.length + 1) := Nat.mul_le_mul (by omega) (by omega)
    by_cases e1 : (line P i).ring = R.1
    · have := a _ (upto_le (hR i e1).2)
      rw [if_pos e1, if_neg (e1 ▸ (hR i e1).1)]
      have := dotted_le (line P i)
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, weightOf, dottedOf] at *
      omega
    · have := a _ le_rfl
      rw [if_neg e1]
      split <;> simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, weightOf] at * <;>
        omega
theorem sizes_any [Mode] (h : Firm c n) {among : List ℕ} (ha : among.Nodup ∧ ∀ i ∈ among, i < c.plan.lines.val.length) {R : Ring × Ring × ℕ}
    (hR : ∀ i, (line c.plan i).ring = R.1 → R.1 ≠ R.2.1 ∧ 0 < R.2.2) : groups c.plan among R + singles c.plan among R ≤ n :=
  (sizes_sum _ hR _).trans ((sum_among c.plan.lines.val weightOf ha.1 ha.2).trans h.sums.2.2.1)
theorem rings_ok {R : Ring × Ring × ℕ} (hR : R ∈ rings) : R.1 ≠ R.2.1 ∧ 0 < R.2.2 ∧ R.2.2 ≤ 256 ∧ Served R.1 ∧ Served R.2.1 ∧ Whole R.2.1 := by
  simp only [rings, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl <;> simp [Served, PlainRing, Whole]
theorem sizes_le [Mode] (h : Firm c n) {among : List ℕ} (ha : among.Nodup ∧ ∀ i ∈ among, i < c.plan.lines.val.length) {R : Ring × Ring × ℕ}
    (hR : R ∈ rings) : groups c.plan among R + singles c.plan among R ≤ n :=
  sizes_any h ha fun _ _ => ⟨(rings_ok hR).1, (rings_ok hR).2.1⟩
theorem mul_eq (a b : Usize) (h : a.val * b.val < 2 ^ 32) : a * b = ok (word (a.val * b.val)) := by
  refine eq_ok ?_
  have := le_max h
  step as ⟨y, hy⟩
  exact word_eq hy
theorem joined_eq (L : Line) (h : dottedOf L < 2 ^ 32) : Line.joined L = ok (word (dottedOf L)) := by
  unfold Line.joined dottedOf at *
  cases e : L.dot with
  | none => exact congrArg ok Build.Code.zero_word.symm
  | some d =>
    rw [e] at h
    exact mul_eq _ _ h

theorem le_max' (x : Usize) : x.val ≤ Usize.max := by scalar_tac
theorem word_wide' (a : ℕ) (h : a ≤ Usize.max) : (word a).val = a := by
  show (BitVec.ofNat _ a).toNat = a
  rw [BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt ?_
  have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  omega
/-- Those of some lines that lie in a ring, where all rings modulo 2^n count as one, their groups of products, and their whole products
with those of stars and dots. -/
def alikeIn (P : Plan) (among : List ℕ) (ring : Ring) : List ℕ := among.filter fun i => Alike (line P i).ring ring
def starLanes (P : Plan) (L : Line) : ℕ := L.form.star.elim 0 fun a => (node P a.2.val).count.val
def groupsIn (P : Plan) (among : List ℕ) (R : Ring × Ring × ℕ) : ℕ :=
  ((alikeIn P among R.1).map fun i => upto (line P i).count.val R.2.2 * (line P i).form.products.val.length).sum
def singlesIn (P : Plan) (among : List ℕ) (R : Ring × Ring × ℕ) : ℕ :=
  ((alikeIn P among R.1).map fun i => starLanes P (line P i) + dottedOf (line P i)).sum +
    ((alikeIn P among R.2.1).map fun i => (line P i).count.val * (line P i).form.products.val.length).sum
theorem alikeIn_snoc (P : Plan) (l : List ℕ) (i : ℕ) (ring : Ring) :
    alikeIn P (l ++ [i]) ring = alikeIn P l ring ++ if Alike (line P i).ring ring then [i] else [] := by
  unfold alikeIn; rw [List.filter_append]; split <;> simp_all
theorem starLanes_le (P : Plan) (L : Line) : starLanes P L ≤ starOf P L := by
  unfold starLanes starOf starWires; cases L.form.star <;> simp
theorem sizes_wide (P : Plan) {R : Ring × Ring × ℕ} (l : List ℕ)
    (hR : ∀ i ∈ l, Alike (line P i).ring R.1 → ¬ Alike (line P i).ring R.2.1 ∧ 0 < R.2.2) :
    groupsIn P l R + singlesIn P l R ≤ (l.map fun i => weightOf (line P i) + starOf P (line P i)).sum := by
  induction l using List.reverseRecOn with
  | nil => simp [groupsIn, singlesIn, alikeIn]
  | append_singleton l i ih =>
    replace ih := ih fun j hj => hR j (List.mem_append_left _ hj)
    replace hR := hR i (by simp)
    unfold groupsIn singlesIn at *
    rw [alikeIn_snoc, alikeIn_snoc]
    have a (u) (hu : u ≤ (line P i).count.val) : u * (line P i).form.products.val.length ≤
      ((line P i).count.val + 1) * ((line P i).form.products.val.length + 1) := Nat.mul_le_mul (by omega) (by omega)
    by_cases e1 : Alike (line P i).ring R.1
    · have := a _ (upto_le (hR e1).2)
      rw [if_pos e1, if_neg (hR e1).1]
      have := dotted_le (line P i)
      have := starLanes_le P (line P i)
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, weightOf] at *
      omega
    · have := a _ le_rfl
      rw [if_neg e1]
      split <;> simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, weightOf] at * <;>
        omega
theorem sorted_wide [Mode] (h : Firm c n) (among : Slice Usize)
    (ha : (nats among.val).Nodup ∧ ∀ i ∈ among.val, i.val < c.plan.lines.val.length) (R : Ring × Ring × ℕ) (pack : Usize) (hp : pack.val = R.2.2)
    (hR : ∀ i ∈ nats among.val, (Alike (line c.plan i).ring R.1 → ¬ Alike (line c.plan i).ring R.2.1 ∧ 0 < R.2.2) ∧
      (Alike (line c.plan i).ring R.2.1 → (line c.plan i).ring = R.2.1))
    (hb : ((nats among.val).map fun i => weightOf (line c.plan i) + starOf c.plan (line c.plan i)).sum < 2 ^ 32) :
    Program.sorted c among R.1 R.2.1 pack =
      ok (vec ((alikeIn c.plan (nats among.val) R.1).map word), vec ((alikeIn c.plan (nats among.val) R.2.1).map word),
        word (groupsIn c.plan (nats among.val) R), word (singlesIn c.plan (nats among.val) R)) := by
  have hn := h.small
  have hL := h.lines_le
  have all : ∀ i ∈ nats among.val, i < c.plan.lines.val.length := fun i hi => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    exact ha.2 x hx
  have len : among.val.length ≤ c.plan.lines.val.length := by
    have := (List.subperm_of_subset (l₂ := List.range c.plan.lines.val.length) ha.1 fun i hi => List.mem_range.2 (all i hi)).length_le
    simpa [nats] using this
  unfold Program.sorted Program.sorted_loop
  refine range_eq _ (fun k => (vec ((alikeIn c.plan ((nats among.val).take k) R.1).map word),
    vec ((alikeIn c.plan ((nats among.val).take k) R.2.1).map word), word (groupsIn c.plan ((nats among.val).take k) R),
    word (singlesIn c.plan ((nats among.val).take k) R))) _ _ _ _ (by simp)
    (by simp [alikeIn, groupsIn, singlesIn, new_eq, Build.Code.zero_word]) ?_ ?_
  · intro k it it' _ hk e
    have hk : k.val < among.val.length := by simpa using hk
    have hi := ha.2 _ (mem_at hk)
    obtain ⟨r1, r2⟩ := hR _ (List.mem_map_of_mem (f := UScalar.val) (mem_at hk))
    generalize hx : among.val[k.val]! = x at hi r1 r2
    have tk : (nats among.val).take (k.val + 1) = (nats among.val).take k.val ++ [x.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [nats] using hk), ← hx, getElem!_pos among.val _ hk]; simp [nats]
    have hm : line c.plan x.val ∈ c.plan.lines.val := mem_at hi
    obtain ⟨hs, hstar, -⟩ := h.lines _ hm
    have tot : groupsIn c.plan ((nats among.val).take (k.val + 1)) R + singlesIn c.plan ((nats among.val).take (k.val + 1)) R < 2 ^ 32 :=
      ((sizes_wide _ _ fun i hi => (hR i (List.mem_of_mem_take hi)).1).trans
        (((List.take_sublist ..).map _).sum_le_sum fun _ _ => Nat.zero_le _)).trans_lt hb
    have l1 (r) : ((alikeIn c.plan ((nats among.val).take k.val) r).map word).length + 1 < 2 ^ 32 := by
      have := List.length_filter_le (fun i => decide (Alike (line c.plan i).ring r)) ((nats among.val).take k.val)
      simp only [List.length_map, alikeIn, List.length_take] at *
      omega
    have pu (r) : (vec ((alikeIn c.plan ((nats among.val).take k.val) r).map word)).push x =
        ok (vec ((alikeIn c.plan ((nats among.val).take k.val) r ++ [x.val]).map word)) := by
      rw [push_eq _ _ (by rw [vec_val (by have := l1 r; omega)]; exact l1 r), snoc, vec_val (by have := l1 r; omega)]; simp
    have li : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Line) c.plan.lines x = ok (line c.plan x.val) := idx _ _ hi
    simp only [Program.sorted_loop.body, e, bind_tc_ok, uncurry_apply_pair, sidx among k hk, hx, li, alike_eq, ringEq_eq]
    rw [tk] at tot ⊢
    unfold groupsIn singlesIn at *
    simp only [alikeIn_snoc] at tot ⊢
    by_cases e1 : Alike (line c.plan x.val).ring R.1
    · obtain ⟨e2, hpack⟩ := r1 e1
      simp only [if_pos e1, if_neg e2, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.append_nil, Nat.add_zero] at tot ⊢
      generalize ((alikeIn c.plan ((nats among.val).take k.val) R.1).map fun i =>
        upto (line c.plan i).count.val R.2.2 * (line c.plan i).form.products.val.length).sum = g at *
      generalize ((alikeIn c.plan ((nats among.val).take k.val) R.1).map fun i =>
        starLanes c.plan (line c.plan i) + dottedOf (line c.plan i)).sum = j at *
      generalize ((alikeIn c.plan ((nats among.val).take k.val) R.2.1).map fun i =>
        (line c.plan i).count.val * (line c.plan i).form.products.val.length).sum = w at *
      have u := upto_le (a := (line c.plan x.val).count.val) hpack
      have uv : (word (upto (line c.plan x.val).count.val R.2.2)).val = _ := word_wide' _ (u.trans (le_max' _))
      have large : R.1 ≠ .Large := by
        rintro z
        rcases e1 with a | ⟨-, _, a⟩
        · rcases wide_ok (a.trans z ▸ hs) with ((a | a | a | a) | a | a) | ⟨-, _, a | a⟩ <;> cases a
        · cases z.symm.trans a
      simp only [e1, decide_true, if_true, pu, bind_tc_ok, upto_eq _ pack (by omega), hp, large, decide_false, Bool.false_eq_true, if_false,
        bind_assoc, Std.uncurry_apply_pair]
      rw [mul_eq _ _ (by rw [uv]; simp; omega), bind_tc_ok, uv, add_eq _ _ (by rw [word_val (by omega), word_val (by simp; omega)]; simp; omega),
        bind_tc_ok, joined_eq _ (by omega), bind_tc_ok, add_eq _ _ (by rw [word_val (by omega), word_val (by omega)]; omega), bind_tc_ok,
        word_val (by omega), word_val (by simp; omega), word_val (by omega), word_val (by omega)]
      unfold starLanes at tot ⊢
      cases st : (line c.plan x.val).form.star with
      | none => simp [Nat.add_right_comm]
      | some a =>
        have := (hstar a.2.val (by simp [starWires, st])).2
        simp only [st, Option.elim] at tot
        simp only [unc, count_at c _ this, bind_tc_ok, wire]
        rw [add_eq _ _ (by rw [word_val (by omega)]; omega), bind_tc_ok, word_val (by omega)]
        simp only [Option.elim, alloc.vec.Vec.len_val, alloc.vec.Vec.length, List.map_append, List.map_cons, List.map_nil]
        congr 7; omega
    · simp only [e1, decide_false, Bool.false_eq_true, if_false, List.append_nil] at tot ⊢
      by_cases e2 : (line c.plan x.val).ring = R.2.1
      · simp only [if_pos (show Alike _ _ from .inl e2), List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero] at tot ⊢
        generalize ((alikeIn c.plan ((nats among.val).take k.val) R.1).map fun i =>
          starLanes c.plan (line c.plan i) + dottedOf (line c.plan i)).sum = j at *
        simp only [e2, decide_true, if_true, pu, bind_tc_ok]
        rw [mul_eq _ _ (by simp; omega), bind_tc_ok, add_eq _ _ (by rw [word_val (by omega), word_val (by simp; omega)]; simp; omega),
          bind_tc_ok, word_val (by omega), word_val (by simp; omega)]
        simp [Nat.add_assoc]
      · simp only [e2, if_neg (mt r2 e2), decide_false, Bool.false_eq_true, if_false, List.append_nil]
  · intro it it' e
    simp only [Program.sorted_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [nats])]
theorem sorted_any (h : Firm c n) (among : Slice Usize) (ha : (nats among.val).Nodup ∧ ∀ i ∈ among.val, i.val < c.plan.lines.val.length)
    (R : Ring × Ring × ℕ) (pack : Usize) (hp : pack.val = R.2.2) (hR : Served R.1 → R.1 ≠ R.2.1 ∧ 0 < R.2.2) :
    Program.sorted c among R.1 R.2.1 pack =
      ok (vec ((linesIn c.plan (nats among.val) R.1).map word), vec ((linesIn c.plan (nats among.val) R.2.1).map word),
        word (groups c.plan (nats among.val) R), word (singles c.plan (nats among.val) R)) := by
  have all : ∀ i ∈ nats among.val, i < c.plan.lines.val.length := fun i hi => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    exact ha.2 x hx
  have sv (i) (hi : i ∈ nats among.val) : Served (line c.plan i).ring := (h.lines _ (mem_at (all i hi))).1.served
  have al (i) (hi : i ∈ nats among.val) (r) : Alike (line c.plan i).ring r ↔ (line c.plan i).ring = r := or_iff_left fun ⟨⟨k, e⟩, _⟩ => by
    have := sv i hi
    simp [e, Served, PlainRing] at this
  have e (r) : alikeIn c.plan (nats among.val) r = linesIn c.plan (nats among.val) r := List.filter_congr fun i hi => by simp [al i hi]
  have z (i) (hi : i ∈ nats among.val) : (line c.plan i).form.star = none := h.starless (mem_at (all i hi))
  rw [sorted_wide h among ha R pack hp (fun i hi => ⟨fun a => ?_, (al i hi _).1⟩) ?_, groupsIn, singlesIn, e, e, List.map_congr_left
    (f := fun i => starLanes c.plan (line c.plan i) + dottedOf (line c.plan i)) (g := fun i => dottedOf (line c.plan i)) fun i hi => by rw [starLanes, z i (List.mem_filter.1 hi).1]; exact Nat.zero_add _]
  · rfl
  · rw [List.map_congr_left (g := fun i => weightOf (line c.plan i)) fun i hi => by simp [starOf, stars_none (z i hi)]]
    exact ((sum_among c.plan.lines.val weightOf ha.1 all).trans h.sums.2.2.1).trans_lt (by have := h.small; omega)
  · rw [al i hi] at a ⊢
    rw [a]; exact hR (a ▸ sv i hi)

theorem sorted_eq (W : Words64) (h : Firm c n) (among : Slice Usize) (ha : (nats among.val).Nodup ∧ ∀ i ∈ among.val, i.val < c.plan.lines.val.length)
    {R : Ring × Ring × ℕ} (hR : R ∈ rings) : Program.sorted c among R.1 R.2.1 (word R.2.2) =
      ok (vec ((linesIn c.plan (nats among.val) R.1).map word), vec ((linesIn c.plan (nats among.val) R.2.1).map word),
        word (groups c.plan (nats among.val) R), word (singles c.plan (nats among.val) R)) :=
  have _ := W
  sorted_any h among ha R _ (word_val (by have := (rings_ok hR).2.2.1; omega)) fun _ => ⟨(rings_ok hR).1, (rings_ok hR).2.1⟩
theorem eights_eq [Mode] (W : Words64) (h : Firm c n) {among : List ℕ} (ha : among.Nodup ∧ ∀ i ∈ among, i < c.plan.lines.val.length)
    {R : Ring × Ring × ℕ} (hR : R ∈ rings) :
    Program.eights c R.2.1 (word R.2.2) (word (groups c.plan among R), word (singles c.plan among R)) 0#usize =
      ok (vec ((eights c.plan among R).map word), decide (Splits c.plan among R)) := by
  have hn := (sizes_le h ha hR).trans_lt h.small
  obtain ⟨-, hp1, hp2, -⟩ := rings_ok hR
  have hpv : (word R.2.2).val = R.2.2 := word_val (by omega)
  rw [eights_at W c (by omega) (by omega) _ (by simp), hpv]
  rfl
theorem cuts_small (k m : ℕ) : (cuts k 0 m).length ≤ k ∧ ∀ b ∈ cuts k 0 m, 2 ≤ b ∧ b ≤ 8 := ⟨Build.Code.Rows.cuts_length .., Build.Code.Rows.cuts_mem _ _ _⟩
theorem blocksAt_small (P : Plan) (whole : Ring) (pack g w : ℕ) :
    (blocksAt P whole pack 0 g w).length ≤ 66 ∧ ∀ b ∈ blocksAt P whole pack 0 g w, 2 ≤ b ∧ b ≤ 8 := by
  unfold blocksAt
  dsimp only
  split
  · rename_i h
    have hb : 2 ≤ (if g = 0 ∧ w < 8 then w + 1 else 8) ∧ (if g = 0 ∧ w < 8 then w + 1 else 8) ≤ 8 := by split <;> omega
    split
    · refine ⟨Nat.succ_le_succ (Nat.succ_le_succ (cuts_small 64 _).1), fun b hb' => ?_⟩
      simp only [List.mem_cons] at hb'
      rcases hb' with rfl | rfl | hb'
      · exact hb
      · omega
      · exact (cuts_small 64 _).2 b hb'
    · refine ⟨(Nat.succ_le_succ (cuts_small 64 _).1).trans (by omega), fun b hb' => ?_⟩
      rcases List.mem_cons.1 hb' with rfl | hb'
      · exact hb
      · exact (cuts_small 64 _).2 b hb'
  · simp
theorem eights_small (P : Plan) (among : List ℕ) (R : Ring × Ring × ℕ) :
    (eights P among R).length ≤ 66 ∧ ∀ b ∈ eights P among R, 2 ≤ b ∧ b ≤ 8 := blocksAt_small P R.2.1 R.2.2 (groups P among R) (singles P among R)

end Refine.SeedEngine.Batch.Full.Code
