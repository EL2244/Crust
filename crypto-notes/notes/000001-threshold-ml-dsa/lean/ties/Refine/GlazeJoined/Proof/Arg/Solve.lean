import Refine.GlazeJoined.Proof.Arg.Draws
/-! # The values that the verifier solves -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (eval_spec dot_spec eval_cons getD_range_map Holds.deref Rows.get)

theorem flatMap_getD_at {α β : Type} (l : List α) (f : α → List β) (n : ℕ) (h : ∀ x ∈ l, (f x).length = n) (p c : ℕ) (hp : p < l.length) (hc : c < n) (d : β) :
    (l.flatMap f).getD (p * n + c) d = (f l[p]).getD c d := by
  induction l generalizing p with
  | nil => simp at hp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    rw [List.flatMap_cons]
    cases p with
    | zero => rw [List.getD_append _ _ _ _ (by omega)]; simp
    | succ p =>
      rw [List.getD_append_right _ _ _ _ (by rw [ha, Nat.succ_mul]; omega), ha, show (p + 1) * n + c - n = p * n + c by rw [Nat.succ_mul]; omega]
      exact ih (fun x m => h x (List.mem_cons_of_mem _ m)) p (by simpa using hp)
theorem drop_getD_at {α : Type} (l : List α) (a i : ℕ) (d : α) : (l.drop a).getD i d = l.getD (a + i) d := by
  simp [List.getD_eq_getElem?_getD]
/-- The columns below c that a proof sends. -/
def sentBelow (S : Sizes) (c : ℕ) : ℕ := (S.sent.filter (· < c)).length
theorem sent_facts {S} (f : Fine S) : S.sent.length = S.columns - S.mixes ∧ sentBelow S S.columns = S.sent.length ∧
    (∀ c < S.columns, sentBelow S (c + 1) = sentBelow S c + (if c ∈ S.sent then 1 else 0) ∧ (c ∈ S.sent → S.sent.idxOf c = sentBelow S c ∧ sentBelow S c < S.sent.length) ∧
      match (List.range S.mixes).find? (S.first · = c) with | none => c ∈ S.sent | some k => k < S.mixes ∧ c = S.first k) ∧
    (∀ r < S.rows, 1 + r ∈ S.sent) ∧ ∀ k < S.mixes, S.first k ∉ S.sent ∧ ∀ j < 3, S.first k + (j + 1) ∈ S.sent := by
  refine ⟨?_, ?_, fun c hc => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  case refine_5 =>
    split
    · rename_i e
      rw [List.find?_eq_none] at e
      simp only [Sizes.sent, List.mem_filter, List.mem_range, decide_eq_true_iff] at *
      exact ⟨hc, fun k hk q => e k hk q.symm⟩
    · rename_i k e
      exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some e), by simpa [eq_comm] using List.find?_some e⟩
  all_goals (try revert c); rcases f with rfl | rfl | rfl | rfl <;> decide +kernel

variable {su S pairs} (h : SetupIs su S pairs)
include h
/-- The value that was sent for column c at point i. -/
def sentAt (S : Sizes) (sent : List F) (i c : ℕ) : F := sent.getD (i * S.sent.length + S.sent.idxOf c) 0
/-- v holds the sent values, and the values val at the first columns that are done. -/
def Filled (S : Sizes) (sent : List F) (val : ℕ → ℕ → F) (done : ℕ → ℕ → Prop) (v : List Fp) : Prop := v.length = S.points * S.columns ∧
  ∀ i < S.points, ∀ c < S.columns, Canon v[i * S.columns + c]! ∧ (c ∈ S.sent → fp v[i * S.columns + c]! = sentAt S sent i c) ∧
    ∀ k < S.mixes, c = S.first k → done i k → fp v[i * S.columns + c]! = val i k
omit h in
theorem grid_lt {i c n m : ℕ} (hi : i < m) (hc : c < n) : i * n + c < m * n :=
  calc i * n + c < (i + 1) * n := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hi
theorem with_gaps_spec (sent : Slice Fp) (X : List F) (hx : Holds sent.val X) (lx : X.length = S.points * (S.columns - S.mixes)) (val) :
    argument.with_gaps su sent ⦃ v => Filled S X val (fun _ _ => False) v.val ⦄ := by
  unfold argument.with_gaps argument.with_gaps_loop
  have big := usize_big
  obtain ⟨-, b1, -, b3, b4, -, -, -, -, -, -, b11, -, -, -⟩ := h.fine.bounds
  obtain ⟨f1, f2, f3, -, -⟩ := sent_facts h.fine
  have c0 : 0 < S.columns := by omega
  have t : S.points * S.columns ≤ 6 * 101 := Nat.mul_le_mul (by omega) (by omega)
  have : su.p.points.val * su.shape.nu.val ≤ Usize.max := by rw [h.p.points, h.shape.nu]; omega
  step as ⟨n, hn⟩
  rw [h.p.points, h.shape.nu] at hn
  step with alloc.vec.from_elem_spec Fp.Insts.CoreCloneClone Fp.ZERO n rfl as ⟨v, hv, lv⟩
  have ls := hx.length
  refine index_loop _ (fun a (x : Fps × Usize) => x.1.val.length = n.val ∧ x.2.val = a / S.columns * S.sent.length + sentBelow S (a % S.columns) ∧
    ∀ b < n.val, Canon x.1.val[b]! ∧ (b < a → b % S.columns ∈ S.sent → fp x.1.val[b]! = sentAt S X (b / S.columns) (b % S.columns))) _ _ _ _ (by simp)
    ⟨lv, by simp [sentBelow], fun b hb => ⟨by rw [hv, getElem!_pos _ _ (by simpa using hb)]; simpa using Glaze.zero_canon, nofun⟩⟩ ?_ ?_
  · rintro a it it' ⟨w, j⟩ ha e ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    have ha : a.val < n.val := by simpa [lv] using ha
    have m := Nat.mod_lt a.val c0
    have q : a.val / S.columns < S.points := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    obtain ⟨k1, k2, -⟩ := f3 _ m
    have nxt : (a.val + 1) / S.columns * S.sent.length + sentBelow S ((a.val + 1) % S.columns) =
        a.val / S.columns * S.sent.length + sentBelow S (a.val % S.columns + 1) := by
      by_cases z : a.val % S.columns + 1 = S.columns
      · have e1 : a.val + 1 = S.columns * (a.val / S.columns + 1) := by have := Nat.div_add_mod a.val S.columns; rw [mul_add]; omega
        rw [z, f2, e1, Nat.mul_div_cancel_left _ c0, Nat.mul_mod_right, Nat.succ_mul]; simp [sentBelow]
      · have e1 : a.val + 1 = a.val % S.columns + 1 + S.columns * (a.val / S.columns) := by have := Nat.div_add_mod a.val S.columns; omega
        rw [e1, Nat.add_mul_div_left _ _ c0, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), zero_add]
    simp only [argument.with_gaps_loop.body, e, bind_tc_ok]
    step with is_solved_spec h a (by omega) as ⟨b, hb⟩
    split
    · rename_i c
      have c := hb.1 c
      refine (spec_ok _).2 ⟨(w, j), rfl, g1, by rw [nxt, k1, if_neg c]; exact g2, fun b hb => ⟨(g3 b hb).1, fun l m => (g3 b hb).2 ?_ m⟩⟩
      exact lt_of_le_of_ne (by omega) fun q => c (q ▸ m)
    · rename_i c
      have c : a.val % S.columns ∈ S.sent := by by_contra z; exact c (hb.2 z)
      have lt : j.val < sent.val.length := by rw [g2, ls, lx, ← f1]; exact grid_lt q (k2 c).2
      have : S.points * (S.columns - S.mixes) ≤ S.points * S.columns := Nat.mul_le_mul_left _ (by omega)
      step as ⟨x, hx'⟩
      step as ⟨_, back, _, hback⟩
      step as ⟨j1, hj1⟩
      refine ⟨(_, j1), rfl, by simp [hback, g1], by rw [nxt, k1, if_pos c, hj1, g2, add_assoc], fun b hb => ?_⟩
      dsimp only
      rw [hback, alloc.vec.Vec.set_val_eq]
      by_cases z : b = a.val
      · subst z
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hx']
        exact ⟨hx.canon lt, fun _ _ => by rw [hx.get, sentAt, (k2 c).1, g2]⟩
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm z), ← List.getElem!_eq_getElem?_getD]
        exact ⟨(g3 b hb).1, fun l m => (g3 b hb).2 (by omega) m⟩
  · rintro it it' ⟨w, j⟩ e ⟨g1, -, g3⟩
    simp only [argument.with_gaps_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨w, rfl, g1.trans hn, fun i hi c hc => ?_⟩
    have lt := grid_lt hi hc
    have := g3 _ (hn ▸ lt)
    rw [mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mul_add_div c0, Nat.div_eq_of_lt hc, add_zero, mul_comm _ i] at this
    exact ⟨this.1, this.2 (by simp [lv]; omega), nofun⟩
theorem with_constant_spec (q : Slice Fp) (Q : List F) (hq : Holds q.val Q) (lq : Q.length ≤ 100) (t : Fp) (ht : Canon t) :
    argument.with_constant su q t ⦃ r => ∃ W, Holds r.val W ∧ ∀ x, eval W x = whole Q (fp t) x ⦄ := by
  unfold argument.with_constant argument.with_constant_loop
  have big := usize_big
  have l := hq.length
  have w := h.p.width
  have pl := h.places.points
  have lp : su.places.points.val.length = 17 := by simpa using pl.length
  step as ⟨i1, h1⟩
  have : (alloc.vec.Vec.with_capacity Fp i1).val.length < Usize.max := by simp [alloc.vec.Vec.with_capacity]; omega
  step as ⟨w1, hw1⟩
  step with extend_spec' Fp.Insts.CoreCloneClone (fun _ => rfl) w1 q (by simp [hw1]; omega) as ⟨w2, hw2⟩
  have hW : Holds w2.val (0 :: Q) := by rw [hw2, hw1]; exact (Holds.single Glaze.zero_canon Glaze.zero_fp).append hq
  refine spec_bind (index_loop _ (fun n (s : Fp) => Canon s ∧ fp s = ∑ c ∈ range n, eval Q (c + 1 : ℕ) * (c + 1 : ℕ))
    (fun s : Fp => Canon s ∧ fp s = ∑ c ∈ range 17, eval Q (c + 1 : ℕ) * (c + 1 : ℕ)) _ _ _ (by simp) ⟨Glaze.zero_canon, by simp [Glaze.zero_fp]⟩ ?_ ?_) ?_
  · rintro c it it' s hc e ⟨g1, g2⟩
    simp only [argument.with_constant_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    step with eval_spec w2.deref f _ (Holds.deref hW) (hf ▸ pl.canon (by omega)) as ⟨f1, c1, e1⟩
    step as ⟨s1, c2, e2⟩
    refine ⟨_, rfl, c2, ?_⟩
    rw [sum_range_succ, e2, g2, e1, eval_cons, hf, pl.get, getD_range_map _ _ _ _ (by omega)]; ring
  · rintro it it' s e g
    simp only [argument.with_constant_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, w ▸ g⟩
  rintro s ⟨c0, e0⟩
  step as ⟨f, c1, e1⟩
  step as ⟨i2, h2⟩
  step as ⟨f1, c2, e2⟩
  step as ⟨f2, c3, e3⟩
  step as ⟨f3, c4, e4⟩
  have := hW.length
  step as ⟨_, back, _, hback⟩
  refine ⟨fp f3 :: Q, by rw [hback, alloc.vec.Vec.set_val_eq]; exact hW.set 0 c4 rfl, fun x => ?_⟩
  rw [eval_cons, whole, e4, e3, e2, e1, e0, h2, usize_cast_u64, w, div_eq_mul_inv, add_comm, mul_comm x, Nat.cast_ofNat]
theorem with_constants_spec (sent : Slice Fps) (Q : List (List F)) (hq : Rows sent.val Q) (sq : Glaze.Argument.Sized Q S.mixes S.degree)
    (sums : Slice argument.Sum) (laws : List Law) (hs : SumsAre sums.val laws S pairs) : argument.with_constants su sent sums ⦃ r =>
      r.val.length = S.mixes ∧ ∀ k (hk : k < r.val.length), ∃ W, Holds r.val[k].val W ∧ ∀ x, eval W x = whole (Q.getD k []) (-(laws.getD k 0).2.2) x ⦄ := by
  unfold argument.with_constants argument.with_constants_loop
  have big := usize_big
  obtain ⟨-, -, -, b3, b4, -, -, -, -, b9, -⟩ := h.fine.bounds
  have l1 := hq.length_eq
  have l2 := hs.2.length_eq
  have l3 := hs.1
  have l4 := sq.1
  have m := h.p.mixes
  refine index_loop _ (fun n (r : alloc.vec.Vec Fps) => r.val.length = n ∧
    ∀ k (hk : k < r.val.length), ∃ W, Holds r.val[k].val W ∧ ∀ x, eval W x = whole (Q.getD k []) (-(laws.getD k 0).2.2) x) _ _ _ _ (by simp)
    ⟨rfl, fun k hk => absurd hk (by simp)⟩ ?_ ?_
  · rintro k it it' r hk e ⟨g1, g2⟩
    simp only [argument.with_constants_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨s, hs'⟩
    have t := (List.Forall₂.get hs.2 (show k.val < _ by omega) (show k.val < _ by omega)).target
    simp only [List.get_eq_getElem, ← hs'] at t
    have lk : (Q.getD k.val []).length = S.degree := by rw [List.getD_eq_getElem _ _ (by omega)]; exact sq.2 _ (List.getElem_mem _)
    step with with_constant_spec h v.deref _ (Holds.deref (hv ▸ Rows.get hq (by omega))) (by omega) s.target t.1 as ⟨W, y, y1, y2⟩
    step as ⟨r1, h1⟩
    refine ⟨r1, rfl, by simp [h1, g1], fun j hj => ?_⟩
    simp only [h1, List.getElem_append]
    split
    · exact g2 j _
    · obtain rfl : j = k.val := by simp [h1] at hj; omega
      exact ⟨W, by simpa using y1, fun x => by rw [y2, t.2, List.getD_eq_getElem laws _ (by omega)]⟩
  · rintro it it' r e g
    simp only [argument.with_constants_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, m ▸ g⟩
theorem at_point_spec (sum : argument.Sum) (g : Law) (hs : SumIs sum g S.rows pairs) (weights rows : Slice Fp) (L row : ℕ → F)
    (hw : Holds weights.val ((List.range 17).map L)) (hr : Holds rows.val ((List.range S.rows).map row)) :
    argument.at_point su sum weights rows ⦃ r => Canon r ∧ fp r = g.spread S.rows pairs L row ⦄ := by
  unfold argument.at_point argument.at_point_loop0 argument.at_point_loop1
  have big := usize_big
  have b1 := h.fine.bounds.rows
  have w := h.p.width
  have r := h.p.rows
  have lw : weights.val.length = 17 := by simpa using hw.length
  have lr : rows.val.length = S.rows := by simpa using hr.length
  have ll : sum.lin.val.length = 17 * S.rows := by simpa using hs.lin.length
  have lq : sum.quad.val.length = pairs.length * 17 := by simpa [List.length_flatMap] using hs.quad.length
  have lp : su.pairs.val.length = pairs.length := by rw [← h.listed]; simp [pairsOf]
  have i1 := h.inside.1
  refine spec_bind (index_loop _ (fun n (a : Fp) => Canon a ∧ fp a = ∑ p ∈ range (17 * n), g.1 p • (L (p % 17) * row (p / 17)))
    (fun y : argument.Sum × Fp => y.1 = sum ∧ Canon y.2 ∧ fp y.2 = ∑ p ∈ range (17 * S.rows), g.1 p • (L (p % 17) * row (p / 17)))
    _ _ _ (by simp) ⟨Glaze.zero_canon, by simp [Glaze.zero_fp]⟩ ?_ ?_) ?_
  · rintro k it it' a hk e ⟨g1, g2⟩
    simp only [argument.at_point_loop0.body, e, bind_tc_ok]
    have : k.val * su.p.width.val ≤ Usize.max := by rw [w]; omega
    step as ⟨i, hi⟩
    rw [w] at hi
    step as ⟨s, s1, s2⟩
    step with dot_spec s weights su.p.width _ _ (s1 ▸ hs.lin.drop _) hw (by simp [s1]; omega) (by simp; omega) as ⟨f, c1, e1⟩
    step as ⟨f1, e2⟩
    have c2 : Canon f1 := e2 ▸ hr.canon (by omega)
    step as ⟨f2, c3, e3⟩
    step as ⟨a1, c4, e4⟩
    refine ⟨_, rfl, c4, ?_⟩
    rw [e4, g2, e3, e1, e2, hr.get, getD_range_map _ _ _ _ (by omega), w, mul_add, mul_one, sum_range_add, sum_mul]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun c hc => ?_)
    have := mem_range.1 hc
    rw [drop_getD_at, getD_range_map _ _ _ _ (by omega), getD_range_map _ _ _ _ this, show (17 * k.val + c) % 17 = c by omega,
      show (17 * k.val + c) / 17 = k.val by omega, hi, mul_comm k.val, smul_eq_mul, mul_assoc]
  · rintro it it' a e g
    simp only [argument.at_point_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, r ▸ g⟩
  rintro ⟨sum', a⟩ ⟨e', c0, e0⟩
  obtain rfl : sum = sum' := e'.symm
  refine index_loop _ (fun n (b : Fp) => Canon b ∧ fp b = fp a + ((pairs.take n).map fun r => ∑ c ∈ range 17,
    g.2.1 (17 * r.1 + c, 17 * r.2 + c) • (L c * row r.1 * row r.2)).sum) _ _ _ _ (by simp) ⟨c0, by simp⟩ ?_ ?_
  · rintro k it it' b hk e ⟨g1, g2⟩
    have hk : k.val < pairs.length := by simpa [lp] using hk
    simp only [argument.at_point_loop1.body, e, bind_tc_ok]
    step as ⟨x, y, hxy⟩
    have pk : pairs[k.val] = (x.val, y.val) := by simp [← h.listed, pairsOf, ← hxy]
    have ins := h.inside.2 _ (List.getElem_mem hk)
    rw [pk] at ins
    have : k.val * su.p.width.val ≤ Usize.max := by rw [w]; omega
    step as ⟨i, hi⟩
    rw [w] at hi
    step as ⟨s, s1, s2⟩
    step with dot_spec s weights su.p.width _ _ (s1 ▸ hs.quad.drop _) hw (by simp only [Slice.length, s1, List.length_drop]; omega) (by simp; omega) as ⟨f, c1, e1⟩
    step as ⟨f1, e2⟩
    have c2 : Canon f1 := e2 ▸ hr.canon (by omega)
    step as ⟨f2, c3, e3⟩
    step as ⟨f3, e5⟩
    have c5 : Canon f3 := e5 ▸ hr.canon (by omega)
    step as ⟨f4, c6, e6⟩
    step as ⟨a1, c4, e4⟩
    refine ⟨_, rfl, c4, ?_⟩
    rw [e4, g2, e6, e3, e1, e2, e5, hr.get, hr.get, getD_range_map _ _ _ _ ins.1, getD_range_map _ _ _ _ ins.2, w,
      List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, add_assoc, pk, List.map_singleton, List.sum_singleton, sum_mul, sum_mul]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl (sum_congr rfl fun c hc => ?_))
    have := mem_range.1 hc
    rw [drop_getD_at, hi, flatMap_getD_at _ _ 17 (by simp) _ _ hk this, pk, getD_range_map _ _ _ _ this, getD_range_map _ _ _ _ this, smul_eq_mul]; ring
  · rintro it it' b e ⟨g1, g2⟩
    simp only [argument.at_point_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨b, rfl, g1, ?_⟩
    rw [g2, List.take_of_length_le (by simp [lp]), Law.spread]; exact congrArg (· + _) e0

end Refine.GlazeJoined
