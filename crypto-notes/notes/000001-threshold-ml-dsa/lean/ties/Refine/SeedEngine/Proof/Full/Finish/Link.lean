import Refine.SeedEngine.Proof.Full.Finish.LinkLoops
/-! # The code of the link under two moduli -/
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
open Build (word_val vec_val most_le most_append afterOf ownersOf one_val)
open Build.Code (Counts Few ownOf mapM_snoc readyAt ownerSet owners_eq owners_lt owners_le uncurry_eq div_eq rem_eq at_map push_map shl_word
  filter_range_succ moduli0 moduli1 modQ modP zero_word one_word word_wide depth_eq most_numbers rule4 rule5 rule8 product_eq linear_eq)

/-- The pairs of a dealer and a modulus that the first k turns meet. -/
def pairsTo (P : Plan) (O : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter fun i => Deals P O[i / 2]! (i % 2)).map fun i => (O[i / 2]!, i % 2)
theorem pairsTo_succ (P : Plan) (O : List ℕ) (k : ℕ) :
    pairsTo P O (k + 1) = pairsTo P O k ++ if Deals P O[k / 2]! (k % 2) then [(O[k / 2]!, k % 2)] else [] := by
  unfold pairsTo; rw [filter_range_succ, List.map_append]; by_cases h : Deals P O[k / 2]! (k % 2) <;> simp only [h, decide_true, decide_false] <;> rfl
theorem pairsTo_le (P : Plan) (O : List ℕ) (k : ℕ) : (pairsTo P O k).length ≤ k := by
  rw [pairsTo, List.length_map]; exact (List.length_filter_le ..).trans (by simp)
def pairsOf (P : Plan) (O : List ℕ) : List (ℕ × ℕ) := O.flatMap fun j => ([0, 1].filter (Deals P j)).map fun m => (j, m)
theorem pairs_eq (P : Plan) (O : List ℕ) : ∀ k ≤ O.length, pairsTo P O (2 * k) = pairsOf P (O.take k) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, pairsTo_succ, pairsTo_succ, ih (by omega), show (2 * k + 1) / 2 = k by omega,
      show 2 * k / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, show 2 * k % 2 = 0 by omega, List.take_succ_eq_append_getElem hk,
      getElem!_pos O k hk, pairsOf, pairsOf, List.flatMap_append, List.append_assoc]
    congr 1
    by_cases a : Deals P O[k] 0 <;> by_cases b : Deals P O[k] 1 <;> simp [a, b]
theorem mem_pairs {P : Plan} {O : List ℕ} {x : ℕ × ℕ} : x ∈ pairsOf P O ↔ x.1 ∈ O ∧ x.2 < 2 ∧ Deals P x.1 x.2 := by
  obtain ⟨j, k⟩ := x
  simp only [pairsOf, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨j, a, k, ⟨b, d⟩, rfl, rfl⟩
    exact ⟨a, by simp at b; omega, d⟩
  · rintro ⟨a, b, d⟩
    exact ⟨j, a, k, ⟨by simp; omega, d⟩, rfl, rfl⟩
/-- The constants of the modulus with number k. -/
theorem moduli_at (W : Words64) {k : ℕ} (hk : k < 2) : ∃ M, Array.index_usize MODULI (word k) = ok M ∧
    M.ring = (if k = 0 then .Residue else .Short) ∧ M.sums = word (if k = 0 then 9 else 20) ∧
    M.bits * word (if k = 0 then 9 else 20) = ok (word (if k = 0 then 207 else 200)) ∧
    M.quotient * word (if k = 0 then 9 else 20) = ok (word (if k = 0 then 387 else 620)) := by
  have y (m : ℕ) (hm : m < 2 ^ 20) : (word m).val = m := word_val (by omega)
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · refine ⟨modQ, zero_word ▸ moduli0, rfl, Build.word_eq sums_val, ?_, ?_⟩ <;> rw [mul_wide W _ _ (by simp [modQ, y])] <;> simp [modQ, y]
  · have a : SHORT_SUMS.val = 20 := by unfold SHORT_SUMS; rfl
    have b : SHORT_QUOTIENT_BITS.val = 31 := by unfold SHORT_QUOTIENT_BITS; rfl
    refine ⟨modP, one_word ▸ moduli1, rfl, Build.word_eq a, ?_, ?_⟩ <;> rw [mul_wide W _ _ (by simp [modP, y, b])] <;> simp [modP, y, b]

theorem baseOf_pos {l : List Sums} (h : l ≠ []) : 0 < baseOf l := by
  cases l with
  | nil => exact absurd rfl h
  | cons s l => simp only [baseOf, List.map_cons, List.sum_cons]; split <;> omega

variable [M : Mode]
theorem loop2 (W : Words64) (h : Firm c n) (hn : n ≤ 2 ^ 31) {O : List ℕ} (hO : O.length ≤ 32) (hlt : ∀ j ∈ O, j < 32) (b : Usize)
    (hb : b.val = 2 * O.length) : let a := (pairsOf c.plan O).mapM (m := Makes) (fun x => firstSums x.1 x.2) c
    Program.add_link_loop2 ⟨0#usize, b⟩ c (vec (O.map word)) (vec []) = ok (a.2, vec (a.1.map nuRow)) := by
  unfold Program.add_link_loop2
  refine range_eq _ (fun k => (((pairsTo c.plan O k).mapM (m := Makes) (fun x => firstSums x.1 x.2) c).2,
    vec (((pairsTo c.plan O k).mapM (m := Makes) (fun x => firstSums x.1 x.2) c).1.map nuRow))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' _ hi e
    have l1 := pairsTo_le c.plan O i.val
    obtain ⟨k1, m1, -⟩ := nu_all h hn (pairsTo c.plan O i.val) (by omega)
    have l2 : ((pairsTo c.plan O i.val).mapM (m := Makes) (fun x => firstSums x.1 x.2) c).1.length ≤ 64 := by
      have := congrArg List.length m1
      rw [List.length_map] at this; omega
    rw [pairsTo_succ]
    have v : (word (i.val / 2)).val = i.val / 2 := word_val (by omega)
    have hl : (word (i.val / 2)).val < O.length := by omega
    have hj := hlt _ (List.getElem_mem hl)
    have ej : O[i.val / 2]! = O[(word (i.val / 2)).val] := by simp only [v]; exact getElem!_pos O _ (by omega)
    have v2 : (2#usize : Usize).val = 2 := rfl
    have hk : i.val % 2 < 2 := by omega
    obtain ⟨M, e1, e2, e3, e4, -⟩ := moduli_at W hk
    rw [ej]
    simp only [Program.add_link_loop2.body, e, bind_tc_ok, uncurry_apply_pair, div_eq i 2#usize (by simp), rem_eq i 2#usize (by simp), v2,
      at_map _ word (by omega) _ hl, shl_word hj, deals_eq k1.firm, e1, e2, e3, e4]
    generalize O[(word (i.val / 2)).val] = j at *
    generalize i.val % 2 = k at *
    have hd : (∃ x ∈ ((pairsTo c.plan O i.val).mapM (m := Makes) (fun x => firstSums x.1 x.2) c).2.plan.numbers.val,
        (one (word j)).val.testBit (x.owner.val % 32) ∧ x.modulus.val = (word k).val) ↔ Deals c.plan j k := by
      rw [k1.numbers, one_val, word_val (n := j) (by omega), word_val (n := k) (by omega), Nat.mod_eq_of_lt hj]
      simp only [Nat.testBit_two_pow, decide_eq_true_eq, Deals, eq_comm (a := j)]
    simp only [hd]
    by_cases d : Deals c.plan j k
    · rw [if_pos d, mapM_snoc]
      generalize (pairsTo c.plan O i.val).mapM (m := Makes) (fun x => firstSums x.1 x.2) c = a at *
      have k2 := keep_nuSource k1.firm (by omega) j k
      have x1 := source_eq W k1.firm (.Known (word j) 0#u32) (served_if k) (word (if k = 0 then 9 else 20))
        (by rw [word_if _ (by omega) (by omega)]; split <;> simp [room, Build.room] <;> omega)
      have x2 := input_eq W k2.firm (word j) served_bit.wire (word (if k = 0 then 207 else 200)) 1#usize
        (by rw [word_if _ (by omega) (by omega)]; split <;> simp [room, Build.room] <;> omega)
      simp only [d, decide_true, if_true, x1, x2, bind_tc_ok, uncurry_eq, push_map (a.1.map nuRow) (by simp; omega), List.map_append]
      rfl
    · simp only [d, decide_false, Bool.false_eq_true, if_false, List.append_nil]
  · intro it it' e
    simp only [Program.add_link_loop2.body, e, bind_tc_ok, uncurry_eq, hb, pairs_eq c.plan O _ le_rfl, List.take_length]

theorem loop3 (W : Words64) (h : Firm c n) (hn : n ≤ 2 ^ 31 + 2 ^ 15) {after : ℕ} (ha : after ≤ n) {l : List (ℕ × ℕ × Wire × Wire)}
    (hl : l.length ≤ 64) (hw : ∀ x ∈ l, x.2.1 < 2 ∧ Counts c x.2.2.2 (if x.2.1 = 0 then 207 else 200)) (hj : ∀ x ∈ l, x.1 < 32) (b : Usize)
    (hb : b.val = l.length) : let d := l.mapM (m := Makes) (secondSums after) c
    Program.add_link_loop3 ⟨0#usize, b⟩ c (word after) (vec (l.map nuRow)) (vec []) = ok (d.2, vec (d.1.map (·.2))) := by
  unfold Program.add_link_loop3
  refine range_eq _ (fun k => (((l.take k).mapM (m := Makes) (secondSums after) c).2,
    vec (((l.take k).mapM (m := Makes) (secondSums after) c).1.map (·.2)))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < l.length := by omega
    have l1 : (l.take i.val).length = i.val := by simp; omega
    obtain ⟨k1, m1, -⟩ := sum_all' h hn ha (l.take i.val) (by omega) fun x hx => hw x (List.mem_of_mem_take hx)
    have l2 := congrArg List.length m1
    rw [List.length_map, List.length_map, l1] at l2
    rw [l1] at k1
    rw [List.take_succ_eq_append_getElem hi, mapM_snoc]
    generalize (l.take i.val).mapM (m := Makes) (secondSums after) c = a at *
    have v : (word after).val = after := word_val (by omega)
    have j := hj _ (List.getElem_mem hi)
    obtain ⟨M, e1, e2, e3, -, e4⟩ := moduli_at W (hw _ (List.getElem_mem hi)).1
    have e5 := at_map l nuRow (by omega) _ hi
    generalize l[i.val] = x at *
    have k2 := keep_note k1.firm (m := n + 768 * i.val + 22) (by omega) le_rfl (after := after) (by omega) x.1 x.2.1
    have x1 := noted_eq k1.firm (word x.1) (by rw [word_val (by omega)]; exact j) (if x.2.1 = 0 then .Residue else .Short)
      (word (if x.2.1 = 0 then 9 else 20)) (word (after + 2))
    have x2 := input_eq W k2.firm (word x.1) served_bit.wire (word (if x.2.1 = 0 then 387 else 620)) (word (after + 2))
      (by rw [word_if _ (by omega) (by omega)]; split <;> simp [room, Build.room] <;> omega)
    simp only [Program.add_link_loop3.body, e, bind_tc_ok, uncurry_eq, e5, nuRow, e1, e2, e3, e4,
      add_eq (word after) 2#usize (by simp [v]; omega), v, show (2#usize : Usize).val = 2 from rfl, x1, x2,
      push_map (a.1.map (·.2)) (by simp; omega), List.map_append]
    rfl
  · intro it it' e
    simp only [Program.add_link_loop3.body, e, bind_tc_ok, uncurry_eq, hb, List.take_length]

theorem loop4 (W : Words64) (h : Firm c n) (hn : n ≤ 2 ^ 31 + 2 ^ 17) (few : Few c.plan.numbers.val) {after : ℕ} (ha : after ≤ n)
    {O : List ℕ} (hO : O.length ≤ 32) (hlt : ∀ j ∈ O, j < 32) {a : List (ℕ × ℕ × Wire × Wire)} {d : List (ℕ × Sums)} (hd : d.length ≤ 64)
    (ed : d.map (·.1) = a.map (·.1)) (hj : ∀ x ∈ a, x.1 < 32) (hc : ∀ x ∈ d, Sized' c x.2) (all : ∀ j ∈ O, sumsOf d j ≠ []) (b : Usize)
    (hb : b.val = O.length) : let g := O.mapM (m := Makes) (dealer after d) c
    Program.add_link_loop4 ⟨0#usize, b⟩ c (word after) c.plan.terms.slots (vec (O.map word)) (vec (a.map nuRow)) (vec (d.map (·.2))) (vec []) =
      ok (g.2, vec g.1) := by
  unfold Program.add_link_loop4
  refine range_eq _ (fun k => (((O.take k).mapM (m := Makes) (dealer after d) c).2, vec ((O.take k).mapM (m := Makes) (dealer after d) c).1))
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < O.length := by omega
    have l1 : (O.take i.val).length = i.val := by simp; omega
    obtain ⟨k, l2, -⟩ := deal_all h hn few ha hd (O.take i.val) (by omega)
    rw [l1] at k l2
    rw [List.take_succ_eq_append_getElem hi, mapM_snoc]
    generalize (O.take i.val).mapM (m := Makes) (dealer after d) c = g at *
    obtain ⟨r, c'⟩ := g
    dsimp only at k l2 ⊢
    have hm := List.getElem_mem hi
    have few' : Few c'.plan.numbers.val := by rw [k.numbers]; exact few
    have vo : (vec (O.map word)).val = O.map word := vec_val (by simp; omega)
    have e0 := loop40 (c := c') W hO hlt hd ed hj (fun x hx => ⟨k.counts (hc x hx).1, k.counts (hc x hx).2⟩) i hi
    have s1 := sumsOf_le d O[i.val]
    have s2 := baseOf_le (sumsOf d O[i.val])
    have e1 := loop41 W c'.plan.numbers few' (vec (O.map word)) i (j := O[i.val]) (by simp [vo]; omega)
      (by rw [vo, getElem!_pos (O.map word) _ (by simp; omega), List.getElem_map, word_val (by have := hlt _ hm; omega)])
      (B0 := baseOf (sumsOf d O[i.val])) (by omega)
    have e2 := at_map O word (by omega) i hi
    have b0 := baseOf_pos (all _ hm)
    rw [dealer_eq, ← k.terms]
    generalize O[i.val] = j at *
    have b1 := words_le few' hd j
    have b2 := depth_le few' hd j
    have b3 := few'.counts (t := ownOf c'.plan.numbers.val j) List.filter_sublist
    have b4 : 1 < 64 * (baseOf (sumsOf d j) + leavesOf c'.plan.numbers.val j) := by omega
    simp only [Program.add_link_loop4.body, e, bind_tc_ok, uncurry_eq, new_eq, e0, e1, most_numbers, need_eq]
    rw [depth_eq W b4 b1, ← depthAt]
    generalize depthAt c'.plan.numbers.val d j = D at *
    generalize ((ownOf c'.plan.numbers.val j).map fun l => (c'.plan.numbers.val[l]!).count.val).sum = A at *
    have hdd : D * (D + 1) ≤ 60 * 61 := Nat.mul_le_mul b2 (by omega)
    have v0 : (word after).val = after := word_val (by omega)
    have v1 : (word D).val = D := word_val (by omega)
    have v2 : (word (D + 1)).val = D + 1 := word_val (by omega)
    have v3 : (word (D * (D + 1))).val = D * (D + 1) := word_val (by omega)
    have v4 : (word (after + 4)).val = after + 4 := word_val (by omega)
    have cond : need c' (decide (word A ≤ word (2 ^ 20)) = true) = need c' (A ≤ 2 ^ 20) := need_congr _ (by
      rw [decide_eq_true_iff, UScalar.le_equiv, word_wide W (by omega), word_val (by norm_num)])
    have k1 := list_keep k.firm (by omega) b2 (after := after) (by omega) (word j) (A ≤ 2 ^ 20)
    have e3 := listed_eq W (k.firm.need (A ≤ 2 ^ 20)) (word j) served_k.wire (word (D * (D + 1))) (word (after + 4))
      (by simp [room, Build.room, v3]; omega) fun _ => nofun
    have e4 : (entered (word j) .K (word (D * (D + 1))) (word (after + 4)) (need c' (A ≤ 2 ^ 20))).2.plan.steps.len - 1#usize =
        ok (word c'.plan.steps.val.length) := by
      obtain ⟨_, _, _, _, x⟩ := masked_steps (c := need c' (A ≤ 2 ^ 20))
        (bare (word (after + 4)) (.Input (word j)) .K (word (D * (D + 1))) (one (word j))) (.Known (word j) 0#u32) (one (word j))
      unfold entered
      rw [x]
      exact last_eq c'.plan.steps _ (by have := k.firm.lens.2.1; omega)
    simp only [cond, add_eq (word after) 4#usize (by simp [v0]; omega), add_eq (word D) 1#usize (by simp [v1]; omega), v0, v1, v2, bind_tc_ok,
      show (4#usize : Usize).val = 4 from rfl, show (1#usize : Usize).val = 1 from rfl, e2, mul_wide W (word D) (word (D + 1)) (by rw [v1, v2]; omega),
      e3, uncurry_eq, e4]
    generalize entered (word j) .K (word (D * (D + 1))) (word (after + 4)) (need c' (A ≤ 2 ^ 20)) = t at *
    obtain ⟨s1, s2, s3, s4, -⟩ := rows_keep k1.firm (by omega) (d := word D) (r := word (after + 4)) (slots := c'.plan.terms.slots)
      (by omega) (by omega) (slots_le k.firm) (by omega) rfl rfl rfl rfl
    simp only [given_eq k1.firm served_k.form, given_eq s1 served_k.form, given_eq s2 served_k.form, given_eq s3 served_k.form,
      bind_tc_ok, uncurry_eq, product_eq,
      linear_eq, rule4, rule5, plain_eq]
    generalize given .K (word D) (word (after + 4)) 0#u32 t.2 = left at *
    generalize given .K (word D) (word (after + 4)) 0#u32 left.2 = right at *
    generalize given .K (word D) (word (after + 4)) 0#u32 right.2 = claims at *
    generalize given .K c'.plan.terms.slots (word (after + 4)) 0#u32 claims.2 = last at *
    have := s4.lens.2.2.2.1
    rw [push_eq _ _ (by omega), bind_tc_ok, push_eq _ _ (by rw [Build.snoc_val _ (by omega)]; simp; omega), bind_tc_ok,
      push_map _ (by omega), bind_tc_ok]
    rfl
  · intro it it' e
    simp only [Program.add_link_loop4.body, e, bind_tc_ok, uncurry_eq, hb, List.take_length]

theorem coin_eq (W : Words64) (h : Firm c n) (hn : n + 6 < 2 ^ 32 - 2 ^ 22) {after : ℕ} (ha : after + 4 < 2 ^ 32) {U : U32}
    (hU : c.plan.parties.narrow = U) {β : Type} (k : Place → Program → Result β) :
    (do let (w, c1) ← Program.source c .All .K 1#usize
        let f ← Form.impl.linear w
        let ((p, _), c2) ← Program.opened c1 f U (word after) (ruled 8)
        k p c2) = k (coin after c).1 (coin after c).2 := by
  subst hU
  have r : (head (source .All .K 1#usize c).2 (lone (some (source .All .K 1#usize c).1))).ring = .K := by
    rw [head, lone_wires]; exact (coin_wire h).2.1
  have e := opened_eq W (keep_source h hn).firm (f := lone (some (source .All .K 1#usize c).1))
    ⟨by simp [lone_wires], by rw [Build.reads_none rfl]; simpa [lone_wires] using (coin_wire h).1, by simp [lone]⟩ (r ▸ served_k.form) rfl
    (.inl (.inl r)) c.plan.parties.narrow (word after) 8 (by rw [word_val (by omega)]; omega)
  rw [source_eq W h _ served_k _ (by simp [room, Build.room]; omega), bind_tc_ok, uncurry_eq, linear_eq, bind_tc_ok]
  erw [e]
  rw [bind_tc_ok]
  rfl

/-- The link changes the field link alone beside what Keep allows. -/
theorem addLink_eq (W : Words64) (h : Firm c n) (hn : n ≤ 2 ^ 31) :
    Program.add_link c = ok (link c) ∧ Keep c (link c) (n + 2 ^ 20) ∧
      2 * ((link c).plan.link.elim [] (·.dealers.val)).length ≤ (link c).plan.lines.val.length := by
  have ha := after_le h
  have ho := owners_le c.plan
  have hf := h.factors.1
  have r2 : most ((c.plan.ties.val.flatMap (·.val)).map (readyAt c)) ≤ n := most_le fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    obtain ⟨t, ht, hw⟩ := List.mem_flatMap.1 hw
    exact (h.wire (tie_in h ht hw)).2.2.1
  have v0 : (word (max 1 c.plan.factors_ready.val)).val = max 1 c.plan.factors_ready.val := word_val (by omega)
  have e0 := loop0 h (word (max 1 c.plan.factors_ready.val)) (by omega)
  rw [v0] at e0
  have v1 := word_val (n := max (max 1 c.plan.factors_ready.val) (most ((c.plan.ties.val.flatMap (·.val)).map (readyAt c)))) (by omega)
  have e1 := loop1 h _ (v1.trans_le (by omega))
  have e1 := e1.trans (congrArg (fun x => ok (word x, ownerSet c.plan.numbers.val)) (show _ = afterOf c.plan by
    rw [v1, max_assoc, ← most_append, ← List.map_append]; rfl))
  have vo : (vec ((ownersOf c.plan).map word)).len.val = (ownersOf c.plan).length := by
    simp [vec_val (l := (ownersOf c.plan).map word) (by simp; omega)]
  have e2 := loop2 W h hn ho (fun _ => owners_lt) (word (2 * (ownersOf c.plan).length)) (word_val (by omega))
  have lp : (pairsOf c.plan (ownersOf c.plan)).length ≤ 64 := by
    have := pairsTo_le c.plan (ownersOf c.plan) (2 * (ownersOf c.plan).length)
    rw [pairs_eq _ _ _ le_rfl, List.take_length] at this; omega
  have eq : link c = (let a := (pairsOf c.plan (ownersOf c.plan)).mapM (m := Makes) (fun x => firstSums x.1 x.2) c
      let b := coin (afterOf c.plan) a.2
      let d := a.1.mapM (m := Makes) (secondSums (afterOf c.plan)) b.2
      let e := coin (afterOf c.plan + 2) d.2
      let g := (ownersOf c.plan).mapM (m := Makes) (dealer (afterOf c.plan) d.1) e.2
      { g.2 with plan.link := some ⟨word (afterOf c.plan), .make 2#usize [b.1, e.1], vec g.1⟩ }) := rfl
  obtain ⟨k1, m1, w1⟩ := nu_all h hn _ lp
  rw [eq]
  unfold Program.add_link
  simp only [larger_eq, show (1#usize : Usize).val = 1 from rfl, bind_tc_ok, e0, e1, uncurry_apply_pair, owners_eq, rule8, new_eq,
    mul_wide W 2#usize (vec ((ownersOf c.plan).map word)).len (by rw [vo]; simp; omega), vo, show (2#usize : Usize).val = 2 from rfl] at e2 ⊢
  rw [e2, bind_tc_ok, uncurry_apply_pair]
  generalize (pairsOf c.plan (ownersOf c.plan)).mapM (m := Makes) (fun x => firstSums x.1 x.2) c = a at *
  have k1 := k1.mono (m := n + 16384) (by omega) (by omega)
  have la : a.1.length ≤ 64 := by
    have := congrArg List.length m1
    rw [List.length_map] at this; omega
  have ma : ∀ x ∈ a.1, x.1 ∈ ownersOf c.plan ∧ x.2.1 < 2 := fun x hx =>
    have y := mem_pairs.1 (m1 ▸ List.mem_map_of_mem (f := fun x : ℕ × ℕ × Wire × Wire => (x.1, x.2.1)) hx)
    ⟨y.1, y.2.1⟩
  have k2 := keep_coin k1.firm (m := n + 16400) (by omega) (after := afterOf c.plan) le_rfl (by omega)
  rw [coin_eq W k1.firm (by omega) (by omega) (congrArg (·.narrow) k1.parties)]
  generalize coin (afterOf c.plan) a.2 = b at *
  have w2 : ∀ x ∈ a.1, x.2.1 < 2 ∧ Counts b.2 x.2.2.2 (if x.2.1 = 0 then 207 else 200) := fun x hx => ⟨(ma x hx).2, k2.counts (w1 x hx)⟩
  have e5 := loop3 W k2.firm (by omega) (after := afterOf c.plan) (by omega) la w2 (fun x hx => owners_lt (ma x hx).1)
    (vec (a.1.map nuRow)).len (by simp [vec_val (l := a.1.map nuRow) (by simp; omega)])
  obtain ⟨k3, m3, w3⟩ := sum_all' k2.firm (by omega) (after := afterOf c.plan) (by omega) a.1 la w2
  dsimp only at e5
  rw [e5, bind_tc_ok, uncurry_apply_pair]
  generalize a.1.mapM (m := Makes) (secondSums (afterOf c.plan)) b.2 = d at *
  have k3 := k3.mono (m := n + 65552) (by omega) (by omega)
  have j3 := (k1.trans k2).trans k3
  have ld : d.1.length ≤ 64 := by
    have := congrArg List.length m3
    rw [List.length_map, List.length_map] at this; omega
  have k4 := keep_coin k3.firm (m := n + 65568) (by omega) (after := afterOf c.plan + 2) le_rfl (by omega)
  have va : (word (afterOf c.plan)).val = afterOf c.plan := word_val (by omega)
  simp only [add_eq (word (afterOf c.plan)) 2#usize (by simp [va]; omega), va, show (2#usize : Usize).val = 2 from rfl, bind_tc_ok]
  rw [coin_eq W k3.firm (by omega) (by omega) (congrArg (·.narrow) j3.parties)]
  generalize coin (afterOf c.plan + 2) d.2 = e at *
  have j4 := j3.trans k4
  have few : Few e.2.plan.numbers.val := by rw [j4.numbers]; exact few_of h hn
  have all : ∀ j ∈ ownersOf c.plan, sumsOf d.1 j ≠ [] := fun j hj => by
    obtain ⟨x, hx, ex⟩ : ∃ x ∈ c.plan.numbers.val, x.owner.val % 32 = j := by simpa using (List.mem_filter.1 hj).2
    have : (j, x.modulus.val) ∈ a.1.map fun x => (x.1, x.2.1) :=
      m1 ▸ mem_pairs.2 ⟨hj, Nat.lt_succ_of_le (h.numbers x hx).1, x, hx, ex, rfl⟩
    obtain ⟨y, hy, ey⟩ := List.mem_map.1 this
    have : j ∈ d.1.map (·.1) := m3 ▸ List.mem_map.2 ⟨y, hy, congrArg Prod.fst ey⟩
    obtain ⟨z, hz, ez⟩ := List.mem_map.1 this
    exact List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨hz, by simpa using ez⟩))
  have e8 := loop4 W k4.firm (by omega) few (after := afterOf c.plan) (by omega) ho (fun _ => owners_lt) ld m3
    (fun x hx => owners_lt (ma x hx).1) (fun x hx => ⟨k4.counts (w3 x hx).1, k4.counts (w3 x hx).2⟩) all _ vo
  obtain ⟨k5, n1, n2⟩ := deal_all k4.firm (by omega) few (after := afterOf c.plan) (by omega) ld _ ho
  replace k5 := (j4.trans k5).mono (m := n + 2 ^ 20) (by omega) (by omega)
  rw [j4.terms] at e8
  dsimp only at e8
  rw [e8, bind_tc_ok, uncurry_apply_pair]
  generalize (ownersOf c.plan).mapM (m := Makes) (dealer (afterOf c.plan) d.1) e.2 = g at *
  exact ⟨rfl, ⟨{ k5.firm with extra := fun F e => { k5.firm.extra F e with } }, k5.terms, k5.parties, k5.ties, k5.numbers, k5.weighed, k5.folds, k5.slot, k5.nodes, k5.late, k5.short, k5.steps,
    k5.fresh, k5.rest⟩, by show 2 * (vec g.1).val.length ≤ g.2.plan.lines.val.length; rw [vec_val (by omega)]; omega⟩

end Refine.SeedEngine.Batch.Full.Code
