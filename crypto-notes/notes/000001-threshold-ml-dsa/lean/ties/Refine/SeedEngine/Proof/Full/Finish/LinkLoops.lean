import Refine.SeedEngine.Proof.Full.Finish.LinkStages
/-! # The loops of the link that only read -/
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
open Build (word_val vec_val most_le)
open Build.Code (Counts Few ownOf max_loop readyAt most_flat most_take most_take_le ownerSet mem_at uncurry_eq mod32 shl_eq ceil64
  filter_range_succ word_wide at_map push_map)

theorem loop00 [Mode] (h : Firm c n) (i a : Usize) (hi : i.val < c.plan.ties.val.length) (ha : a.val ≤ n + 1) :
    Program.add_link_loop0_loop0 ⟨0#usize, (c.plan.ties.val[i.val]!).len⟩ c.plan.terms.n c.plan.terms.f c.plan.terms.holders
      c.plan.terms.long c.plan.terms.slots c.plan.parties c.plan.nodes c.plan.steps c.plan.publics c.plan.lines c.plan.regions c.plan.ties
      c.plan.numbers c.plan.factors c.plan.factors_ready c.plan.own_wires c.plan.link c.plan.weighed c.plan.folds c.plan.run c.plan.checks
      c.plan.covered c.plan.rounds c.plan.firm c.plan.seals c.slot c.follows c.packs c.name c.growth c.wide c.hides c.refused a i =
      ok (word (max a.val (most ((c.plan.ties.val[i.val]!).val.map (readyAt c))))) := by
  have := h.small
  unfold Program.add_link_loop0_loop0
  refine max_loop _ _ _ _ _ (k := n + 1) (by simp) (by omega) ha
    (fun w hw => (h.wire (tie_in h (mem_at hi) hw)).2.2.1.trans (by omega)) ?_ ?_
  · intro j it it' x hj _ e
    simp only [Program.add_link_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi, idx _ _ hj, Program.ready, Plan.ready,
      nodeAt c _ (tie_in h (mem_at hi) (mem_at hj)), larger_eq]
    rfl
  · intro it it' x e
    simp only [Program.add_link_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
theorem loop0 [Mode] (h : Firm c n) (a : Usize) (ha : a.val ≤ n + 1) :
    Program.add_link_loop0 ⟨0#usize, c.plan.ties.len⟩ c.plan.terms.n c.plan.terms.f c.plan.terms.holders
      c.plan.terms.long c.plan.terms.slots c.plan.parties c.plan.nodes c.plan.steps c.plan.publics c.plan.lines c.plan.regions c.plan.ties
      c.plan.numbers c.plan.factors c.plan.factors_ready c.plan.own_wires c.plan.link c.plan.weighed c.plan.folds c.plan.run c.plan.checks
      c.plan.covered c.plan.rounds c.plan.firm c.plan.seals c.slot c.follows c.packs c.name c.growth c.wide c.hides c.refused a =
      ok (word (max a.val (most ((c.plan.ties.val.flatMap (·.val)).map (readyAt c))))) := by
  have := h.small
  unfold Program.add_link_loop0
  rw [most_flat]
  refine max_loop _ _ _ _ _ (k := n + 1) (by simp) (by omega) ha (fun t ht => most_le fun x hx => ?_) ?_ ?_
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact (h.wire (tie_in h ht hw)).2.2.1.trans (by omega)
  · intro j it it' x hj hx e
    simp only [Program.add_link_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hj, loop00 h j x hj hx]
  · intro it it' x e
    simp only [Program.add_link_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
theorem loop10 [Mode] (h : Firm c n) (i a : Usize) (hi : i.val < c.plan.numbers.val.length) (ha : a.val ≤ n + 1) :
    Program.add_link_loop1_loop0 ⟨0#usize, (c.plan.numbers.val[i.val]!).bits.len⟩ c.plan.terms.n c.plan.terms.f c.plan.terms.holders
      c.plan.terms.long c.plan.terms.slots c.plan.parties c.plan.nodes c.plan.steps c.plan.publics c.plan.lines c.plan.regions c.plan.ties
      c.plan.numbers c.plan.factors c.plan.factors_ready c.plan.own_wires c.plan.link c.plan.weighed c.plan.folds c.plan.run c.plan.checks
      c.plan.covered c.plan.rounds c.plan.firm c.plan.seals c.slot c.follows c.packs c.name c.growth c.wide c.hides c.refused a i =
      ok (word (max a.val (most ((c.plan.numbers.val[i.val]!).bits.val.map fun b => readyAt c b.1)))) := by
  have := h.small
  have hb := (h.numbers _ (mem_at hi)).2.2
  unfold Program.add_link_loop1_loop0
  refine max_loop _ _ _ _ _ (k := n + 1) (by simp) (by omega) ha (fun w hw => (h.wire (hb w hw)).2.2.1.trans (by omega)) ?_ ?_
  · intro j it it' x hj _ e
    simp only [Program.add_link_loop1_loop0.body, e, bind_tc_ok, uncurry_eq, idx _ _ hi, idx _ _ hj, Program.ready, Plan.ready,
      nodeAt c _ (hb _ (mem_at hj)), larger_eq]
    rfl
  · intro it it' x e
    simp only [Program.add_link_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
theorem loop1 [Mode] (h : Firm c n) (a : Usize) (ha : a.val ≤ n + 1) :
    Program.add_link_loop1 ⟨0#usize, c.plan.numbers.len⟩ c.plan.terms.n c.plan.terms.f c.plan.terms.holders
      c.plan.terms.long c.plan.terms.slots c.plan.parties c.plan.nodes c.plan.steps c.plan.publics c.plan.lines c.plan.regions c.plan.ties
      c.plan.numbers c.plan.factors c.plan.factors_ready c.plan.own_wires c.plan.link c.plan.weighed c.plan.folds c.plan.run c.plan.checks
      c.plan.covered c.plan.rounds c.plan.firm c.plan.seals c.slot c.follows c.packs c.name c.growth c.wide c.hides c.refused a 0#u32 =
      ok (word (max a.val (most ((c.plan.numbers.val.flatMap fun x => x.bits.val.map (·.1)).map (readyAt c)))), ownerSet c.plan.numbers.val) := by
  have := h.small
  have hg : ∀ x ∈ c.plan.numbers.val, most (x.bits.val.map fun b => readyAt c b.1) ≤ n + 1 := fun x hx => most_le fun y hy => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
    exact (h.wire ((h.numbers x hx).2.2 w hw)).2.2.1.trans (by omega)
  unfold Program.add_link_loop1
  rw [most_flat]
  simp only [List.map_map]
  refine range_eq _ (fun i => (word (max a.val (most ((c.plan.numbers.val.take i).map fun x => most (x.bits.val.map fun b => readyAt c b.1)))),
    ownerSet (c.plan.numbers.val.take i))) _ _ _ _ (by simp) (by simp [ownerSet]) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.numbers.val.length := by simpa using hi
    have := most_take_le hg i.val
    have v := word_val (n := max a.val (most ((c.plan.numbers.val.take i.val).map fun x => most (x.bits.val.map fun b => readyAt c b.1)))) (by omega)
    simp only [Program.add_link_loop1.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi, mod32, shl_eq, lift]
    rw [loop10 h i _ hi (by omega), bind_tc_ok, v, most_take _ hi, max_assoc, List.take_succ_eq_append_getElem hi, getElem!_pos c.plan.numbers.val _ hi]
    simp only [ownerSet, List.foldl_concat]
  · intro it it' e
    simp only [Program.add_link_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    simp [Function.comp_def]

/-- The numbers of one dealer. -/
theorem loop41 (W : Words64) (v : alloc.vec.Vec Numbers) (few : Few v.val) (owners : alloc.vec.Vec Usize) (i : Usize) {j : ℕ}
    (hi : i.val < owners.val.length) (hj : (owners.val[i.val]!).val = j) {B0 : ℕ} (h0 : B0 ≤ 1000) :
    Program.add_link_loop4_loop1 ⟨0#usize, v.len⟩ v owners i (vec []) 0#usize (word (64 * B0)) =
      ok (vec ((ownOf v.val j).map word), word ((ownOf v.val j).map fun l => (v.val[l]!).count.val).sum, word (64 * (B0 + leavesOf v.val j))) := by
  have hl := few.length
  unfold Program.add_link_loop4_loop1
  refine range_eq _ (fun k => let t := (List.range k).filter fun l => (v.val[l]!).owner.val = j
    (vec (t.map word), word (t.map fun l => (v.val[l]!).count.val).sum,
      word (64 * (B0 + (t.map fun l => ((v.val[l]!).count.val + 63) / 64 * (v.val[l]!).bits.val.length).sum)))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' _ hk e
    have hk : k.val < v.val.length := by simpa using hk
    simp only [Program.add_link_loop4_loop1.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hk, idx _ _ hi, filter_range_succ]
    by_cases o : (v.val[k.val]!).owner.val = j
    · have s1 : ((List.range (k.val + 1)).filter fun l => (v.val[l]!).owner.val = j).Sublist (List.range v.val.length) :=
        List.filter_sublist.trans (List.range_sublist.2 hk)
      have b1 := few.leaves s1
      have b2 := few.counts s1
      have b3 : ((List.range k.val).filter fun l => decide ((v.val[l]!).owner.val = j)).length ≤ k.val :=
        (List.length_filter_le ..).trans (by simp)
      have b4 := few.2 _ (mem_at hk)
      simp only [filter_range_succ, o, decide_true, if_true, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at b1 b2 ⊢
      generalize (List.filter (fun l => decide ((v.val[l]!).owner.val = j)) (List.range k.val)) = t at *
      generalize (t.map fun l => (v.val[l]!).count.val).sum = A at *
      generalize (t.map fun l => ((v.val[l]!).count.val + 63) / 64 * (v.val[l]!).bits.val.length).sum = B at *
      have v1 : (vec (t.map word)).val = t.map word := vec_val (by simp; omega)
      have v2 : (word A).val = A := word_wide W (by omega)
      have v3 : (word (((v.val[k.val]!).count.val + 63) / 64)).val = ((v.val[k.val]!).count.val + 63) / 64 := word_val (by omega)
      have v4 : (word (64 * (((v.val[k.val]!).count.val + 63) / 64))).val = 64 * (((v.val[k.val]!).count.val + 63) / 64) := word_val (by omega)
      have v5 : (word (64 * (B0 + B))).val = 64 * (B0 + B) := word_wide W (by omega)
      have v6 : (64#usize : Usize).val = 64 := rfl
      have v7 : (v.val[k.val]!).bits.len.val = (v.val[k.val]!).bits.val.length := by simp
      rw [if_pos (UScalar.eq_of_val_eq (o.trans hj.symm)), push_eq _ _ (by rw [v1]; simp; omega), bind_tc_ok, add_wide W _ _ (by omega),
        bind_tc_ok, ceil64, bind_tc_ok, mul_wide W _ _ (by rw [v6, v3]; omega), bind_tc_ok, v6, v3, mul_wide W _ _ (by rw [v4, v7, mul_assoc]; omega),
        bind_tc_ok, v4, v7, mul_assoc, add_wide W _ _ (by rw [v5, word_wide W (by omega)]; omega), bind_tc_ok, v5, v2, word_wide W (by omega)]
      simp only [snoc, v1, Build.word_of_val, Nat.add_zero, Nat.mul_add, Nat.add_assoc]
    · rw [if_neg fun e => o (by rw [e, hj])]
      simp [o, -List.getElem!_eq_getElem?_getD]
  · intro it it' e
    simp only [Program.add_link_loop4_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    simp [ownOf, leavesOf, up64, -List.getElem!_eq_getElem?_getD]

def nuRow (x : ℕ × ℕ × Wire × Wire) : Usize × Usize × Wire × Wire := (word x.1, word x.2.1, x.2.2.1, x.2.2.2)
theorem sumsOf_snoc (l : List (ℕ × Sums)) (x : ℕ × Sums) (j : ℕ) : sumsOf (l ++ [x]) j = sumsOf l j ++ if x.1 = j then [x.2] else [] := by
  unfold sumsOf; rw [List.filter_append]; split <;> simp_all
theorem sumsOf_le (l : List (ℕ × Sums)) (j : ℕ) : (sumsOf l j).length ≤ l.length := by
  rw [sumsOf, List.length_map]; exact List.length_filter_le ..
/-- The sums of one dealer. -/
theorem loop40 (W : Words64) {O : List ℕ} (hO : O.length ≤ 32) (hlt : ∀ j ∈ O, j < 32) {a : List (ℕ × ℕ × Wire × Wire)} {d : List (ℕ × Sums)}
    (hd : d.length ≤ 64) (ed : d.map (·.1) = a.map (·.1)) (ha : ∀ x ∈ a, x.1 < 32) (hc : ∀ x ∈ d, Sized' c x.2) (i : Usize) (hi : i.val < O.length) :
    Program.add_link_loop4_loop0 ⟨0#usize, (vec (d.map (·.2))).len⟩ c (vec (O.map word)) (vec (a.map nuRow)) (vec (d.map (·.2))) i
      (vec []) 0#usize = ok (vec (sumsOf d O[i.val]), word (64 * baseOf (sumsOf d O[i.val]))) := by
  have la : a.length = d.length := by simpa using (congrArg List.length ed).symm
  have lb : (vec (d.map (·.2))).len.val = d.length := by simp [vec_val (l := d.map (·.2)) (by simp; omega)]
  unfold Program.add_link_loop4_loop0
  refine range_eq _ (fun k => (vec (sumsOf (d.take k) O[i.val]), word (64 * baseOf (sumsOf (d.take k) O[i.val])))) _ _ _ _ (by simp)
    (by simp [sumsOf, baseOf, Build.Code.zero_word]) ?_ ?_
  · intro k it it' _ hk e
    have hk : k.val < d.length := by omega
    have ek : a[k.val].1 = d[k.val].1 := by
      have := List.getElem_of_eq ed (i := k.val) (by simpa using hk)
      simpa using this.symm
    have same : (word d[k.val].1 = word O[i.val]) ↔ d[k.val].1 = O[i.val] := by
      rw [UScalar.eq_equiv, word_val (lt_trans (ek ▸ ha _ (List.getElem_mem _)) (by norm_num)),
        word_val (lt_trans (hlt _ (List.getElem_mem _)) (by norm_num))]
    simp only [Program.add_link_loop4_loop0.body, e, bind_tc_ok, uncurry_eq, at_map a nuRow (by omega) k (by omega),
      at_map O word (by omega) i hi, at_map d (·.2) (by omega) k hk, nuRow, ek, same, List.take_succ_eq_append_getElem hk, sumsOf_snoc]
    by_cases p : d[k.val].1 = O[i.val]
    · obtain ⟨⟨w1, c1⟩, w2, c2⟩ := hc _ (List.getElem_mem hk)
      have s1 := sumsOf_le (d.take k.val) O[i.val]
      have s2 := baseOf_le (sumsOf (d.take k.val) O[i.val])
      have s3 : (d.take k.val).length ≤ 64 := by simp; omega
      have y (m : ℕ) (hm : m < 2 ^ 20) : (word m).val = m := word_val (by omega)
      have bs : baseOf (sumsOf (d.take k.val) O[i.val] ++ [d[k.val].2]) =
          baseOf (sumsOf (d.take k.val) O[i.val]) + if d[k.val].2.modulus.val = 0 then 11 else 14 := by simp [baseOf]
      rw [if_pos p, if_pos p, bs]
      generalize baseOf (sumsOf (d.take k.val) O[i.val]) = B at *
      have x1 : (wire c d[k.val].2.nu_bits).count.val = _ := c1
      have x2 : (wire c d[k.val].2.quotients).count.val = _ := c2
      have v6 : (64#usize : Usize).val = 64 := rfl
      rw [push_map _ (by omega), bind_tc_ok, count_at c _ w1, bind_tc_ok, ceil64, bind_tc_ok, x1, count_at c _ w2]
      simp only [bind_tc_ok, ceil64, x2]
      split <;>
        (rw [mul_wide W _ _ (by simp [y]), bind_tc_ok, v6, y _ (by omega), add_wide W _ _ (by rw [y _ (by omega), y _ (by omega)]; omega),
          bind_tc_ok, mul_wide W _ _ (by simp [y]), bind_tc_ok, v6, y _ (by omega), y _ (by omega), y _ (by omega),
          add_wide W _ _ (by rw [y _ (by omega), y _ (by omega)]; omega), bind_tc_ok, y _ (by omega), y _ (by omega)]
         congr 5)
    · simp only [p, if_false, List.append_nil]
  · intro it it' e
    simp only [Program.add_link_loop4_loop0.body, e, bind_tc_ok, uncurry_eq, lb, List.take_length]

end Refine.SeedEngine.Batch.Full.Code
