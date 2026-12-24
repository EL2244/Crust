import Refine.SeedEngine.Proof.Program.Finish.LinkLoops
import Refine.SeedEngine.Proof.Plan.Consts
/-! # The code of the link -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

theorem mapM_snoc {α β : Type} (f : α → Makes β) (l : List α) (x : α) (c : Program) :
    (l ++ [x]).mapM f c = ((l.mapM f c).1 ++ [(f x (l.mapM f c).2).1], (f x (l.mapM f c).2).2) := by
  rw [List.mapM_append]; simp only [List.mapM_cons, List.mapM_nil]; rfl
/-- A loop of the code that runs f on the items of l. It has done κ i items before turn i. -/
theorem mapM_loop {α β γ : Type} (f : α → Makes β) (g : β → γ) (l : List α) (I : ℕ → List β → Program → Prop) (c : Program) (h0 : I 0 [] c)
    (hI : ∀ i (hi : i < l.length) a c, a.length = i → I i a c → I (i + 1) (a ++ [(f l[i] c).1]) (f l[i] c).2)
    (body : Span × Program × alloc.vec.Vec γ → Result (ControlFlow (Span × Program × alloc.vec.Vec γ) (Program × alloc.vec.Vec γ)))
    (b : Usize) (κ : ℕ → ℕ) (κ0 : κ 0 = 0) (κb : κ b.val = l.length) (κle : ∀ i < b.val, κ i ≤ l.length)
    (hs : ∀ (i : Usize) it it' a c', i.val < b.val → nextOf it = ok (some i, it') → a.length = κ i.val → I (κ i.val) a c' →
      (κ (i.val + 1) = κ i.val ∧ body (it, c', vec (a.map g)) = ok (.cont (it', c', vec (a.map g)))) ∨
      ∃ h : κ i.val < l.length, κ (i.val + 1) = κ i.val + 1 ∧
        body (it, c', vec (a.map g)) = ok (.cont (it', (f l[κ i.val] c').2, vec (a.map g ++ [g (f l[κ i.val] c').1]))))
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done s)) :
    loop body (⟨0#usize, b⟩, c, vec []) = ok ((l.mapM f c).2, vec ((l.mapM f c).1.map g)) := by
  have inv (k : ℕ) (hk : k ≤ l.length) : I k ((l.take k).mapM f c).1 ((l.take k).mapM f c).2 ∧ ((l.take k).mapM f c).1.length = k := by
    induction k with
    | zero => exact ⟨h0, rfl⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.take_succ_eq_append_getElem hk, mapM_snoc]
      exact ⟨hI k hk _ _ h2 h1, by simp [h2]⟩
  refine range_eq _ (fun i => (((l.take (κ i)).mapM f c).2, vec (((l.take (κ i)).mapM f c).1.map g))) _ _ _ _ (by simp)
    (by simp only [show (0#usize : Usize).val = 0 from rfl, κ0]; rfl) ?_ ?_
  · intro i it it' _ hi e
    obtain ⟨h1, h2⟩ := inv _ (κle _ hi)
    rcases hs i it it' _ _ hi e h2 h1 with ⟨a, b⟩ | ⟨h, a, b⟩
    · rw [b, a]
    · rw [b, a, List.take_succ_eq_append_getElem h, mapM_snoc, List.map_append]; rfl
  · intro it it' e
    rw [hd it it' _ e, κb, List.take_length]

theorem shl_word {j : ℕ} (hj : j < 32) : (1#u32 <<< word j : Result U32) = ok (one (word j)) := by
  have := shl_eq (word j)
  rwa [word_val (by omega), Nat.mod_eq_of_lt hj] at this
theorem at_map {α β : Type} [Inhabited β] (l : List α) (g : α → β) (hl : l.length < 2 ^ 32) (i : Usize) (hi : i.val < l.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice β) (vec (l.map g)) i = ok (g l[i.val]) := by
  have v : (vec (l.map g)).val = l.map g := vec_val (by simpa using hl)
  rw [idx _ _ (by simpa [v] using hi), v]
  simp [hi]
theorem push_map {α : Type} (l : List α) (hl : l.length + 1 < 2 ^ 32) (x : α) : (vec l).push x = ok (vec (l ++ [x])) := by
  have v : (vec l).val = l := vec_val (by omega)
  rw [push_eq _ _ (by rwa [v]), snoc, v]
theorem q_ring : modQ.ring = .Residue := rfl
theorem q_sums : modQ.sums = 9#usize := UScalar.eq_of_val_eq sums_val
theorem q_bits (W : Words64) : modQ.bits * 9#usize = ok 207#usize := by
  rw [mul_wide W _ _ (by simp [modQ])]; exact congrArg ok (word_eq (by simp [modQ])).symm
theorem q_quotient (W : Words64) : modQ.quotient * 9#usize = ok 387#usize := by
  rw [mul_wide W _ _ (by simp [modQ])]; exact congrArg ok (word_eq (by simp [modQ])).symm
def nuRow (x : ℕ × Wire × Wire) : Usize × Usize × Wire × Wire := (word x.1, 0#usize, x.2.1, x.2.2)

theorem loop2 (W : Words64) (h : Sound c n) (hn : n ≤ 2 ^ 31) (b : Usize) (hb : b.val = 2 * (ownersOf c.plan).length) :
    Program.add_link_loop2 ⟨0#usize, b⟩ c (vec ((ownersOf c.plan).map word)) (vec []) =
      ok (((ownersOf c.plan).mapM nuStep c).2, vec (((ownersOf c.plan).mapM nuStep c).1.map nuRow)) := by
  have ho := owners_le c.plan
  unfold Program.add_link_loop2
  refine mapM_loop nuStep nuRow _ (NuI c n (ownersOf c.plan)) c ⟨.refl h, rfl, by simp⟩ (nu_step hn ho) _ b (fun i => (i + 1) / 2) rfl
    (by omega) (fun i hi => by omega) ?_ ?_
  · intro i it it' a c' hi e ha hI
    have v : (word (i.val / 2)).val = i.val / 2 := word_val (by omega)
    have hl : (word (i.val / 2)).val < (ownersOf c.plan).length := by omega
    have hm := List.getElem_mem hl
    have hj := owners_lt hm
    have v2 : (2#usize : Usize).val = 2 := rfl
    simp only [Program.add_link_loop2.body, e, bind_tc_ok, uncurry_apply_pair, div_eq i 2#usize (by simp), rem_eq i 2#usize (by simp), v2,
      at_map _ word (by omega) _ hl, shl_word hj, deals_eq hI.1.sound]
    rcases Nat.mod_two_eq_zero_or_one i.val with p | p
    · have k : (i.val + 1) / 2 = (word (i.val / 2)).val := by omega
      refine .inr ⟨by omega, by omega, ?_⟩
      simp only [k] at ha hI ⊢
      generalize (ownersOf c.plan)[(word (i.val / 2)).val] = j at *
      have hd : ∃ x ∈ c'.plan.numbers.val, (one (word j)).val.testBit (x.owner.val % 32) := by
        obtain ⟨x, hx, e⟩ : ∃ x ∈ c.plan.numbers.val, x.owner.val % 32 = j := by simpa using (List.mem_filter.1 hm).2
        refine ⟨x, by rwa [hI.1.numbers], ?_⟩
        rw [one_val, word_val (by omega), Nat.mod_eq_of_lt hj, e, Nat.testBit_two_pow_self]
      have k1 := keep_nuSource hI.1.sound (by omega) j
      have e1 := source_eq W hI.1.sound (.Known (word j) 0#u32) ok_res 9#usize (by simp [room]; omega)
      have e2 := input_any W k1.sound (word j) ok_bit 207#usize 1#usize (by simp [room]; omega)
      simp only [p, zero_word, moduli0, bind_tc_ok, q_ring, q_sums, q_bits W, show (0#usize : Usize).val = 0 from rfl, hd, and_self, decide_true,
        if_true, uncurry_eq, e1, e2, push_map (a.map nuRow) (by simp; omega)]
      rfl
    · refine .inl ⟨by omega, ?_⟩
      simp [p, one_word, moduli1]
  · intro it it' s e
    simp only [Program.add_link_loop2.body, e, bind_tc_ok, uncurry_eq]

theorem loop3 (W : Words64) (h : Sound c n) (hn : n ≤ 2 ^ 31 + 2 ^ 14) {l : List (ℕ × Wire × Wire)} (hl : l.length ≤ 32) {after : ℕ}
    (ha : after ≤ n) (hw : ∀ x ∈ l, Counts c x.2.2 207) (hj : ∀ x ∈ l, x.1 < 32) (b : Usize) (hb : b.val = l.length) :
    Program.add_link_loop3 ⟨0#usize, b⟩ c (word after) (vec (l.map nuRow)) (vec []) =
      ok ((l.mapM (sumStep after) c).2, vec ((l.mapM (sumStep after) c).1.map (·.2))) := by
  unfold Program.add_link_loop3
  refine mapM_loop (sumStep after) (·.2) _ (SumI c n l) c ⟨.refl h, rfl, by simp⟩ (sum_step hn hl ha hw) _ b id rfl hb
    (fun i hi => by simp; omega) ?_ ?_
  · intro i it it' a c' hi e hlen hI
    have hi : i.val < l.length := by omega
    refine .inr ⟨hi, rfl, ?_⟩
    have v : (word after).val = after := word_val (by omega)
    have j := hj _ (List.getElem_mem hi)
    simp only [id] at hlen hI ⊢
    have k1 := keep_note hI.1.sound (m := n + 512 * i.val + 11) (by omega) le_rfl (after := after) (by omega) l[i.val].1
    have e1 := noted_eq hI.1.sound (word l[i.val].1) (by rw [word_val (by omega)]; exact j) .Residue 9#usize (word (after + 2))
    have e2 := input_any W k1.sound (word l[i.val].1) ok_bit 387#usize (word (after + 2)) (by simp [room]; omega)
    simp only [Program.add_link_loop3.body, e, bind_tc_ok, uncurry_eq, at_map l nuRow (by omega) _ hi, nuRow, moduli0, q_ring, q_sums,
      q_quotient W, add_eq (word after) 2#usize (by simp [v]; omega), v, show (2#usize : Usize).val = 2 from rfl, e1, e2,
      push_map (a.map (·.2)) (by simp; omega)]
    rfl
  · intro it it' s e
    simp only [Program.add_link_loop3.body, e, bind_tc_ok, uncurry_eq]

/-- The sums of one dealer. -/
theorem loop40 (W : Words64) {O : List ℕ} (hO : O.length ≤ 32) (hn : O.Nodup) (hlt : ∀ j ∈ O, j < 32) {a : List (ℕ × Wire × Wire)} {d : List (ℕ × Sums)}
    (ea : a.map (·.1) = O) (ed : d.map (·.1) = O) (hc : ∀ x ∈ d, Counts c x.2.nu_bits 207 ∧ Counts c x.2.quotients 387)
    (i : Usize) (hi : i.val < d.length) :
    Program.add_link_loop4_loop0 ⟨0#usize, (vec (d.map (·.2))).len⟩ c (vec (O.map word)) (vec (a.map nuRow)) (vec (d.map (·.2))) i
      (vec []) 0#usize = ok (vec [d[i.val].2], word 704) := by
  have la : a.length = O.length := by simp [← ea]
  have ld : d.length = O.length := by simp [← ed]
  have lb : (vec (d.map (·.2))).len.val = d.length := by simp [vec_val (l := d.map (·.2)) (by simp; omega)]
  unfold Program.add_link_loop4_loop0
  refine range_eq _ (fun k => if i.val < k then (vec [d[i.val].2], word 704) else (vec [], 0#usize)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' _ hk e
    have hk : k.val < d.length := by omega
    have ek : a[k.val].1 = O[k.val] := by simp [← ea]
    have same : (word O[k.val] = word O[i.val]) ↔ k.val = i.val := by
      rw [UScalar.eq_equiv, word_val (lt_trans (hlt _ (List.getElem_mem _)) (by norm_num)),
        word_val (lt_trans (hlt _ (List.getElem_mem _)) (by norm_num)), hn.getElem_inj_iff]
    simp only [Program.add_link_loop4_loop0.body, e, bind_tc_ok, uncurry_eq, at_map a nuRow (by omega) k (by omega),
      at_map O word (by omega) i (by omega), at_map d (·.2) (by omega) k hk, nuRow, ek, same]
    by_cases p : k.val = i.val
    · obtain ⟨⟨w1, c1⟩, w2, c2⟩ := hc _ (List.getElem_mem hk)
      have x1 : (wire c d[k.val].2.nu_bits).count = 207#usize := UScalar.eq_of_val_eq c1
      have x2 : (wire c d[k.val].2.quotients).count = 387#usize := UScalar.eq_of_val_eq c2
      have y (m : ℕ) (hm : m < 2 ^ 20) : (word m).val = m := word_val (by omega)
      simp only [p, lt_irrefl, if_false, if_true, Nat.lt_succ_self] at *
      rw [push_map _ (by simp), bind_tc_ok, count_at c _ w1, bind_tc_ok, x1, ceil64, bind_tc_ok, mul_wide W _ _ (by simp [y]), bind_tc_ok,
        add_wide W _ _ (by simp [y]), bind_tc_ok, count_at c _ w2, bind_tc_ok, x2, ceil64, bind_tc_ok, mul_wide W _ _ (by simp [y]), bind_tc_ok,
        add_wide W _ _ (by simp [y]), bind_tc_ok]
      simp [y]
    · have : i.val < k.val + 1 ↔ i.val < k.val := by omega
      simp only [p, if_false, this]
  · intro it it' e
    simp only [Program.add_link_loop4_loop0.body, e, bind_tc_ok, uncurry_eq, lb, hi, if_true]

theorem ruled_eq {x : U64} {i : ℕ} (h : x.val = 2 ^ i) : x = ruled i := by
  apply UScalar.eq_of_val_eq
  show _ = (BitVec.ofNat _ (2 ^ i)).toNat
  rw [BitVec.toNat_ofNat, ← h]
  exact (Nat.mod_eq_of_lt x.bv.isLt).symm
theorem rule4 : rule.TREE_PRODUCTS = ok (ruled 4) := eq_ok (spec_mono rule_tree_products fun _ => ruled_eq)
theorem rule5 : rule.TREE_LAST = ok (ruled 5) := eq_ok (spec_mono rule_tree_last fun _ => ruled_eq)
theorem rule8 : rule.COIN_ROWS = ok (ruled 8) := eq_ok (spec_mono rule_coin_rows fun _ => ruled_eq)
theorem product_eq (a b : Wire) : Form.product a b none = ok ⟨vec [(a, b)], none, none⟩ := by
  refine eq_ok (spec_mono (product_spec a b none) fun r h => ?_)
  obtain ⟨x, y, z⟩ := r
  obtain ⟨h1, rfl, rfl⟩ := h
  rw [vec_eq (v := x) h1]
theorem linear_eq (a : Wire) : Form.impl.linear a = ok (coinForm a) := by
  refine eq_ok (spec_mono (linear_spec a) fun r h => ?_)
  obtain ⟨x, y, z⟩ := r
  obtain ⟨h1, rfl, rfl⟩ := h
  rw [vec_eq (v := x) h1]; rfl
theorem most_numbers : MOST_NUMBERS = ok (word (2 ^ 20)) := by
  unfold MOST_NUMBERS
  refine eq_ok ?_
  have : (20#i32 : I32).val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> simp [e]
  step as ⟨x, hx⟩
  refine word_eq ?_
  rw [hx, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem loop4 (W : Words64) (h : Sound c n) (hn : n ≤ 2 ^ 31 + 2 ^ 15) (few : Few c.plan.numbers.val) {after : ℕ} (ha : after ≤ n)
    {O : List ℕ} (hO : O.length ≤ 32) (hd : O.Nodup) (hlt : ∀ j ∈ O, j < 32) {a : List (ℕ × Wire × Wire)} {d : List (ℕ × Sums)}
    (ea : a.map (·.1) = O) (ed : d.map (·.1) = O) (hc : ∀ x ∈ d, Counts c x.2.nu_bits 207 ∧ Counts c x.2.quotients 387)
    (b : Usize) (hb : b.val = O.length) :
    Program.add_link_loop4 ⟨0#usize, b⟩ c (word after) c.plan.terms.slots (vec (O.map word)) (vec (a.map nuRow)) (vec (d.map (·.2))) (vec []) =
      ok ((d.mapM (fun x => dealer after x.1 x.2) c).2, vec (d.mapM (fun x => dealer after x.1 x.2) c).1) := by
  have ld : d.length = O.length := by simp [← ed]
  unfold Program.add_link_loop4
  refine (mapM_loop (fun x : ℕ × Sums => dealer after x.1 x.2) id d (DealI c n) c (Keep.refl h) (deal_step hn (by omega) ha few) _ b id rfl
    (by simp; omega) (fun i hi => by simp; omega) ?_ ?_).trans (by rw [List.map_id])
  · intro i it it' r c' hi e hlen hI
    have hi : i.val < d.length := by omega
    refine .inr ⟨hi, rfl, ?_⟩
    simp only [id] at hlen hI ⊢
    have k : Keep c c' (n + 18944 * i.val) := hI
    have ej : O[i.val] = d[i.val].1 := by simp [← ed]
    have hj : d[i.val].1 < 32 := ej ▸ hlt _ (List.getElem_mem _)
    have few' : Few c'.plan.numbers.val := by rw [k.numbers]; exact few
    have vo : (vec (O.map word)).val = O.map word := vec_val (by simp; omega)
    have e0 := loop40 (c := c') W hO hd hlt ea ed (fun x hx => ⟨(hc x hx).1.mono k.ext, (hc x hx).2.mono k.ext⟩) i hi
    have e1 := loop41 W c'.plan.numbers few' (vec (O.map word)) i (j := d[i.val].1) (by simp [vo]; omega)
      (by rw [vo, getElem!_pos (O.map word) _ (by simp; omega), List.getElem_map, ej, word_val (by omega)])
    have e2 := at_map O word (by omega) i (by omega)
    rw [ej] at e2
    rw [dealer_eq, ← k.ext.fixed.1]
    generalize d[i.val] = x at *
    have b1 := few'.words x.1
    have b2 := few'.depth x.1
    have b3 := few'.counts (t := ownOf c'.plan.numbers.val x.1) List.filter_sublist
    have b4 : 1 < 64 * wordsOf' c'.plan.numbers.val x.1 := by unfold wordsOf'; omega
    simp only [Program.add_link_loop4.body, e, bind_tc_ok, uncurry_eq, new_eq, e0, e1, most_numbers, need_eq]
    rw [depth_eq W b4 b1, ← depthOf]
    generalize depthOf c'.plan.numbers.val x.1 = D at *
    generalize ((ownOf c'.plan.numbers.val x.1).map fun l => (c'.plan.numbers.val[l]!).count.val).sum = A at *
    have hdd : D * (D + 1) ≤ 60 * 61 := Nat.mul_le_mul b2 (by omega)
    have v0 : (word after).val = after := word_val (by omega)
    have v1 : (word D).val = D := word_val (by omega)
    have v2 : (word (D + 1)).val = D + 1 := word_val (by omega)
    have v3 : (word (D * (D + 1))).val = D * (D + 1) := word_val (by omega)
    have v4 : (word (after + 4)).val = after + 4 := word_val (by omega)
    have cond : need c' (decide (word A ≤ word (2 ^ 20)) = true) = need c' (A ≤ 2 ^ 20) := need_congr _ (by
      rw [decide_eq_true_iff, UScalar.le_equiv, word_wide W (by omega), word_val (by norm_num)])
    have k1 := list_keep k.sound (by omega) b2 (after := after) (by omega) (word x.1) (A ≤ 2 ^ 20)
    have e3 := listed_any W (k.sound.need (A ≤ 2 ^ 20)) (word x.1) ok_k (word (D * (D + 1))) (word (after + 4))
      (by simp only [room, v3]; omega)
    have e4 : (listed' (word x.1) .K (word (D * (D + 1))) (word (after + 4)) (need c' (A ≤ 2 ^ 20))).2.plan.steps.len - 1#usize =
        ok (word c'.plan.steps.val.length) := last_eq c'.plan.steps _ (by have := k.sound.steps_le; omega)
    simp only [cond, add_eq (word after) 4#usize (by simp [v0]; omega), add_eq (word D) 1#usize (by simp [v1]; omega), v0, v1, v2, bind_tc_ok,
      show (4#usize : Usize).val = 4 from rfl, show (1#usize : Usize).val = 1 from rfl, e2, mul_wide W (word D) (word (D + 1)) (by rw [v1, v2]; omega),
      e3, uncurry_eq, e4]
    generalize listed' (word x.1) .K (word (D * (D + 1))) (word (after + 4)) (need c' (A ≤ 2 ^ 20)) = t at *
    obtain ⟨s1, s2, s3, s4, -⟩ := rows_keep k1.sound (by omega) (d := word D) (r := word (after + 4)) (slots := c'.plan.terms.slots)
      (by omega) (by omega) (Sound.slots_le k.sound) (by omega) rfl rfl rfl rfl
    have pk : RingOk .K := ok_k
    simp only [given_eq k1.sound pk, given_eq s1 pk, given_eq s2 pk, given_eq s3 pk, bind_tc_ok, uncurry_eq, product_eq, linear_eq, rule4, rule5, plain_eq]
    generalize given .K (word D) (word (after + 4)) 0#u32 t.2 = left at *
    generalize given .K (word D) (word (after + 4)) 0#u32 left.2 = right at *
    generalize given .K (word D) (word (after + 4)) 0#u32 right.2 = claims at *
    generalize given .K c'.plan.terms.slots (word (after + 4)) 0#u32 claims.2 = last at *
    have := s4.lines_le
    rw [push_eq _ _ (by omega), bind_tc_ok, push_eq _ _ (by rw [snoc_val _ (by omega)]; simp; omega), bind_tc_ok,
      push_map _ (by simp; omega), bind_tc_ok]
    rfl
  · intro it it' s e
    simp only [Program.add_link_loop4.body, e, bind_tc_ok, uncurry_eq]

theorem coin_eq (W : Words64) (h : Sound c n) (hn : n + 6 < 2 ^ 32 - 2 ^ 20) {after : ℕ} (ha : after + 4 < 2 ^ 32) :
    Program.source c .All .K 1#usize = ok (source .All .K 1#usize c) ∧
    Program.opened (source .All .K 1#usize c).2 (coinForm (source .All .K 1#usize c).1) c.plan.parties.narrow (word after) (ruled 8) =
      ok (opened (coinForm (source .All .K 1#usize c).1) c.plan.parties.narrow (word after) 8 (source .All .K 1#usize c).2) :=
  ⟨source_eq W h _ ok_k _ (by simp [room]; omega), opened_eq W (keep_source h hn).sound
    ⟨by simp [coinForm_wires], by simpa [reads_none (f := coinForm _) rfl, coinForm_wires] using (coin_wire h).1, by simp [coinForm]⟩ _ _ _
    (by rw [word_val (by omega)]; exact ha)⟩

theorem addLink_eq (W : Words64) (h : Sound c n) (hn : n ≤ 2 ^ 31) : Program.add_link c = ok (link c).2 := by
  have ha := after_le h
  have ho := owners_le c.plan
  have hf := h.factors.1
  have r1 : ∀ l : List Wire, (∀ w ∈ l, w.val < c.plan.nodes.val.length) → most (l.map (readyAt c)) ≤ n := fun l hl => most_le fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact (h.wire (hl w hw)).2.2.1
  have r2 := r1 (c.plan.ties.val.flatMap (·.val)) fun w hw => by
    obtain ⟨t, ht, hw⟩ := List.mem_flatMap.1 hw
    exact tie_in h ht hw
  have v0 : (word (max 1 c.plan.factors_ready.val)).val = max 1 c.plan.factors_ready.val := word_val (by omega)
  have e0 := loop0 h (word (max 1 c.plan.factors_ready.val)) (by omega)
  rw [v0] at e0
  have v1 := word_val (n := max (max 1 c.plan.factors_ready.val) (most ((c.plan.ties.val.flatMap (·.val)).map (readyAt c)))) (by omega)
  have e1 := loop1 h _ (v1.trans_le (by omega))
  have e1 := e1.trans (congrArg (fun x => ok (word x, ownerSet c.plan.numbers.val)) (show _ = afterOf c.plan by
    rw [v1, max_assoc, ← most_append, ← List.map_append]; rfl))
  have vo : (vec ((ownersOf c.plan).map word)).len.val = (ownersOf c.plan).length := by
    simp [vec_val (l := (ownersOf c.plan).map word) (by simp; omega)]
  have e2 := loop2 W h hn (word (2 * (ownersOf c.plan).length)) (word_val (by omega))
  obtain ⟨⟨k1, m1⟩, ⟨k2, w2⟩, ⟨k3, m3⟩, ⟨k4, w4⟩, -⟩ := stages h hn rfl rfl rfl rfl
  rw [link_eq]
  unfold Program.add_link
  simp only [larger_eq, show (1#usize : Usize).val = 1 from rfl, bind_tc_ok, e0, e1, uncurry_eq, owners_eq, rule8, new_eq,
    mul_wide W 2#usize (vec ((ownersOf c.plan).map word)).len (by rw [vo]; simp; omega), vo, show (2#usize : Usize).val = 2 from rfl, e2]
  generalize (ownersOf c.plan).mapM nuStep c = a at *
  have la : a.1.length = (ownersOf c.plan).length := by simp [← m1]
  obtain ⟨e3, e4⟩ := coin_eq W k1.sound (by omega) (after := afterOf c.plan) (by omega)
  rw [k1.ext.fixed.2] at e4
  have e5 := loop3 W k2.sound (by omega) (l := a.1) (by omega) (after := afterOf c.plan) (by omega) w2
    (fun x hx => owners_lt (m1 ▸ List.mem_map_of_mem hx)) (vec (a.1.map nuRow)).len (by simp [vec_val (l := a.1.map nuRow) (by simp; omega)])
  have c2 : (opened (coinForm (source .All .K 1#usize a.2).1) c.plan.parties.narrow (word (afterOf c.plan)) 8 (source .All .K 1#usize a.2).2).2 =
      (coin (afterOf c.plan) a.2).2 := by rw [← k1.ext.fixed.2]; rfl
  have c1 : (opened (coinForm (source .All .K 1#usize a.2).1) c.plan.parties.narrow (word (afterOf c.plan)) 8 (source .All .K 1#usize a.2).2).1.1 =
      (coin (afterOf c.plan) a.2).1 := rfl
  simp only [e3, linear_eq, bind_tc_ok, uncurry_eq, e4, c1, c2, e5]
  generalize coin (afterOf c.plan) a.2 = b at *
  generalize a.1.mapM (sumStep (afterOf c.plan)) b.2 = d at *
  obtain ⟨e6, e7⟩ := coin_eq W k3.sound (by omega) (after := afterOf c.plan + 2) (by omega)
  rw [k3.ext.fixed.2] at e7
  have c4 : (opened (coinForm (source .All .K 1#usize d.2).1) c.plan.parties.narrow (word (afterOf c.plan + 2)) 8
      (source .All .K 1#usize d.2).2).2 = (coin (afterOf c.plan + 2) d.2).2 := by rw [← k3.ext.fixed.2]; rfl
  have c3 : (opened (coinForm (source .All .K 1#usize d.2).1) c.plan.parties.narrow (word (afterOf c.plan + 2)) 8
      (source .All .K 1#usize d.2).2).1.1 = (coin (afterOf c.plan + 2) d.2).1 := rfl
  have va : (word (afterOf c.plan)).val = afterOf c.plan := word_val (by omega)
  have e8 := loop4 W k4.sound (by omega) (by rw [k4.numbers]; exact Sound.few h hn) (after := afterOf c.plan) (by omega) ho (owners_nodup _)
    (fun _ => owners_lt) m1 m3 w4 _ vo
  rw [k4.ext.fixed.1] at e8
  simp only [e6, uncurry_eq, bind_tc_ok, add_eq (word (afterOf c.plan)) 2#usize (by simp [va]; omega), va, show (2#usize : Usize).val = 2 from rfl, e7,
    c3, c4, e8]
theorem link_keep (h : Sound c n) (hn : n ≤ 2 ^ 31) : Sound (link c).2 (n + 2 ^ 20) ∧ (link c).2.slot = c.slot ∧
    (Late c → Late (link c).2) ∧ (Short c → Short (link c).2) ∧ (Outer c → Outer (link c).2) := by
  have k := (stages h hn rfl rfl rfl rfl).2.2.2.2
  have s := k.sound
  rw [link_eq]
  exact ⟨⟨s.small, s.terms, s.modes, s.slot, s.lengths, s.sums, s.nodes, s.publics, s.steps, s.lines, s.ties, s.numbers, s.factors, s.regions,
    s.stars, s.wide, s.picks, s.kind⟩, k.slot, k.late, k.short, k.outer⟩

end Refine.SeedEngine.Batch.Build.Code
