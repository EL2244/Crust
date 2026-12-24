import Refine.Pingo.Proof.Engine.Check.Right
/-! # Weights, bytes from masks, and the plan -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
variable (τ : Tower)

theorem plan_ok (n : Usize) (h : 1 < n.val) (h' : n.val < 2 ^ 30) :
    check.plan n ⦃ r => nats r.val = (List.range (Engine.levels n.val)).map fun i => Engine.blocks n.val (i + 1) ⦄ := by
  have big := @usize_big
  have l : check.plan_loop n 1#usize 1#usize ⦃ a b => a.val = Engine.levels n.val ∧ b.val = 8 ^ (a.val - 1) ∧ 1 ≤ a.val ⦄ := by
    unfold check.plan_loop
    refine loop.spec_decr_nat (fun x => n.val - x.2.val) (fun x => 1 ≤ x.1.val ∧ x.2.val = 8 ^ (x.1.val - 1) ∧ x.2.val < n.val) _ _ _ ?_ (by simp; omega)
    rintro ⟨a, b⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have la : a.val - 1 < 8 ^ (a.val - 1) := Nat.lt_pow_self (by norm_num)
    have e : 8 ^ a.val = 8 * b.val := by rw [h2, ← pow_succ']; congr 1; omega
    have lb : b.val ≤ 8 ^ 9 := h2 ▸ Nat.pow_le_pow_right (by norm_num) (by
      by_contra c
      have : 8 ^ 10 ≤ 8 ^ (a.val - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    simp only [check.plan_loop.body]
    step as ⟨i, hi⟩
    split
    · step as ⟨a', ha⟩
      step as ⟨b', hb⟩
      have : 0 < b.val := h2 ▸ Nat.pos_of_ne_zero (by positivity)
      refine ⟨by omega, by rw [hb, ha, Nat.add_sub_cancel, e, mul_comm], by scalar_tac, by scalar_tac⟩
    · refine (spec_ok _).2 ⟨le_antisymm ?_ ?_, h2, h1⟩
      · have := (Nat.lt_clog_iff_pow_lt (b := 8) (by norm_num) (x := n.val) (y := a.val - 1)).2 (by omega)
        unfold Engine.levels; dsimp only; omega
      · exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (by scalar_tac)
  unfold check.plan
  step with l as ⟨a, b, ha, hb, h1⟩
  step as ⟨v, hv, lv⟩
  have : 0 < b.val := hb ▸ Nat.pos_of_ne_zero (by positivity)
  step as ⟨c, hc⟩
  step as ⟨x, bk, _, h0⟩; subst h0
  rw [alloc.vec.Vec.set_val_eq, hv, ← ha]
  obtain ⟨k, hk⟩ : ∃ k, a.val = k + 1 := ⟨a.val - 1, by omega⟩
  rw [hk, List.replicate_succ, List.range_succ_eq_map]
  simp only [UScalar.ofNatCore_val_eq, List.set_cons_zero, nats, List.map_cons, List.map_replicate, List.map_map, List.cons.injEq]
  refine ⟨by rw [hc, Engine.blocks, if_pos rfl, Engine.span, ← ha, ← hb], List.ext_getElem (by simp) fun i _ _ => ?_⟩
  simp [Engine.blocks]
theorem get_zero (n : ℕ) : τ.get (List.replicate n 0) = 0 := by
  have : number (List.replicate n 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [number, List.replicate_succ, Nat.ofDigits_cons] using ih
  simp [Tower.get, this, valueOf]
theorem multiples_spec {s f j} (h : Gives s f j) (n : Usize) (hn : n.val ≤ 32) : check.multiples s n ⦃ m s' => Gives s' f (j + 32 * n.val) ∧
    ∀ c < 8, ∀ i < 32, runAt τ m.val[c]! i = τ.z ^ c * if i < n.val then τ.get (read f (j + 32 * i) 32) else 0 ⦄ := by
  have inner (o : Std.Array Runs 8#usize) (i : Usize) (hi : i.val < 32) (w : ext.Ext) : check.multiples_loop0_loop0 ⟨0#usize, 8#usize⟩ o i w ⦃ r =>
      ∀ c < 8, ∀ k < 32, g2 r.val[0]! c k = if k = i.val then w.val[c]! else g2 o.val[0]! c k ⦄ := by
    unfold check.multiples_loop0_loop0
    refine index_loop _ (fun d (y : Std.Array Runs 8#usize × ext.Ext) => y.2 = w ∧ ∀ c < 8, ∀ k < 32, g2 y.1.val[0]! c k =
      if c < d ∧ k = i.val then w.val[c]! else g2 o.val[0]! c k) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro d it it' ⟨r, _⟩ hd e ⟨rfl, ih⟩
      have hd : d.val < 8 := by simpa using hd
      simp only [check.multiples_loop0_loop0.body, e, bind_tc_ok]
      iterate 3 (step with idx as ⟨_, h0⟩; subst h0)
      step with idx_mut as ⟨a, bk, ha, h0⟩; subst h0
      step with idx_mut as ⟨b, bk, hb, h0⟩; subst h0
      step with upd as ⟨u, hu⟩
      refine ⟨_, rfl, rfl, fun c hc k hk => ?_⟩
      have := row_set r 0#usize (by simp) (a.set d u) 0
      dsimp only at ih ⊢
      rw [this, if_pos (show 0 = (0#usize).val from rfl), g2_row _ _ (by simpa using hd)]
      split
      · subst c
        rw [hu, row_set _ _ (by simpa using hi)]
        split
        · rw [if_pos ⟨by omega, ‹_›⟩]
        · have := ih _ hd k hk
          rw [if_neg (by omega)] at this ⊢
          rw [← this, hb, ha]; rfl
      · rw [ha]; refine (ih c hc k hk).trans ?_; congr 1; simp; omega
    · rintro it it' ⟨r, _⟩ e ⟨rfl, ih⟩
      simp only [check.multiples_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun c hc k hk => by rw [ih c hc k hk]; simp [hc]⟩
  have first (b : Std.Array U8 1024#usize) (o : Std.Array Runs 8#usize) : check.multiples_loop0 ⟨0#usize, check.SIDE⟩ b o ⦃ r =>
      ∀ i < 32, runAt τ r.val[0]! i = τ.get (((bytes b.val).drop (32 * i)).take 32) ⦄ := by
    unfold check.multiples_loop0
    refine index_loop _ (fun d (r : Std.Array Runs 8#usize) => ∀ i < d, runAt τ r.val[0]! i = τ.get (((bytes b.val).drop (32 * i)).take 32))
      _ _ _ _ (by simp) (fun _ h => absurd h (Nat.not_lt_zero _)) ?_ ?_
    · intro d it it' r hd e ih
      rw [side] at hd
      simp only [check.multiples_loop0.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨a', ha'⟩
      step as ⟨c, hc⟩
      step as ⟨t, ht, lt⟩
      step with decode_spec τ t (by omega) as ⟨w, hw⟩
      step with inner as ⟨r', hr⟩
      refine ⟨_, rfl, fun i hi => ?_⟩
      by_cases q : i = d.val
      · subst q
        have : (bytes t.val).take 32 = ((bytes b.val).drop (32 * d.val)).take 32 := by
          rw [ht, List.slice, ha, hc, ha', Nat.add_sub_cancel_left, Array.val_to_slice]
          simp only [bytes, List.map_take, List.map_drop, List.take_take, min_self]
        rw [← this, ← hw]
        exact planes_congr τ fun c hc => by have := hr c hc _ hd; rw [if_pos rfl] at this; exact congrArg (·.val) this
      · rw [← ih i (by omega)]
        exact planes_congr τ fun c hc => by have := hr c hc i (by omega); rw [if_neg q] at this; exact congrArg (·.val) this
    · intro it it' r e ih
      simp only [check.multiples_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun i hi => ih i (by rw [side]; exact hi)⟩
  have second (o : Std.Array Runs 8#usize) : check.multiples_loop1 ⟨1#usize, 8#usize⟩ o ⦃ r =>
      ∀ c < 8, ∀ i < 32, runAt τ r.val[c]! i = τ.z ^ c * runAt τ o.val[0]! i ⦄ := by
    unfold check.multiples_loop1
    refine index_loop _ (fun d (r : Std.Array Runs 8#usize) => 1 ≤ d ∧ ∀ c < d, ∀ i < 32, runAt τ r.val[c]! i = τ.z ^ c * runAt τ o.val[0]! i)
      _ _ _ _ (by simp) ⟨le_rfl, fun c hc i _ => by rw [show c = 0 by simpa using hc]; simp⟩ ?_ ?_
    · rintro d it it' r hd e ⟨h1, ih⟩
      have hd : d.val < 8 := by simpa using hd
      simp only [check.multiples_loop1.body, e, bind_tc_ok]
      step as ⟨p, hp⟩
      step with idx as ⟨a, ha⟩
      step with run_double_spec τ as ⟨b, hb⟩
      step with upd as ⟨r', hr⟩
      refine ⟨_, rfl, by omega, fun c hc i hi => ?_⟩
      rw [hr, row_set _ _ (by simpa using hd)]
      split
      · subst c; rw [hb i hi, ha, ih _ (by omega) i hi, ← mul_assoc, ← pow_succ', hp, Nat.sub_add_cancel h1]
      · exact ih c (by omega) i hi
    · rintro it it' r e ⟨_, ih⟩
      simp only [check.multiples_loop1.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, ih⟩
  unfold check.multiples
  step as ⟨m, hm⟩
  step as ⟨t, bk, h1, h2, h3⟩
  step with Mldsa.squeeze_spec s t h as ⟨s', u, l1, l2, l3⟩
  step with first as ⟨a, ha⟩
  step with second as ⟨b, hb⟩
  have lt : t.val.length = 32 * n.val := by simpa [hm] using h2
  refine ⟨lt ▸ l3, fun c hc i hi => ?_⟩
  rw [hb c hc i hi, ha i hi]
  congr 1
  have lu : u.val.length = 32 * n.val := l1.trans lt
  have at' (k) (hk : k < 1024) : (bytes (bk u).val)[k]! = if k < 32 * n.val then f (j + k) else 0 := by
    have e : (bytes (bk u).val)[k]! = byte (bk u).val[k]! := by
      rw [getElem!_pos _ _ (by rw [bytes, List.length_map, (bk u).property]; exact hk), getElem!_pos _ _ (by rw [(bk u).property]; exact hk)]
      exact List.getElem_map ..
    rw [e, h3, setSlice_bang _ _ _ _ (by rw [lu, Array.repeat_val, List.length_replicate]; exact (by omega : 0 + 32 * n.val ≤ 1024)), lu]
    by_cases c : k < 32 * n.val
    · rw [if_pos (by omega), if_pos c, Nat.sub_zero]
      have := congrArg (·[k]!) l2
      simp only [bytes, Mldsa.read] at this
      rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_ofFn] at this
      rw [getElem!_pos _ _ (by omega), this]
    · rw [if_neg (by omega), if_neg c, repeat_bang (N := 1024#usize) _ _ hk]; rfl
  have lb : (bytes (bk u).val).length = 1024 := by rw [bytes, List.length_map, (bk u).property]; rfl
  have : ((bytes (bk u).val).drop (32 * i)).take 32 = if i < n.val then read f (j + 32 * i) 32 else List.replicate 32 0 := by
    refine List.ext_getElem (by split <;> simp [lb, Mldsa.read] <;> omega) fun k h1 h2 => ?_
    have hk : k < 32 := by simp at h1; omega
    rw [List.getElem_take, List.getElem_drop, ← getElem!_pos, at' _ (by omega)]
    by_cases c : i < n.val
    · simp only [c, if_true, Mldsa.read, List.getElem_ofFn, if_pos (show 32 * i + k < 32 * n.val by omega), add_assoc]
    · simp only [c, if_false, List.getElem_replicate, if_neg (show ¬ 32 * i + k < 32 * n.val by omega)]
  rw [this]; split
  · rfl
  · exact get_zero τ 32
theorem small_of_spec {m : Runs} {y} (h : IsMasks τ m y) : check.small_of m ⦃ r => ∀ i < 32, τ.byte (r.val[i]!).val = y i ⦄ := by
  have inner (o : Std.Array U8 32#usize) (c : Usize) (hc : c.val < 8) : check.small_of_loop0_loop0 ⟨0#usize, check.SIDE⟩ m o c ⦃ r =>
      ∀ i < 32, (r.val[i]!).val = (o.val[i]!).val ||| ((g2 m c.val i).val % 256 &&& 2 ^ c.val) ⦄ := by
    unfold check.small_of_loop0_loop0
    refine index_loop _ (fun d (r : Std.Array U8 32#usize) => ∀ i < 32, (r.val[i]!).val =
      if i < d then (o.val[i]!).val ||| ((g2 m c.val i).val % 256 &&& 2 ^ c.val) else (o.val[i]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro d it it' r hd e ih
      rw [side] at hd
      simp only [check.small_of_loop0_loop0.body, e, bind_tc_ok, lift]
      iterate 2 (step with idx as ⟨_, h0⟩; subst h0)
      step as ⟨p, hp⟩
      step with idx as ⟨u, hu⟩
      step with upd as ⟨v, hv⟩
      have : p.val = 2 ^ c.val := by
        rw [hp, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right (by norm_num) hc).trans_eq (by simp [U8.size, U8.numBits]))
      refine ⟨_, rfl, fun i hi => ?_⟩
      rw [hv, row_set _ _ (by simpa using hd)]
      split
      · subst i; rw [if_pos (by omega), UScalar.val_or, UScalar.val_and, this, hu, ih _ hd, if_neg (by omega), UScalar.cast_val_eq]; rfl
      · rw [ih i hi]; congr 1; simp; omega
    · intro it it' r e ih
      simp only [check.small_of_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun i hi => by rw [ih i hi, if_pos (by rw [side]; exact hi)]⟩
  unfold check.small_of check.small_of_loop0
  refine index_loop _ (fun d (r : Std.Array U8 32#usize) => ∀ i < 32, ∀ b, (r.val[i]!).val.testBit b = (decide (b < d) && (g2 m b i).val.testBit 0))
    _ _ _ _ (by simp) (fun i hi b => by rw [repeat_bang (N := 32#usize) _ _ hi]; simp) ?_ ?_
  · intro d it it' r hd e ih
    have hd : d.val < 8 := by simpa using hd
    simp only [check.small_of_loop0.body, e, bind_tc_ok]
    step with inner as ⟨r', hr⟩
    refine ⟨_, rfl, fun i hi b => ?_⟩
    rw [hr i hi, Nat.testBit_or, ih i hi, Nat.testBit_and, Nat.testBit_two_pow]
    by_cases q : d.val = b
    · subst q
      have := h.1 _ hd i hi
      rw [← g2] at this
      rcases this with e | e <;> rw [e]
      · simp
      · generalize d.val = k at hd; interval_cases k <;> rfl
    · have : (b < d.val + 1) = (b < d.val) := by simp; omega
      simp [q, this]
  · intro it it' r e ih
    simp only [check.small_of_loop0.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, fun i hi => ?_⟩
    rw [← h.2 i hi]
    exact Finset.sum_congr rfl fun c hc => by rw [ih i hi c, bitE, g2]; simp [Finset.mem_range.1 hc]

end Refine.Pingo.Eng
