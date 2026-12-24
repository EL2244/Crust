import Refine.Rime87.Proof.SteerFloor
/-! # steer.rs: the score of a candidate -/
namespace Rime.Mldsa87.MaskedForm.Tie.Steer
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust rime

theorem add_low_spec (turned : Slice I16) (ht : turned.val.length = 64) (o : Array I16 64#usize) : rime.steer.add_low turned o
    ⦃ r => ∀ k < 64, (r.val[k]!).val ≡ (o.val[k]!).val + (turned.val[k]!).val [ZMOD 2 ^ 16] ⦄ := by
  unfold rime.steer.add_low rime.steer.add_low_loop
  refine spec_mono (fill_loop _ (fun k (x : I16) => x.val ≡ (o.val[k]!).val + (turned.val[k]!).val [ZMOD 2 ^ 16])
    _ _ _ (by simp) (by simp) ?_ ?_) fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' u _ hi e _ old
    have hi' : i.val < 64 := hi
    unfold rime.steer.add_low_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (array_index u i hi) fun x hx => spec_bind (slice_index turned i (by omega)) fun y hy => ?_
    refine spec_bind (Array.update_spec u i _ (by simpa using hi)) fun u' hu => (spec_ok _).2 ⟨_, ?_, congrArg (fun z => cont (it', z)) hu⟩
    rw [core.num.I16.wrapping_add_val_eq, hx, hy, old _ (.inr le_rfl)]
    exact (Int.bmod_emod : _ % _ = _ % _)
  · intro it it' o e
    unfold rime.steer.add_low_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
theorem predicted_spec (low : Array I16 768#usize) (c : arith.Turns) (hc : c.count.val ≤ 256)
    (hs : ∀ m < c.count.val, (c.starts.val[m]!).val ≤ 512) (off : Array I16 256#usize) (a : Usize) (ha : a.val + 64 ≤ 256) :
    rime.steer.predicted low c off a ⦃ r => ∀ k < 64, (r.val[k]!).val ≡ (off.val[a.val + k]!).val +
      ∑ m ∈ range c.count.val, (low.val[(c.starts.val[m]!).val + (a.val + k)]!).val [ZMOD 2 ^ 16] ⦄ := by
  unfold rime.steer.predicted rime.steer.predicted_loop
  step as ⟨s, back, s1, s2⟩
  step as ⟨b, eb⟩
  refine spec_bind (part_spec off a b 64 (by simp; omega) eb) fun z ⟨z1, z2⟩ => ?_
  step as ⟨v, ev⟩
  have o0 : (back v).val = z.val := by rw [s2, ev]; simp [z1]
  refine range_loop _ c.count.val (fun n (o : Array I16 64#usize) => ∀ k < 64, (o.val[k]!).val ≡ (off.val[a.val + k]!).val +
      ∑ m ∈ range n, (low.val[(c.starts.val[m]!).val + (a.val + k)]!).val [ZMOD 2 ^ 16]) _ _ _ rfl (Nat.zero_le _)
    (fun k hk => by rw [o0, z2 k hk]; exact (Int.add_zero _).symm ▸ rfl) ?_ ?_
  · intro m it it' o hm e h
    unfold rime.steer.predicted_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index c.starts m (by simp; omega)) fun s es => ?_
    have := hs _ hm
    refine spec_bind (UScalar.cast_inBounds_spec .Usize s (by scalar_tac)) fun s' es' => ?_
    rw [← es] at this
    step as ⟨f, ef⟩
    step as ⟨g, eg⟩
    refine spec_bind (part_spec low f g 64 (by simp; omega) eg) fun y ⟨y1, y2⟩ => spec_bind (add_low_spec y y1 o) fun o' ho => ?_
    refine (spec_ok _).2 ⟨_, rfl, fun k hk => (ho k hk).trans ?_⟩
    rw [sum_range_succ, y2 k hk, ef, es', es, Nat.add_assoc, ← Int.add_assoc]
    exact (h k hk).add_right _
  · intro it o e h
    unfold rime.steer.predicted_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- A quarter of what the reach r exceeds the distance of x to the edge by. -/
def room (r x : ℤ) : ℤ := max (r - |16384 - min |x| 32767|) 0 / 4
theorem hintTerm_eq (r x : ℤ) : hintTerm r x =
    (if 16384 < |x| then -(room r x * room r x) else room r x * room r x) + 2 * (r / 4) * (r / 4) * if 16384 < |x| then 1 else 0 := by
  unfold hintTerm room; dsimp only
  by_cases c : 16384 < |x|
  · rw [if_neg (by omega), if_pos c, if_pos c]; ring
  · rw [if_pos (by omega), if_neg c, if_neg c]; ring
theorem or_zero {a b : ℕ} (h : a = 0 ∨ b = 0) : a ||| b = a + b := by rcases h with rfl | rfl <;> simp
theorem add64 (x y : I64) (h : -2 ^ 63 ≤ x.val + y.val ∧ x.val + y.val < 2 ^ 63) : x + y ⦃ r => r.val = x.val + y.val ⦄ :=
  I64.add_spec (by scalar_tac) (by scalar_tac)
theorem times64 (x y : I64) (h : -2 ^ 63 ≤ x.val * y.val ∧ x.val * y.val < 2 ^ 63) : x * y ⦃ r => r.val = x.val * y.val ⦄ :=
  I64.mul_spec (by scalar_tac) (by scalar_tac)
theorem hint_part_spec (x : Array I16 64#usize) (reach : U16) (hr : reach.val < 2 ^ 14) :
    rime.steer.hint_part x reach ⦃ r => r.val = ∑ k ∈ range 64, hintTerm reach.val (x.val[k]!).val ⦄ := by
  unfold rime.steer.hint_part rime.steer.hint_part_loop
  let S (n : ℕ) : ℤ := ∑ k ∈ range n, if 16384 < |(x.val[k]!).val| then -(room reach.val (x.val[k]!).val * room reach.val (x.val[k]!).val)
    else room reach.val (x.val[k]!).val * room reach.val (x.val[k]!).val
  let C (n : ℕ) : ℤ := ∑ k ∈ range n, if 16384 < |(x.val[k]!).val| then 1 else 0
  refine spec_bind (range_loop _ 64 (fun n (y : I32 × U16) => y.1.val = S n ∧ |y.1.val| ≤ n * 2 ^ 24 ∧ (y.2.val : ℤ) = C n ∧ y.2.val ≤ n)
    (fun y : I32 × U16 => y.1.val = S 64 ∧ |y.1.val| ≤ 64 * 2 ^ 24 ∧ (y.2.val : ℤ) = C 64 ∧ y.2.val ≤ 64) _ _ rfl (Nat.zero_le _)
    ⟨rfl, le_rfl, rfl, le_rfl⟩ ?_ ?_) ?_
  · rintro i it it' ⟨s, n⟩ hi e ⟨h1, h2, h3, h4⟩
    unfold rime.steer.hint_part_loop.body
    dsimp only at h1 h2 h3 h4 ⊢; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index x i hi) fun y hy => ?_
    have hb : -32768 ≤ y.val ∧ y.val ≤ 32767 := by scalar_tac
    refine spec_bind (Pₘ := fun m : U16 => (m.val : ℤ) = |y.val|) ?_ fun m hm => ?_
    · split <;> rename_i c <;> refine spec_bind (array_index x i hi) fun y' hy' => ?_ <;> rw [← hy] at hy' <;> subst hy'
      · have c : y'.val < 0 := c
        simp only [Std.lift, bind_tc_ok, spec_ok]
        rw [core.num.U16.wrapping_sub_val_eq, IScalar.hcast_val_eq, abs_of_neg c]
        simp only [UScalarTy.numBits, UScalar.size, show (0#u16).val = 0 from rfl]; omega
      · have c : ¬ y'.val < 0 := c
        rw [spec_ok, IScalar.hcast_val_eq, abs_of_nonneg (by omega)]
        simp only [UScalarTy.numBits]; omega
    simp only [Std.lift, bind_tc_ok]
    have ho : (core.num.U16.saturating_sub m 16384#u16).val = m.val - 16384 := sat_sub16 _ _
    have hu : (core.num.U16.saturating_sub 16384#u16 m).val = 16384 - m.val := sat_sub16 _ _
    generalize core.num.U16.saturating_sub m 16384#u16 = ov at ho ⊢
    generalize core.num.U16.saturating_sub 16384#u16 m = un at hu ⊢
    have hd : (core.num.U16.saturating_sub reach (ov ||| un)).val = reach.val - (ov.val + un.val) := by
      rw [sat_sub16, UScalar.val_or, or_zero (by omega)]
    generalize core.num.U16.saturating_sub reach (ov ||| un) = d at hd ⊢
    step as ⟨g0, eg0⟩
    rw [Nat.shiftRight_eq_div_pow] at eg0
    have eg : (UScalar.hcast .I16 g0).val = room reach.val y.val := by
      rw [(spec_ok _).1 (UScalar.hcast_inBounds_spec .I16 g0 (by scalar_tac)), room, ← hm]
      have := abs_nonneg y.val
      rcases abs_cases (16384 - min (m.val : ℤ) 32767) with ⟨c, _⟩ | ⟨c, _⟩ <;> rw [c] <;> omega
    have gb : 0 ≤ room reach.val y.val ∧ room reach.val y.val < 4096 := by
      have := abs_nonneg (16384 - min |y.val| 32767); unfold room; omega
    generalize UScalar.hcast .I16 g0 = g at eg ⊢
    have hov : ov = 0#u16 ↔ ¬ 16384 < |y.val| := by rw [UScalar.eq_equiv]; show ov.val = 0 ↔ _; omega
    refine spec_bind (Pₘ := fun z : I16 => z.val = if 16384 < |y.val| then -g.val else g.val) ?_ fun z hz => ?_
    · split <;> rename_i c
      · exact (spec_ok _).2 (if_neg (hov.1 c)).symm
      · rw [spec_ok, if_pos (not_not.1 fun c' => c (hov.2 c')), core.num.I16.wrapping_sub_val_eq]
        show Int.bmod (0 - g.val) _ = _
        rw [zero_sub]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    have c1 : (IScalar.cast .I32 g).val = g.val := by simp
    have c2 : (IScalar.cast .I32 z).val = z.val := by simp
    have gg : 0 ≤ g.val * g.val ∧ g.val * g.val ≤ 2 ^ 24 := by rw [eg]; constructor <;> nlinarith [gb.1, gb.2]
    have gz : g.val * z.val = if 16384 < |y.val| then -(g.val * g.val) else g.val * g.val := by rw [hz]; split_ifs <;> ring
    have gz' : -2 ^ 24 ≤ g.val * z.val ∧ g.val * z.val ≤ 2 ^ 24 := by rw [gz]; split_ifs <;> omega
    have h2' := abs_le.1 h2
    have e1 : (core.num.I32.wrapping_mul (IScalar.cast .I32 g) (IScalar.cast .I32 z)).val = g.val * z.val := by
      rw [core.num.I32.wrapping_mul_val_eq, c1, c2]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    have e2 : (core.num.I32.wrapping_add s (core.num.I32.wrapping_mul (IScalar.cast .I32 g) (IScalar.cast .I32 z))).val =
        s.val + g.val * z.val := by
      rw [core.num.I32.wrapping_add_val_eq, e1]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    have e3 : (core.convert.num.FromU16Bool.from (ov != 0#u16)).val = if 16384 < |y.val| then 1 else 0 := by
      by_cases c : ov = 0#u16
      · rw [if_neg (hov.1 c), c]; rfl
      · rw [if_pos (not_not.1 fun c' => c (hov.2 c')), show (ov != 0#u16) = true by simpa using c]; rfl
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [e2, h1, gz, eg, hy]; exact (sum_range_succ _ _).symm
    · rw [e2, abs_le]; push_cast; omega
    · rw [add16, e3, Nat.mod_eq_of_lt (by split_ifs <;> omega), Nat.cast_add, h3, Nat.cast_ite, hy]; exact (sum_range_succ _ _).symm
    · rw [add16, e3]; split_ifs <;> omega
  · rintro it ⟨s, n⟩ e h
    unfold rime.steer.hint_part_loop.body
    dsimp only at h ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨s, n⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have h2' := abs_le.1 h2
    refine spec_bind (IScalar.cast_inBounds_spec .I64 s (by scalar_tac)) fun s' es => ?_
    step as ⟨a, ea⟩
    refine spec_bind (UScalar.hcast_inBounds_spec .I64 a (by scalar_tac)) fun a' ea' => ?_
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    refine spec_bind (UScalar.hcast_inBounds_spec .I64 c (by scalar_tac)) fun c' ec' => ?_
    have m1 : 0 ≤ b.val * c'.val ∧ b.val * c'.val ≤ 2 * 4096 * 4096 := by
      rw [eb, ea', ec']; constructor
      · positivity
      · have : (a.val : ℤ) ≤ 4096 := by omega
        have : (c.val : ℤ) ≤ 4096 := by omega
        gcongr
    refine spec_bind (times64 _ _ (by omega)) fun d ed => ?_
    refine spec_bind (UScalar.hcast_inBounds_spec .I64 n (by scalar_tac)) fun n' en => ?_
    have m2 : 0 ≤ d.val * n'.val ∧ d.val * n'.val ≤ 2 * 4096 * 4096 * 64 := by
      rw [ed, en]; constructor
      · exact mul_nonneg m1.1 (by positivity)
      · exact mul_le_mul m1.2 (by omega) (by positivity) (by norm_num)
    refine spec_bind (times64 _ _ (by omega)) fun f ef => ?_
    refine spec_mono (add64 _ _ (by omega)) fun r er => ?_
    rw [er, ef, ed, eb, ea', ec', ea, ec, en, es, h1, h3]
    simp only [S, C, hintTerm_eq, sum_add_distrib, ← mul_sum]
    push_cast; rfl
theorem hint_row_spec (low : Array I16 768#usize) (t : arith.Turns) {c f : Fin 256 → ℤ} (ht : IsTurns t c) (hc : ∀ k, |c k| ≤ 1)
    (hl : ∀ k : Fin 256, ∀ j < 3, (low.val[256 * j + k.val]!).val = if j = 1 then f k else -f k) (off : Array I16 256#usize)
    (reach : U16) (hr : reach.val < 2 ^ 14) : rime.steer.hint_row low t off reach ⦃ r =>
      r.val = ∑ k : Fin 256, hintTerm reach.val (((off.val[k.val]!).val + times c f k + 32768) % 2 ^ 16 - 32768) ⦄ := by
  let F (k : ℕ) : ℤ := if h : k < 256 then hintTerm reach.val (((off.val[k]!).val + times c f ⟨k, h⟩ + 32768) % 2 ^ 16 - 32768) else 0
  have hF (k) : 0 ≤ F k ∧ F k ≤ 2 ^ 25 := by
    simp only [F]; split
    · exact hintTerm_mem (by positivity) (by exact_mod_cast hr) _
    · norm_num
  have hS (n) : 0 ≤ ∑ k ∈ range n, F k ∧ ∑ k ∈ range n, F k ≤ n * 2 ^ 25 :=
    ⟨sum_nonneg fun k _ => (hF k).1, (sum_le_card_nsmul _ _ _ fun k _ => (hF k).2).trans (by simp)⟩
  unfold rime.steer.hint_row rime.steer.hint_row_loop
  refine range_loop _ 4 (fun n (s : I64) => s.val = ∑ k ∈ range (64 * n), F k) _ _ _ rfl (Nat.zero_le _) rfl ?_ ?_
  · intro m it it' s hm e h
    unfold rime.steer.hint_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by clear * - hm; scalar_tac)) fun a ea => ?_
    replace ea : a.val = 64 * m.val := ea
    refine spec_bind (predicted_spec low t ht.count_le ht.le off a (by omega)) fun x hx => spec_bind (hint_part_spec x reach hr) fun v hv => ?_
    have e1 : s.val + v.val = ∑ k ∈ range (64 * (m.val + 1)), F k := by
      rw [Nat.mul_succ, sum_range_add, h, hv]
      refine congrArg _ (sum_congr rfl fun k hk => ?_)
      have hk := mem_range.1 hk
      have hk' : 64 * m.val + k < 256 := by omega
      have g := hx k hk
      rw [ea, ht.times hc (x := fun i => (low.val[i]!).val) hl ⟨_, hk'⟩] at g
      simp only [F, dif_pos hk']
      refine congrArg _ ?_
      have : -32768 ≤ (x.val[k]!).val ∧ (x.val[k]!).val ≤ 32767 := by clear * -; scalar_tac
      unfold Int.ModEq at g; omega
    have := hS (64 * (m.val + 1))
    refine spec_bind (add64 _ _ (by omega)) fun s' es => (spec_ok _).2 ⟨_, rfl, es.trans e1⟩
  · intro it s e h
    unfold rime.steer.hint_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.trans ?_⟩
    rw [← Fin.sum_univ_eq_sum_range F 256]
    exact sum_congr rfl fun k _ => dif_pos k.isLt
/-- The whole score, or a part of it that is at least best. -/
theorem hint_score_spec (low : Slice (Array I16 768#usize)) {key : Vec 8 Fq} (hl : low.val.length = 8)
    (hk : ∀ p : Fin (8 * 256), ∀ k < 3, (at2 low.val p.divNat (256 * k + p.modNat)).val = if k = 1 then fine key p else -fine key p)
    (t : arith.Turns) {c : Fin 256 → ℤ} (ht : IsTurns t c) (hc : ∀ k, |c k| ≤ 1) (o : Slice (Array I16 256#usize))
    (ho : o.val.length = 8) (reach : U16) {hidden : ℕ} (hr : reach.val = hidden * 24 / 10 * 2 ^ 19 / q) (hr' : reach.val < 2 ^ 14)
    (best : I64) : rime.steer.hint_score low t o reach best ⦃ r => r.val ≤ hintScore hidden key (off6 o.val) c ∧
      (r.val < best.val → r.val = hintScore hidden key (off6 o.val) c) ∧ hintScore hidden key (off6 o.val) c < 2 ^ 40 ⦄ := by
  let row (l : ℕ) : ℤ := if h : l < 8 then ∑ k : Fin 256, hintTerm reach.val ((off6 o.val (finProdFinEquiv (⟨l, h⟩, k)) +
    scale (n := 8) c (fine key) (finProdFinEquiv (⟨l, h⟩, k)) + 32768) % 2 ^ 16 - 32768) else 0
  have hrow (l) : 0 ≤ row l ∧ row l ≤ 2 ^ 33 := by
    simp only [row]; split
    · exact ⟨sum_nonneg fun k _ => (hintTerm_mem (by positivity) (by exact_mod_cast hr') _).1,
        (sum_le_card_nsmul _ _ _ fun k _ => (hintTerm_mem (by positivity) (by exact_mod_cast hr') _).2).trans (by simp)⟩
    · norm_num
  have hS (n) : 0 ≤ ∑ l ∈ range n, row l ∧ ∑ l ∈ range n, row l ≤ n * 2 ^ 33 :=
    ⟨sum_nonneg fun k _ => (hrow k).1, (sum_le_card_nsmul _ _ _ fun k _ => (hrow k).2).trans (by simp)⟩
  have whole : hintScore hidden key (off6 o.val) c = ∑ l ∈ range 8, row l := by
    rw [← Fin.sum_univ_eq_sum_range, hintScore, ← hr, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun l _ => ?_
    simp only [row, dif_pos l.isLt]
    exact sum_congr rfl fun k _ => plainTerm_eq (by exact_mod_cast hr') (by omega)
  rw [whole]
  have top : ∑ l ∈ range 8, row l < 2 ^ 40 := (hS 8).2.trans_lt (by norm_num)
  unfold rime.steer.hint_score rime.steer.hint_score_loop
  refine loop.spec_decr_nat (fun x => 8 - x.2.val) (fun x => x.2.val ≤ 8 ∧ x.1.val = ∑ l ∈ range x.2.val, row l) _ _ _ ?_
    ⟨Nat.zero_le _, rfl⟩
  rintro ⟨s, l⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  have hle : s.val ≤ ∑ l ∈ range 8, row l :=
    h2 ▸ sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h1) fun l _ _ => (hrow l).1
  unfold rime.steer.hint_score_loop.body
  dsimp only
  split
  · rename_i c0
    have hi : l.val < 8 := by clear * - c0 hl; scalar_tac
    split
    · refine spec_bind (slice_index low l (by omega)) fun a ha => spec_bind (slice_index o l (by omega)) fun b hb => ?_
      refine spec_bind (hint_row_spec a t (f := fun k => fine key (finProdFinEquiv (⟨_, hi⟩, k))) ht hc (fun k j hj => ?_) b reach hr')
        fun v hv => ?_
      · have := hk (finProdFinEquiv (⟨_, hi⟩, k)) j hj
        rw [(pair_div _ _).1, (pair_div _ _).2] at this
        rw [ha]; exact this
      have hv' : v.val = row l.val := by
        rw [hv]; simp only [row, dif_pos hi]
        refine sum_congr rfl fun k _ => ?_
        rw [off6, scale, (pair_div _ _).1, (pair_div _ _).2, hb]; rfl
      have b1 := hS l.val
      have b2 := hrow l.val
      refine spec_bind (add64 _ _ (by omega)) fun s1 hs => spec_bind (Usize.add_spec (by clear * - hi; scalar_tac)) fun l1 hl1 => ?_
      replace hl1 : l1.val = l.val + 1 := hl1
      exact (spec_ok _).2 ⟨⟨by dsimp only; omega, by dsimp only; rw [hl1, sum_range_succ, hs, h2, hv']⟩, by dsimp only; omega⟩
    · rename_i c2
      exact (spec_ok _).2 ⟨hle, fun h => absurd h c2, top⟩
  · rename_i c0
    have c' : l.val = 8 := by clear * - c0 hl h1; scalar_tac
    exact (spec_ok _).2 ⟨hle, fun _ => by rw [h2, c'], top⟩
end Rime.Mldsa87.MaskedForm.Tie.Steer
