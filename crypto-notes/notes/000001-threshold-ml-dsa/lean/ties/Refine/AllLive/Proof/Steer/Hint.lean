import Refine.AllLive.Proof.Steer.Cells
import Refine.AllLive.Proof.Steer.Floor
/-! # steer.rs: the score of a candidate -/
namespace AllLive.Tie.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust all_live AllLive.Tie.SteerModel
open Rime (Phase phase turn co phases cells nearest times conj least shiftOf)
open Refine.Mldsa (Poly SignedPoly Red rq ri si centre1 norm1 intProduct AllUnder AllRed vq vi IsMatrix)

theorem add_turned_spec (o : Array I16 256#usize) (low : Array I16 512#usize) (j : Usize) (hj : j.val < 256) (c : I16) :
    all_live.steer.add_turned o low j c ⦃ r => ∀ k < 256,
      (r.val[k]!).val ≡ (o.val[k]!).val + (low.val[256 - j.val + k]!).val * c.val [ZMOD 2 ^ 16] ⦄ := by
  unfold all_live.steer.add_turned all_live.steer.add_turned_loop
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  refine spec_bind (part_spec low a b 256 (by simp; omega) (by omega)) fun t ⟨t1, t2⟩ => ?_
  refine spec_mono (fill_loop _ (fun k (x : I16) => x.val ≡ (o.val[k]!).val + (low.val[256 - j.val + k]!).val * c.val [ZMOD 2 ^ 16])
    _ _ _ (by simp) (by simp) ?_ ?_) fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' u _ hi e _ old
    have hi' : i.val < 256 := hi
    unfold all_live.steer.add_turned_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (array_index u i hi) fun x hx => spec_bind (slice_index t i (by omega)) fun y hy => ?_
    refine spec_bind (Array.update_spec u i _ (by simpa using hi)) fun u' hu => (spec_ok _).2 ⟨_, ?_, congrArg (fun z => cont (it', z)) hu⟩
    rw [core.num.I16.wrapping_add_val_eq, core.num.I16.wrapping_mul_val_eq, hx, hy, old _ (.inr le_rfl), t2 _ hi', ea]
    exact Int.ModEq.trans (Int.bmod_emod : _ % _ = _ % _) (Int.ModEq.add_left _ (Int.bmod_emod : _ % _ = _ % _))
  · intro it it' o e
    unfold all_live.steer.add_turned_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
/-- A slice of a row laid out as (-f, f) is the row times X^j. -/
theorem half_turn {x : ℕ → ℤ} {f : Fin 256 → ℤ} (h : ∀ k : Fin 256, ∀ j < 2, x (256 * j + k.val) = if j = 1 then f k else -f k)
    (j k : Fin 256) : x (256 - j.val + k.val) = if j ≤ k then f (k - j) else -f (k - j) := by
  have hj := j.isLt
  have hk := k.isLt
  have hv : (k - j).val = (256 - j.val + k.val) % 256 := rfl
  have := h (k - j) ((256 - j.val + k.val) / 256) (by omega)
  rw [hv, Nat.div_add_mod] at this
  rw [this]
  exact if_congr (by rw [Fin.le_def]; omega) rfl rfl
theorem predicted_row_spec (low : Array I16 512#usize) (a : SignedPoly) {c f : Fin 256 → ℤ} (ha : ∀ k : Fin 256, (a.val[k.val]!).val = c k)
    (hc : ∀ k, |c k| ≤ 1) (hl : ∀ k : Fin 256, ∀ j < 2, (low.val[256 * j + k.val]!).val = if j = 1 then f k else -f k)
    (off : Array I16 256#usize) : all_live.steer.predicted_row low a off ⦃ r =>
      ∀ k : Fin 256, (r.val[k.val]!).val ≡ (off.val[k.val]!).val + times c f k [ZMOD 2 ^ 16] ⦄ := by
  unfold all_live.steer.predicted_row all_live.steer.predicted_row_loop
  refine range_loop _ 256 (fun n (o : Array I16 256#usize) => ∀ k : Fin 256, (o.val[k.val]!).val ≡ (off.val[k.val]!).val +
      ∑ e : Fin 256 with e.val < n, (if e ≤ k then f (k - e) else -f (k - e)) * c e [ZMOD 2 ^ 16]) _ _ _ rfl (Nat.zero_le _)
    (fun k => by rw [show (0#usize).val = 0 from rfl, sum_below_zero, add_zero]) ?_ ?_
  · intro j it it' o hj e h
    unfold all_live.steer.predicted_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index a j hj) fun x hx => ?_
    have ex : x.val = c ⟨_, hj⟩ := hx ▸ ha ⟨_, hj⟩
    split
    · refine spec_bind (array_index a j hj) fun y hy => ?_
      have ey : y.val = c ⟨_, hj⟩ := hy ▸ ha ⟨_, hj⟩
      have b := abs_le.1 (hc ⟨_, hj⟩)
      refine spec_bind (IScalar.cast_inBounds_spec .I16 y (by scalar_tac)) fun z hz => ?_
      refine spec_bind (add_turned_spec o low j hj z) fun o' ho => (spec_ok _).2 ⟨_, rfl, fun k => (ho k k.isLt).trans ?_⟩
      rw [sum_below_succ _ _ hj, ← add_assoc, hz, ey, half_turn (x := fun i => (low.val[i]!).val) hl ⟨_, hj⟩ k]
      exact (h k).add_right _
    · rename_i z
      have z : c ⟨_, hj⟩ = 0 := by rw [← ex]; scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, fun k => ?_⟩
      rw [sum_below_succ _ _ hj, z, mul_zero, add_zero]
      exact h k
  · intro it o e h
    unfold all_live.steer.predicted_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun k => ?_⟩
    have := h k
    rwa [sum_below_all, ← times, times_comm] at this
theorem sub32 (x y : I32) (h : -2 ^ 31 ≤ x.val - y.val ∧ x.val - y.val < 2 ^ 31) : x - y ⦃ r => r.val = x.val - y.val ⦄ :=
  I32.sub_spec (by scalar_tac) (by scalar_tac)
theorem times32 (x y : I32) (h : -2 ^ 31 ≤ x.val * y.val ∧ x.val * y.val < 2 ^ 31) : x * y ⦃ r => r.val = x.val * y.val ⦄ :=
  I32.mul_spec (by scalar_tac) (by scalar_tac)
theorem quarter (x : I32) (h : 0 ≤ x.val) : x / 4#i32 ⦃ r => r.val = x.val / 4 ⦄ := by
  step as ⟨z, ez⟩
  rw [ez, Int.tdiv_eq_ediv_of_nonneg h]
/-- One turn adds the score of one value. -/
theorem hint_turn (x : Array I16 256#usize) (reach full : I32) (h0 : 0 ≤ reach.val) (hr : reach.val < 2 ^ 14)
    (ef : full.val = 2 * (reach.val / 4) ^ 2) (i : Usize) (hi : i.val < 256) (it it') (s : I64) (hs : 0 ≤ s.val ∧ s.val ≤ 2 ^ 40)
    (e : core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it')) :
    all_live.steer.hint_row_loop.body x reach full it s ⦃ r =>
      ∃ s', r = cont (it', s') ∧ s'.val = s.val + hintTerm reach.val (x.val[i.val]!).val ⦄ := by
  have f0 : 0 ≤ full.val ∧ full.val ≤ 2 * 4096 ^ 2 := by
    have : 0 ≤ reach.val / 4 ∧ reach.val / 4 ≤ 4096 := by omega
    rw [ef]; constructor <;> nlinarith [this.1, this.2]
  unfold all_live.steer.hint_row_loop.body
  rw [e]; simp only [bind_tc_ok]
  refine spec_bind (array_index x i hi) fun y hy => ?_
  rw [← hy]
  have b2 := hintTerm_mem h0 hr y.val
  refine spec_bind (IScalar.cast_inBounds_spec .I32 y (by clear * -; scalar_tac)) fun u eu => ?_
  refine spec_bind (size_abs u (by clear * - eu; scalar_tac)) fun m em => ?_
  rw [eu] at em
  have m0 : 0 ≤ m.val := em ▸ abs_nonneg _
  refine spec_bind (Pₘ := fun z : I32 => z.val = min m.val 32767) ?_ fun m' em' => ?_
  · clear * -
    split <;> exact (spec_ok _).2 (by scalar_tac)
  refine spec_bind (sub32 _ _ (by show _ ≤ 16384 - _ ∧ 16384 - _ < _; omega)) fun d ed => ?_
  replace ed : d.val = 16384 - m'.val := ed
  refine spec_bind (size_abs d (by omega)) fun d' ed' => ?_
  have d0 : 0 ≤ d'.val ∧ d'.val ≤ 16384 := by rw [ed']; exact ⟨abs_nonneg _, abs_le.2 (by omega)⟩
  refine spec_bind (sub32 _ _ (by omega)) fun room er => ?_
  refine spec_bind (Pₘ := fun z : I32 => z.val = max room.val 0 / 4) ?_ fun g eg => ?_
  · clear * -
    split
    · exact spec_mono (quarter room (by scalar_tac)) fun z ez => by rw [ez, max_eq_left (by scalar_tac)]
    · exact (spec_ok _).2 (by rw [max_eq_right (by scalar_tac)]; rfl)
  have g0 : 0 ≤ g.val ∧ g.val ≤ 4096 := by omega
  have gg : 0 ≤ g.val * g.val ∧ g.val * g.val ≤ 4096 * 4096 := by constructor <;> nlinarith [g0.1, g0.2]
  refine spec_bind (Pₘ := fun z : I32 => z.val = hintTerm reach.val y.val) ?_ fun v ev => ?_
  · unfold hintTerm
    dsimp only
    rw [← em, ← em', ← ed, ← ed', ← er, ← eg, ← ef, sq]
    split <;> rename_i c
    · rw [if_pos (by clear * - c; scalar_tac)]; exact times32 _ _ (by omega)
    · rw [if_neg (by clear * - c; scalar_tac)]
      exact spec_bind (times32 _ _ (by omega)) fun z ez => spec_mono (sub32 _ _ (by omega)) fun r hr => by rw [hr, ez]
  have ec : (IScalar.cast .I64 v).val = v.val := by simp
  simp only [Std.lift, bind_tc_ok]
  exact spec_bind (add64 _ _ (by omega)) fun s' es => (spec_ok _).2 ⟨_, rfl, by rw [es, ec, ev]⟩
theorem hint_row_spec (x : Array I16 256#usize) (reach : I32) (h0 : 0 ≤ reach.val) (hr : reach.val < 2 ^ 14) :
    all_live.steer.hint_row x reach ⦃ r => r.val = ∑ k ∈ range 256, hintTerm reach.val (x.val[k]!).val ⦄ := by
  have qa : 0 ≤ reach.val / 4 ∧ reach.val / 4 ≤ 4096 := by omega
  unfold all_live.steer.hint_row all_live.steer.hint_row_loop
  refine spec_bind (quarter reach h0) fun a ea => spec_bind (times32 _ _ (by show _ ≤ 2 * _ ∧ 2 * _ < _; omega)) fun b eb => ?_
  replace eb : b.val = 2 * a.val := eb
  refine spec_bind (quarter reach h0) fun a' ea' => ?_
  have m1 : 0 ≤ b.val * a'.val ∧ b.val * a'.val ≤ 2 * 4096 * 4096 := by rw [eb, ea, ea']; constructor <;> nlinarith [qa.1, qa.2]
  refine spec_bind (times32 _ _ (by omega)) fun full ef => ?_
  have ef' : full.val = 2 * (reach.val / 4) ^ 2 := by rw [ef, eb, ea, ea']; ring
  refine range_loop _ 256 (fun n (s : I64) => s.val = ∑ k ∈ range n, hintTerm reach.val (x.val[k]!).val) _ _ _ rfl (Nat.zero_le _) rfl ?_ ?_
  · intro i it it' s hi e h
    have b1 : 0 ≤ s.val := h ▸ sum_nonneg fun k _ => (hintTerm_mem h0 hr _).1
    have b2 : s.val ≤ i.val * 2 ^ 25 := h ▸ (sum_le_card_nsmul _ _ _ fun k _ => (hintTerm_mem h0 hr _).2).trans (by simp)
    refine spec_mono (hint_turn x reach full h0 hr ef' i hi it it' s (by omega) e) ?_
    rintro _ ⟨s', rfl, es⟩
    exact ⟨_, rfl, by rw [es, h, sum_range_succ]⟩
  · intro it s e h
    unfold all_live.steer.hint_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem hint_score_spec (low : Slice (Array I16 512#usize)) {key : Vec 6 Fq} (hl : low.val.length = 6)
    (hk : ∀ p : Fin (6 * 256), ∀ k < 2, (at2 low.val p.divNat (256 * k + p.modNat)).val = if k = 1 then fine key p else -fine key p)
    (a : SignedPoly) {c : Fin 256 → ℤ} (ha : ∀ k : Fin 256, (a.val[k.val]!).val = c k) (hc : ∀ k, |c k| ≤ 1)
    (o : Slice (Array I16 256#usize)) (ho : o.val.length = 6) (reach : I32) {hidden : ℕ}
    (hr : reach.val = (hidden * 24 / 10 * 2 ^ 19 / q : ℕ)) (hr' : reach.val < 2 ^ 14) :
    all_live.steer.hint_score low a o reach ⦃ r => r.val = hintScore hidden key (off6 o.val) c ⦄ := by
  have h0 : 0 ≤ reach.val := hr ▸ Int.natCast_nonneg _
  let row (l : ℕ) : ℤ := if h : l < 6 then ∑ k : Fin 256, hintTerm reach.val ((off6 o.val (finProdFinEquiv (⟨l, h⟩, k)) +
    scale (n := 6) c (fine key) (finProdFinEquiv (⟨l, h⟩, k)) + 32768) % 2 ^ 16 - 32768) else 0
  have hrow (l) : 0 ≤ row l ∧ row l ≤ 2 ^ 33 := by
    simp only [row]; split
    · exact ⟨sum_nonneg fun k _ => (hintTerm_mem h0 hr' _).1,
        (sum_le_card_nsmul _ _ _ fun k _ => (hintTerm_mem h0 hr' _).2).trans (by simp)⟩
    · norm_num
  have hS (n) : 0 ≤ ∑ l ∈ range n, row l ∧ ∑ l ∈ range n, row l ≤ n * 2 ^ 33 :=
    ⟨sum_nonneg fun k _ => (hrow k).1, (sum_le_card_nsmul _ _ _ fun k _ => (hrow k).2).trans (by simp)⟩
  have whole : hintScore hidden key (off6 o.val) c = ∑ l ∈ range 6, row l := by
    rw [← Fin.sum_univ_eq_sum_range, hintScore, ← hr, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    exact sum_congr rfl fun l _ => by simp only [row, dif_pos l.isLt]
  rw [whole]
  unfold all_live.steer.hint_score all_live.steer.hint_score_loop
  refine range_loop _ 6 (fun n (s : I64) => s.val = ∑ l ∈ range n, row l) _ _ _ (by simpa using hl) (Nat.zero_le _) rfl ?_ ?_
  · intro l it it' s hi e h
    unfold all_live.steer.hint_score_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index low l (by omega)) fun u hu => spec_bind (slice_index o l (by omega)) fun b hb => ?_
    refine spec_bind (predicted_row_spec u a (f := fun k => fine key (finProdFinEquiv (⟨_, hi⟩, k))) ha hc (fun k j hj => ?_) b)
      fun x hx => spec_bind (hint_row_spec x reach h0 hr') fun v hv => ?_
    · have := hk (finProdFinEquiv (⟨_, hi⟩, k)) j hj
      rw [(pair_div _ _).1, (pair_div _ _).2] at this
      rw [hu]; exact this
    have hv' : v.val = row l.val := by
      rw [hv, ← Fin.sum_univ_eq_sum_range (fun k => hintTerm reach.val (x.val[k]!).val)]; simp only [row, dif_pos hi]
      refine sum_congr rfl fun k _ => congrArg _ ?_
      have g := hx k
      have e1 : off6 o.val (finProdFinEquiv (⟨_, hi⟩, k)) + scale (n := 6) c (fine key) (finProdFinEquiv (⟨_, hi⟩, k)) =
          (b.val[k.val]!).val + times c (fun k => fine key (finProdFinEquiv (⟨_, hi⟩, k))) k := by
        rw [off6, scale, (pair_div _ _).1, (pair_div _ _).2, hb]; rfl
      have : -32768 ≤ (x.val[k.val]!).val ∧ (x.val[k.val]!).val ≤ 32767 := by clear * -; scalar_tac
      rw [e1]
      unfold Int.ModEq at g; omega
    have b1 := hS l.val
    have b2 := hrow l.val
    refine spec_bind (add64 _ _ (by omega)) fun s1 hs => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [sum_range_succ, hs, h, hv']
  · intro it s e h
    unfold all_live.steer.hint_score_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end AllLive.Tie.Steer
