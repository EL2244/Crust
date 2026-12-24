import Refine.Pingo.Proof.Engine.Draw.Planes
/-! # The marks of slots, and the marked words -/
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
namespace Dr
/-- Bit j of slot x of a lane, at four slots to a word. -/
def slotBit (s : List Lanes) (l x j : ℕ) : Bool := (cell s (x / 4) l).testBit (16 * (x % 4) + j)
theorem field_bit (b : Bool) (r q j : ℕ) (hr : r < 4) (hq : q < 4) (hj : j < 16) :
    ((b.toNat * 65535) <<< (16 * r) % U64.size).testBit (16 * q + j) = (b && decide (q = r)) := by
  rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, decide_eq_true (show 16 * q + j < 64 by omega)]
  cases b
  · simp
  · rw [Bool.toNat_true, one_mul, show 65535 = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    by_cases e : q = r
    · subst e; simp; omega
    · simp [e]; omega
theorem mark_turn (row : params.Row) (T A : ℕ) (hT : row.t.val = T) (hA : row.active.val = A) (h17 : T ≤ 17) (hA0 : 0 < A) (hAT : A ≤ T) (u : U32) (n l e t : Usize)
    (hl : l.val < 4) (ht : t.val < T) (he : n.val ≤ 4 * e.val) (hw : Words64) (he' : e.val < 2 ^ 32) (s : Slice Lanes) (hs : (t.val + 1) * e.val ≤ s.val.length) :
    draw.kept_loop0_loop0 ⟨0#usize, n⟩ row u l s e t 0#usize ⦃ row' r => row' = row ∧ r.val.length = s.val.length ∧
      (∀ w m, m ≠ l.val → cell r.val w m = cell s.val w m) ∧ ∀ x, ∀ j < 16, slotBit r.val l.val x j = (slotBit s.val l.val x j ||
        (decide (4 * (t.val * e.val) ≤ x ∧ x < 4 * (t.val * e.val) + n.val) && !u.val.testBit ((t.val + (x - 4 * (t.val * e.val)) % A) % T))) ⦄ := by
  have big := hw.max
  have b1 : t.val * e.val ≤ 17 * e.val := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul, one_mul] at hs
  unfold draw.kept_loop0_loop0
  refine index_loop _ (fun k (y : Slice Lanes × Usize) => y.2.val = k % A ∧ y.1.val.length = s.val.length ∧
      (∀ w m, m ≠ l.val → cell y.1.val w m = cell s.val w m) ∧ ∀ x, ∀ j < 16, slotBit y.1.val l.val x j = (slotBit s.val l.val x j ||
        (decide (4 * (t.val * e.val) ≤ x ∧ x < 4 * (t.val * e.val) + k) && !u.val.testBit ((t.val + (x - 4 * (t.val * e.val)) % A) % T)))) _ _ _ _ (by simp)
    ⟨by simp, rfl, fun _ _ _ => rfl, fun x j _ => by simp; omega⟩ ?_ ?_
  · rintro k it it' ⟨r, a⟩ hk e0 ⟨h0, h1, h2, h3⟩
    dsimp only at h0 h1 h2 h3
    have ha : a.val < A := h0 ▸ Nat.mod_lt _ hA0
    simp only [draw.kept_loop0_loop0.body, e0, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    have c : (if i < row.t then t + a else do let i1 ← t + a; i1 - row.t) ⦃ m => m.val = (t.val + a.val) % T ⦄ := by
      split
      · step as ⟨m, hm⟩; rw [hm, Nat.mod_eq_of_lt (by scalar_tac)]
      · have : T ≤ t.val + a.val := by scalar_tac
        step as ⟨m, hm⟩
        step as ⟨m', hm'⟩
        rw [Nat.mod_eq_sub_mod this, Nat.mod_eq_of_lt (by omega)]; omega
    step with c as ⟨pl, hpl⟩
    have lt : pl.val < 17 := by have := Nat.mod_lt (t.val + a.val) (show T > 0 by omega); omega
    step as ⟨y, hy⟩
    have lk : (UScalar.cast .U64 y &&& 1#u64).val = (!u.val.testBit pl.val).toNat := by
      have : (UScalar.cast .U64 y).val = (~~~u).val >>> pl.val := by rw [← hy]; simp
      rw [UScalar.val_and, this, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
      congr 1
      show (~~~u.bv).getLsbD pl.val = !u.bv.getLsbD pl.val
      rw [BitVec.getLsbD_not, decide_eq_true (show pl.val < 32 by omega), Bool.true_and]
    have lk1 : (UScalar.cast .U64 y &&& 1#u64).val ≤ 1 := lk ▸ Bool.toNat_le _
    step as ⟨z, hz⟩
    step as ⟨q, hq⟩
    step as ⟨q', hq'⟩
    have : q.val < 4 := by omega
    step as ⟨v, hv⟩
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    step as ⟨w, hw'⟩
    step with sget r w (by omega) as ⟨c1, g1⟩
    step with Sq.get_spec c1 l (by simpa using hl) as ⟨o, ho⟩
    step with smut r w (by omega) as ⟨c2, back, g2, hb⟩
    step as ⟨_, back1, _, hb1⟩
    step as ⟨a', ha'⟩
    have fin (a2 : Usize) (h : a2.val = (k.val + 1) % A) : ∃ s', (ControlFlow.cont (it', back (back1 (o ||| v)), a2) :
        ControlFlow (Span × Slice Lanes × Usize) (params.Row × Slice Lanes)) = .cont (it', s') ∧ s'.2.val = (k.val + 1) % A ∧ s'.1.val.length = s.val.length ∧
        (∀ w m, m ≠ l.val → cell s'.1.val w m = cell s.val w m) ∧ ∀ x, ∀ j < 16, slotBit s'.1.val l.val x j = (slotBit s.val l.val x j ||
          (decide (4 * (t.val * e.val) ≤ x ∧ x < 4 * (t.val * e.val) + (k.val + 1)) && !u.val.testBit ((t.val + (x - 4 * (t.val * e.val)) % A) % T))) := by
      have cs (w' m) : cell (back (back1 (o ||| v))).val w' m = if w' = w.val ∧ m = l.val then (o ||| v).val else cell r.val w' m := by
        rw [hb, hb1, g2, cell_set _ _ (by omega) _ hl]
      refine ⟨_, rfl, h, by simp [hb, h1], fun w' m hm => by rw [cs, if_neg fun h => hm h.2, h2 _ _ hm], fun x j hj => ?_⟩
      have := h3 x j hj
      unfold slotBit at this ⊢
      rw [cs]
      by_cases c : x / 4 = w.val
      · rw [if_pos ⟨c, rfl⟩, UScalar.val_or, Nat.testBit_or, hv, hz, lk, hq', field_bit _ _ _ _ (by omega) (by omega) hj,
          show o.val = cell r.val (x / 4) l.val by rw [ho, g1, c]; rfl, this, Bool.or_assoc]
        congr 1
        by_cases d : x % 4 = q.val
        · have : x - 4 * (t.val * e.val) = k.val := by omega
          rw [this, ← h0, ← hpl, decide_eq_true d, decide_eq_false (by omega), decide_eq_true (by omega)]; simp
        · rw [decide_eq_false d, Bool.and_false, Bool.or_false]; congr 2; exact propext ⟨fun h => by omega, fun h => by omega⟩
      · rw [if_neg fun h => c h.1, this]; congr 3; exact propext ⟨fun h => by omega, fun h => by omega⟩
    split
    · rename_i d
      exact (spec_ok _).2 (fin _ (by rw [Nat.add_mod, ← h0, show (a.val + 1 % A) % A = (a.val + 1) % A by simp, ← ha', d, hA, Nat.mod_self]; rfl))
    · rename_i d
      have : a'.val ≠ A := fun h => d (UScalar.eq_of_val_eq (h.trans hA.symm))
      step as ⟨a2, h⟩
      exact fin _ (by rw [Nat.add_mod, ← h0, show (a.val + 1 % A) % A = (a.val + 1) % A by simp, Nat.mod_eq_of_lt (by omega), h])
  · rintro it it' ⟨r, a⟩ e0 ⟨_, h⟩
    simp only [draw.kept_loop0_loop0.body, e0, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, h⟩
variable {Γ : Family} {d : params.Derived}
/-- A lane marks, for each turn, the slots of the places that u lacks. -/
def Marks (Γ : Family) (s : List Lanes) (n l u : ℕ) : Prop := ∀ t < Γ.turns, ∀ x < n, ∀ j < 16,
  slotBit s l (4 * (t * ((n + 3) / 4)) + x) j = !u.testBit ((t + x % Γ.row.active) % Γ.row.T)
theorem kept_spec (hw : Words64) (hd : OnRow d Γ.row) (u : U32) (n l : Usize) (hl : l.val < 4) (hn : n.val < 2 ^ 32) (s : Slice Lanes)
    (hs : s.val.length = (n.val + 3) / 4 * Γ.turns) (h0 : ∀ w, cell s.val w l.val = 0) : draw.kept d.row u n l s ⦃ r => r.val.length = s.val.length ∧
      (∀ w m, m ≠ l.val → cell r.val w m = cell s.val w m) ∧ Marks Γ r.val n.val l.val u.val ⦄ := by
  have big := hw.max
  have b := hd.bounds.T
  have b' := hd.bounds.sizes.active
  have tl := turns_le hd
  unfold draw.kept
  step as ⟨e, he⟩
  have he : e.val = (n.val + 3) / 4 := by simpa using he
  step with turns_spec hd as ⟨m, hm⟩
  unfold draw.kept_loop0
  refine index_loop _ (fun k (y : params.Row × Slice Lanes) => y.1 = d.row ∧ y.2.val.length = s.val.length ∧
    (∀ w m, m ≠ l.val → cell y.2.val w m = cell s.val w m) ∧ (∀ x, 4 * (k * e.val) ≤ x → ∀ j < 16, slotBit y.2.val l.val x j = false) ∧
    ∀ t < k, ∀ x < n.val, ∀ j < 16, slotBit y.2.val l.val (4 * (t * e.val) + x) j = !u.val.testBit ((t + x % Γ.row.active) % Γ.row.T)) _ _ _ _ (by simp)
    ⟨rfl, rfl, fun _ _ _ => rfl, fun x _ j _ => by simp [slotBit, h0], by simp⟩ ?_ ?_
  · rintro t it it' ⟨row, r⟩ ht e0 ⟨rfl, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [draw.kept_loop0.body, e0, bind_tc_ok]
    step with mark_turn d.row _ _ hd.1.T hd.1.active (by omega) (by omega) (by omega) u n l e t hl (by omega) (by omega) hw (by omega) r
      (by rw [h1, hs, ← he, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)) as ⟨row', r', g0, g1, g2, g3⟩
    refine ⟨_, rfl, g0, g1.trans h1, fun w m hm => (g2 w m hm).trans (h2 w m hm), fun x hx j hj => ?_, fun t' ht' x hx j hj => ?_⟩
    · rw [add_mul, one_mul] at hx
      rw [g3 x j hj, h3 x (by omega) j hj, decide_eq_false (by omega)]; rfl
    · rw [g3 _ j hj]
      by_cases q : t' = t.val
      · subst q; rw [h3 _ (by omega) j hj, decide_eq_true (by omega), Nat.add_sub_cancel_left]; simp
      · have : (t' + 1) * e.val ≤ t.val * e.val := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at this
        rw [h4 t' (by omega) x hx j hj, decide_eq_false (by omega)]; simp
  · rintro it it' ⟨row, r⟩ e0 ⟨_, h1, h2, _, h4⟩
    simp only [draw.kept_loop0.body, e0, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, h2, fun t ht x hx j hj => he ▸ h4 t (by omega) x hx j hj⟩

theorem kept_lanes (v k : Slice Lanes) (mk a s w : Usize) (b : Slice Lanes) (hw : w.val < b.val.length) (hs : a.val + s.val + w.val < v.val.length)
    (hk : mk.val + s.val + w.val < k.val.length) : draw.add_kept_loop0_loop0_loop0 ⟨0#usize, stream.LANES⟩ k mk v a s b w ⦃ r => r.val.length = v.val.length ∧
      ∀ u, ∀ l < 4, cell r.val u l = if u = a.val + s.val + w.val then cell v.val u l ^^^ (cell b.val w.val l &&& cell k.val (mk.val + s.val + w.val) l)
        else cell v.val u l ⦄ := by
  unfold draw.add_kept_loop0_loop0_loop0
  have big := v.property
  have big' := k.property
  refine index_loop _ (fun n (r : Slice Lanes) => r.val.length = v.val.length ∧ ∀ u l, cell r.val u l = if u = a.val + s.val + w.val ∧ l < n then
    cell v.val u l ^^^ (cell b.val w.val l &&& cell k.val (mk.val + s.val + w.val) l) else cell v.val u l) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro n it it' r hn e ⟨h1, h2⟩
    have hn : n.val < 4 := lanes4 ▸ hn
    simp only [draw.add_kept_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step with sget b w hw as ⟨c, hc⟩
    step with Sq.get_spec c n (by simpa using hn) as ⟨x, hx⟩
    step as ⟨i1, g1⟩
    step as ⟨i2, g2⟩
    step with sget k i2 (by omega) as ⟨c1, hc1⟩
    step with Sq.get_spec c1 n (by simpa using hn) as ⟨x1, hx1⟩
    step as ⟨i5, g5⟩
    step as ⟨i, hi⟩
    step with sget r i (by omega) as ⟨c2, hc2⟩
    step with Sq.get_spec c2 n (by simpa using hn) as ⟨z, hz⟩
    step with smut r i (by omega) as ⟨y, back, hy, hb⟩
    step with Sq.upd_spec y n (z ^^^ (x &&& x1)) (by simpa using hn) as ⟨y', hy'⟩
    refine ⟨_, rfl, by simp [hb, h1], fun u l => ?_⟩
    rw [hb, hy', hy, cell_set _ _ (by omega) _ hn, hi, g5]
    by_cases q : u = a.val + s.val + w.val ∧ l = n.val
    · obtain ⟨rfl, rfl⟩ := q
      have := h2 (a.val + s.val + w.val) n.val
      rw [if_neg (by omega)] at this
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, by omega⟩, UScalar.val_xor, UScalar.val_and, ← this, hz, hc2, hi, g5, hx, hc, hx1, hc1, g2, g1]; rfl
    · rw [if_neg q, h2]
      congr 1
      exact propext ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
  · rintro it it' r e ⟨h1, h2⟩
    simp only [draw.add_kept_loop0_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, fun u l hl => by rw [h2, lanes4]; simp [hl]⟩
theorem kept_block (v k : Slice Lanes) (mk a s n : Usize) (b : Slice Lanes) (hw : n.val ≤ b.val.length) (hs : a.val + s.val + n.val ≤ v.val.length)
    (hk : mk.val + s.val + n.val ≤ k.val.length) : draw.add_kept_loop0_loop0 ⟨0#usize, n⟩ k mk v a s b ⦃ r => r.val.length = v.val.length ∧
      ∀ u, ∀ l < 4, cell r.val u l = if a.val + s.val ≤ u ∧ u < a.val + s.val + n.val then
        cell v.val u l ^^^ (cell b.val (u - a.val - s.val) l &&& cell k.val (mk.val + (u - a.val)) l) else cell v.val u l ⦄ := by
  unfold draw.add_kept_loop0_loop0
  refine index_loop _ (fun j (r : Slice Lanes) => r.val.length = v.val.length ∧ ∀ u, ∀ l < 4, cell r.val u l = if a.val + s.val ≤ u ∧ u < a.val + s.val + j then
    cell v.val u l ^^^ (cell b.val (u - a.val - s.val) l &&& cell k.val (mk.val + (u - a.val)) l) else cell v.val u l) _ _ _ _ (by simp)
    ⟨rfl, fun u l _ => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    simp only [draw.add_kept_loop0_loop0.body, e, bind_tc_ok]
    step with kept_lanes r k mk a s j b (by omega) (by omega) (by omega) as ⟨r', g1, g2⟩
    refine ⟨_, rfl, g1.trans h1, fun u l hl => ?_⟩
    rw [g2 u l hl, h2 u l hl]
    by_cases q : u = a.val + s.val + j.val
    · subst q; rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]; congr 3 <;> omega
    · rw [if_neg q]; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
  · rintro it it' r e h
    simp only [draw.add_kept_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
theorem add_kept_spec (hw : Words64) (v k : Slice Lanes) (mk a n : Usize) (hs : a.val + n.val ≤ v.val.length) (hk : mk.val + n.val ≤ k.val.length)
    {four f} (h : Ahead four f 0) : draw.add_kept four k mk v a n ⦃ _ r => r.val.length = v.val.length ∧ ∀ u, ∀ l < 4, cell r.val u l =
      if a.val ≤ u ∧ u < a.val + n.val then cell v.val u l ^^^ (wordOf (f l) (u - a.val) &&& cell k.val (mk.val + (u - a.val)) l) else cell v.val u l ⦄ := by
  unfold draw.add_kept
  simp only [core.iter.traits.iterator.Iterator.step_by.trait_default, core.iter.traits.iterator.Iterator.step_by.default]
  rw [if_neg (by have := words17; omega), bind_tc_ok]
  unfold draw.add_kept_loop0
  refine Sq.step_loop _ (fun j (y : stream.Four × Slice Lanes) => (j < n.val → 17 ∣ j ∧ Ahead y.1 f (j / 17)) ∧ y.2.val.length = v.val.length ∧
    ∀ u, ∀ l < 4, cell y.2.val u l = if a.val ≤ u ∧ u < a.val + j then cell v.val u l ^^^ (wordOf (f l) (u - a.val) &&& cell k.val (mk.val + (u - a.val)) l)
      else cell v.val u l) _ _ _ _ _ (by rw [words17]; omega) (by simp) ⟨fun _ => ⟨by simp, by simpa using h⟩, rfl, fun u l _ => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro j it it' ⟨x, r⟩ hj e ⟨h0, h1, h2⟩
    obtain ⟨d, c0⟩ := h0 hj
    dsimp only at c0 h1 h2
    have w := words17
    simp only [draw.add_kept_loop0.body, e, bind_tc_ok]
    step with block_spec (laws hw) c0 as ⟨b, x', b1, b2, b3⟩
    step as ⟨i, hi⟩
    have c : (if i < stream.WORDS then n - j else ok stream.WORDS) ⦃ m => m.val = min (j.val + 17) n.val - j.val ⦄ := by
      split
      · step as ⟨m, hm⟩; scalar_tac
      · simp only [spec_ok]; scalar_tac
    step with c as ⟨m, hm⟩
    have b1 : b.val.length = 17 := b1
    step with kept_block r k mk a j m b (by omega) (by omega) (by omega) as ⟨r', g1, g2⟩
    refine ⟨_, rfl, fun q => ?_, g1.trans h1, fun u l hl => ?_⟩
    · rw [w] at q ⊢
      rw [min_eq_left (by omega)]
      exact ⟨by omega, by rw [Nat.add_div_right _ (by norm_num)]; exact b3⟩
    · dsimp only
      rw [g2 u l hl, h2 u l hl, w]
      by_cases q : a.val + j.val ≤ u ∧ u < a.val + j.val + m.val
      · rw [if_pos q, if_neg (by omega), if_pos (by omega), cell.eq_1 b.val, b2 l hl _ (by omega), wordOf]; congr 5; omega
      · rw [if_neg q]; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
  · rintro it it' ⟨x, r⟩ e ⟨_, h⟩
    simp only [draw.add_kept_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩

end Dr
end Refine.Pingo.Eng
