import Refine.GyreHelpedBatch.Proof.Circuit.LinAdd
import Refine.GyreHelped.Proof.Assemble
import Gyre.Circuit.Proof.Base
/-! # The sums of the mask and of y₀ - m -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
attribute [-simp] Aeneas.ReduceZMod.reduceZModInv
variable [Wide] {κ : ℕ} {t : Fq} {A : Mat} {kid : Bytes} {τ : ℕ → Fq} {an : Ans κ} {r ph : ℕ} {x : circuit.Attempts}
  {s : shows.Show} {L : Lin κ Fq} {n : ℕ}
theorem apply_spec {a : mldsa.ring.Matrix} (ha : IsMat a A) (v : Slice U32) (y : Vec 5 Fq) (hv : Holds v.val (ofFn y)) :
    shows.apply a v ⦃ o => Holds o.val (ofFn (Gyre.Circuit.matAct A y)) ⦄ := by
  have := Wide.max
  have := n1_val; have := n2_val
  obtain ⟨M, hM, rfl⟩ := ha
  have hl : v.val.length = 1280 := hv.length.trans List.length_ofFn
  unfold shows.apply shows.apply_loop0 shows.apply_loop1
  refine spec_bind (index_loop _ (fun k (z : Std.Array (Std.Array U32 256#usize) 5#usize) => ∀ c : Fin (5 * 256), c.val < k →
    Is (z.val[c.val / 256]!).val[c.val % 256]! (y c)) (fun z => ∀ c : Fin (5 * 256), Is (z.val[c.val / 256]!).val[c.val % 256]! (y c))
    _ _ _ (Nat.zero_le _) (fun c hc => absurd hc (Nat.not_lt_zero _)) ?_ ?_) fun z hz => ?_
  · intro i it it' z hi e h
    have hi : i.val < 1280 := by simpa using hi
    simp only [shows.apply_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (slice_get _ _ (by omega)) fun w hw => ?_
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨row, back, h3, h4⟩
    step as ⟨row', h5⟩
    refine ⟨_, rfl, fun c hc => ?_⟩
    have zl := z.property
    have rl := row.property
    simp only [h4, h5, Std.Array.set_val_eq, h1]
    rw [get_set (by simp; omega)]
    split_ifs with q
    · simp only [Std.Array.set_val_eq, h2]
      rw [get_set (by simp; omega)]
      split_ifs with q'
      · obtain rfl : c = ⟨i.val, hi⟩ := Fin.ext (by simp only; omega)
        exact hw ▸ hv.ofFn_get ⟨i.val, hi⟩
      · have := h c (by omega)
        rw [h3, ← getElem!_pos z.val i1.val (by simp; omega), h1, ← q]
        exact this
    · exact h c (by omega)
  · intro it it' z e h
    simp only [shows.apply_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, fun c => h c c.2⟩
  simp only [Std.lift, bind_tc_ok, Std.Array.to_slice_mut, Std.uncurry_apply_pair]
  refine spec_bind (times_rows (v := y) a _ _ hM (by simp) (fun i => row_of fun j => ?_) (by simp)) fun o ⟨o1, o2⟩ => ?_
  · have := hz (finProdFinEquiv (i, j))
    have e1 : (finProdFinEquiv (i, j)).val / 256 = i := by simp only [finProdFinEquiv_apply_val]; omega
    have e2 : (finProdFinEquiv (i, j)).val % 256 = j := by simp only [finProdFinEquiv_apply_val]; omega
    rw [e1, e2] at this
    rw [Std.Array.val_to_slice]
    exact this
  refine spec_bind (push_loop _ (fun j w => ∀ hj : j < 6 * 256, Is w ((Fips204.toMat M).app y ⟨j, hj⟩)) _ _ rfl ?_ ?_)
    fun out ⟨u1, u2⟩ => ?_
  · intro i it it' w hi e hw
    have hi : i.val < 1536 := by simpa using hi
    simp only [shows.apply_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    refine spec_bind (array_get _ _ (by simp; omega)) fun row h3 => ?_
    refine spec_bind (array_get _ _ (by simp; omega)) fun c h4 => ?_
    step as ⟨w', h5⟩
    refine ⟨c, w', fun hj => ?_, h5, rfl⟩
    have := (o2 ⟨i.val / 256, by omega⟩).is ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
    rw [elt_split _ ⟨i.val, hj⟩] at this
    rw [h4, h3, h1, h2, Std.Array.from_slice_val _ _ (by simp [o1])]
    exact this
  · intro it it' w e
    simp only [shows.apply_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  simp only [wipe_rows, bind_tc_ok, spec_ok, Gyre.Circuit.matAct_eq]
  exact holds_ofFn (by simpa using u1) fun i => u2 i (by simpa using i.2) i.2
section
omit [Wide]
theorem c_pow (b : ℕ) : (2 ^ b : Fin κ → Fq) = fun _ => 2 ^ b := funext fun _ => Pi.pow_apply ..
theorem c_nine (b : ℕ) : (9 * 2 ^ b : Fin κ → Fq) = fun _ => 9 * 2 ^ b := funext fun _ => by rw [Pi.mul_apply, Pi.pow_apply]; rfl
theorem c_one : (1 : Fin κ → Fq) = fun _ => 1 := (rfl)
theorem c3 : (3 : Fin κ → Fq) = fun _ => 3 := (rfl)
theorem c288 : (-288 : Fin κ → Fq) = fun _ => -288 := (rfl)
theorem cy0 : (-523776 : Fin κ → Fq) = fun _ => -523776 := (rfl)
theorem w_m (i b) (w : Fin κ → Fq) : bitLin (fresh τ (.bit (.m i b))) (weightAt an r (.m i b)) w = bitL τ an (.m i b) w := (rfl)
theorem w_u (i b) (w : Fin κ → Fq) : bitLin (fresh τ (.bit (.u i b))) (weightAt an r (.u i b)) w = bitL τ an (.u i b) w := (rfl)
theorem t_add (a b : Lin κ Fq) : (a + b).terms = a.terms ++ b.terms := (rfl)
theorem t_zero : (0 : Lin κ Fq).terms = [] := (rfl)
theorem t_smul (c : Fq) (a : Lin κ Fq) : (c • a).terms = a.terms.map fun x => (x.1, c • x.2) := (rfl)
theorem t_sub (a b : Lin κ Fq) : (a - b).terms = a.terms ++ b.terms.map fun x => (x.1, (-1 : Fq) • x.2) := (rfl)
theorem t_pub (c : Fin κ → Fq) : (Lin.ofPub c : Lin κ Fq).terms = [] := (rfl)
theorem t_held (c : Fq) : (Lin.ofHeld c : Lin κ Fq).terms = [] := (rfl)
end
omit [Wide] in
theorem nine_is (i : Usize) (h : i.val < 6) : 9#u32 <<< i ⦃ r => Is r ((9 : Fq) * 2 ^ i.val) ⦄ := by
  step as ⟨r, e⟩
  have : 2 ^ i.val ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e' : r.val = 9 * 2 ^ i.val := by rw [e, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]
  simpa using is_lit e' (by unfold q; omega)
omit [Wide] in
theorem is288 : Is 288#u32 (288 : Fq) := by unfold Is; decide
omit [Wide] in
theorem is3 : Is 3#u32 (3 : Fq) := by unfold Is; decide
omit [Wide] in
theorem one_is : Is 1#u32 (1 : Fq) := by simpa using is_lit (a := 1#u32) (n := 1) rfl (by decide)
theorem mask_spec (h : Inv t A kid τ an r ph x) (hr : 1 < r) (c : Usize) (i : Fin (5 * 256)) (hc : c.val = i) :
    x.mask c ⦃ s => IsShow s ((mLin (At κ t) τ an i).toShow (At κ t)) ⦄ := by
  have := Wide.max
  have := n1_val; have := n2_val
  have hi := i.2
  obtain ⟨k1, k2⟩ := h.fix.range
  unfold circuit.Attempts.mask circuit.Attempts.mask_loop
  refine spec_bind (lin_new (κ := κ) (t := t) _) fun s0 ⟨a0, _⟩ => ?_
  rw [if_neg (by scalar_tac)]
  refine spec_bind (neg_is is288) fun w hw => ?_
  refine spec_bind (lin_plus a0 hw) fun s1 ⟨a1, _⟩ => ?_
  refine spec_bind (sum_loop _ id (List.finRange 6) Fin.val (fun b => bitL τ an (.m i b) fun _ => 9 * 2 ^ b.val) 1 _ _ (by simp)
    (fin_range 6 rfl) a1 ?_ ?_) ?_
  · intro u it it' s' L' m b _ hu e hs hm
    have := b.2
    simp only [List.length_finRange] at hm
    simp only [circuit.Attempts.mask_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    refine spec_bind (nine_is u (by omega)) fun w hw => ?_
    refine spec_bind (add_bit_spec h (by omega) hs (by omega) (.m i b) i4 (by simp only [bi]; omega) hw) fun s2 ⟨q1, q2⟩ => ?_
    rw [w_m, hu] at q1
    exact (spec_ok _).2 ⟨_, rfl, q1, q2⟩
  · intro it it' s' e
    simp only [circuit.Attempts.mask_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok, id]
  rintro _ ⟨s2, rfl, a2, -⟩
  simp only [List.length_finRange] at a2 ⊢
  step as ⟨i1, h1⟩
  refine spec_bind (add_trit_spec h hr a2 (by omega) (.m i 1) i1 (by simp [ti]; omega) is3) fun s3 ⟨a3, _⟩ => ?_
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  refine spec_mono (add_trit_spec h hr a3 (by omega) (.m i 0) i3 (by simp [ti]; omega) one_is) fun s4 ⟨a4, _⟩ => (a4.to ?_ ?_ le_rfl).1
  · rw [mLin]; simp -implicitDefEqProofs only [c_nine, c_one, c3, t_add, t_zero, t_held, t_pub, List.nil_append, List.append_nil]
  · simp only [mLin, c_nine, c_one, c3, c288, low_add, low_zero, low_held, low_pub, at_const k1 k2]
    ring
omit [Wide] in
theorem row_xi (h : Inv t A kid τ an r ph x) (hr : 3 < r) (i : Fin (5 * 256)) :
    Row' x.pick_xi.deref i.val fun s => (.inl (pickX an s i) : Cand) := by
  have := i.2
  refine ⟨?_, by omega, fun s => by rw [deref_val]; exact (h.picked hr).xi i s⟩
  rw [deref_val, h.fix.len.2.2.2.2.2.2.2.2.1]; exact Nat.mul_le_mul_right _ (by omega)
omit [Wide] in
theorem row_r (h : Inv t A kid τ an r ph x) (hr : 3 < r) (k : NK) :
    Row' x.pick_r.deref k.val fun s => (.inr (pickR an s k) : Cand) := by
  have := k.2
  refine ⟨?_, by omega, fun s => by rw [deref_val]; exact (h.picked hr).r k s⟩
  rw [deref_val, h.fix.len.2.2.2.2.2.2.2.2.2.1]; exact Nat.mul_le_mul_right _ (by omega)
theorem short_of_spec (h : Inv t A kid τ an r ph x) (hr : 3 < r) (c : Usize) (i : Fin (5 * 256)) (hc : c.val = i) :
    x.short_of c ⦃ s => IsLin t s (lin t τ an (.short i)) (2 ^ 20) ∧ s.kind = .Keep ⦄ := by
  have := Wide.max
  have := n1_val; have := n2_val
  have hi := i.2
  have hl := h.fix.len
  obtain ⟨k1, k2⟩ := h.fix.range
  unfold circuit.Attempts.short_of circuit.Attempts.short_of_loop0 circuit.Attempts.short_of_loop1
  refine spec_bind (lin_new (κ := κ) (t := t) _) fun s0 ⟨a0, b0⟩ => ?_
  refine spec_bind (Pₘ := fun y => Is y (-523776)) ?_ fun y hy => ?_
  · simp only [mldsa.ring.Q, circuit.Y0]
    step as ⟨y, hy⟩
    have : (-523776 : Fq) = ((7856641 : ℕ) : Fq) := by decide
    rw [this]; exact is_lit (by omega) (by decide)
  refine spec_bind (add_is is288 hy) fun w hw => ?_
  refine spec_bind (lin_plus a0 hw) fun s1 ⟨a1, b1⟩ => ?_
  refine spec_bind (sum_loop _ (fun s => (x, s)) ((List.finRange 23).drop 3) Fin.val (fun b => xBit τ an i b fun _ => 2 ^ (b.val - 3)) 128 _ _
    (by simp) (by rw [width_val]; rfl) a1 ?_ ?_) ?_
  · intro u it it' s' L' m b hb hu e hs hm
    have := b.2
    have b3 : 3 ≤ b.val := (by decide : ∀ b ∈ (List.finRange 23).drop 3, 3 ≤ b.val) b hb
    simp only [List.length_drop, List.length_finRange] at hm
    simp only [circuit.Attempts.short_of_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (at_spec _ _ (by omega)) fun sm h1 => ?_
    step as ⟨i1, h2⟩
    refine spec_bind (pow_is i1 (by omega)) fun w hw => ?_
    refine spec_bind (add_picked_spec h (by omega) hs (by omega) _ sm c u (fun s => .inl (pickX an s i)) (by rw [hc]; exact row_xi h hr i)
      (fun q u u' => congrArg _ ((h.picked hr).sameX i (by rw [← hc, ← h1, q]) u u')) b hu hw) fun s2 ⟨q1, q2⟩ => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, hu] at q1; exact q1, q2⟩
  · intro it it' s' e
    simp only [circuit.Attempts.short_of_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  rintro _ ⟨s2, rfl, a2, b2⟩
  simp only [List.length_drop, List.length_finRange, Std.uncurry_apply_pair] at a2 ⊢
  refine spec_bind (sum_loop _ id (List.finRange 6) Fin.val (fun b => (-1 : Fq) • bitL τ an (.m i b) fun _ => 9 * 2 ^ b.val) 1 _ _ (by simp)
    (fin_range 6 rfl) a2 ?_ ?_) ?_
  · intro u it it' s' L' m b _ hu e hs hm
    have := b.2
    simp only [List.length_finRange] at hm
    simp only [circuit.Attempts.short_of_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    refine spec_bind (nine_is u (by omega)) fun w hw => ?_
    refine spec_bind (neg_is hw) fun w' hw' => ?_
    refine spec_bind (add_bit_spec h (by omega) hs (by omega) (.m i b) i4 (by simp only [bi]; omega) hw') fun s2 ⟨q1, q2⟩ => ?_
    rw [bitLin_neg, w_m, hu] at q1
    exact (spec_ok _).2 ⟨_, rfl, q1, q2⟩
  · intro it it' s' e
    simp only [circuit.Attempts.short_of_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok, id]
  rintro _ ⟨s3, rfl, a3, b3⟩
  simp only [List.length_finRange] at a3 b3 ⊢
  step as ⟨i1, h1⟩
  refine spec_bind (neg_is is3) fun w3 hw3 => ?_
  refine spec_bind (add_trit_spec h (by omega) a3 (by omega) (.m i 1) i1 (by simp [ti]; omega) hw3) fun s4 ⟨a4, b4⟩ => ?_
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  refine spec_bind (neg_is one_is) fun w1 hw1 => ?_
  refine spec_mono (add_trit_spec h (by omega) a4 (by omega) (.m i 0) i3 (by simp [ti]; omega) hw1) fun s5 ⟨a5, b5⟩ =>
    ⟨a5.to ?_ ?_ (by omega), by rw [b5, b4, b3, b2, b1, b0]⟩
  all_goals
    have e : (List.finRange 23).map (fun b => if 3 ≤ b.val then xBit τ an i b (2 ^ (b.val - 3)) else 0) =
        [0, 0, 0] ++ ((List.finRange 23).drop 3).map fun b => xBit τ an i b (2 ^ (b.val - 3)) := rfl
    rw [lin, vals, mLin, e]
    simp only [c_nine]
    rw [tritL, tritL, tritL, tritL]
    simp only [tritLin_neg, c_pow, c_one, c3, c288, cy0]
  · simp -implicitDefEqProofs only [t_add, t_sub, t_zero, t_held, t_pub, terms_total, t_smul, List.nil_append, List.append_nil,
      List.map_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.flatMap_map, List.map_flatMap]
  · simp -implicitDefEqProofs only [low_add, low_sub, low_zero, low_held, low_pub, low_total, low_smul, List.map_append, List.map_map, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_def, List.sum_map_mul_left]
    rw [at_const k1 k2, at_const k1 k2]
    ring
end Refine.GyreHelpedBatch.Attempt
