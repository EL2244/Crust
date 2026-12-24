import Refine.PingoHelped.Proof.Pieces.Draws
import Refine.Pingo.Proof.Store.Sums
/-! # Sums of pieces and noises in words -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (HoldsPair)
open Refine.Pingo.Sto (cell co z Z64 bang_set cell_set sget aget vget uget vmut umut z_add z_mul z_sub z_val)
open Refine.Mldsa (Took cshakeHead)
open ControlFlow
namespace Pc
open Finset (sum_range_succ)
abbrev Row64 := Std.Array I64 256#usize
abbrev Both := zeroize.Zeroizing (alloc.vec.Vec Row64 × alloc.vec.Vec Row64)
instance : Inhabited Both := ⟨⟨(.new _, .new _)⟩⟩
/-- Eleven polynomials of words hold y modulo 2^64. -/
def Sums (v : List Row64) (y : Pair) : Prop := ∀ j < 11, ∀ i < 256, z (cell v j i) = (co j i y : ℤ)

/-- A loop that writes each cell of row j once. -/
theorem row_loop (body : Span × Slice Row64 → Result (ControlFlow (Span × Slice Row64) (Slice Row64))) (j : Usize) (hj : j.val < 11)
    (F : ℕ → I64 → Z64) (v : Slice Row64) (lv : v.val.length = 11)
    (hs : ∀ (i : Usize) it it' (u : Slice Row64), i.val < 256 → nextOf it = ok (some i, it') → u.val.length = 11 → body (it, u) ⦃ r =>
      ∃ y u', r = cont (it', u') ∧ u'.val = u.val.set j.val ((u.val[j.val]!).set i y) ∧ z y = F i.val (cell u.val j.val i.val) ⦄)
    (hd : ∀ it it' u, nextOf it = ok (none, it') → body (it, u) = ok (.done u)) : loop body (⟨0#usize, 256#usize⟩, v) ⦃ r =>
      r.val.length = 11 ∧ ∀ l < 11, ∀ i < 256, if l = j.val then z (cell r.val l i) = F i (cell v.val l i) else cell r.val l i = cell v.val l i ⦄ := by
  refine index_loop _ (fun n (r : Slice Row64) => r.val.length = 11 ∧ ∀ l < 11, ∀ i < 256,
    if l = j.val ∧ i < n then z (cell r.val l i) = F i (cell v.val l i) else cell r.val l i = cell v.val l i) _ _ _ _ (by simp) ⟨lv, by simp⟩ ?_ ?_
  · rintro i it it' u hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' u hi e h1) ?_
    rintro _ ⟨y, u', rfl, e1, e2⟩
    refine ⟨_, rfl, by simp [e1, h1], fun l hl t ht => ?_⟩
    have a := h2 l hl t ht
    rw [e1, cell_set _ _ _ (by omega) hi]
    by_cases c : l = j.val ∧ t = i.val
    · obtain ⟨rfl, rfl⟩ := c
      rw [if_neg (by omega)] at a
      rw [if_pos ⟨rfl, Nat.lt_succ_self _⟩, if_pos ⟨rfl, rfl⟩, e2, a]
    · rw [if_neg c]
      split_ifs at a ⊢ <;> first | exact a | omega
  · rintro it it' u e ⟨h1, h2⟩
    rw [hd it it' u e]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun l hl t ht => ?_⟩
    have a := h2 l hl t ht
    have : t < (256#usize).val := ht
    split_ifs at a ⊢ <;> first | exact a | omega
/-- A loop over the rows. -/
theorem grid_loop (body : Span × Slice Row64 → Result (ControlFlow (Span × Slice Row64) (Slice Row64))) (F : ℕ → ℕ → I64 → Z64)
    (v : Slice Row64) (lv : v.val.length = 11)
    (hs : ∀ (j : Usize) it it' (u : Slice Row64), j.val < 11 → nextOf it = ok (some j, it') → u.val.length = 11 → body (it, u) ⦃ r =>
      ∃ u', r = cont (it', u') ∧ u'.val.length = 11 ∧ ∀ l < 11, ∀ i < 256,
        if l = j.val then z (cell u'.val l i) = F j.val i (cell u.val l i) else cell u'.val l i = cell u.val l i ⦄)
    (hd : ∀ it it' u, nextOf it = ok (none, it') → body (it, u) = ok (.done u)) : loop body (⟨0#usize, 11#usize⟩, v) ⦃ r =>
      r.val.length = 11 ∧ ∀ l < 11, ∀ i < 256, z (cell r.val l i) = F l i (cell v.val l i) ⦄ := by
  refine index_loop _ (fun n (r : Slice Row64) => r.val.length = 11 ∧ ∀ l < 11, ∀ i < 256,
    if l < n then z (cell r.val l i) = F l i (cell v.val l i) else cell r.val l i = cell v.val l i) _ _ _ _ (by simp) ⟨lv, by simp⟩ ?_ ?_
  · rintro j it it' u hj e ⟨h1, h2⟩
    refine spec_mono (hs j it it' u hj e h1) ?_
    rintro _ ⟨u', rfl, e1, e2⟩
    refine ⟨_, rfl, e1, fun l hl t ht => ?_⟩
    have a := h2 l hl t ht
    have b := e2 l hl t ht
    by_cases c : l = j.val
    · subst c
      rw [if_neg (by omega)] at a
      rw [if_pos rfl] at b
      rw [if_pos (Nat.lt_succ_self _), b, a]
    · rw [if_neg c] at b
      rw [b]
      split_ifs at a ⊢ <;> first | exact a | omega
  · rintro it it' u e ⟨h1, h2⟩
    rw [hd it it' u e]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun l hl t ht => by simpa [hl] using h2 l hl t ht⟩
theorem smut {T : Type} [Inhabited T] (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_mut_usize v i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, b, e, f⟩; exact ⟨by rw [e, getElem!_pos], fun y => by rw [f]; simp⟩

theorem add_spec (v : Slice Row64) (lv : v.val.length = 11) (c : I64) (x : Slice Row32) (lx : x.val.length = 11) :
    pieces.add v c x ⦃ r => r.val.length = 11 ∧ ∀ y u, Sums v.val y → Has32 x.val u → Sums r.val (y + c.val • u) ⦄ := by
  unfold pieces.add pieces.add_loop0
  simp only [Refine.Pingo.Dr.L_eq, Refine.Pingo.Dr.K_eq, Refine.Pingo.Dr.eleven, bind_tc_ok]
  refine spec_mono (grid_loop _ (fun j i a => z a + z c * ((cell x.val j i).val : ℤ)) v lv ?_ ?_) fun r q => ⟨q.1, fun y u hy hu j hj i hi => ?_⟩
  · intro j it it' u hj e lu
    simp only [pieces.add_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    unfold pieces.add_loop0_loop0
    refine spec_bind (row_loop _ j hj (fun i a => z a + z c * ((cell x.val j.val i).val : ℤ)) u lu ?_ ?_) fun r q => (spec_ok _).2 ⟨_, rfl, q.1, fun l hl t ht => ?_⟩
    · intro i it it' w hi e lw
      simp only [pieces.add_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step with sget w j (by omega) as ⟨a, ea⟩
      step with aget a i hi as ⟨b, eb⟩
      step with sget x j (by omega) as ⟨a1, ea1⟩
      step with aget a1 i hi as ⟨b1, eb1⟩
      step with smut w j (by omega) as ⟨a2, back, ea2, eb2⟩
      step as ⟨a3, ea3⟩
      exact ⟨_, _, rfl, by rw [eb2, ea3, ea2], by rw [z_add, z_mul, Refine.Pingo.Sto.z_cast, eb, ea, eb1, ea1]; rfl⟩
    · intro it it' w e
      simp only [pieces.add_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    · exact q.2 l hl t ht
  · intro it it' w e
    simp only [pieces.add_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
  · rw [q.2 j hj i hi, hy j hj i hi, hu j hj i hi, map_add, map_zsmul, z]; push_cast; simp

theorem less_spec (L : I64) (s : Slice Row64) (ls : s.val.length = 11) (v : Slice Row64) (lv : v.val.length = 11) :
    pieces.less L s v ⦃ r => r.val.length = 11 ∧ ∀ S R, Sums s.val S → Sums v.val R → ∀ j < 11, ∀ i < 256, |L.val * co j i R + 2 ^ 19| < 2 ^ 63 →
      z (cell r.val j i) = ((co j i S - (L.val * co j i R + 2 ^ 19) / 2 ^ 20 : ℤ) : Z64) ⦄ := by
  unfold pieces.less pieces.less_loop0
  simp only [Refine.Pingo.Dr.L_eq, Refine.Pingo.Dr.K_eq, Refine.Pingo.Dr.eleven, bind_tc_ok]
  refine spec_mono (grid_loop _ (fun j i a => z (cell s.val j i) -
    (((core.num.I64.wrapping_add (core.num.I64.wrapping_mul L a) 524288#i64).val / 2 ^ 20 : ℤ) : Z64)) v lv ?_ ?_)
    fun r q => ⟨q.1, fun S R hS hR j hj i hi hb => ?_⟩
  · intro j it it' u hj e lu
    simp only [pieces.less_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    unfold pieces.less_loop0_loop0
    refine spec_bind (row_loop _ j hj (fun i a => z (cell s.val j.val i) -
      (((core.num.I64.wrapping_add (core.num.I64.wrapping_mul L a) 524288#i64).val / 2 ^ 20 : ℤ) : Z64)) u lu ?_ ?_)
      fun r q => (spec_ok _).2 ⟨_, rfl, q.1, fun l hl t ht => ?_⟩
    · intro i it it' w hi e lw
      simp only [pieces.less_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, pieces.WEIGHT]
      step with sget w j (by omega) as ⟨a, ea⟩
      step with aget a i hi as ⟨b, eb⟩
      step as ⟨x4, e4, _⟩
      step as ⟨x5, e5, _⟩
      have v5 : x5 = 524288#i64 := IScalar.eq_of_val_eq (by rw [e5, e4, I64.size, I64.numBits]; decide)
      step as ⟨kn, ek, _⟩
      step with sget s j (by omega) as ⟨a1, ea1⟩
      step with aget a1 i hi as ⟨b1, eb1⟩
      step with smut w j (by omega) as ⟨a2, back, ea2, eb2⟩
      step as ⟨a3, ea3⟩
      exact ⟨_, _, rfl, by rw [eb2, ea3, ea2], by rw [z_sub, eb1, ea1, z, z, ek, Int.shiftRight_eq_div_pow, v5, eb, ea]; rfl⟩
    · intro it it' w e
      simp only [pieces.less_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    · exact q.2 l hl t ht
  · intro it it' w e
    simp only [pieces.less_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
  · have := z_val (a := core.num.I64.wrapping_add (core.num.I64.wrapping_mul L (cell v.val j i)) 524288#i64) (y := L.val * co j i R + 2 ^ 19)
      (by rw [z_add, z_mul, hR j hj i hi, z, z]; push_cast; rfl) hb
    rw [q.2 j hj i hi, hS j hj i hi, this]; push_cast; rfl

/-! ## The weight of a piece -/

def wtOf (e : ℕ × (ℕ × ℕ) × List ℕ) (g k : ℕ) : ℕ := ∑ a ∈ Finset.range e.1, e.2.2.getD a 0 * ((k - 1).choose a * (g - k).choose (e.1 - 1 - a))
def wt (l : Line) (g k : ℕ) : ℕ := ∑ s ∈ Finset.range 3, wtOf (l.estimates.getD s (0, (0, 0), [])) g k
theorem slot_small {l} (d : Drawable l) (s : ℕ) : let x := l.estimates.getD s (0, (0, 0), []); x.1 ≤ 7 ∧ ∀ a < 7, x.2.2.getD a 0 < 2 ^ 19 := by
  by_cases c : s < l.estimates.length
  · rw [List.getD_eq_getElem _ _ c]; have := d.2.2 _ (List.getElem_mem c); exact ⟨this.2.1, this.2.2.2.2⟩
  · rw [List.getD_eq_default _ _ (by omega)]; simp
theorem weight_spec (hw : Words64) {r l} (h : IsLine r l) (d : Drawable l) (g k : Usize) (h1 : 0 < k.val) (h2 : k.val ≤ g.val) (h3 : g.val ≤ 25) :
    pieces.weight r g k ⦃ w => w.val = wt l g.val k.val ⦄ := by
  have m64 := hw.max
  unfold pieces.weight pieces.weight_loop0
  refine index_loop _ (fun n (o : I64) => o.val = (∑ s ∈ Finset.range n, wtOf (l.estimates.getD s (0, (0, 0), [])) g.val k.val : ℕ) ∧ o.val ≤ n * 2 ^ 50)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro s it it' o hs e ⟨q1, q2⟩
    have hs : s.val < 3 := hs
    simp only [pieces.weight_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step with slot_spec h s hs as ⟨x, x1, _, x3⟩
    obtain ⟨y1, y2⟩ := slot_small d s.val
    generalize ex : l.estimates.getD s.val (0, (0, 0), []) = y at x1 x3 y1 y2
    have o0 : 0 ≤ o.val := by rw [q1]; positivity
    unfold pieces.weight_loop0_loop0
    refine spec_bind (index_loop _ (fun n (u : I64) => u.val = o.val + (∑ a ∈ Finset.range n,
      y.2.2.getD a 0 * ((k.val - 1).choose a * (g.val - k.val).choose (y.1 - 1 - a)) : ℕ) ∧ u.val ≤ o.val + n * 2 ^ 45)
      (fun u : I64 => u.val = o.val + wtOf y g.val k.val ∧ u.val ≤ o.val + 2 ^ 50) _ _ _ (by simp) (by simp) ?_ ?_) fun u q => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rintro a it it' u ha e ⟨p1, p2⟩
      simp only [pieces.weight_loop0_loop0.body, e, bind_tc_ok, lift, uncurry_apply_pair]
      have u0 : 0 ≤ u.val := by rw [p1]; positivity
      split
      · step as ⟨x0, e0, _⟩
        step as ⟨x1', e1, _⟩
        step as ⟨x2, e2, _⟩
        split
        · step with x3 a (by omega) as ⟨x9, e9⟩
          step as ⟨x3', e3, _⟩
          step with Refine.Pingo.choose_spec x3' a (by scalar_tac) (by omega) as ⟨x4, e4⟩
          step as ⟨x5, e5, _⟩
          step as ⟨x6, e6, _⟩
          step as ⟨x7, e7, _⟩
          step with Refine.Pingo.choose_spec x5 x7 (by scalar_tac) (by omega) as ⟨x8, e8⟩
          have : x4.val * x8.val ≤ 2 ^ 25 := by
            rw [e4, e8]
            refine (Nat.mul_le_mul (Nat.choose_le_two_pow ..) (Nat.choose_le_two_pow ..)).trans ?_
            rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          step as ⟨c, ec⟩
          have v12 : (UScalar.hcast .I64 c).val = c.val := by
            rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
          have := y2 a.val (by omega)
          have b : y.2.2.getD a.val 0 * c.val ≤ 2 ^ 19 * 2 ^ 25 := Nat.mul_le_mul (by omega) (by omega)
          have b' : x9.val * (UScalar.hcast .I64 c).val = (y.2.2.getD a.val 0 * c.val : ℕ) := by rw [v12, e9]; push_cast; rfl
          step as ⟨x11, e11⟩
          rw [b'] at e11
          step as ⟨o', eo⟩
          refine ⟨_, rfl, ?_, by push_cast; omega⟩
          rw [eo, sum_range_succ, p1, e11, ec, e4, e8, e3, e5, e7, e6, x1]; push_cast; ring
        · refine (spec_ok _).2 ⟨_, rfl, ?_, by push_cast; omega⟩
          rw [sum_range_succ, p1, Nat.choose_eq_zero_of_lt (k := _ - 1 - a.val) (by scalar_tac)]; simp
      · refine (spec_ok _).2 ⟨_, rfl, ?_, by push_cast; omega⟩
        rw [sum_range_succ, p1, Nat.choose_eq_zero_of_lt (k := a.val) (by scalar_tac)]; simp
    · rintro it it' u e ⟨p1, p2⟩
      simp only [pieces.weight_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rw [p1, x1, wtOf], by omega⟩
    · rw [q.1, q1, sum_range_succ, ex]; push_cast; rfl
    · have := q.2; push_cast; omega
  · rintro it it' o e ⟨q1, -⟩
    simp only [pieces.weight_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q1⟩

/-! ## Loops over the sets -/

def Fit (v : List Both) (n : ℕ) : Prop := v.length = n ∧ ∀ a < n, v[a]!.val.1.val.length = 11 ∧ v[a]!.val.2.val.length = 11
/-- The pair at place a holds S a and R a. -/
def At (v : List Both) (n : ℕ) (S R : ℕ → Pair) : Prop := ∀ a < n, Sums v[a]!.val.1.val (S a) ∧ Sums v[a]!.val.2.val (R a)
/-- A loop that changes each pair once. -/
theorem sets_loop {σ γ : Type} (get : σ → List Both) (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (fin : σ → γ) (K : σ → Prop)
    (T : ℕ → Both → Both → Prop) (n : Usize) (s : σ) (h0 : Fit (get s) n.val) (k0 : K s)
    (hs : ∀ (a : Usize) it it' u, a.val < n.val → nextOf it = ok (some a, it') → Fit (get u) n.val → K u → body (it, u) ⦃ r =>
      ∃ u' b, r = cont (it', u') ∧ K u' ∧ get u' = (get u).set a.val b ∧ b.val.1.val.length = 11 ∧ b.val.2.val.length = 11 ∧ T a.val (get u)[a.val]! b ⦄)
    (hd : ∀ it it' u, nextOf it = ok (none, it') → body (it, u) = ok (.done (fin u))) : loop body (⟨0#usize, n⟩, s) ⦃ r =>
      ∃ u, r = fin u ∧ K u ∧ Fit (get u) n.val ∧ ∀ a < n.val, T a (get s)[a]! (get u)[a]! ⦄ := by
  refine index_loop _ (fun m u => K u ∧ Fit (get u) n.val ∧ ∀ a < n.val, if a < m then T a (get s)[a]! (get u)[a]! else (get u)[a]! = (get s)[a]!)
    _ _ _ _ (by simp) ⟨k0, h0, by simp⟩ ?_ ?_
  · rintro a it it' u ha e ⟨h1, h2, h3⟩
    refine spec_mono (hs a it it' u ha e h2 h1) ?_
    rintro _ ⟨u', b, rfl, g1, g2, g3, g4, g5⟩
    have l := h2.1
    refine ⟨_, rfl, g1, ⟨by simp [g2, l], fun c hc => ?_⟩, fun c hc => ?_⟩ <;> rw [g2, bang_set _ _ _ _ (by omega)]
    · split
      exacts [⟨g3, g4⟩, h2.2 c hc]
    · have q := h3 c hc
      by_cases d : c = a.val
      · subst d
        rw [if_neg (by omega)] at q
        rw [if_pos (Nat.lt_succ_self _), if_pos rfl, ← q]; exact g5
      · rw [if_neg d]
        split_ifs at q ⊢ <;> first | exact q | omega
  · rintro it it' u e ⟨h1, h2, h3⟩
    rw [hd it it' u e]
    exact (spec_ok _).2 ⟨_, rfl, u, rfl, h1, h2, fun a ha => by simpa [ha] using h3 a ha⟩
theorem size_cast (x : U64) : core.num.U64.count_ones x ⦃ r => (UScalar.cast .Usize r).val = size x.val ∧ size x.val ≤ 64 ⦄ :=
  spec_mono (Refine.Pingo.Sto.count_spec x) fun r e => by
    have : size x.val ≤ 64 := (List.length_filter_le ..).trans (by simp)
    have e : r.val = size x.val := e
    exact ⟨by rw [Refine.Pingo.Sto.cast_small r (by omega) (.inl rfl), e], this⟩
theorem mut_vec (v : alloc.vec.Vec Row64) : ∃ s back, alloc.vec.Vec.deref_mut v = (s, back) ∧ s.val = v.val ∧ ∀ t : Slice Row64, (back t).val = t.val :=
  ⟨_, _, rfl, rfl, fun _ => rfl⟩

variable (sets : Slice U64) (G : U64) (x : Slice Row32) (lx : x.val.length = 11) {r l} (h : IsLine r l)
include lx h
theorem add_noise_spec (s : Usize) (hs : s.val < 3) (out : pieces.Drawn) (ho : Fit out.shares.val sets.length)
    (hk : ∀ A ∈ sets.val, 0 < size (G.val &&& A.val) ∧ size (G.val &&& A.val) ≤ 7) : pieces.add_noise r s G sets x out ⦃ o =>
      o.carried = out.carried ∧ o.good = out.good ∧ Fit o.shares.val sets.length ∧ ∀ S R u, At out.shares.val sets.length S R → Has32 x.val u →
        At o.shares.val sets.length S fun a => R a +
          (((l.estimates.getD s.val (0, (0, 0), [])).2.2.getD (size (G.val &&& (sets.val[a]!).val) - 1) 0 : ℕ) : ℤ) • u ⦄ := by
  unfold pieces.add_noise pieces.add_noise_loop
  step with slot_spec h s hs as ⟨e, _, _, x3⟩
  refine spec_mono (sets_loop (·.shares.val) _ id (fun o : pieces.Drawn => o.carried = out.carried ∧ o.good = out.good)
    (fun a b b' => b'.val.1 = b.val.1 ∧ ∀ R u, Sums b.val.2.val R → Has32 x.val u → Sums b'.val.2.val (R +
      (((l.estimates.getD s.val (0, (0, 0), [])).2.2.getD (size (G.val &&& (sets.val[a]!).val) - 1) 0 : ℕ) : ℤ) • u)) sets.len out ho ⟨rfl, rfl⟩ ?_ ?_) ?_
  · rintro a it it' u ha e f k
    have ha : a.val < sets.val.length := ha
    have fl : u.shares.val.length = sets.val.length := f.1
    obtain ⟨f1, f2⟩ := f.2 a.val ha
    simp only [pieces.add_noise_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with sget sets a ha as ⟨A, eA⟩
    step with size_cast (G &&& A) as ⟨c, ec, _⟩
    rw [UScalar.val_and] at ec
    have := hk A (eA ▸ Refine.Pingo.Sto.bang_mem ha)
    step with umut u.shares a (by omega) as ⟨b, back, eb, eb'⟩
    obtain ⟨⟨v, v1⟩⟩ := b
    obtain ⟨t, bk, et, t1, t2⟩ := mut_vec v1
    simp only [et, uncurry_apply_pair]
    rw [← eb] at f1 f2
    step as ⟨c1, e1⟩
    step with x3 c1 (by omega) as ⟨y, ey⟩
    step with add_spec t (t1 ▸ f2) y x lx as ⟨w, w1, w2⟩
    refine ⟨_, ⟨(v, bk w)⟩, rfl, k.1, k.2, eb' _, f1, t2 w ▸ w1, by rw [← eb], fun R u hR hu => ?_⟩
    rw [← eb, ← t1] at hR
    rw [t2, ← eA, ← ec, ← e1, ← ey]; exact w2 R u hR hu
  · intro it it' u e
    simp only [pieces.add_noise_loop.body, e, bind_tc_ok, uncurry_apply_pair, id]
  · rintro _ ⟨u, rfl, k, f, t⟩
    exact ⟨k.1, k.2, f, fun S R y hA hy a ha => ⟨(t a ha).1 ▸ (hA a ha).1, (t a ha).2 _ _ (hA a ha).2 hy⟩⟩
omit lx in
theorem shares_spec (hw : Words64) (d : Drawable l) (hL : rows.Row.lcm r ⦃ v => v.val = l.lcm ⦄) (v : alloc.vec.Vec Both) (ho : Fit v.val sets.length)
    (X : zeroize.Zeroizing (alloc.vec.Vec Row32)) (lX : X.val.val.length = 11) (hg : size G.val ≤ 25)
    (hk : ∀ A ∈ sets.val, 0 < size (G.val &&& A.val) ∧ size (G.val &&& A.val) ≤ size G.val) :
    pieces.Laws.add_pieces_loop0_loop0 ⟨0#usize, sets.len⟩ sets v r X G ⦃ o => Fit o.val sets.length ∧ ∀ S R u, At v.val sets.length S R → Has32 X.val.val u →
      At o.val sets.length (fun a => S a + ((l.lcm / size (G.val &&& (sets.val[a]!).val) : ℕ) : ℤ) • u)
        fun a => R a + (wt l (size G.val) (size (G.val &&& (sets.val[a]!).val)) : ℤ) • u ⦄ := by
  unfold pieces.Laws.add_pieces_loop0_loop0
  refine spec_mono (sets_loop (·.val) _ id (fun _ => True) (fun a b b' => ∀ S R u, Sums b.val.1.val S → Sums b.val.2.val R → Has32 X.val.val u →
    Sums b'.val.1.val (S + ((l.lcm / size (G.val &&& (sets.val[a]!).val) : ℕ) : ℤ) • u) ∧
      Sums b'.val.2.val (R + (wt l (size G.val) (size (G.val &&& (sets.val[a]!).val)) : ℤ) • u)) sets.len v ho trivial ?_ ?_) ?_
  · rintro a it it' u ha e f -
    have ha : a.val < sets.val.length := ha
    have fl : u.val.length = sets.val.length := f.1
    obtain ⟨f1, f2⟩ := f.2 a.val ha
    simp only [pieces.Laws.add_pieces_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with sget sets a ha as ⟨A, eA⟩
    step with size_cast (G &&& A) as ⟨c, ec, _⟩
    rw [UScalar.val_and] at ec
    have := hk A (eA ▸ Refine.Pingo.Sto.bang_mem ha)
    generalize UScalar.cast .Usize c = k at ec
    step with umut u a (by omega) as ⟨b, back, eb, eb'⟩
    obtain ⟨⟨v, v1⟩⟩ := b
    obtain ⟨t, bk, et, t1, t2⟩ := mut_vec v
    simp only [et, uncurry_apply_pair]
    rw [← eb] at f1 f2
    step with hL as ⟨L, eL⟩
    have vk : (UScalar.hcast .I64 k).val = k.val := by
      rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
    step as ⟨y, ey⟩
    have vy : y.val = (l.lcm / size (G.val &&& A.val) : ℕ) := by rw [ey, eL, vk, ec, Int.tdiv_eq_ediv_of_nonneg (by positivity)]; push_cast; rfl
    step with add_spec t (t1 ▸ f1) y X.val.deref (by simpa using lX) as ⟨w, w1, w2⟩
    step with umut (back ⟨(bk w, v1)⟩) a (by rw [eb']; simp; omega) as ⟨b2, back2, eb2, eb2'⟩
    rw [eb', bang_set _ _ _ _ (by omega), if_pos rfl] at eb2
    subst eb2
    obtain ⟨t', bk', et', t1', t2'⟩ := mut_vec v1
    simp only [et', uncurry_apply_pair]
    step with size_cast G as ⟨g, eg, _⟩
    step with weight_spec hw h d (UScalar.cast .Usize g) k (by omega) (by omega) (by omega) as ⟨y', ey'⟩
    step with add_spec t' (t1' ▸ f2) y' X.val.deref (by simpa using lX) as ⟨w', w1', w2'⟩
    refine ⟨_, ⟨(bk w, bk' w')⟩, rfl, by rw [eb2', eb', List.set_set], t2 w ▸ w1, t2' w' ▸ w1', fun S R y0 hS hR hu => ?_⟩
    rw [← eb] at hS hR
    rw [t2, t2', ← eA, ← vy, ← eg, ← ec, ← ey']
    exact ⟨w2 S y0 (t1 ▸ hS) (by simpa using hu), w2' R y0 (t1' ▸ hR) (by simpa using hu)⟩
  · intro it it' u e
    simp only [pieces.Laws.add_pieces_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, id]
  · rintro _ ⟨u, rfl, -, f, t⟩
    exact ⟨f, fun S R y hA hy a ha => t a ha _ _ _ (hA a ha).1 (hA a ha).2 hy⟩
omit lx h
/-- The words of the carried sum hold y. -/
def Flat (v : List I64) (y : Pair) : Prop := ∀ c < 2816, z v[c]! = (co (c / 256) (c % 256) y : ℤ)
theorem carry_spec (v : zeroize.Zeroizing (alloc.vec.Vec I64)) (lv : v.val.val.length = 2816) (X : zeroize.Zeroizing (alloc.vec.Vec Row32))
    (lX : X.val.val.length = 11) : pieces.Laws.add_pieces_loop0_loop1 ⟨0#usize, 2816#usize⟩ v X ⦃ o => o.val.val.length = 2816 ∧
      ∀ y u, Flat v.val.val y → Has32 X.val.val u → Flat o.val.val (y + u) ⦄ := by
  unfold pieces.Laws.add_pieces_loop0_loop1
  refine index_loop _ (fun n (o : zeroize.Zeroizing (alloc.vec.Vec I64)) => o.val.val.length = 2816 ∧ ∀ c < 2816,
    z o.val.val[c]! = z v.val.val[c]! + if c < n then (((cell X.val.val (c / 256) (c % 256)).val : ℤ) : Z64) else 0) _ _ _ _ (by simp) ⟨lv, by simp⟩ ?_ ?_
  · rintro c it it' o hc e ⟨h1, h2⟩
    have hc : c.val < 2816 := hc
    simp only [pieces.Laws.add_pieces_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with uget o.val c (by omega) as ⟨a, ea⟩
    step as ⟨j, ej⟩
    step with uget X.val j (by omega) as ⟨p, ep⟩
    step as ⟨i, ei⟩
    step with aget p i (by simp; omega) as ⟨b, eb⟩
    step with umut o.val c (by omega) as ⟨_, back, _, ek⟩
    refine ⟨_, rfl, by simp [ek, h1], fun d hd => ?_⟩
    have q := h2 d hd
    rw [ek, bang_set _ _ _ _ (by omega)]
    by_cases g : d = c.val
    · subst g
      rw [if_neg (by omega), add_zero] at q
      rw [if_pos rfl, if_pos (Nat.lt_succ_self _), z_add, Refine.Pingo.Sto.z_cast, ea, q, eb, ep, ej, ei]; rfl
    · rw [if_neg g, q]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' o e ⟨h1, h2⟩
    simp only [pieces.Laws.add_pieces_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun y u hy hu c hc => ?_⟩
    rw [h2 c hc, if_pos (by simpa using hc), hy c hc, hu _ (by omega) _ (by omega), map_add]; push_cast; rfl
end Pc

end Refine.PingoHelped
