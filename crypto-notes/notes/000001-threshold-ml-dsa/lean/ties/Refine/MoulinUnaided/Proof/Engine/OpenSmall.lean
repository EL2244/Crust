import Refine.MoulinUnaided.Proof.Engine.Multiply
import Refine.MoulinUnaided.Proof.Engine.Toss
/-! # src/engine/openings.rs: small steps, masks and the test of own terms -/
noncomputable section
namespace Refine.MoulinUnaided.Engine.Op
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.openings

theorem fits {n : ℕ} (h : n < 2 ^ 31) : n < Usize.max := by have := usize_big; omega
theorem add_is {x y : Usize} {n : ℕ} (h : x.val + y.val = n) (hn : n < 2 ^ 31) : x + y ⦃ z => z.val = n ⦄ :=
  spec_mono (Usize.add_spec (h ▸ (fits hn).le)) fun _ e => e.trans h
theorem mul_is {x y : Usize} {n : ℕ} (h : x.val * y.val = n) (hn : n < 2 ^ 31) : x * y ⦃ z => z.val = n ⦄ :=
  spec_mono (Usize.mul_spec (h ▸ (fits hn).le)) fun _ e => e.trans h
theorem sub_is {x y : Usize} {n : ℕ} (h : x.val = y.val + n) : x - y ⦃ z => z.val = n ⦄ :=
  spec_mono (Usize.sub_spec (by omega)) fun _ e => by omega
theorem div_is {x y : Usize} {d : ℕ} (h : y.val = d) (hd : 0 < d) : x / y ⦃ z => z.val = x.val / d ⦄ :=
  spec_mono (Usize.div_spec x (by omega)) fun _ e => h ▸ e
theorem rem_is {x y : Usize} {d : ℕ} (h : y.val = d) (hd : 0 < d) : x % y ⦃ z => z.val = x.val % d ⦄ :=
  spec_mono (Usize.rem_spec x (by omega)) fun _ e => h ▸ e
theorem push_is {α : Type} (v : alloc.vec.Vec α) (a : α) (h : v.val.length < 2 ^ 31) : v.push a ⦃ w => w.val = v.val ++ [a] ⦄ :=
  alloc.vec.Vec.push_spec v a (fits h)
theorem of_eq {α : Type} {x : Result α} {a : α} (h : x = ok a) : x ⦃ r => r = a ⦄ := h ▸ (spec_ok _).2 rfl
theorem ite_spec {α : Type} {c : Prop} [Decidable c] {a b : Result α} {P : α → Prop} (h1 : c → a ⦃ x => P x ⦄)
    (h2 : ¬ c → b ⦃ x => P x ⦄) : (if c then a else b) ⦃ x => P x ⦄ := by split_ifs with h; exacts [h1 h, h2 h]
theorem bang_push {α : Type} [Inhabited α] (l : List α) (a : α) (x : ℕ) : (l ++ [a])[x]! = if x = l.length then a else l[x]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · simp [h2]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem n_val : ring.N.val = 16384 := by unfold ring.N; rfl
theorem base_val : ring.BASE.val = 128 := by unfold ring.BASE; rfl
theorem digits_val : engine.params.DIGITS.val = 8 := by unfold engine.params.DIGITS; rfl
theorem lanes_val : engine.params.LANES.val = 3 := by unfold engine.params.LANES; rfl
theorem limbs_val : LIMBS.val = 6 := by unfold LIMBS; rfl
theorem points_val : POINTS.val = 32 := by unfold POINTS; rfl
theorem group_val : GROUP.val = 8 := by unfold GROUP; rfl
theorem radix_val : engine.params.RADIX.val = 45 := by unfold engine.params.RADIX; rfl
theorem radix_word : (IScalar.hcast .U64 engine.params.RADIX).val = 45 := by unfold engine.params.RADIX; rfl
theorem openings_val : OPENINGS ⦃ n => n.val = 24 ⦄ := by unfold OPENINGS; exact mul_is (by rw [digits_val, lanes_val]) (by decide)
/-- A part of a slice that is written back. -/
theorem part_mut {α : Type} [Inhabited α] (s : Slice α) {a b : Usize} {d : ℕ} (hb : b.val = a.val + d) (hs : b.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨a, b⟩ s ⦃ r => r.1.val.length = d ∧
      (∀ i < d, r.1.val[i]! = s.val[a.val + i]!) ∧ ∀ (t : Slice α) (P : ℕ → α → Prop), t.val.length = d →
        (∀ i < d, P (a.val + i) t.val[i]!) → Patch s.val (r.2 t).val a.val d P ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ s (by scalar_tac) hs) ?_
  rintro ⟨u, back⟩ ⟨h1, h2, h3⟩
  have h2 : u.val.length = b.val - a.val := h2
  refine ⟨by dsimp only; omega, fun i hi => by rw [h1]; exact sliced_at (by simp; omega), fun t P ht hP => ?_⟩
  dsimp only
  rw [h3, Slice.setSlice!_val]
  exact .slice (a := a.val) ht (by omega) hP
theorem vec_part_mut {α : Type} [Inhabited α] (s : alloc.vec.Vec α) {a b : Usize} {d : ℕ} (hb : b.val = a.val + d)
    (hs : b.val ≤ s.val.length) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s ⟨a, b⟩ ⦃ r =>
      r.1.val.length = d ∧ ∀ (t : Slice α) (P : ℕ → α → Prop), t.val.length = d →
        (∀ i < d, P (a.val + i) t.val[i]!) → Patch s.val (r.2 t).val a.val d P ⦄ :=
  spec_bind (part_mut s.slice hb hs) fun ⟨_, _⟩ h => (spec_ok _).2 ⟨h.1, h.2.2⟩
theorem check_is (a : error.Abort) (b : Bool) : error.check a b = ok (if b then .Ok () else .Err a) := by
  cases b <;> simp [error.check, ct.open]
theorem bmod_val (x : ℤ) {m : ℕ} (h : m % 2 = 1) : Int.bmod x m = (x : ZMod m).valMinAbs := by
  haveI : NeZero m := ⟨by omega⟩
  have := bmod_half x h
  rw [eq_comm, ZMod.valMinAbs_spec]
  refine ⟨(ZMod.intCast_eq_intCast_iff _ _ _).2 (bmod_modEq x m).symm, ?_⟩
  rw [Set.mem_Ioc]; have := abs_lt.1 (show |Int.bmod x m| < m by omega); rw [abs] at *; omega

variable [X : Ext]
theorem joined_spec {l : Slice ring.int192.I192} {n : ℕ} {x : ℕ → ℤ} (h : Bigs l.val n x) :
    engine.openings.joined l ⦃ r => Word r ((∑ k ∈ range n, 45 ^ k * x k : ℤ) : Fp) ⦄ := by
  have hl : l.len.val = n := by simpa using h.1
  unfold engine.openings.joined joined_loop
  refine index_loop _ (fun k (s : U64) => Word s ((∑ j ∈ range k, 45 ^ j * x (n - k + j) : ℤ) : Fp)) _ _ _ _ (by simp)
    (by simpa using fp_zero) ?_ ?_
  · intro k it it' s hk e hs
    rw [hl] at hk
    simp only [joined_loop.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (fp_reduce _) fun f hf => spec_bind (fp_mul hs hf) fun g hg => ?_
    refine spec_bind (sub_is (n := n - 1) (by simp [h.1]; omega)) fun a ha => spec_bind (sub_is (n := n - 1 - k) (by omega)) fun b hb => ?_
    refine spec_bind (At.slice l (by rw [h.1]; omega)) fun y hy => spec_bind field_spec fun p hp => ?_
    refine spec_bind (of_big_spec hp y) fun w hw => spec_bind (fp_reduce w) fun u hu => ?_
    refine spec_bind (fp_add hg hu) fun s' hs' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have e1 : ((w.val : ℕ) : Fp) = (x (n - (k + 1)) : Fp) := by
      rw [← Int.cast_natCast, hw, hy, h.2 _ (by omega), hb, ZMod.intCast_mod, Nat.sub_sub, add_comm]
    rw [radix_word, e1] at hs'
    convert hs' using 1
    rw [sum_range_succ']
    push_cast
    rw [sum_mul, one_mul, add_zero]
    refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
    rw [show n - (k + 1) + (j + 1) = n - k + j by omega]; ring
  · intro it it' s e hs
    simp only [joined_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [h.1] using hs⟩
theorem test_own_spec {iv own : Slice _} {x y} (hi : Bigs iv.val 24 x) (ho : Bigs own.val 24 y)
    (small : ∀ c < 24, |x c| < 2 ^ 170 ∧ |y c| < 2 ^ 170) : test_own iv own ⦃ r => Ends (fun _ _ => True) r
      (check .OwnTerms (∀ c < 24, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (x c + y c))) ⦄ := by
  unfold test_own
  refine spec_bind openings_val fun n hn => ?_
  refine spec_bind (Pₘ := fun o => Mask o (∃ c < 24, ¬ Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (x c + y c))) ?_ fun o ho' => ?_
  · unfold test_own_loop
    refine index_loop _ (fun k (o : U64) => Mask o (∃ c < k, ¬ Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (x c + y c))) _ _ _ _ (by simp)
      (Mask.zero.congr (by simp)) ?_ ?_
    · intro c it it' o hc e h
      rw [hn] at hc
      simp only [test_own_loop.body, e, bind_tc_ok, Std.lift]
      refine spec_bind (At.slice iv (hi.1 ▸ hc)) fun a ha => spec_bind (At.slice own (ho.1 ▸ hc)) fun b hb => ?_
      refine spec_bind (big_add _ _) fun s hs => spec_bind intervals.1 fun v hv => ?_
      have := small c hc
      have le := abs_add_le (x c) (y c)
      rw [ha, hb, hi.2 c hc, ho.2 c hc, wrap_eq (by omega)] at hs
      refine spec_bind (outside_spec hv (by norm_num) s (by rw [hs]; omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, (h.or hw).congr ?_⟩
      rw [hs, Nat.exists_lt_succ_right]; norm_num
    · intro it it' o e h
      simp only [test_own_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
  · simp only [core.hint.black_box, ct.open, bind_tc_ok, check_is, check, decide_eq_true_eq, ho'.eq_zero]
    refine (spec_ok _).2 ?_
    push_neg
    split_ifs <;> trivial
theorem Bigs.set {l : List ring.int192.I192} {n i : ℕ} {x y : ℕ → ℤ} (h : Bigs l n x) (hi : i < n) {a} (ha : big a = y i)
    (e : ∀ j < n, j ≠ i → x j = y j) : Bigs (l.set i a) n y :=
  ⟨by simp [h.1], fun j hj => by
    rw [set_get _ _ _ (h.1 ▸ hi)]; split_ifs with c
    exacts [c ▸ ha, (h.2 j hj).trans (e j hj c)]⟩
theorem masks_sum {iv lm : alloc.vec.Vec ring.int192.I192} {x y : ℕ → ℤ} (hi : Bigs iv.val 24 x) (hl : Bigs lm.val 24 y)
    (small : ∀ c, |x c + y c| < 2 ^ 160) {n : Usize} (hn : n.val = 24) :
    masks_loop0 ⟨0#usize, n⟩ iv lm ⦃ r => Bigs r.val 24 fun c => x c + y c ⦄ := by
  unfold masks_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec _) => Bigs r.val 24 fun c => if c < k then x c + y c else y c) _ _ _ _ (by simp)
    (by simpa using hl) ?_ ?_
  · intro c it it' r hc e h
    rw [hn] at hc
    simp only [masks_loop0.body, e, bind_tc_ok, secret_deref, deref_mut_eq]
    refine spec_bind (At.vec r (h.1 ▸ hc)) fun a ha => spec_bind (At.vec iv (hi.1 ▸ hc)) fun b hb => spec_bind (big_add _ _) fun s hs => ?_
    rw [ha, hb, (h.2 c hc).trans (if_neg (lt_irrefl _)), hi.2 c hc, add_comm, wrap_eq ((small c).trans (by norm_num))] at hs
    refine spec_bind (At.vec_cell r (h.1 ▸ hc)) fun ⟨_, back⟩ hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hb.2]
    exact Bigs.set h hc (hs.trans (if_pos (by omega)).symm) fun j _ c => if_congr (by omega) rfl rfl
  · intro it it' r e h
    simp only [masks_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, fun c hc => (h.2 c hc).trans (if_pos (by omega))⟩
/-- The first value of each lane moves so that the lane joins to 0. -/
def movedAt (x : ℕ → ℤ) (c : ℕ) : ℤ := x c + if c % 8 = 0 then (0 - ((∑ k ∈ range 8, 45 ^ k * x (c + k) : ℤ) : Fp)).valMinAbs else 0
theorem masks_move {lm : alloc.vec.Vec ring.int192.I192} {x : ℕ → ℤ} (h1 : Bigs lm.val 24 x) (small : ∀ c, |x c| < 2 ^ 160) :
    masks_loop1 ⟨0#usize, engine.params.LANES⟩ lm ⦃ r => Bigs r.val 24 (movedAt x) ⦄ := by
  unfold masks_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec _) => Bigs r.val 24 fun c => if c < 8 * k then movedAt x c else x c) _ _ _ _ (by simp)
    (by simpa using h1) ?_ ?_
  · intro l it it' r hl e h
    rw [lanes_val] at hl
    have now (k : ℕ) (hk : k < 8) : big r.val[8 * l.val + k]! = x (8 * l + k) := (h.2 _ (by omega)).trans (if_neg (by omega))
    simp only [masks_loop1.body, e, bind_tc_ok, secret_deref, deref_mut_eq]
    refine spec_bind (mul_is (n := 8 * l) (by rw [digits_val]) (by omega)) fun a ha => ?_
    refine spec_bind (At.vec r (by rw [h.1]; omega)) fun b hb => spec_bind (add_is (n := 8 * l + 1) (by rw [ha]; rfl) (by omega)) fun a1 h1 => ?_
    refine spec_bind (At.part r.slice (by omega) (by have := h.1; change _ ≤ r.val.length; omega)) fun s hs => ?_
    refine spec_bind (joined_spec (n := 1) (x := fun k => x (8 * l + k))
      ⟨by omega, fun k hk => by rw [hs.2.1 k (by omega), ha]; exact now k (by omega)⟩) fun f hf => ?_
    refine spec_bind (add_is (n := 8 * l + 8) (by rw [ha, digits_val]) (by omega)) fun a2 h2 => ?_
    refine spec_bind (At.part r.slice (by omega) (by have := h.1; change _ ≤ r.val.length; omega)) fun s' hs' => ?_
    refine spec_bind (joined_spec (n := 8) (x := fun k => x (8 * l + k))
      ⟨by omega, fun k hk => by rw [hs'.2.1 k (by omega), ha]; exact now k hk⟩) fun f' hf' => ?_
    have hb' : big b = x (8 * l) := by rw [hb, ha]; exact now 0 (by decide)
    refine spec_bind (fp_sub hf hf') fun g hg => spec_bind (near_spec b (by rw [hb']; exact (small _).trans (by norm_num)) hg) fun w hw => ?_
    refine spec_bind (At.vec_cell r (by rw [h.1]; omega)) fun ⟨_, back⟩ hk => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hk.2, ha]
    refine Bigs.set h (by omega) ?_ fun j _ c => ?_
    · refine .trans ?_ (if_pos (by omega)).symm
      rw [hw, hb', movedAt, if_pos (by omega), sum_range_one, pow_zero, one_mul, add_zero, sub_right_comm, sub_self]
    · by_cases q : j < 8 * l.val
      · rw [if_pos q, if_pos (by omega)]
      · rw [if_neg q]; split_ifs
        · rw [movedAt, if_neg (by omega), add_zero]
        · rfl
  · intro it it' r e h
    simp only [masks_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, fun c hc => (h.2 c hc).trans (if_pos (by rw [lanes_val]; omega))⟩
omit X in
theorem moved_eq (x y : ℕ → ℤ) {c : ℕ} (hc : c < 24) : movedAt (fun c => x c + y c) c = nth (nth (fun l : Fin 3 =>
    moved ((fun k : Fin 8 => x (8 * l + k)) + fun k : Fin 8 => y (8 * l + k)) 0) (c / 8)) (c % 8) := by
  rw [nth, dif_pos (show c % 8 < 8 by omega), nth, dif_pos (show c / 8 < 3 by omega), moved, movedAt]
  simp only [Pi.add_apply, Nat.div_add_mod, Fin.ext_iff, Fin.val_zero]
  refine congrArg _ (if_ctx_congr Iff.rfl (fun q => ?_) fun _ => rfl)
  rw [Fin.sum_univ_eq_sum_range (fun k => (45 : Fp) ^ k * ((x (8 * (c / 8) + k) + y (8 * (c / 8) + k) : ℤ) : Fp)),
    show 8 * (c / 8) = c by omega]
  push_cast; rfl
theorem masks_spec {H : Calls} (hH : Serves H) (d : engine.sample.Draws) : masks d ⦃ r => let dk := bytes d.val
    let cu (l : Fin 3) (k : Fin 8) := Engine.interval H dk (9 * 2 ^ 152) "lane-interval" 0 (8 * l + k)
    let ga (l : Fin 3) (k : Fin 8) := chain H dk 51 0 "lane" 0 (8 * l + k)
    Bigs r.1.val 24 (fun c => nth (nth cu (c / 8)) (c % 8)) ∧
      Bigs r.2.val 24 fun c => nth (nth (fun l => moved (cu l + ga l) 0) (c / 8)) (c % 8) ⦄ := by
  unfold masks
  refine spec_bind intervals.1 fun v hv => spec_bind openings_val fun n hn => ?_
  refine spec_bind (interval_spec hH (s := "lane-interval") (by rw [toStr_bytes _ (by decide)]; decide) 0#usize n (by simp) (by omega) hv
    (.inl rfl)) fun iv ⟨hi, hi'⟩ => spec_bind chains.2.2.1 fun c hc => spec_bind openings_val fun n' hn' => ?_
  refine spec_bind (big_spec hH (s := "lane") (by rw [toStr_bytes _ (by decide)]; decide) 0#usize n' (by simp) (by omega) hc) fun lm hl => ?_
  refine spec_bind openings_val fun n'' hn'' => ?_
  rw [hn] at hi; rw [hn'] at hl
  have b (c : ℕ) := chain_le H (bytes d.val) 51 0 "lane" (0#usize).val c
  have t : (top 51 0 : ℤ) < 2 ^ 147 := by exact_mod_cast tops.2.2.1
  have small (c : ℕ) := (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt (hi' c) ((b c).trans_lt t)).trans
    (show _ < (2 : ℤ) ^ 160 by norm_num))
  refine spec_bind (masks_sum hi hl small hn'') fun lm1 h1 => spec_bind (masks_move h1 small) fun lm2 h2 =>
    (spec_ok _).2 ⟨⟨hi.1, fun c hc => (hi.2 c hc).trans ?_⟩, h2.1, fun c hc => (h2.2 c hc).trans (moved_eq _ _ hc)⟩
  dsimp only
  rw [nth, dif_pos (show c % 8 < 8 by omega), nth, dif_pos (show c / 8 < 3 by omega), Nat.div_add_mod]; rfl
end Refine.MoulinUnaided.Engine.Op
