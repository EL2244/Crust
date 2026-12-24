import Refine.MoulinUnaided.Proof.Engine.Draws
import Refine.MoulinUnaided.Proof.CoreScan
/-! # Chains of Gaussian draws: their weights, and the sums that hold their values -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii word)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.sample hiding weights

open _root_.Moulin.Sampler (weights)
/-! ## The values -/
theorem gauss_le (s K f t) : |gauss s K f t| ≤ K := by
  have le (p : ℕ → Prop) [DecidablePred p] : (#{k ∈ Icc 1 K | p k} : ℤ) ≤ K := by
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  unfold gauss
  dsimp only
  split_ifs <;> simp only [abs_neg, Nat.abs_cast] <;> exact le _
theorem small_le (H dk s k i) : |Engine.small H dk s k i| ≤ 48 := gauss_le ..
/-- Weight number t, and the draw that meets it in value i, plus 256. -/
def weight (n last t : ℕ) : ℕ := (weights n last).getD t 0
def biased (f : ℕ → Stream) (j t : ℕ) : ℕ := (gauss 13.2 155 (f j) t + 256).toNat
theorem biased_eq (f j t) : (biased f j t : ℤ) = gauss 13.2 155 (f j) t + 256 ∧ biased f j t < 512 := by
  have := abs_le.1 (gauss_le 13.2 155 (f j) t); unfold biased; push_cast at this; omega
theorem sum_getD (l : List ℕ) (g : ℕ → ℤ) : ∑ t : Fin l.length, l[t] * g t = ∑ t ∈ range l.length, (l.getD t 0 : ℤ) * g t := by
  rw [sum_range]; exact sum_congr rfl fun t _ => by simp
theorem weights_sum (n last : ℕ) : ((weights n last).sum : ℤ) = ∑ t ∈ range (weights n last).length, (weight n last t : ℤ) := by
  have := sum_getD (weights n last) fun _ => 1
  simp only [mul_one] at this
  unfold weight
  rw [← this, ← Nat.cast_sum, ← Fin.sum_univ_getElem]; rfl
theorem chain_le (H dk n last s k i) : |chain H dk n last s k i| ≤ top n last := by
  rw [chain, sum_getD _ fun t => gauss 13.2 155 _ (_ * _ + t), top, Nat.cast_mul, weights_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [abs_mul, Nat.abs_cast, mul_comm]
  exact mul_le_mul_of_nonneg_right (gauss_le ..) (Int.natCast_nonneg _)
theorem weights_length (n last : ℕ) : (weights n last).length = n + if last = 0 then 0 else 1 := by
  unfold weights; split_ifs <;> simp
theorem weight_eq {n last t : ℕ} (h : t < (weights n last).length) : weight n last t = if t < n then Moulin.Sampler.w (t + 1) else last := by
  rw [weights_length] at h
  unfold weight weights
  split_ifs with c1 c2 c2 <;> simp only [c1, if_true, if_false] at h
  · simp [c2, Nat.add_comm]
  · omega
  · rw [List.getD_append _ _ _ _ (by simpa)]; simp [c2, Nat.add_comm]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]; simp [show t = n by omega]
theorem weight_le (n last t : ℕ) : weight n last t ≤ (weights n last).sum := by
  by_cases h : t < (weights n last).length
  · exact List.le_sum_of_mem (by rw [weight, List.getD_eq_getElem _ _ h]; exact List.getElem_mem _)
  · rw [weight, List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
theorem sum_eq (n last : ℕ) : (weights n last).sum = last + ∑ i ∈ range n, Moulin.Sampler.w (i + 1) := by
  unfold weights
  rw [List.sum_append, List.range'_eq_map_range, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.add_comm]
  congr 1
  · split_ifs with c <;> simp [c]
  · exact sum_congr rfl fun i _ => by simp [Nat.add_comm]
theorem weights_part_lt {n : ℕ} (hn : n ≤ 51) : ∑ i ∈ range n, Moulin.Sampler.w (i + 1) < 2 ^ 146 :=
  (sum_le_card_nsmul _ _ (2 ^ 140) fun i hi => (weight_facts i (by have := mem_range.1 hi; omega)).2.le).trans_lt (by
    rw [card_range, smul_eq_mul]; omega)
/-- Piece l of x, and sum l of value i. -/
def piece32 (x l : ℕ) : ℕ := x / 2 ^ (32 * l) % 2 ^ 32
def partial' (n last : ℕ) (f : ℕ → Stream) (first j l k : ℕ) : ℕ :=
  ∑ t ∈ range k, biased f j ((weights n last).length * first + t) * piece32 (weight n last t) l
def acc (n last : ℕ) (f : ℕ → Stream) (l i : ℕ) : ℕ := partial' n last f (i / 4) (i % 4) l (weights n last).length
theorem pieces_sum (x : ℕ) : ∀ L, ∑ l ∈ range L, 2 ^ (32 * l) * piece32 x l = x % 2 ^ (32 * L)
  | 0 => by simp [Nat.mod_one]
  | L + 1 => by rw [sum_range_succ, pieces_sum x L, Nat.mul_succ, pow_add, Nat.mod_mul]; rfl
theorem partial_le (n last f first j l k) : partial' n last f first j l k ≤ k * 2 ^ 41 :=
  (sum_le_card_nsmul _ _ (2 ^ 41) fun t _ => (Nat.mul_le_mul (biased_eq ..).2.le (Nat.mod_lt _ (by decide)).le).trans (by decide)).trans
    (by simp)
theorem acc_lt {n last : ℕ} (hn : n ≤ 51) (f l i) : acc n last f l i < 2 ^ 47 := by
  have := partial_le n last f (i / 4) (i % 4) l (weights n last).length
  have len := weights_length n last
  unfold acc; split_ifs at len <;> omega
/-- The sums give the value of the chain. -/
theorem chain_eq {H dk n last s k L} (fit : ∀ t < (weights n last).length, weight n last t < 2 ^ (32 * L)) {f : ℕ → Stream}
    (hf : ∀ j < 4, f j = stream H dk s (4 * k + j)) (i : ℕ) :
    chain H dk n last s k i = ∑ l ∈ range L, 2 ^ (32 * l) * (acc n last f l i : ℤ) - 256 * (weights n last).sum := by
  rw [chain, sum_getD _ fun t => gauss 13.2 155 _ (_ * _ + t), weights_sum, ← hf _ (Nat.mod_lt _ (by decide))]
  simp only [acc, partial', Nat.cast_sum, mul_sum, Nat.cast_mul]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  have e := congrArg (Nat.cast : ℕ → ℤ) ((pieces_sum (weight n last t) L).trans (Nat.mod_eq_of_lt (fit t (mem_range.1 ht))))
  push_cast at e
  simp only [mul_left_comm ((2 : ℤ) ^ _), ← mul_sum, e, (biased_eq ..).1]
  unfold weight
  ring

/-! ## Vectors that a loop writes place by place -/
/-- The first b of N places meet P, and the others meet Q. -/
def Written {α : Type} [Inhabited α] (P : ℕ → α → Prop) (Q : α → Prop) (N b : ℕ) (l : List α) : Prop :=
  l.length = N ∧ ∀ x < N, if x < b then P x l[x]! else Q l[x]!
section Written
variable {α : Type} [Inhabited α] {P : ℕ → α → Prop} {Q : α → Prop} {N b : ℕ} {l : List α}
theorem Written.start {a : α} (h : l = List.replicate N a) (ha : Q a) : Written P Q N 0 l :=
  ⟨by simp [h], fun x hx => by rw [if_neg (Nat.not_lt_zero _), h, getElem!_pos _ x (by simpa)]; simpa⟩
theorem Written.set (h : Written P Q N b l) {w : α} (hw : P b w) : Written P Q N (b + 1) (l.set b w) := by
  refine ⟨by simp [h.1], fun x hx => ?_⟩
  have := h.2 x hx
  rw [getElem!_pos _ x (by simpa [h.1]), List.getElem_set, ← getElem!_pos l x (h.1 ▸ hx)]
  by_cases e : b = x
  · subst e; simpa
  · rw [if_neg e]; split_ifs at this ⊢ <;> first | assumption | omega
theorem Written.all (h : Written P Q N N l) : ∀ x < N, P x l[x]! := fun x hx => by simpa [hx] using h.2 x hx
theorem put_vec {α : Type} (v : alloc.vec.Vec α) {i : Usize} (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ y => ∀ w, (y.2 w).val = v.val.set i.val w ⦄ := by
  step as ⟨x, _, hb, w⟩
  simp [hb]
theorem put_usize {α : Type} (v : alloc.vec.Vec α) {i : Usize} (hi : i.val < v.val.length) :
    v.index_mut_usize i ⦃ y => ∀ w, (y.2 w).val = v.val.set i.val w ⦄ := by simpa using put_vec v hi
theorem get_usize (v : alloc.vec.Vec α) {i : Usize} (hi : i.val < v.val.length) : v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ :=
  spec_mono (alloc.vec.Vec.index_usize_spec v i hi) fun _ e => by rw [e, getElem!_pos]
theorem array_get {N : Usize} (v : Array α N) {i : Usize} (hi : i.val < N.val) : Array.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec v i (by simpa using hi)) fun _ e => by rw [e, getElem!_pos]
end Written

theorem cast_small {l : Usize} (h : l.val < 2 ^ 32) : (UScalar.cast .U32 l).val = l.val := by scalar_tac

/-! ## Weights -/
variable {c : engine.params.Chain} {n last : ℕ} (hc : ChainIs c n last)
include hc
theorem sum_lt : (weights n last).sum < 2 ^ 147 := by have := weights_part_lt hc.2.2.2.1; have := hc.2.2.2.2; rw [sum_eq]; omega
theorem chain_sum : Chain.sum c ⦃ r => Ring.big r = (weights n last).sum ⦄ := by
  obtain ⟨e1, e2, -, most, small⟩ := hc
  unfold Chain.sum Chain.sum_loop
  refine loop.spec_decr_nat (fun x => n - x.2.val) (fun x => x.2.val ≤ n ∧
    Ring.big x.1 = (last + ∑ i ∈ range x.2.val, Moulin.Sampler.w (i + 1) : ℕ)) _ _ _ ?_ ⟨Nat.zero_le _, by simpa using e2⟩
  rintro ⟨s, i⟩ ⟨hi, hs⟩
  simp only at hi hs
  simp only [Chain.sum_loop.body]
  split
  · rename_i lt
    have lt : i.val < n := by scalar_tac
    refine spec_bind weights_spec fun a ha => spec_bind (array_get a (by show _ < 51; omega)) ?_; rintro _ rfl
    refine spec_bind (big_add _ _) fun s' hs' => ?_
    step as ⟨j, hj⟩
    have := weights_part_lt (n := i.val + 1) (by omega)
    refine ⟨by omega, ?_, by omega⟩
    rw [hs', hs, ha i (by omega), hj, sum_range_succ, ← Nat.add_assoc, ← Nat.cast_add]
    rw [sum_range_succ] at this
    exact wrap_nat (by omega)
  · exact spec.ret (show Ring.big s = _ by rw [hs, sum_eq, show i.val = n by scalar_tac])
theorem chain_bias : Chain.bias c ⦃ r => Ring.big r = 256 * (weights n last).sum ⦄ := by
  have := sum_lt hc
  refine spec_bind (chain_sum hc) fun s hs => spec_mono (mul_u64_spec _ _) fun r hr => ?_
  rw [hr, hs, show moulin_core.gauss.scan.BIAS.val = 256 by unfold moulin_core.gauss.scan.BIAS; rfl, ← Nat.cast_mul, wrap_nat (by omega)]
  push_cast; ring
theorem top_bits : (do let i ← Chain.top c; ring.int192.I192.bits i) ⦃ r => r.val = Nat.size (top n last) ⦄ := by
  have := sum_lt hc
  refine spec_bind (Pₘ := fun r => Ring.big r = top n last) ?_ fun r hr => spec_mono (bits_spec r (by omega)) fun _ e => by simpa [hr] using e
  refine spec_bind (chain_sum hc) fun s hs => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (mul_u64_spec _ _) fun r hr => ?_
  rw [hr, hs, cast64 (by simp), show (Slice.len moulin_core.gauss.tables.WIDE.to_slice).val = 155 by simp, ← Nat.cast_mul,
    wrap_nat (by omega), top, Nat.mul_comm]
theorem pieces_spec {L : Usize} (hL : L.val ≤ 5) (fit : ∀ t < (weights n last).length, weight n last t < 2 ^ (32 * L.val)) :
    Chain.pieces L c ⦃ r => r.val.length = (weights n last).length ∧
      ∀ t < (weights n last).length, ∀ l < L.val, ((r.val[t]!).val[l]!).val = piece32 (weight n last t) l ⦄ := by
  obtain ⟨e1, e2, -, most, small⟩ := hc
  have len := weights_length n last
  unfold Chain.pieces Chain.pieces_loop0
  refine spec_bind (bits_spec _ (by omega)) fun b hb => ?_
  rw [e2, Int.toNat_natCast] at hb
  have one : (UScalar.cast_fromBool .Usize (decide (b > 0#u32))).val = if last = 0 then 0 else 1 := by
    by_cases z : last = 0
    · rw [if_pos z, decide_eq_false (by subst z; simp at hb; scalar_tac)]; simp
    · have := Nat.size_pos.2 (Nat.pos_of_ne_zero z)
      rw [if_neg z, decide_eq_true (by scalar_tac)]; simp
  simp only [Std.lift, bind_tc_ok]
  have few : (weights n last).length ≤ 52 := by split_ifs at len <;> omega
  step as ⟨count, hcount⟩
  have hcount : count.val = (weights n last).length := by omega
  refine index_loop _ (fun k (r : alloc.vec.Vec (Array U64 L)) => r.val.length = k ∧
    ∀ t < k, ∀ l < L.val, ((r.val[t]!).val[l]!).val = piece32 (weight n last t) l) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
  · rintro k it it' out hk e ⟨lo, ho⟩
    rw [hcount] at hk
    simp only [Chain.pieces_loop0.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (Pₘ := fun w => Ring.big w = weight n last k) ?_ fun w hw => ?_
    · rw [weight_eq hk]
      split
      · rename_i lt
        have lt : k.val < n := e1 ▸ lt
        refine spec_bind weights_spec fun a ha => spec_mono (array_get a (by show _ < 51; omega)) fun _ e => ?_
        rw [e, ha k (by omega), if_pos lt]
      · rename_i ge
        exact spec.ret (by rw [e2, if_neg (by rw [← e1]; exact ge)])
    refine spec_bind (bits_spec _ (hw ▸ Int.natCast_nonneg _)) fun b hb => ?_
    rw [hw, Int.toNat_natCast] at hb
    have := Nat.size_le.2 (fit k hk)
    have cb : (UScalar.cast .Usize b).val = b.val := by scalar_tac
    step as ⟨m, hm⟩
    simp only [massert, show UScalar.cast .Usize b ≤ m by scalar_tac, if_true, bind_tc_ok]
    refine spec_bind (fill_loop _ (fun l (x : U64) => x.val = piece32 (weight n last k) l) 0#usize L _ (by simp) le_rfl
      (fun l it it' x _ hl e _ _ => ?_) fun it it' x e => by simp only [Chain.pieces_loop0_loop0.body, e, bind_tc_ok]; exact spec.ret rfl)
      fun p hp => ?_
    · simp only [Chain.pieces_loop0_loop0.body, e, bind_tc_ok, Std.lift]
      have cl : (UScalar.cast .U32 l).val = l.val := by scalar_tac
      step as ⟨s, hs⟩
      refine spec_bind (shr_spec _ s (by omega)) fun y hy => spec_bind (array_get y (by decide)) ?_; rintro _ rfl
      step as ⟨a, ha⟩
      refine ⟨_, ?_, by rw [ha]⟩
      have e := big_word y
      rw [hy, hw, hs, cl] at e
      rw [Scalar.and_low (k := 32) rfl, piece32]
      have e : (y.val[0]!).val = weight n last k / 2 ^ (32 * l.val) % 2 ^ 64 := by exact_mod_cast e
      show (y.val[0]!).val % 2 ^ 32 = _
      rw [e, Nat.mod_mod_of_dvd _ (by decide)]
    step as ⟨out', eo⟩
    refine ⟨_, rfl, by simp [eo, lo], fun t ht l hl => ?_⟩
    by_cases c : t = k.val
    · rw [eo, c, show (out.val ++ [p])[k.val]! = p by rw [← lo]; simp]; exact hp.1 l (by simp) hl
    · rw [eo, show (out.val ++ [p])[t]! = out.val[t]! by simp [List.getElem?_append_left (show t < out.val.length by omega)]]
      exact ho t (by omega) l hl
  · rintro it it' out e h
    simp only [Chain.pieces_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, hcount ▸ h⟩
end Refine.MoulinUnaided.Engine
