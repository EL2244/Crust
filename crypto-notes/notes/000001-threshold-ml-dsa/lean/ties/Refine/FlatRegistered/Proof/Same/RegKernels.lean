-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.E
import Refine.FlatRegistered.Proof.Same.RegPoint
import Refine.Flat203.Proof.Math.Shifts
import Rust.FlatVerifyRegistered.Funs.RegisteredRounds
/-! # The small sums and products of the registered form -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Refine.Flat Refine.Flat203.Shifts aggregate_flat_verify_registered
open Aggregate.Flat (eqR cat)
open Aggregate.Registered (pointQ pointP onShift)

section Lists
variable {T β : Type} [Inhabited T] {I : T → β → Prop} {n m : ℕ} {p q : ℕ → β}
theorem at_slice {v : Slice T} (h : Pt I v.val n p) (i : Usize) (hi : i.val < n) : v.index_usize i ⦃ x => I x (p i.val) ⦄ := by
  have hl : i.val < v.val.length := h.1.symm ▸ hi
  step as ⟨x, hx⟩
  exact hx ▸ h.get hl
theorem at_vec {v : alloc.vec.Vec T} (h : Pt I v.val n p) (i : Usize) (hi : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => I x (p i.val) ⦄ := by
  have hl : i.val < v.val.length := h.1.symm ▸ hi
  step as ⟨x, hx⟩
  exact hx ▸ h.get hl
theorem at_array {N : Usize} {v : Array T N} (h : Pt I v.val n p) (i : Usize) (hi : i.val < n) :
    v.index_usize i ⦃ x => I x (p i.val) ⦄ := by
  have hl : i.val < v.val.length := h.1.symm ▸ hi
  step as ⟨x, hx⟩
  exact hx ▸ h.get hl
theorem kernel_to {v : alloc.vec.Vec T} (h : Pt I v.val n p) (a : Usize) (ha : a.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v { «end» := a } ⦃ s => Pt I s.val a.val p ⦄ := by
  have := h.1
  step as ⟨s, hs⟩
  rw [hs]; simpa [List.slice] using h.take ha
theorem kernel_from {v : alloc.vec.Vec T} (h : Pt I v.val n p) (a : Usize) (ha : a.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v { start := a } ⦃ s =>
      Pt I s.val (n - a.val) fun i => p (a.val + i) ⦄ := by
  have := h.1
  step as ⟨s, hs⟩
  rw [hs]; exact h.drop a.val
theorem pt_joined (c : core.marker.Copy T) (hc : ∀ x, c.cloneInst.clone x = ok x) {a b : Slice T} (ha : Pt I a.val n p)
    (hb : Pt I b.val m q) (h : n + m ≤ 2 ^ 16) : joined c a b ⦃ r => Pt I r.val (n + m) (cat n p q) ⦄ :=
  WP.spec_mono (joined_spec c hc a b (by have := ha.1; have := hb.1; have := usize_big; simp only [Slice.length]; omega))
    fun _ hr => hr ▸ ha.append hb
theorem pt_push {v : alloc.vec.Vec T} {x : T} (h : Pt I v.val n p) (hx : I x (p n)) (hn : n < 2 ^ 31) :
    v.push x ⦃ r => Pt I r.val (n + 1) p ⦄ := by
  have := h.1
  have := usize_big
  step as ⟨r, hr⟩
  rw [hr]; simpa using h.push hx
theorem row_point_spec (c : core.marker.Copy T) (hc : ∀ x, c.cloneInst.clone x = ok x) {x : link.Point T}
    (hs : Pt I x.slot.val n p) (hu : Pt I x.coefficient.val 8 q) (h2 : 2 ≤ n) (hn : n ≤ 64) :
    registered.rounds.row_point c x ⦃ r => Pt I r.val (n + 2) (cat 4 (fun k => q (4 + k)) p) ⦄ := by
  unfold registered.rounds.row_point
  have := hs.1
  refine WP.spec_bind (kernel_from hu 4#usize (by decide)) fun s h1 => ?_
  step as ⟨i, hi⟩
  refine WP.spec_bind (kernel_to hs i (by scalar_tac)) fun t h2 => ?_
  have e : n + 2 = 4 + i.val := by scalar_tac
  exact e ▸ pt_joined c hc h1 h2 (by omega)
end Lists

section Rings
variable {T R : Type} [Inhabited T] [CommRing R] {I : T → R → Prop} {add : core.ops.arith.Add T T T}
  {sub : core.ops.arith.Sub T T T} {mul : core.ops.arith.Mul T T T}
/-- The three operations follow those of R. -/
structure Follows (I : T → R → Prop) (add : core.ops.arith.Add T T T) (sub : core.ops.arith.Sub T T T)
    (mul : core.ops.arith.Mul T T T) : Prop where
  add : ∀ {a b x y}, I a x → I b y → add.add a b ⦃ r => I r (x + y) ⦄
  sub : ∀ {a b x y}, I a x → I b y → sub.sub a b ⦃ r => I r (x - y) ⦄
  mul : ∀ {a b x y}, I a x → I b y → mul.mul a b ⦃ r => I r (x * y) ⦄
omit [Inhabited T] in
theorem after_queries_spec (o : Follows I add sub mul) (c : core.marker.Copy T) {a : T} {x : R} (ha : I a x) (n : Usize) :
    registered.rounds.after_queries c mul a n ⦃ r => I r (x ^ (n.val + 1)) ⦄ := by
  unfold registered.rounds.after_queries registered.rounds.after_queries_loop
  refine index_loop _ (fun k t => I t (x ^ (k + 1))) _ _ _ _ (by simp) (by simpa using ha) ?_ ?_
  · intro i it it' t hi e h
    simp only [registered.rounds.after_queries_loop.body, e, bind_tc_ok]
    exact WP.spec_bind (o.mul h ha) fun r hr => (WP.spec_ok _).2 ⟨_, rfl, by rwa [pow_succ]⟩
  · intro it it' t e h
    simp only [registered.rounds.after_queries_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, h⟩
theorem at_records_spec (o : Follows I add sub mul) (c : core.marker.Copy T) {one : T} (h1 : I one 1) {m : ℕ} {a z : ℕ → R}
    {row v : Slice T} (hr : Pt I row.val m a) (hv : Pt I v.val (4 + m) z) (hm : m ≤ 64) :
    registered.rounds.at_records c add sub mul one row v ⦃ r =>
      I r (∑ y ∈ range (2 ^ m), eqR m a y * eqR (4 + m) z (16 * y)) ⦄ := by
  unfold registered.rounds.at_records registered.rounds.at_records_loop
  rw [records_eq]
  refine WP.spec_bind (at_slice hv 0#usize (by simp)) fun _ a0 => WP.spec_bind (o.sub h1 a0) fun _ b0 => ?_
  refine WP.spec_bind (at_slice hv 1#usize (by simp; omega)) fun _ a1 => WP.spec_bind (o.sub h1 a1) fun _ b1 => ?_
  refine WP.spec_bind (o.mul b0 b1) fun _ c1 => ?_
  refine WP.spec_bind (at_slice hv 2#usize (by simp; omega)) fun _ a2 => WP.spec_bind (o.sub h1 a2) fun _ b2 => ?_
  refine WP.spec_bind (o.mul c1 b2) fun _ c2 => ?_
  refine WP.spec_bind (at_slice hv 3#usize (by simp; omega)) fun _ a3 => WP.spec_bind (o.sub h1 a3) fun _ b3 => ?_
  refine WP.spec_bind (o.mul c2 b3) fun _ c3 => ?_
  refine range_loop _ m (fun k t => I t ((1 - z 0) * (1 - z 1) * (1 - z 2) * (1 - z 3) *
    ∏ j ∈ range k, ((1 - a j) * (1 - z (4 + j)) + a j * z (4 + j)))) _ _ _ (by simpa using hr.1) (by simp) (by simpa using c3) ?_ ?_
  · intro i it it' t hi e h
    simp only [registered.rounds.at_records_loop.body, e, bind_tc_ok]
    have c4 : registered.rounds.LOG_RECORD_WORDS.val = 4 := by simp [registered.rounds.LOG_RECORD_WORDS]
    refine WP.spec_bind (at_slice hr i hi) fun _ d1 => ?_
    step as ⟨j, hj⟩
    refine WP.spec_bind (at_slice hv j (by omega)) fun _ d2 => ?_
    rw [hj, c4] at d2
    refine WP.spec_bind (o.sub h1 d1) fun _ e1 => WP.spec_bind (o.sub h1 d2) fun _ e2 => WP.spec_bind (o.mul e1 e2) fun _ e3 => ?_
    refine WP.spec_bind (o.mul d1 d2) fun _ e4 => WP.spec_bind (o.add e3 e4) fun _ e5 => WP.spec_bind (o.mul h e5) fun _ e6 => ?_
    exact (WP.spec_ok _).2 ⟨_, rfl, by rwa [prod_range_succ, ← mul_assoc]⟩
  · intro it t e h
    simp only [registered.rounds.at_records_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, h⟩
end Rings
theorem follows_F : Follows IsF fq.F.Insts.CoreOpsArithAddFF fq.F.Insts.CoreOpsArithSubFF fq.F.Insts.CoreOpsArithMulFF :=
  ⟨fq_add_spec, fq_sub_spec, fq_mul_spec⟩
theorem follows_G :
    Follows IsG fp.Fp.Insts.CoreOpsArithAddFpFp fp.Fp.Insts.CoreOpsArithSubFpFp fp.Fp.Insts.CoreOpsArithMulFpFp :=
  ⟨fp_add_spec, fp_sub_spec, fp_mul_spec⟩

theorem bit_of (s k : Usize) (hk : k.val < 32) {β : Type} (f : Usize → Result β) (post : β → Prop)
    (h : ∀ b : Usize, (b = 1#usize ↔ s.val.testBit k.val) → f b ⦃ post ⦄) :
    (do let i ← s >>> k; let b ← lift (i &&& 1#usize); f b) ⦃ post ⦄ := by
  have : k.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨i, hi⟩
  step as ⟨b, hb⟩
  refine h b ?_
  have e : b.val = i.val % 2 := by rw [hb]; exact Scalar.and_low (k := 1) rfl
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← hi, ← e]
  exact ⟨fun h => by simp [h], fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
theorem above (s : Usize) {T : Type} (v : Slice T) (hn : v.length < 32) :
    (s >>> v.len : Result Usize) ⦃ r => (r != 0#usize) = true ↔ 2 ^ v.length ≤ s.val ⦄ := by
  have : v.len.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> scalar_tac
  step as ⟨i, hi⟩
  rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, hi, Nat.shiftRight_eq_div_pow]
  simp [Nat.div_eq_zero_iff]

variable {n : ℕ}
theorem index_eq_at_spec {p : ℕ → Fp} (v : Slice fp.Fp) (hv : Pt IsG v.val n p) (hn : n < 32) (j : Usize) (hj : j.val < 2 ^ n) :
    registered.indices.eq_at v j ⦃ r => IsG r (eqR n p j.val) ⦄ := by
  unfold registered.indices.eq_at registered.indices.eq_at_loop
  have hl : v.length = n := hv.1
  refine WP.spec_bind (above j v (by omega)) fun i hi => ?_
  rw [if_neg (by rw [hi, hl]; omega)]
  refine WP.spec_bind fp_ONE_spec fun one h1 => ?_
  refine range_loop _ n (fun k t => IsG t (eqR k p j.val)) _ _ _ (by simpa using hl) (by simp) h1 ?_ ?_
  · intro k it it' t hk e h
    simp only [registered.indices.eq_at_loop.body, e, bind_tc_ok]
    refine bit_of j k (by omega) _ _ fun b hb => ?_
    refine WP.spec_bind (Pₘ := fun f => IsG f (if j.val.testBit k.val then p k.val else 1 - p k.val)) ?_ fun f hf =>
      WP.spec_bind (fp_mul_spec h hf) fun _ hr => (WP.spec_ok _).2 ⟨_, rfl, by rwa [eqR, prod_range_succ]⟩
    split
    · rw [if_pos (hb.1 ‹_›)]; exact at_slice hv k hk
    · rw [if_neg (mt hb.2 ‹_›)]
      exact WP.spec_bind (at_slice hv k hk) fun _ a => WP.spec_bind fp_ONE_spec fun _ b => fp_sub_spec b a
  · intro it t e h
    simp only [registered.indices.eq_at_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, h⟩
theorem below_spec {p : ℕ → Fq} (v : Slice fq.F) (hv : Pt IsF v.val n p) (hn : n < 32) (s : Usize) (hs : s.val ≤ 2 ^ n) :
    registered.indices.below v s ⦃ r => IsF r (∑ j ∈ range s.val, eqR n p j) ⦄ := by
  unfold registered.indices.below registered.indices.below_loop
  have hl : v.length = n := hv.1
  refine WP.spec_bind (above s v (by omega)) fun i hi => ?_
  rw [hl] at hi
  split
  · rw [le_antisymm hs (hi.1 ‹_›), sum_eqR]; exact fq_ONE_spec
  have hlt : s.val < 2 ^ n := not_le.1 (mt hi.2 ‹_›)
  refine range_loop _ n (fun k t => IsF t (∑ j ∈ range (s.val % 2 ^ k), eqR k p j)) _ _ _ (by simpa using hl) (by simp)
    (by simpa [Nat.mod_one] using IsF.zero) ?_ ?_
  · intro k it it' t hk e h
    simp only [registered.indices.below_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (at_slice hv k hk) fun x hx => bit_of s k (by omega) _ _ fun b hb => ?_
    rw [below_step]
    split
    · rw [if_pos (hb.1 ‹_›)]
      exact WP.spec_bind fq_ONE_spec fun _ a => WP.spec_bind (fq_sub_spec a hx) fun _ b => WP.spec_bind (fq_mul_spec hx h)
        fun _ c => WP.spec_bind (fq_add_spec b c) fun _ d => (WP.spec_ok _).2 ⟨_, rfl, d⟩
    · rw [if_neg (mt hb.2 ‹_›)]
      exact WP.spec_bind (fq_mul_spec hx h) fun _ a => WP.spec_bind (fq_sub_spec h a) fun _ d => (WP.spec_ok _).2 ⟨_, rfl, d⟩
  · intro it t e h
    simp only [registered.indices.below_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, by rwa [Nat.mod_eq_of_lt hlt] at h⟩
theorem slot_weights_spec {p : ℕ → Fp} (v : Slice fp.Fp) (hv : Pt IsG v.val n p) (hn : n ≤ 30) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ 2 ^ n) : registered.rounds.slot_weights v a b ⦃ r => Pt IsG r.val (b.val - a.val) fun j => eqR n p (a.val + j) ⦄ := by
  unfold registered.rounds.slot_weights registered.rounds.slot_weights_loop
  have : 2 ^ n ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hn
  refine index_loop _ (fun k (t : alloc.vec.Vec fp.Fp) => a.val ≤ k ∧ Pt IsG t.val (k - a.val) fun j => eqR n p (a.val + j)) _ _ _ _
    hab ⟨le_rfl, by simpa using Pt.nil⟩ ?_ ?_
  · rintro k it it' t hk e ⟨h0, h⟩
    simp only [registered.rounds.slot_weights_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (index_eq_at_spec v hv (by omega) k (by omega)) fun x hx => ?_
    refine WP.spec_bind (pt_push h (by rwa [Nat.add_sub_cancel' h0]) (by omega)) fun _ hr => ?_
    exact (WP.spec_ok _).2 ⟨_, rfl, by omega, by rwa [Nat.sub_add_comm h0]⟩
  · intro it it' t e h
    simp only [registered.rounds.slot_weights_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, h.2⟩
theorem at_zero_spec {p : ℕ → Fq} (v : Slice fq.F) (hv : Pt IsF v.val n p) :
    registered.rounds.at_zero v ⦃ r => IsF r (eqR n p 0) ⦄ := by
  unfold registered.rounds.at_zero registered.rounds.at_zero_loop
  refine WP.spec_bind fq_ONE_spec fun one h1 => ?_
  rw [eqR_at_zero]
  refine range_loop _ n (fun k t => IsF t (∏ b ∈ range k, (1 - p b))) _ _ _ (by simpa using hv.1) (by simp) h1 ?_ ?_
  · intro k it it' t hk e h
    simp only [registered.rounds.at_zero_loop.body, e, bind_tc_ok]
    exact WP.spec_bind (at_slice hv k hk) fun _ a => WP.spec_bind fq_ONE_spec fun _ b => WP.spec_bind (fq_sub_spec b a)
      fun _ c => WP.spec_bind (fq_mul_spec h c) fun _ d => (WP.spec_ok _).2 ⟨_, rfl, by rwa [prod_range_succ]⟩
  · intro it t e h
    simp only [registered.rounds.at_zero_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, h⟩
theorem transform_at_spec {p w : ℕ → Fq} (t : alloc.vec.Vec fq.F) (ht : Pt IsF t.val 256 w) (v : Slice fq.F) (hv : Pt IsF v.val 8 p) :
    registered.rounds.plain.Transform.at t v ⦃ r => IsF r (∑ i ∈ range 256, eqR 8 p i * w i) ⦄ := by
  unfold registered.rounds.plain.Transform.at registered.rounds.plain.Transform.at_loop
  refine WP.spec_bind (fq_eq_table_spec v hv (by decide)) fun u hu => ?_
  refine range_loop _ 256 (fun k x => IsF x (∑ i ∈ range k, eqR 8 p i * w i)) _ _ _ (by simpa using ht.1) (by simp) IsF.zero ?_ ?_
  · intro k it it' x hk e h
    simp only [registered.rounds.plain.Transform.at_loop.body, e, bind_tc_ok]
    exact WP.spec_bind (at_vec hu k hk) fun _ a => WP.spec_bind (at_vec ht k hk) fun _ b => WP.spec_bind (fq_mul_spec a b)
      fun _ c => WP.spec_bind (fq_add_spec h c) fun _ d => (WP.spec_ok _).2 ⟨_, rfl, by rwa [sum_range_succ]⟩
  · intro it x e h
    simp only [registered.rounds.plain.Transform.at_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, h⟩
theorem shifts_at_spec {yu yg z : ℕ → Fp} {ρ : Fp} (u v : Slice fp.Fp) {a : fp.Fp} (hu : Pt IsG u.val 12 (cat 4 yg yu))
    (ha : IsG a ρ) (hv : Pt IsG v.val 12 z) :
    registered.rounds.shifts_at u a v ⦃ r => IsG r (∑ i ∈ range 4096, eqR 12 z i * onShift ρ yu yg i) ⦄ := by
  unfold registered.rounds.shifts_at registered.rounds.shifts_at_loop
  rw [← shifts_eq]
  generalize cat 4 yg yu = y at hu
  refine WP.spec_bind fp_ONE_spec fun one h1 => ?_
  refine WP.spec_bind (range_loop _ 12 (fun k (x : fp.Fp × fp.Fp × fp.Fp) => IsG x.1 (clear y z ρ k) ∧ IsG x.2.1 (carry y z ρ k) ∧
    IsG x.2.2 (ρ ^ 2 ^ k)) (fun x : fp.Fp × fp.Fp => IsG x.1 (clear y z ρ 12) ∧ IsG x.2 (carry y z ρ 12)) _ _
    (by simpa using hu.1) (by simp) ⟨clear_zero y z ρ ▸ h1, carry_zero y z ρ ▸ IsG.zero, by simpa using ha⟩ ?_ ?_)
    fun x hx => fp_sub_spec hx.1 hx.2
  · rintro k it it' ⟨c, d, s⟩ hk e ⟨hc, hd, hs⟩
    simp only [registered.rounds.shifts_at_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (at_slice hu k hk) fun _ f => WP.spec_bind (at_slice hv k hk) fun _ f1 => WP.spec_bind (fp_mul_spec f f1) fun _ both => ?_
    refine WP.spec_bind (at_slice hu k hk) fun _ f2 => WP.spec_bind (at_slice hv k hk) fun _ f3 => WP.spec_bind (fp_add_spec f2 f3) fun _ f4 => ?_
    refine WP.spec_bind (fp_sub_spec f4 both) fun _ f5 => WP.spec_bind (fp_sub_spec f5 both) fun _ on => WP.spec_bind fp_ONE_spec fun _ f6 => ?_
    refine WP.spec_bind (fp_sub_spec f6 on) fun _ f7 => WP.spec_bind (fp_sub_spec f7 both) fun _ no => WP.spec_bind (fp_mul_spec hs on) fun _ f8 => ?_
    refine WP.spec_bind (fp_add_spec no f8) fun _ f9 => WP.spec_bind (fp_mul_spec hc f9) fun _ f10 => WP.spec_bind (fp_mul_spec hd hs) fun _ f11 => ?_
    refine WP.spec_bind (fp_mul_spec f11 no) fun _ f12 => WP.spec_bind (fp_add_spec f10 f12) fun _ c1 => WP.spec_bind (fp_mul_spec hc both) fun _ f13 => ?_
    refine WP.spec_bind (fp_mul_spec hs both) fun _ f14 => WP.spec_bind (fp_add_spec on f14) fun _ f15 => WP.spec_bind (fp_mul_spec hd f15) fun _ f16 => ?_
    refine WP.spec_bind (fp_add_spec f13 f16) fun _ d1 => WP.spec_bind (fp_mul_spec hs hs) fun _ s1 => ?_
    exact (WP.spec_ok _).2 ⟨_, rfl, clear_succ y z ρ k ▸ c1, carry_succ y z ρ k ▸ d1, by rwa [pow_succ 2, pow_mul ρ, sq (ρ ^ _)]⟩
  · rintro it ⟨c, d, s⟩ e ⟨hc, hd, -⟩
    simp only [registered.rounds.shifts_at_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, hc, hd⟩

theorem indices_ring_spec {s : ℕ} {p q : ℕ → Fq} {ix : ℕ → ℕ} (u v : Slice fq.F) (w : Slice Usize) (hu : Pt IsF u.val n p)
    (hv : Pt IsF v.val n q) (hn : n ≤ 31) (hw : w.val.map (·.val) = (List.range s).map ix) (hs : s ≤ 2 ^ n)
    (hi : ∀ j < s, ix j < 2 ^ n) :
    registered.indices.plain.ring u v w ⦃ r => IsF r (∑ j ∈ range s, eqR n p j * eqR n q (ix j)) ⦄ := by
  unfold registered.indices.plain.ring registered.indices.plain.ring_loop
  have hl : w.val.length = s := by simpa using congrArg List.length hw
  refine WP.spec_bind (fq_eq_table_spec u hu hn) fun a ha => WP.spec_bind (fq_eq_table_spec v hv hn) fun b hb => ?_
  refine range_loop _ s (fun k x => IsF x (∑ j ∈ range k, eqR n p j * eqR n q (ix j))) _ _ _ (by simpa using hl) (by simp)
    IsF.zero ?_ ?_
  · intro k it it' x hk e h
    simp only [registered.indices.plain.ring_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (at_vec ha k (by omega)) fun _ c => ?_
    step as ⟨i, hi'⟩
    have : i.val = ix k.val := by simpa [hi', hl, hk] using congrArg (·[k.val]?) hw
    exact WP.spec_bind (at_vec hb i (this ▸ hi _ hk)) fun _ d => WP.spec_bind (fq_mul_spec c d) fun _ f =>
      WP.spec_bind (fq_add_spec h f) fun _ g => (WP.spec_ok _).2 ⟨_, rfl, by rwa [sum_range_succ, ← this]⟩
  · intro it x e h
    simp only [registered.indices.plain.ring_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, h⟩
theorem ring_power_spec {p : ℕ → Fq} (a : U32) {z : ZMod 8380417} (ha : a.val = z.val) (v : Slice fq.F)
    (hv : Pt IsF v.val n p) : registered.rounds.plain.ring_power a v ⦃ r =>
      IsF r (∏ b ∈ range n, (1 - p b + p b * algebraMap _ Fq (z ^ 2 ^ b))) ⦄ := by
  unfold registered.rounds.plain.ring_power registered.rounds.plain.ring_power_loop
  refine WP.spec_bind fq_ONE_spec fun one h1 => ?_
  refine range_loop _ n (fun k (x : fq.F × U32) => IsF x.1 (∏ b ∈ range k, (1 - p b + p b * algebraMap _ Fq (z ^ 2 ^ b))) ∧
    x.2.val = (z ^ 2 ^ k).val) _ _ _ (by simpa using hv.1) (by simp) ⟨h1, by simpa using ha⟩ ?_ ?_
  · rintro k it it' ⟨x, s⟩ hk e ⟨h, hs⟩
    simp only [registered.rounds.plain.ring_power_loop.body, e, bind_tc_ok]
    have lt : s.val < 8380417 := hs ▸ ZMod.val_lt _
    have cast : ((s.val : ℕ) : Fq) = algebraMap _ Fq (z ^ 2 ^ k.val) := by
      rw [show s.val = _ from hs, ← map_natCast (algebraMap (ZMod 8380417) Fq), ZMod.natCast_zmod_val]
    refine WP.spec_bind (at_slice hv k hk) fun _ a => WP.spec_bind fq_ONE_spec fun _ b => WP.spec_bind (fq_sub_spec b a) fun _ c => ?_
    refine WP.spec_bind (at_slice hv k hk) fun _ d => WP.spec_bind (fq_scale_spec d s lt) fun _ f => ?_
    refine WP.spec_bind (fq_add_spec c f) fun _ g => WP.spec_bind (fq_mul_spec h g) fun _ j => ?_
    refine WP.spec_bind (mulq_spec s s) fun _ l => (WP.spec_ok _).2 ⟨_, rfl, by rwa [prod_range_succ, ← cast], ?_⟩
    rw [show _ = _ from l, pow_succ, pow_mul, sq, ZMod.val_mul, show s.val = _ from hs]
  · rintro it ⟨x, s⟩ e h
    simp only [registered.rounds.plain.ring_power_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, h.1⟩
theorem ring_powers_spec {t : ℕ} {p : ℕ → Fq} {z : ℕ → ZMod 8380417} (a : Slice U32) (ha : Pt (fun x y => x.val = y.val) a.val t z)
    (ht : t ≤ 2 ^ 16) (v : Slice fq.F) (hv : Pt IsF v.val n p) : registered.rounds.plain.ring_powers a v ⦃ r =>
      Pt IsF r.val t fun i => ∏ b ∈ range n, (1 - p b + p b * algebraMap _ Fq (z i ^ 2 ^ b)) ⦄ := by
  unfold registered.rounds.plain.ring_powers registered.rounds.plain.ring_powers_loop
  refine range_loop _ t (fun k (x : alloc.vec.Vec fq.F) =>
    Pt IsF x.val k fun i => ∏ b ∈ range n, (1 - p b + p b * algebraMap _ Fq (z i ^ 2 ^ b))) _ _ _ (by simpa using ha.1) (by simp)
    Pt.nil ?_ ?_
  · intro k it it' x hk e h
    simp only [registered.rounds.plain.ring_powers_loop.body, e, bind_tc_ok]
    exact WP.spec_bind (at_slice ha k hk) fun i hi => WP.spec_bind (ring_power_spec i hi v hv) fun _ c =>
      WP.spec_bind (pt_push h c (by omega)) fun _ d => (WP.spec_ok _).2 ⟨_, rfl, d⟩
  · intro it x e h
    simp only [registered.rounds.plain.ring_powers_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, h⟩
theorem indices_digest_spec {s : ℕ} {p q : ℕ → Fp} {ix : ℕ → ℕ} (u v : Slice fp.Fp) (w : Slice Usize) (hu : Pt IsG u.val n p)
    (hv : Pt IsG v.val n q) (hn : n ≤ 31) (hw : w.val.map (·.val) = (List.range s).map ix) (hs : s ≤ 2 ^ n)
    (hi : ∀ j < s, ix j < 2 ^ n) :
    registered.indices.plain.digest u v w ⦃ r => IsG r (∑ j ∈ range s, eqR n p j * eqR n q (ix j)) ⦄ := by
  unfold registered.indices.plain.digest registered.indices.plain.digest_loop
  have hl : w.val.length = s := by simpa using congrArg List.length hw
  refine WP.spec_bind (fp_eq_table_spec u hu hn) fun a ha => WP.spec_bind (fp_eq_table_spec v hv hn) fun b hb => ?_
  refine range_loop _ s (fun k x => IsG x (∑ j ∈ range k, eqR n p j * eqR n q (ix j))) _ _ _ (by simpa using hl) (by simp)
    IsG.zero ?_ ?_
  · intro k it it' x hk e h
    simp only [registered.indices.plain.digest_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (at_vec ha k (by omega)) fun _ c => ?_
    step as ⟨i, hi'⟩
    have : i.val = ix k.val := by simpa [hi', hl, hk] using congrArg (·[k.val]?) hw
    exact WP.spec_bind (at_vec hb i (this ▸ hi _ hk)) fun _ d => WP.spec_bind (fp_mul_spec c d) fun _ f =>
      WP.spec_bind (fp_add_spec h f) fun _ g => (WP.spec_ok _).2 ⟨_, rfl, by rwa [sum_range_succ, ← this]⟩
  · intro it x e h
    simp only [registered.indices.plain.digest_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, h⟩
theorem digest_power_spec {p : ℕ → Fp} (a : U64) {z : ZMod Aggregate.Flat.p} (ha : a.val = z.val) (v : Slice fp.Fp)
    (hv : Pt IsG v.val n p) : registered.rounds.plain.digest_power a v ⦃ r =>
      IsG r (∏ b ∈ range n, (1 - p b + p b * algebraMap _ Fp (z ^ 2 ^ b))) ⦄ := by
  unfold registered.rounds.plain.digest_power registered.rounds.plain.digest_power_loop
  refine WP.spec_bind fp_ONE_spec fun one h1 => ?_
  refine range_loop _ n (fun k (x : fp.Fp × U64) => IsG x.1 (∏ b ∈ range k, (1 - p b + p b * algebraMap _ Fp (z ^ 2 ^ b))) ∧
    x.2.val = (z ^ 2 ^ k).val) _ _ _ (by simpa using hv.1) (by simp) ⟨h1, by simpa using ha⟩ ?_ ?_
  · rintro k it it' ⟨x, s⟩ hk e ⟨h, hs⟩
    simp only [registered.rounds.plain.digest_power_loop.body, e, bind_tc_ok]
    have lt : s.val < Aggregate.Flat.p := hs ▸ ZMod.val_lt _
    have cast : ((s.val : ℕ) : Fp) = algebraMap _ Fp (z ^ 2 ^ k.val) := by
      rw [show s.val = _ from hs, ← map_natCast (algebraMap (ZMod Aggregate.Flat.p) Fp), ZMod.natCast_zmod_val]
    refine WP.spec_bind (at_slice hv k hk) fun _ a => WP.spec_bind fp_ONE_spec fun _ b => WP.spec_bind (fp_sub_spec b a) fun _ c => ?_
    refine WP.spec_bind (at_slice hv k hk) fun _ d => WP.spec_bind (fp_scale_spec d s lt) fun _ f => ?_
    refine WP.spec_bind (fp_add_spec c f) fun _ g => WP.spec_bind (fp_mul_spec h g) fun _ j => ?_
    refine WP.spec_bind (mulp_spec s s (lt.trans (by decide)) (lt.trans (by decide))) fun _ l => (WP.spec_ok _).2 ⟨_, rfl, by rwa [prod_range_succ, ← cast], ?_⟩
    rw [show _ = _ from l, pow_succ, pow_mul, sq, ZMod.val_mul, show s.val = _ from hs]
  · rintro it ⟨x, s⟩ e h
    simp only [registered.rounds.plain.digest_power_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, h.1⟩
theorem digest_powers_spec {t : ℕ} {p : ℕ → Fp} {z : ℕ → ZMod Aggregate.Flat.p} (a : Slice U64) (ha : Pt (fun x y => x.val = y.val) a.val t z)
    (ht : t ≤ 2 ^ 16) (v : Slice fp.Fp) (hv : Pt IsG v.val n p) : registered.rounds.plain.digest_powers a v ⦃ r =>
      Pt IsG r.val t fun i => ∏ b ∈ range n, (1 - p b + p b * algebraMap _ Fp (z i ^ 2 ^ b)) ⦄ := by
  unfold registered.rounds.plain.digest_powers registered.rounds.plain.digest_powers_loop
  refine range_loop _ t (fun k (x : alloc.vec.Vec fp.Fp) =>
    Pt IsG x.val k fun i => ∏ b ∈ range n, (1 - p b + p b * algebraMap _ Fp (z i ^ 2 ^ b))) _ _ _ (by simpa using ha.1) (by simp)
    Pt.nil ?_ ?_
  · intro k it it' x hk e h
    simp only [registered.rounds.plain.digest_powers_loop.body, e, bind_tc_ok]
    exact WP.spec_bind (at_slice ha k hk) fun i hi => WP.spec_bind (digest_power_spec i hi v hv) fun _ c =>
      WP.spec_bind (pt_push h c (by omega)) fun _ d => (WP.spec_ok _).2 ⟨_, rfl, d⟩
  · intro it x e h
    simp only [registered.rounds.plain.digest_powers_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, h⟩
theorem points_of_spec {xs : List ℕ} (a : Slice U32) (ha : a.val.map (·.val) = xs) (ht : xs.length ≤ 2 ^ 16) :
    registered.rounds.points_of a ⦃ r => Pt (fun x y => x.val = y.val) r.1.val xs.length (fun i => pointQ (xs.getD i 0)) ∧
      Pt (fun x y => x.val = y.val) r.2.val xs.length fun i => pointP (xs.getD i 0) ⦄ := by
  unfold registered.rounds.points_of registered.rounds.points_of_loop
  have hl : a.val.length = xs.length := by simp [← ha]
  refine range_loop _ xs.length (fun k (r : alloc.vec.Vec U32 × alloc.vec.Vec U64) =>
    Pt (fun x y => x.val = y.val) r.1.val k (fun i => pointQ (xs.getD i 0)) ∧
      Pt (fun x y => x.val = y.val) r.2.val k fun i => pointP (xs.getD i 0)) _ _ _ (by simpa using hl) (by simp) ⟨Pt.nil, Pt.nil⟩ ?_ ?_
  · rintro k it it' ⟨x, y⟩ hk e ⟨hx, hy⟩
    simp only [registered.rounds.points_of_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    have : i.val = xs.getD k.val 0 := by
      subst ha
      rw [hi, List.getD_eq_getElem _ _ hk, List.getElem_map]
    refine WP.spec_bind (points_spec i) ?_
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    exact WP.spec_bind (pt_push hx (this ▸ hu) (by omega)) fun _ c => WP.spec_bind (pt_push hy (this ▸ hv) (by omega)) fun _ d =>
      (WP.spec_ok _).2 ⟨_, rfl, c, d⟩
  · rintro it ⟨x, y⟩ e h
    simp only [registered.rounds.points_of_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, h⟩

end Refine.FlatRegistered.Code
