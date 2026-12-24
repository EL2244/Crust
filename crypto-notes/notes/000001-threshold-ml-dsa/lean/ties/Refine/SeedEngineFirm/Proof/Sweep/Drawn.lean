import Refine.SeedEngineFirm.Proof.Sweep.Weigh
/-! # From sums to what take reads -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.sweep (Sums)
variable {m c n : ℕ} {J : Job} {s : Weights} {w : ℕ → Weights} {x : ℕ → ℕ → ℕ → ℕ} {I : Finset ℕ} {S : Sums} {e : small.Small} {L : Logs}

abbrev Two := Array (zeroize.Zeroizing (alloc.vec.Vec U64)) 2#usize
/-- The first of two vectors. -/
def firstOf (a : Two) : List U64 := ((a.val.map (·.val))[0]!).val
theorem first_mut (a : Two) : Array.index_mut_usize a 0#usize ⦃ z back => z.val.val = firstOf a ∧ ∀ y, firstOf (back y) = y.val.val ⦄ := by
  step as ⟨z, back, hz, hb⟩
  have := a.property
  refine ⟨by rw [hz, firstOf, getElem!_pos _ _ (by simp), List.getElem_map], fun y => ?_⟩
  rw [hb, firstOf, Array.set_val_eq, List.map_set, get_set _ (by simp)]; rfl
theorem broad_short (W : Words64) (z : zeroize.Zeroizing (alloc.vec.Vec U32)) (h : z.val.val.length < 2 ^ 50) (a : Two) (ha : firstOf a = []) :
    Drawn.broad_loop0 ⟨0#usize, z.val.len⟩ z a ⦃ r => nats (firstOf r) = nats z.val.val ⦄ := by
  have := umax W
  unfold Drawn.broad_loop0
  refine spec_mono (push_loop firstOf _ (fun j v => v.val = (z.val.val[j]!).val) (fun _ _ => True) _ _ a (by simp) trivial ?_ ?_) fun r ⟨_, l, e, g⟩ => ?_
  · intro i it it' y _ hi nx l _
    have hi : i.val < z.val.val.length := hi
    simp only [Drawn.broad_loop0.body, nx, bind_tc_ok, z_lend, z_read, lift]
    refine spec_bind (first_mut y) fun ⟨u, back⟩ ⟨g1, g2⟩ => spec_bind (cell_spec z.val i hi) fun b hb => ?_
    have : u.val.val.length < 2 ^ 50 := by rw [g1, l, ha]; simp; omega
    step as ⟨v, hv⟩
    exact ⟨_, _, rfl, by rw [g2, hv, g1], by rw [U32.cast_U64_val_eq, hb]⟩
  · intro it it' y nx
    simp only [Drawn.broad_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [e, ha, List.nil_append, nats, map_of_rel g, nats, map_of_get (f := fun a : U32 => a.val) rfl fun _ _ => rfl, List.range_eq_range']; simp
theorem broad_big (W : Words64) (z : zeroize.Zeroizing (alloc.vec.Vec U128)) (a : Two) (h : (firstOf a).length + z.val.val.length < 2 ^ 50) :
    Drawn.broad_loop1 ⟨0#usize, z.val.len⟩ z a ⦃ r => nats (firstOf r) = nats (firstOf a) ++ (nats z.val.val).map (· % Large.P) ⦄ := by
  have := umax W
  unfold Drawn.broad_loop1
  refine spec_mono (push_loop firstOf _ (fun j v => v.val = (z.val.val[j]!).val % Large.P) (fun _ _ => True) _ _ a (by simp) trivial ?_ ?_) fun r ⟨_, l, e, g⟩ => ?_
  · intro i it it' y _ hi nx l _
    have hi : i.val < z.val.val.length := hi
    simp only [Drawn.broad_loop1.body, nx, bind_tc_ok, z_lend, z_read, lift]
    refine spec_bind (first_mut y) fun ⟨u, back⟩ ⟨g1, g2⟩ => spec_bind (cell_spec z.val i hi) fun b hb => spec_bind (Large.reduce_long_spec b) fun d hd => ?_
    have : u.val.val.length < 2 ^ 50 := by rw [g1, l]; simp; omega
    step as ⟨v, hv⟩
    exact ⟨_, _, rfl, by rw [g2, hv, g1], by rw [hd, hb]⟩
  · intro it it' y nx
    simp only [Drawn.broad_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [e, nats_append, nats, nats, map_of_rel g, nats, List.map_map, map_of_get (f := (· % Large.P) ∘ fun a : U128 => a.val) rfl fun _ _ => rfl,
      List.range_eq_range']; simp
theorem pair_sum {R : Type} [AddCommMonoid R] (k : ℕ) (f : ℕ → ℕ → R) : ∑ r ∈ I ×ˢ range k, f r.1 r.2 = ∑ i ∈ I, ∑ d ∈ range k, f i d := sum_product' ..
theorem drawn_broad (W : Words64) (hm : m ≤ 8) (hJ : Sized J) (hc : 2 < J.«class».val) (h : Acc m J s w x I c n S) : Drawn.broad J S ⦃ D =>
    HoldsSums m J.«class».val (len0 J) J.own D (I ×ˢ range (rows J)) (fun r => w r.1 * s ^ r.2) fun r => x r.1 r.2 ⦄ := by
  have := umax W
  have := hJ.len
  have kind := hJ.kind
  have own : J.own = false := Bool.eq_false_iff.2 fun o => by have := hJ.own o; omega
  have : m * len0 J ≤ 8 * len0 J := Nat.mul_le_mul_right _ hm
  have ls : S.short.val.val.length = if J.class.val = 3 then m * len0 J else 0 := by
    split; exacts [(h.numbers ‹_›).1, (h.large (by omega)).1]
  have lb := h.big
  rw [sumLen_long (by omega)] at lb
  unfold Drawn.broad
  refine spec_bind (cell_spec J.lens _ hJ.count.1) fun len el => ?_
  replace el : len.val = len0 J := el ▸ (Gr.nats_at ..).symm
  step as ⟨i, ei⟩
  simp only [z_new, z_read, z_lend, bind_tc_ok]
  refine spec_bind (broad_short W S.short (by split at ls <;> omega) _ rfl) fun a ha => ?_
  step as ⟨z, back, hz, hb⟩
  have lp : S.plain.val.val = [] := List.eq_nil_of_length_eq_zero (by simp [h.plain, own])
  step with extend_spec' as ⟨v, hv⟩
  · simp [lp]
  have ea : firstOf (back ⟨v⟩) = firstOf a := by rw [hb, firstOf, Array.set_val_eq, List.map_set, get_set _ (by simp)]; rfl
  have la : (firstOf a).length = S.short.val.val.length := by simpa using congrArg List.length ha
  refine spec_bind (broad_big W S.big _ (by rw [ea]; split at ls <;> split at lb <;> omega)) fun a' ha' => (spec_ok _).2 ((holds_iff hJ.own).2 ⟨el, ?_, by simp [own]⟩)
  rw [ea, ha] at ha'
  have get (j : ℕ) : ((firstOf a')[j]!).val = (nats S.short.val.val ++ (nats S.big.val.val).map (· % Large.P))[j]! := by rw [← Gr.nats_at, ha']
  have la : (firstOf a').length = S.short.val.val.length + S.big.val.val.length := by simpa using congrArg List.length ha'
  show Cells m m _ _ (firstOf a') _ _ _ _
  obtain k | k : J.class.val = 3 ∨ J.class.val = 4 := by omega
  · rw [if_neg (by omega), List.length_eq_zero_iff] at lb
    simp only [lb, nats, List.map_nil, List.append_nil, List.length_nil, add_zero] at get la
    rw [k]
    refine ⟨la.trans (h.numbers k).1, all_of_get fun j _ => ?_, fun j hj => ?_⟩
    · rw [get, ← nats, Gr.nats_at]; exact UScalar.hBounds _
    · rw [pair_sum _ fun i d => (w i * s ^ d).l 32 * x i d j]
      exact (sum_congr rfl fun c _ => by rw [get, ← nats, Gr.nats_at]).trans ((h.numbers k).2 j hj)
  · rw [if_neg (by omega), List.length_eq_zero_iff] at ls
    rw [if_pos k] at lb
    simp only [ls, nats, List.map_nil, List.nil_append, List.length_nil, zero_add] at get la
    rw [k, hJ.single.resolve_right (by omega)]
    refine ⟨la.trans lb, fun j hj => ?_⟩
    have : ((firstOf a')[j]!).val = (S.big.val.val[j]!).val % Large.P := by rw [get]; simp [lb, hj]
    refine ⟨this ▸ Nat.mod_lt _ (by decide), ?_⟩
    rw [Large.resP, this, ZMod.natCast_mod, ((h.large k).2 j hj).2, pair_sum _ fun i d => (w i * s ^ d).g * x i d j]
    exact sum_congr rfl fun i _ => by rw [sum_range_one]; exact congrArg (· * _) (mul_one _).symm

theorem cast_cells {p : ℕ} [NeZero p] {a : ℕ} {u : ℕ → ZMod p} {y : ℕ → ℕ} (h : a ≡ ∑ i ∈ I, (u i).val * y i [MOD p]) : (a : ZMod p) = ∑ i ∈ I, u i * y i := by
  rw [(ZMod.natCast_eq_natCast_iff ..).2 h]; simp
theorem weighed {R : Type} [CommRing R] {k : ℕ} {a : ℕ → R} {u : ℕ → R} {g : R} {y : ℕ → ℕ → R} (h : ∀ d < k, a d = ∑ i ∈ I, u i * y i d) :
    ∑ d ∈ range k, a d * g ^ d = ∑ r ∈ I ×ˢ range k, u r.1 * g ^ r.2 * y r.1 r.2 := by
  rw [pair_sum _ fun i d => u i * g ^ d * y i d, sum_comm]
  exact sum_congr rfl fun d hd => by rw [h d (mem_range.1 hd), sum_mul]; exact sum_congr rfl fun i _ => by ring
theorem drawn_spec (W : Words64) (he : IsSmall e m) (hL : IsLogs m L) (hJ : Sized J) (hs : IsUnits m J.step s) (h : Acc m J s w x I c n S) : Drawn.new e L J S ⦃ D =>
    HoldsSums m J.«class».val (len0 J) J.own D (I ×ˢ range (rows J)) (fun r => w r.1 * s ^ r.2) fun r => x r.1 r.2 ⦄ := by
  have := umax W
  have := hJ.len
  have m8 := he.1.bounds.2.1
  have em := he.2.1
  unfold Drawn.new
  split <;> rename_i hc
  · exact drawn_broad W m8 hJ (by scalar_tac) h
  have hc : J.class.val ≤ 2 := by scalar_tac
  refine spec_bind (cell_spec J.lens _ hJ.count.1) fun len el => ?_
  replace el : len.val = len0 J := el ▸ (Gr.nats_at ..).symm
  have eo := flag_val J.own
  have := Bool.toNat_le J.own
  rw [show lift (UScalar.cast_fromBool .Usize J.own) = ok _ from rfl, bind_tc_ok]
  generalize UScalar.cast_fromBool .Usize J.own = own at *
  refine spec_bind (Pₘ := fun z : Usize × Usize => z.1.val = (if J.class.val = 0 then len0 J else 0) ∧ z.2.val = if J.class.val = 0 then 0 else len0 J) ?_
    fun ⟨a, b⟩ ⟨ea, eb⟩ => ?_
  · split <;> rename_i k
    · simp [k, el]
    · simp [el, show J.class.val ≠ 0 from fun d => k (UScalar.eq_of_val_eq d)]
  dsimp only at ea eb
  have : a.val ≤ len0 J ∧ b.val ≤ len0 J := by split at ea <;> simp_all
  have : e.m.val * a.val ≤ 8 * a.val := Nat.mul_le_mul_right _ (by omega)
  have : own.val * a.val ≤ 1 * a.val := Nat.mul_le_mul_right _ (by omega)
  have : own.val * b.val ≤ 1 * b.val := Nat.mul_le_mul_right _ (by omega)
  step as ⟨i, ei⟩
  refine spec_bind (fromElem_spec _ _ rfl i) fun v hv => ?_
  simp only [z_new, z_read, z_lend, bind_tc_ok]
  step as ⟨i1, e1⟩
  have lp := h.plain
  have l1 : i1.val ≤ S.plain.val.val.length := by
    split at ea
    · rw [lp, each_long (by omega), sumLen_long (by omega), e1, ea, eo, one_mul]
    · simp [e1, ea]
  step as ⟨u, eu, lu⟩
  refine spec_bind (toVec_spec _ (fun _ => rfl) u) fun plain hp => spec_bind (fromElem_spec _ _ rfl b) fun v3 hv3 => ?_
  step as ⟨i2, e2⟩
  refine spec_bind (fromElem_spec _ _ rfl i2) fun v4 hv4 => spec_bind (Pₘ := fun z : zeroize.Zeroizing (alloc.vec.Vec U64) => J.class.val = 0 →
    z.val.val.length = m * len0 J ∧ ∀ p < 64 * len0 J, pt m m (len0 J) z.val.val p = bitSum m (decide (S.by_weight = 1#usize)) (len0 J) S.words.val.val p) ?_
    fun planes hpl => spec_bind (Pₘ := fun z : Bool × Usize => z.1 = isShort J ∧ z.2.val = skipOf J) ?_ ?_
  · split <;> rename_i k
    · have k : J.class.val = 0 := by rw [k]; rfl
      have := (h.bits k).1.1
      rw [h.len, sumLen_long (by omega), ← el] at this
      rw [← el]
      exact spec_bind (Polys.lend_vec _) fun ⟨y, back⟩ ⟨gy, gb⟩ => spec_bind (bits_spec he hL S len (by omega) this y (by rw [gy, hv, ei, em, ea, if_pos k, el]))
        fun y' hy => (spec_ok _).2 fun _ => by rwa [gb]
    · exact (spec_ok _).2 fun d => absurd (UScalar.eq_of_val_eq d) k
  · split <;> rename_i k
    · step as ⟨a, ea⟩
      simp [isShort, k, skipOf, each, ea]
    · simp [isShort, k, skipOf, each, Nat.mod_one]
  rintro ⟨_, skip⟩ ⟨rfl, ek⟩
  dsimp only at ek
  refine spec_bind (Polys.lend_vec _) fun ⟨y, back⟩ ⟨gy, gb⟩ => spec_bind (Pₘ := fun r : Slice U32 => J.class.val ≠ 0 →
    Cells m m J.class.val (len0 J) [] r.val (I ×ˢ range (rows J)) (fun r => w r.1 * s ^ r.2) fun r => x r.1 r.2) ?_ fun y1 hy1 =>
    spec_bind (Polys.lend_vec _) fun ⟨y4, back4⟩ ⟨gy4, gb4⟩ => spec_bind (reduced_spec _ skip (isShort J) y4 fun p => ?_) fun y5 ⟨l5, g5⟩ =>
      (spec_ok _).2 ((holds_iff hJ.own).2 ⟨el, ?_, fun o => ?_⟩)
  · by_cases k : J.class.val = 2
    · obtain ⟨g1, -, g3, -⟩ := h.cells (.inr k)
      refine spec_mono (weigh_s W hJ k hs S g1 skip ek y (by rw [gy, hv3, eb, if_neg (by omega)])) fun r ⟨l, g⟩ _ => ?_
      rw [k]
      simp only [short_iff.2 k, each, if_true, resOf, bound] at g3
      exact ⟨l, fun j hj => by have := g j hj; rwa [weighed fun d hd => cast_cells (g3 d hd j hj)] at this⟩
    have short := Bool.eq_false_iff.2 (mt short_iff.1 k)
    refine spec_mono (weigh_q W hJ k hs S skip y (gy.trans hv3) fun p => ?_) fun r ⟨l, g⟩ k0 => ?_
    · have k0 : J.class.val ≠ 0 := fun d => by simp [eb, d] at p
      have := (h.cells (by omega)).1.2
      rw [short, sumLen_long k] at this
      exact ⟨by rw [eb, if_neg k0], this⟩
    · obtain ⟨-, -, g3, -⟩ := h.cells (by omega)
      rw [show J.class.val = 1 by omega]
      rw [eb, if_neg k0] at l g
      simp only [short, each, Bool.false_eq_true, if_false, resOf, bound, cellOf, skipOf, Nat.mod_one, Nat.div_one, zero_add, sumLen_long k] at g3
      exact ⟨l, fun j hj => by have := g j hj; rwa [weighed fun d hd => cast_cells (g3 d hd j hj)] at this⟩
  · rw [gy4, hv4, List.length_replicate, e2] at p ⊢
    have k0 : J.class.val ≠ 0 := fun d => by simp [eb, d] at p
    have o : J.own.toNat = 1 := by by_contra d; simp [eo, show J.own.toNat = 0 by omega] at p
    rw [deref_val, lp, eo, eb, if_neg k0, o, ek, skipOf, sumLen, wordsIn]
    cases isShort J <;> simp [each] <;> omega
  · show Cells m m _ _ planes.val.val (back y1).val _ _ _
    rw [gb]
    obtain k | k | k : J.class.val = 0 ∨ J.class.val = 1 ∨ J.class.val = 2 := by omega
    · rw [k]
      exact ⟨(hpl k).1, fun p hp => by rw [(hpl k).2 p hp, (h.bits k).2.1 p hp, pair_sum _ fun i d => (w i * s ^ d).k * bitOf (x i d) p]; rfl⟩
    all_goals have := hy1 (by omega); rw [k] at this ⊢; exact this
  · show Cells m 1 _ _ plain.val (back4 y5).val _ _ _
    rw [gb4]
    rw [gy4, hv4, List.length_replicate, e2, eo, o, eb, Bool.toNat_true, one_mul] at l5 g5
    by_cases k : J.class.val = 0
    · rw [e1, eo, o, ea, if_pos k, Bool.toNat_true, one_mul] at eu
      rw [o, each_long (by omega), sumLen_long (by omega)] at lp
      have : plain.val = S.plain.val.val := by rw [hp, eu, List.slice, List.drop_zero, List.take_of_length_le (by simp at lp ⊢; omega)]
      rw [k, this]
      refine ⟨by simpa using lp, fun p hq => ?_⟩
      rw [pt_one, (h.bits k).2.2 o p hq, pair_sum _ fun i d => (1 : Weights).k * bitOf (x i d) p]
      exact sum_congr rfl fun i _ => sum_congr rfl fun d _ => (one_mul _).symm
    rw [if_neg k] at l5 g5
    have g4 := ((h.cells (by omega)).2.2.2 o).2
    have fin {R : Type} [CommRing R] (j) : ((∑ i ∈ I, x i 0 j : ℕ) : R) = ∑ r ∈ I ×ˢ range (rows J), 1 * (x r.1 r.2 j : R) := by
      rw [pair_sum _ fun i d => 1 * (x i d j : R), hJ.single.resolve_right (by simp [o])]; simp
    obtain k | k : J.class.val = 1 ∨ J.class.val = 2 := by omega
    · rw [k]
      refine ⟨l5, fun j hj => ?_⟩
      have := g5 j hj
      rw [deref_val, ek, g4 j hj, Bool.eq_false_iff.2 (mt short_iff.1 (show J.class.val ≠ 2 by omega))] at this
      have := Residue.isQ_of_val this (Nat.mod_lt _ (by decide))
      rwa [show bound false = q from rfl, ZMod.natCast_mod, fin] at this
    · rw [k]
      refine ⟨l5, fun j hj => ?_⟩
      have := g5 j hj
      rw [deref_val, ek, g4 j hj, short_iff.2 k] at this
      have := isS_mod this
      rwa [fin] at this

end Refine.SeedEngineFirm.Proof.Pass
