import Refine.GlazeLasting.Proof.Wide.Weights
/-! # Chains of draws -/
noncomputable section
namespace Refine.GlazeLasting.Draws
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Ring Refine.MoulinUnaided.Engine moulin_mpc
open Refine.MoulinUnaided.Wire (Stream)
open _root_.Moulin.Sampler (weights)
open moulin_core.gauss.scan

/-- Value i of a chain on four streams. -/
def value (n last : ℕ) (f : ℕ → Stream) (i : ℕ) : ℤ :=
  ∑ t : Fin (weights n last).length, (weights n last)[t] * gauss 13.2 155 (f (i % 4)) ((weights n last).length * (i / 4) + t)
theorem value_le (n last f i) : |value n last f i| ≤ 155 * (weights n last).sum := by
  rw [value, sum_getD _ fun t => gauss 13.2 155 _ (_ * _ + t), weights_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [abs_mul, Nat.abs_cast, mul_comm]
  exact mul_le_mul_of_nonneg_right (gauss_le ..) (Int.natCast_nonneg _)
theorem value_eq {n last L} (fit : ∀ t < (weights n last).length, weight n last t < 2 ^ (32 * L)) (f : ℕ → Stream) (i : ℕ) :
    value n last f i = -(256 * (weights n last).sum) + ∑ l ∈ range L, 2 ^ (32 * l) * (acc n last f l i : ℤ) := by
  rw [value, sum_getD _ fun t => gauss 13.2 155 _ (_ * _ + t), weights_sum, neg_add_eq_sub]
  simp only [acc, partial', Nat.cast_sum, mul_sum, Nat.cast_mul]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  have e := congrArg (Nat.cast : ℕ → ℤ) ((pieces_sum (weight n last t) L).trans (Nat.mod_eq_of_lt (fit t (mem_range.1 ht))))
  push_cast at e
  simp only [mul_left_comm ((2 : ℤ) ^ _), ← mul_sum, e, (biased_eq ..).1]
  unfold weight
  ring

abbrev Sums := Array (Array U64 4#usize) 4#usize
section Loops
variable {pieces : alloc.vec.Vec (Array U64 4#usize)} {k : Usize} {drawn : Array U64 4#usize} {D pc : ℕ → ℕ} {old : ℕ → ℕ → ℕ} {U : ℕ}
  (hU : U ≤ 4) (hk : k.val < pieces.val.length) (hD : ∀ j < 4, (drawn.val[j]!).val % 512 = D j)
  (hp : ∀ l < 4, ((pieces.val[k.val]!).val[l]!).val = pc l ∧ pc l < 2 ^ 32) (small : ∀ l < U, ∀ j < 4, old l j < 2 ^ 63)
include hU hk hD hp small
theorem lane_loop {l : Usize} (hl : l.val < U) {s : Sums}
    (hs : ∀ l' < U, ∀ j < 4, laneSum s l' j = old l' j + if l' < l.val then D j * pc l' else 0) :
    draws.Draws.chain_loop0_loop0_loop0_loop0 ⟨0#usize, 4#usize⟩ pieces s k drawn l ⦃ s =>
      ∀ l' < U, ∀ j < 4, laneSum s l' j = old l' j + if l' < l.val + 1 then D j * pc l' else 0 ⦄ := by
  unfold draws.Draws.chain_loop0_loop0_loop0_loop0
  have hl4 : l.val < 4 := by omega
  refine index_loop _ (fun i (s : Sums) => ∀ l' < U, ∀ j < 4,
    laneSum s l' j = old l' j + if l' < l.val ∨ l' = l.val ∧ j < i then D j * pc l' else 0) _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
  · rintro j it it' s hj e hs
    have hj : j.val < 4 := hj
    simp only [draws.Draws.chain_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.index_slice_index]
    refine spec_bind (array_get _ hj) ?_; rintro _ rfl
    refine spec_bind (get_usize _ hk) ?_; rintro _ rfl
    refine spec_bind (array_get _ hl4) ?_; rintro _ rfl
    refine spec_bind (array_get s hl4) ?_; rintro _ rfl
    refine spec_bind (array_get _ hj) ?_; rintro _ rfl
    step as ⟨a, back, ha, hb⟩
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, fun l' h1 j' h2 => ?_⟩
    have now := hs l hl j hj
    rw [if_neg (by omega), Nat.add_zero] at now
    have d : D j < 512 := hD j hj ▸ Nat.mod_lt _ (by decide)
    have m : D j * pc l ≤ 512 * 2 ^ 32 := Nat.mul_le_mul d.le (hp l hl4).2.le
    have := small l hl j hj
    have ls : s.val.length = 4 := s.property
    have la : a.val.length = 4 := a.property
    rw [← getElem!_pos s.val l.val (by omega)] at ha
    have new : laneSum (back a') l' j' = if l' = l.val ∧ j' = j.val then old l j + D j * pc l else laneSum s l' j' := by
      simp only [laneSum, hb, Array.set_val_eq, ha']
      by_cases c : l' = l.val
      · subst c
        rw [getElem!_pos (s.val.set _ _) _ (by simp; omega), List.getElem_set_self, Array.set_val_eq,
          getElem!_pos (a.val.set _ _) _ (by simp; omega), List.getElem_set]
        by_cases c : j.val = j'
        · subst c
          rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
            Scalar.and_low (k := 9) rfl, Scalar.and_low (k := 32) rfl, (hp l hl4).1, Nat.mod_eq_of_lt (hp l hl4).2,
            show (drawn.val[j.val]!).val % 2 ^ 9 = _ from hD j hj,
            show ((s.val[l.val]!).val[j.val]!).val = _ from now, UScalar.size_UScalarTyU64, U64.size_eq]
          omega
        · rw [if_neg c, if_neg (fun e => c e.2.symm), ← getElem!_pos a.val j' (by omega), ha]
      · rw [if_neg (fun e => c e.1), getElem!_pos (s.val.set _ _) _ (by simp; omega), List.getElem_set_ne (Ne.symm c),
          getElem!_pos s.val l' (by omega)]
    rw [new]
    split_ifs with c1 c2 c2
    · rw [c1.1, c1.2]
    · omega
    · rw [hs l' h1 j' h2, if_pos (by omega)]
    · rw [hs l' h1 j' h2, if_neg (by omega)]
  · rintro it it' s e hs
    simp only [draws.Draws.chain_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l' h1 j h2 => (hs l' h1 j h2).trans (congrArg _ (if_congr (by simp; omega) rfl rfl))⟩
theorem piece_loop {used : Usize} (hu : used.val = U) {s : Sums} (hs : ∀ l < U, ∀ j < 4, laneSum s l j = old l j) :
    draws.Draws.chain_loop0_loop0_loop0 ⟨0#usize, used⟩ pieces s k drawn ⦃ s => ∀ l < U, ∀ j < 4, laneSum s l j = old l j + D j * pc l ⦄ := by
  unfold draws.Draws.chain_loop0_loop0_loop0
  refine index_loop _ (fun i (s : Sums) => ∀ l' < U, ∀ j < 4,
    laneSum s l' j = old l' j + if l' < i then D j * pc l' else 0) _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
  · rintro l it it' s hl e hs
    simp only [draws.Draws.chain_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact spec_bind (lane_loop hU hk hD hp small (hu ▸ hl) hs) fun s' hs' => (spec_ok _).2 ⟨_, rfl, hs'⟩
  · rintro it it' s e hs
    simp only [draws.Draws.chain_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l h1 j h2 => by rw [hs l h1 j h2, if_pos (hu ▸ h1)]⟩
end Loops

instance : Inhabited ring.int192.I192 := ⟨ring.int192.I192.ZERO⟩
theorem sum_small {G : ℕ → ℕ} (hG : ∀ l, G l < 2 ^ 47) {k : ℕ} (hk : k ≤ 4) :
    0 ≤ ∑ l ∈ range k, (2 : ℤ) ^ (32 * l) * (G l : ℤ) ∧ ∑ l ∈ range k, (2 : ℤ) ^ (32 * l) * (G l : ℤ) < 2 ^ 150 := by
  have := hG 0; have := hG 1; have := hG 2; have := hG 3
  interval_cases k <;> simp only [sum_range_succ, sum_range_zero] <;> omega
/-- The sums of one value are added to its place. -/
theorem add_loop {first j used : Usize} (hu : used.val ≤ 4) (hj : j.val < 4) {s : Sums} {G : ℕ → ℕ} (hG : ∀ l, G l < 2 ^ 47)
    (hs : ∀ l < used.val, laneSum s l j.val = G l) {out : alloc.vec.Vec ring.int192.I192} (hx : 4 * first.val + j.val < out.val.length)
    {b : ℤ} (hb : |b| < 2 ^ 160) (ho : big out.val[4 * first.val + j.val]! = b) :
    draws.Draws.chain_loop0_loop1_loop0 ⟨0#usize, used⟩ out first s j ⦃ (r : alloc.vec.Vec ring.int192.I192) =>
      ∃ w, r.val = out.val.set (4 * first.val + j.val) w ∧ big w = b + ∑ l ∈ range used.val, 2 ^ (32 * l) * (G l : ℤ) ⦄ := by
  unfold draws.Draws.chain_loop0_loop1_loop0
  have top : out.val.length ≤ Usize.max := out.property
  refine index_loop _ (fun k (r : alloc.vec.Vec ring.int192.I192) =>
    ∃ w, r.val = out.val.set (4 * first.val + j.val) w ∧ big w = b + ∑ l ∈ range k, 2 ^ (32 * l) * (G l : ℤ)) _ _ _ _ (by simp)
    ⟨out.val[4 * first.val + j.val]!, by rw [getElem!_pos out.val _ hx, List.set_getElem_self], by simpa using ho⟩ ?_ ?_
  · rintro l it it' r hl e ⟨w, hr, hw⟩
    have hl4 : l.val < 4 := by omega
    have lr : r.val.length = out.val.length := by rw [hr, List.length_set]
    simp only [draws.Draws.chain_loop0_loop1_loop0.body, e, bind_tc_ok, deref_mut_eq, secret_deref, Std.uncurry_apply_pair, Std.lift,
      alloc.vec.Vec.index_slice_index]
    refine spec_bind (array_get s hl4) ?_; rintro _ rfl
    refine spec_bind (array_get _ hj) ?_; rintro _ rfl
    have cl : (UScalar.cast .U32 l).val = l.val := by scalar_tac
    step as ⟨sh, hsh⟩
    refine spec_bind (shl_spec _ sh (by omega)) fun part hpart => ?_
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    refine spec_bind (get_usize r (by omega)) ?_; rintro _ rfl
    refine spec_bind (big_add _ _) fun z hz => ?_
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    refine spec_bind (put_usize r (i := i8) (by omega)) ?_
    rintro ⟨_, back⟩ hback
    refine (spec_ok _).2 ⟨_, rfl, z, by rw [hback, hr, h8, h7, List.set_set], ?_⟩
    have g := hG l.val
    have p : (2 : ℤ) ^ (32 * l.val) ≤ 2 ^ 96 := pow_le_pow_right₀ (by norm_num) (by omega)
    have e1 : big (Array.make 3#usize [(s.val[l.val]!).val[j.val]!, 0#u64, 0#u64]) = G l.val := by
      rw [big_make, ← hs l hl, laneSum]
      simpa using wrap_nat (n := ((s.val[l.val]!).val[j.val]!).val) ((lt64 _).trans (by norm_num))
    have s1 := sum_small hG (k := l.val + 1) (by omega)
    have s0 := sum_small hG (k := l.val) (by omega)
    rw [sum_range_succ] at s1
    have e2 : big part = 2 ^ (32 * l.val) * (G l.val : ℤ) := by
      rw [hpart, e1, hsh, cl, mul_comm, wrap_eq (by rw [abs_lt]; omega)]
    rw [abs_lt] at hb
    rw [hz, e2, h4, h3, hr, getElem!_pos (out.val.set _ _) _ (by simpa using hx), List.getElem_set_self, hw, sum_range_succ, add_assoc,
      wrap_eq (by rw [abs_lt]; omega)]
  · rintro it it' r e h
    simp only [draws.Draws.chain_loop0_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem write_loop {count used first : Usize} (hu : used.val ≤ 4) (hf : first.val < 2 ^ 24) {s : Sums} {G : ℕ → ℕ → ℕ}
    (hG : ∀ l x, G l x < 2 ^ 47) (hs : ∀ l < used.val, ∀ j < 4, laneSum s l j = G l (4 * first.val + j)) {b : ℤ} (hb : |b| < 2 ^ 160)
    {out : alloc.vec.Vec ring.int192.I192}
    (ho : Written (fun x w => big w = b + ∑ l ∈ range used.val, 2 ^ (32 * l) * (G l x : ℤ)) (big · = b) count.val (4 * first.val) out.val) :
    draws.Draws.chain_loop0_loop1 ⟨0#usize, 4#usize⟩ count used out first s ⦃ (r : alloc.vec.Vec ring.int192.I192) =>
      Written (fun x w => big w = b + ∑ l ∈ range used.val, 2 ^ (32 * l) * (G l x : ℤ)) (big · = b) count.val (4 * (first.val + 1)) r.val ⦄ := by
  unfold draws.Draws.chain_loop0_loop1
  refine index_loop _ (fun j (r : alloc.vec.Vec ring.int192.I192) => Written (fun x w => big w = b + ∑ l ∈ range used.val, 2 ^ (32 * l) * (G l x : ℤ))
    (big · = b) count.val (4 * first.val + j) r.val) _ _ _ _ (by simp) ho ?_ ?_
  · rintro j it it' r hj e hr
    have hj : j.val < 4 := hj
    simp only [draws.Draws.chain_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    split
    · have c : 4 * first.val + j.val < count.val := by scalar_tac
      have now := hr.2 _ c
      rw [if_neg (Nat.lt_irrefl _)] at now
      refine spec_bind (add_loop hu hj (G := fun l => G l (4 * first.val + j.val)) (fun l => hG l _) (fun l hl => hs l hl j hj)
        (by rw [hr.1]; exact c) hb now) ?_
      rintro r' ⟨w, e1, e2⟩
      exact (spec_ok _).2 ⟨_, rfl, e1 ▸ hr.set e2⟩
    · have c : count.val ≤ 4 * first.val + j.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, hr.1, fun x hx => ?_⟩
      have := hr.2 x hx
      rwa [if_pos (by omega)] at this ⊢
  · rintro it it' r e hr
    simp only [draws.Draws.chain_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

variable [X : Ext] {d : draws.Draws} {key s l} (hd : DrawsIs d key) (hs : Spells s l)
include hd hs
theorem four_spec (k : Usize) : draws.Draws.four d s k ⦃ r =>
    ∀ j < 4, r.lanes j = moulin_core.Ext.shake256 (Mldsa.read (stream key l k.val) (64 * j) 64) ⦄ := by
  unfold draws.Draws.four
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (stream_spec k hd hs) fun st hst => ?_
  simp only [deref_mut_eq, secret_deref, Std.uncurry_apply_pair, bind_tc_ok, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut, Std.lift]
  step with Mldsa.squeeze_spec st _ hst as ⟨t, y, h1, h2, h3⟩
  have l0 : (Array.repeat 256#usize 0#u8).to_slice.val.length = 256 := by rw [to_slice_val]; exact (Array.repeat 256#usize 0#u8).property
  rw [l0] at h1 h2
  have ly : y.val.length = 256 := h1
  have ey : bytes ((Array.repeat 256#usize 0#u8).from_slice y).val = Mldsa.read (stream key l k.val) 0 256 := by
    rw [Glaze.back_val (N := 256#usize) _ y ly, h2]
  generalize (Array.repeat 256#usize 0#u8).from_slice y = a at *
  have la : a.val.length = 256 := a.property
  have cut (j : ℕ) (hj : j < 4) : bytes ((a.val.drop (64 * j)).take 64) = Mldsa.read (stream key l k.val) (64 * j) 64 := by
    rw [bytes_take, bytes_drop, ey]
    refine List.ext_getElem (by simp only [Mldsa.read, List.length_take, List.length_drop, List.length_ofFn]; omega) fun i h1 h2 => ?_
    simp only [Mldsa.read, List.getElem_take, List.getElem_drop, List.getElem_ofFn, Nat.zero_add]
  step as ⟨s0, e0⟩
  simp only [moulin_core.hash.shake, UScalar.ofNatCore_val_eq, if_true, bind_tc_ok]
  step as ⟨s1, e1⟩
  step as ⟨s2, e2⟩
  step as ⟨s3, e3⟩
  simp only [moulin_core.hash.Four.new, Std.lift, bind_tc_ok, moulin_core.hash.Four.join]
  rw [if_pos (by simp [moulin_core.hash.opened])]
  refine (spec_ok _).2 fun j hj => ?_
  rw [← cut j hj]
  have last : (a.val.drop 192).take 64 = a.val.drop 192 := List.take_of_length_le (by rw [List.length_drop, la])
  interval_cases j <;> simp [moulin_core.hash.opened, parts, List.slice, *]

theorem chain_spec {c n last} (k count : Usize) (hc : IsChain c n last) (hn : count.val ≤ 2 ^ 24) :
    draws.Draws.chain d s k c count ⦃ r => r.val.map big = chain key l k.val n last count.val ∧
      ∀ x ∈ r.val, |big x| ≤ 155 * (weights n last).sum ⦄ := by
  obtain ⟨At, new, next⟩ := scan_wide
  unfold draws.Draws.chain
  refine spec_bind (four_spec hd hs k) fun four hf => spec_bind (new four) fun scan hscan => ?_
  refine spec_bind (pieces_spec hc) ?_
  rintro ⟨pieces, used⟩ ⟨lp, hu, fit, hp⟩
  generalize four.lanes = f at *
  have sl := sum_lt hc
  refine spec_bind (sum_spec hc) fun i hi => spec_bind (mul_u64_spec _ _) fun i1 h1 => spec_bind (big_negate _) fun i2 h2 => ?_
  have eb : big i2 = -(256 * (weights n last).sum) := by
    rw [h2, h1, hi, show BIAS.val = 256 by unfold BIAS; rfl, wrap_eq (x := _ * _) (by rw [abs_lt]; omega), wrap_eq (by rw [abs_lt]; omega)]
    ring
  refine spec_bind (Pₘ := fun (v : alloc.vec.Vec ring.int192.I192) => v.val = List.replicate count.val i2) ?_ fun out ho => ?_
  · exact spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun _ h => h.1
  simp only [secret_new, bind_tc_ok]
  step as ⟨m, hm⟩
  have len := weights_length n last
  have few : (weights n last).length ≤ 46 := by have := hc.2.2.1; split_ifs at len <;> omega
  unfold draws.Draws.chain_loop0
  refine index_loop _ (fun first (x : Scan × alloc.vec.Vec ring.int192.I192) => At x.1 f ((weights n last).length * first) ∧
    Written (fun x w => big w = -(256 * (weights n last).sum) + ∑ l ∈ range used.val, 2 ^ (32 * l) * (acc n last f l x : ℤ))
      (big · = -(256 * (weights n last).sum)) count.val (4 * first) x.2.val) _ _ _ _ (by simp) ⟨hscan, Written.start ho eb⟩ ?_ ?_
  · rintro first it it' ⟨scan, out⟩ hfi e ⟨hscan, ho⟩
    simp only [draws.Draws.chain_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun x => At x.1 f ((weights n last).length * (first.val + 1)) ∧
      ∀ l < used.val, ∀ j < 4, laneSum x.2 l j = partial' n last f first j l (weights n last).length) ?_ ?_
    · unfold draws.Draws.chain_loop0_loop0
      refine index_loop _ (fun t (x : Scan × Sums) => At x.1 f ((weights n last).length * first.val + t) ∧
        ∀ l < used.val, ∀ j < 4, laneSum x.2 l j = partial' n last f first j l t) _ _ _ _ (by simp)
        ⟨hscan, fun l hl j hj => laneSum_zero (by show _ < 4; omega) hj⟩ ?_ ?_
      · rintro t it it' ⟨scan, a⟩ ht e ⟨hscan, ha⟩
        have ht : t.val < pieces.val.length := by simpa using ht
        simp only [draws.Draws.chain_loop0_loop0.body, e, bind_tc_ok]
        refine spec_bind (next _ _ _ hscan) ?_
        rintro ⟨drawn, scan'⟩ ⟨hs', hdr⟩
        refine spec_bind (piece_loop (D := fun j => biased f j ((weights n last).length * first.val + t.val))
          (pc := piece32 (weight n last t)) hu ht (fun j hj => ?_) (fun l hl => ⟨hp t (lp ▸ ht) l hl, Nat.mod_lt _ (by decide)⟩)
          (fun l _ j _ => by have := partial_le n last f first j l t; omega) rfl ha) fun a' ha' =>
          (spec_ok _).2 ⟨_, rfl, hs', fun l hl j hj => by rw [ha' l hl j hj, partial', partial', sum_range_succ]⟩
        exact Int.natCast_inj.1 ((Int.natCast_mod _ 512).trans ((hdr j hj).trans (biased_eq ..).1.symm))
      · rintro it it' ⟨scan, a⟩ e h
        simp only [draws.Draws.chain_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simpa [lp, Nat.mul_succ] using h⟩
    rintro ⟨scan', a⟩ ⟨hs', ha⟩
    refine spec_bind (write_loop hu (by omega) (G := acc n last f) (acc_lt (by have := hc.2.2.1; omega) f) (fun l hl j hj => ?_)
      (by rw [abs_lt]; omega) ho) fun out' ho' => (spec_ok _).2 ⟨_, rfl, hs', ho'⟩
    rw [ha l hl j hj, acc, show (4 * first.val + j) / 4 = first.val by omega, show (4 * first.val + j) % 4 = j by omega]
  · rintro it it' ⟨scan, out⟩ e ⟨-, ho⟩
    simp only [draws.Draws.chain_loop0.body, e, bind_tc_ok]
    dsimp only at ho
    have all (x : ℕ) (hx : x < out.val.length) : big out.val[x] = value n last f x := by
      have := ho.2 x (ho.1 ▸ hx)
      rwa [if_pos (by have := ho.1; omega), getElem!_pos out.val _ hx, ← value_eq fit] at this
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [chain, ho.1]) fun x h1 h2 => ?_, fun x hx => ?_⟩
    · simp only [chain, List.getElem_map, List.getElem_range]
      rw [all, value, hf _ (Nat.mod_lt _ (by decide))]
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [all]; exact value_le ..

end Refine.GlazeLasting.Draws
