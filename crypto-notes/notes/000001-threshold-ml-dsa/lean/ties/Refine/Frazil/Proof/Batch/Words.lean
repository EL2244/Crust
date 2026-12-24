import Refine.Frazil.Proof.Batch.Base
import Refine.Frazil.Proof.Draw.Modulus
import Refine.SeedEngine.Proof.Large
/-! # The calls on vectors of words -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)
open Refine.SeedEngine.Proof.Roots (sget vget vmut vmut' set_same set_other rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at each_loop cast_mod cut_spec bit_val)
open Refine.SeedEngine.Proof (two_pow_G along_congr digits_eq bit_eq)
open Refine.Frazil.Proof
variable {m count : ℕ}

theorem place_lt {c i : ℕ} (hc : c < m) (hi : i < count) : c * count + i < m * count :=
  lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right count (Nat.succ_le_of_lt hc))
theorem nats_eq {ty : UScalarTy} {l : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (hl : l.length = n) (h : ∀ j < n, (l[j]!).val = f j) :
    nats l = (List.range n).map f := by
  refine List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_
  rw [← getElem!_pos (nats l) j h1, nats_at, h j (by simpa using h2), List.getElem_map, List.getElem_range]
theorem get_mem {α : Type} [Inhabited α] {l : List α} {j : ℕ} (h : j < l.length) : l[j]! ∈ l := by
  rw [getElem!_pos l j h]; exact List.getElem_mem _
theorem lend {α : Type} (v : alloc.vec.Vec α) : lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ u, (back u).val = u.val ⦄ := by
  simp only [lift, alloc.vec.Vec.deref_mut, spec_ok]
  exact ⟨rfl, fun _ => rfl⟩
theorem get_drop {α : Type} [Inhabited α] (l : List α) (a j : ℕ) : (l.drop a)[j]! = l[a + j]! := by
  simp [List.getElem!_eq_getElem?_getD]

theorem zeros_spec (k : Usize) : alloc.vec.from_elem core.clone.CloneU64 0#u64 k ⦃ v => v.val.length = k.val ∧
    ∀ m n count i, laneG m n count v.val i = 0 ⦄ := by
  refine spec_mono (alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 k rfl) fun v h => ⟨by simp [h.1], fun m n count i => ?_⟩
  simp only [laneG, along]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [nats_at, h.1]
  by_cases g : c * count + i < k.val <;> simp [g]
theorem minus_spec (x : Slice U64) (h : x.val.length = m * count) : batch.minus x ⦃ v => v.val.length = m * count ∧
    ∀ n ≤ 64, ∀ i < count, laneG m n count v.val i = -laneG m n count x.val i ⦄ := by
  unfold batch.minus batch.minus_loop
  step as ⟨z, hz, lz⟩
  refine spec_mono (rewrite_loop _ (fun j (v : U64) => v.val = (2 ^ 64 - (x.val[j]!).val) % 2 ^ 64) _ _ (by simpa using lz) ?_ ?_)
    fun r ⟨l, p⟩ => ⟨by simpa [h] using l, fun n hn i hi => ?_⟩
  · rintro i it it' y hi nx l -
    have hi : i.val < x.val.length := by simpa using hi
    have l : y.val.length = x.val.length := by simpa using l
    simp only [batch.minus_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget x i hi]
    step as ⟨t, ht⟩
    simp only [vmut' y i (by omega), bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨t, ht, rfl⟩
  · rintro it it' y nx
    simp only [batch.minus_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · simp only [laneG, along, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have two : (2 : GR m n) ^ 64 = 0 := two_pow_G m hn
    rw [nats_at, nats_at, p _ (by simpa [h] using place_lt (Finset.mem_range.1 hc) hi), cast_mod two,
      Nat.cast_sub (show (x.val[c * count + i]!).val ≤ 2 ^ 64 from (x.val[c * count + i]!).hBounds.le)]
    rw [Nat.cast_pow, Nat.cast_ofNat, two]; ring
theorem lay_spec (both x : Slice U64) (a k : Usize) (ha : a.val < 2) (hk : k.val < 2 ^ 12) (hb : 2816 * (k.val + 1) ≤ both.val.length)
    (hx : places a.val * (k.val + 1) ≤ x.val.length) : batch.lay both x a k ⦃ r => r.val.length = both.val.length ∧ ∀ j,
      (r.val[j]!).val = if 2816 * k.val + 1280 * a.val ≤ j ∧ j < 2816 * k.val + 1280 * a.val + places a.val then
        (x.val[places a.val * k.val + (j - (2816 * k.val + 1280 * a.val))]!).val * 2 ^ a.val % 2 ^ 64 else (both.val[j]!).val ⦄ := by
  have gamma_is := GAMMA_val; have both_is := BOTH_val; have circle_is := CIRCLE_val
  have big := big
  have pl := places_le a.val
  have fit : 1280 * a.val + places a.val ≤ 2816 := by unfold places; split <;> omega
  unfold batch.lay batch.lay_loop
  step as ⟨i, hi⟩
  step with places_spec as ⟨i1, hi1⟩
  have hi1 : i1.val = 1280 := hi1
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have e3 : i3.val = 2816 * k.val + 1280 * a.val := by rw [hi3, hi2, hi, hi1, BOTH_val]; omega
  step as ⟨s, back, hs, ls, hback⟩
  step with places_spec as ⟨i4, hi4⟩
  have b4 : i4.val * k.val ≤ 1536 * 2 ^ 12 := Nat.mul_le_mul (by omega) hk.le
  step as ⟨i5, hi5⟩
  rw [Nat.mul_succ] at hx
  step as ⟨f, hf, lf⟩
  step with places_spec as ⟨i6, hi6⟩
  have ls : s.val.length = both.val.length - i3.val := ls
  have lf : f.val.length = x.val.length - i5.val := lf
  rw [hi4] at hi5
  refine spec_bind (each_loop _ (fun j (v : U64) => v.val = (f.val[j]!).val * 2 ^ a.val % 2 ^ 64) _ _ (by omega) ?_ ?_)
    fun r ⟨l, p, q⟩ => (spec_ok _).2 ⟨by rw [hback, List.length_setSlice!], fun j => ?_⟩
  · rintro j it it' y hj nx l -
    simp only [batch.lay_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget f j (by omega)]
    have hy : j.val < y.val.length := by omega
    step as ⟨t, ht⟩
    step as ⟨u, hu⟩
    refine ⟨t, ?_, by rw [hu]⟩
    rw [ht, Nat.shiftLeft_eq]; simp [U64.size, U64.numBits]
  · rintro it it' y nx
    simp only [batch.lay_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rw [hback, ← e3]
    by_cases c : j < i3.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ c, if_neg (by omega)]
    · by_cases d : j < both.val.length
      · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, d⟩]
        split
        · rw [p _ (by omega), hf, get_drop, hi5]
        · rw [q _ (by omega), hs, get_drop, show i3.val + (j - i3.val) = j by omega]
      · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), if_neg (by omega)]
theorem joined_spec (first second : Slice U64) (runs : Usize) (hr : runs.val = m * count ∧ runs.val ≤ 2 ^ 12)
    (h₁ : first.val.length = m * (1280 * count)) (h₂ : second.val.length = m * (1536 * count)) :
    batch.joined first second runs ⦃ v => v.val.length = m * (2816 * count) ∧ ∀ n ≤ 64, ∀ k < 2816 * count,
      laneG m n (2816 * count) v.val k = if k % 2816 < 1280 then laneG m n (1280 * count) first.val (1280 * (k / 2816) + k % 2816)
        else 2 * laneG m n (1536 * count) second.val (1536 * (k / 2816) + (k % 2816 - 1280)) ⦄ := by
  have gamma_is := GAMMA_val; have both_is := BOTH_val; have circle_is := CIRCLE_val
  have big := big
  have l₁ : first.val.length = 1280 * runs.val := by rw [h₁, hr.1]; ring
  have l₂ : second.val.length = 1536 * runs.val := by rw [h₂, hr.1]; ring
  have := hr.2
  unfold batch.joined batch.joined_loop
  step as ⟨i, hi⟩
  step as ⟨z, hz, lz⟩
  have lz : z.val.length = 2816 * runs.val := by rw [show z.val.length = i.val from lz, hi, BOTH_val]; ring
  refine spec_mono (index_loop _ (fun d (v : alloc.vec.Vec U64) => v.val.length = 2816 * runs.val ∧ ∀ g < d, ∀ j < 2816,
      (v.val[2816 * g + j]!).val = if j < 1280 then (first.val[1280 * g + j]!).val else (second.val[1536 * g + (j - 1280)]!).val * 2 % 2 ^ 64)
      (fun v => v.val.length = 2816 * runs.val ∧ ∀ g < runs.val, ∀ j < 2816,
      (v.val[2816 * g + j]!).val = if j < 1280 then (first.val[1280 * g + j]!).val else (second.val[1536 * g + (j - 1280)]!).val * 2 % 2 ^ 64)
      _ _ _ (by simp) ⟨lz, fun g hg => by simp at hg⟩ ?_ ?_) fun v ⟨l, p⟩ => ⟨by rw [l, hr.1]; ring, fun n hn k hk => ?_⟩
  · rintro d it it' y hd nx ⟨l, p⟩
    simp only [batch.joined_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (lend y) fun ⟨s, back⟩ ⟨es, eb⟩ => ?_
    refine spec_bind (lay_spec s first 0#usize d (by simp) (by omega) (by rw [es]; omega) (by simp [places]; omega)) fun s1 ⟨l1, p1⟩ => ?_
    refine spec_bind (lend (back s1)) fun ⟨s2, back2⟩ ⟨es2, eb2⟩ => ?_
    rw [eb] at es2
    refine spec_bind (lay_spec s2 second 1#usize d (by simp) (by omega) (by rw [es2, l1, es]; omega) (by simp [places]; omega))
      fun s3 ⟨l3, p3⟩ => (spec_ok _).2 ⟨_, rfl, by rw [eb2, l3, es2, l1, es, l], fun g hg j hj => ?_⟩
    simp only [show (0#usize : Usize).val = 0 from rfl, show (1#usize : Usize).val = 1 from rfl, places, if_true, one_ne_zero, if_false,
      pow_zero, pow_one, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at p1 p3
    rw [eb2, p3, es2, p1, es]
    by_cases c : g = d.val
    · subst c
      by_cases b : j < 1280
      · rw [if_neg (by omega), if_pos (by omega), if_pos b, Nat.add_sub_cancel_left,
          Nat.mod_eq_of_lt (show _ < 2 ^ 64 from (first.val[1280 * d.val + j]!).hBounds)]
      · rw [if_pos (by omega), if_neg b, show 2816 * d.val + j - (2816 * d.val + 1280) = j - 1280 by omega]
    · rw [if_neg (by omega), if_neg (by omega), p g (by omega) j hj]
  · rintro it it' y nx h
    simp only [batch.joined_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
  · have two : (2 : GR m n) ^ 64 = 0 := two_pow_G m hn
    have key (c : ℕ) (hc : c < m) := p (c * count + k / 2816) (hr.1 ▸ place_lt hc (by omega)) (k % 2816) (Nat.mod_lt _ (by norm_num))
    have at' (c : ℕ) : c * (2816 * count) + k = 2816 * (c * count + k / 2816) + k % 2816 := by
      have := Nat.div_add_mod k 2816
      rw [Nat.mul_add, Nat.mul_left_comm c]; omega
    simp only [laneG, along, nats_at]
    split
    · refine Finset.sum_congr rfl fun c hc => ?_
      rw [at', key c (Finset.mem_range.1 hc), if_pos ‹_›, show 1280 * (c * count + k / 2816) + k % 2816 =
        c * (1280 * count) + (1280 * (k / 2816) + k % 2816) by ring]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [at', key c (Finset.mem_range.1 hc), if_neg ‹_›, cast_mod two, show 1536 * (c * count + k / 2816) + (k % 2816 - 1280) =
        c * (1536 * count) + (1536 * (k / 2816) + (k % 2816 - 1280)) by ring]
      push_cast; ring
theorem gap_spec (a b : Slice U64) (ha : Sized 128 P a.val) (hb : Sized 128 P b.val) : batch.gap a b ⦃ v =>
    nats v.val = residues 128 fun i => ((nats a.val)[i]! - (nats b.val)[i]! : ZMod P) ⦄ := by
  unfold batch.gap batch.gap_loop
  step as ⟨z, hz⟩
  have ez : z.val = a.val := by rw [hz]; rfl
  refine spec_mono (rewrite_loop _ (fun j (v : U64) => v.val = ((nats a.val)[j]! - (nats b.val)[j]! : ZMod P).val) _ _
    (by rw [ez, ha.1, GAMMA_val]) ?_ ?_) fun r ⟨l, p⟩ => nats_eq (by simpa using l) fun j hj => p j (by simpa using hj)
  · rintro i it it' y hi nx l e
    have hi : i.val < 128 := by simpa using hi
    have l : y.val.length = 128 := by simpa using l
    have := ha.1
    have := hb.1
    simp only [batch.gap_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget y i (by omega), sget b i (by omega), e, ez]
    refine spec_bind ((Large.inP_holds.2.2.2.2.1 _ _ (ha.2 _ (get_mem (by omega)))).1 (hb.2 _ (get_mem (by omega)))).2 fun t ht => ?_
    simp only [vmut y i (by omega), bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨t, ?_, rfl⟩
    rw [nats_at, nats_at]
    exact ((congrArg ZMod.val ht.2).symm.trans (ZMod.val_cast_of_lt ht.1)).symm
  · rintro it it' y nx
    simp only [batch.gap_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
theorem part_spec (x : Slice U64) (t c len k n : Usize) (hm : Degree k.val) (hn : 1 ≤ n.val ∧ n.val < 64) (ht : t.val < c.val)
    (h0 : 0 < len.val) (hx : x.val.length = k.val * (len.val * c.val)) : batch.part x (t, c, len) k n ⦃ v =>
      nats v.val = planes len.val fun i => laneG k.val n.val (len.val * c.val) x.val (len.val * t.val + i) ⦄ := by
  have top : k.val * (len.val * c.val) ≤ Usize.max := hx ▸ x.property
  have one : k.val * len.val ≤ k.val * (len.val * c.val) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  unfold batch.part batch.part_loop
  simp only [Std.uncurry_apply_pair]
  step as ⟨i, hi⟩
  refine spec_bind (index_loop _ (fun d (v : alloc.vec.Vec U64) => v.val.length = d * len.val ∧
      ∀ e < d, ∀ j < len.val, v.val[e * len.val + j]! = x.val[e * (len.val * c.val) + (len.val * t.val + j)]!)
      (fun v => v.val.length = k.val * len.val ∧
      ∀ e < k.val, ∀ j < len.val, v.val[e * len.val + j]! = x.val[e * (len.val * c.val) + (len.val * t.val + j)]!)
      _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], fun e he => by simp at he⟩ ?_ ?_) fun v ⟨l, p⟩ => ?_
  · rintro d it it' y hd nx ⟨l, p⟩
    have in1 : c.val * d.val + t.val + 1 ≤ k.val * c.val := by have := place_lt hd ht; rw [Nat.mul_comm d.val] at this; omega
    have in2 : len.val * (c.val * d.val + t.val) + len.val ≤ k.val * (len.val * c.val) := by
      rw [← Nat.mul_succ, Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ in1
    have in3 : k.val * c.val ≤ k.val * (len.val * c.val) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h0)
    have in4 : d.val * len.val + len.val ≤ k.val * len.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hd
    simp only [batch.part_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨j0, h0⟩
    step as ⟨j1, h1⟩
    have e1 : j1.val = c.val * d.val + t.val := by rw [h1, h0]
    rw [← e1] at in2
    step as ⟨j2, h2⟩
    step as ⟨s, hs, ls⟩
    have hl : len.val ≤ s.val.length := by rw [show s.val.length = x.val.length - j2.val from ls]; omega
    step as ⟨s1, hs1, ls1⟩
    have ls1 : s1.val.length = len.val := ls1
    refine spec_bind (extend_spec' core.clone.CloneU64 (fun _ => rfl) y s1 (by omega)) fun o ho =>
      (spec_ok _).2 ⟨_, rfl, by rw [ho, List.length_append, l, ls1, Nat.succ_mul], fun e he j hj => ?_⟩
    rw [ho]
    by_cases g : e = d.val
    · subst g
      have : (y.val ++ s1.val)[d.val * len.val + j]! = s1.val[j]! := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right, l]
      rw [this, hs1, show d.val * (len.val * c.val) + (len.val * t.val + j) = j2.val + j by rw [h2, e1]; ring, ← get_drop, ← hs]
      simp [List.getElem!_eq_getElem?_getD, List.slice, hj]
    · have : e * len.val + j < y.val.length := l ▸ place_lt (by omega) hj
      rw [← p e (by omega) j hj]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left this]
  · rintro it it' y nx h
    simp only [batch.part_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
  · refine spec_bind (lend v) fun ⟨s, back⟩ ⟨es, eb⟩ => spec_bind (cut_spec s n hn.2) fun s1 e1 => (spec_ok _).2 ?_
    rw [eb, e1, es]
    refine planes_of hm hn.1 l fun j hj => ?_
    simp only [laneG, along, nats_at]
    exact Finset.sum_congr rfl fun e he => by rw [p e (Finset.mem_range.1 he) j hj]
theorem add_scaled_spec {x : draw.Modulus} {M : ℕ} (hx : IsModulus x M) (into shown : Slice U64) (under : U64) (hu : 0 < under.val)
    (hi : ∀ a ∈ into.val, a.val < M) (hs : into.val.length ≤ shown.val.length ∧ ∀ e ∈ shown.val, e.val < under.val) :
    batch.add_scaled x into shown under ⦃ r => nats r.val = plusScaled M under.val into.val.length into.val shown.val ⦄ := by
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hx.range.1
  unfold batch.add_scaled batch.add_scaled_loop
  refine spec_mono (each_loop _ (fun j (v : U64) => v.val =
      (((nats into.val)[j]! + near M ((nats shown.val)[j]! : ZMod under.val) : ℕ) : ZMod M).val) _ _ (by simp) ?_ ?_)
    fun r ⟨l, p, _⟩ => nats_eq l fun j hj => p j (by simpa using hj)
  · rintro i it it' y hj nx l e
    have hj : i.val < into.val.length := by simpa using hj
    have := hs.1
    simp only [batch.add_scaled_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget y i (by omega), sget shown i (by omega), e]
    refine spec_bind (Draw.scaled_spec hx _ _ hu) fun s es => ?_
    refine spec_bind (Draw.add_spec hx _ _ (hi _ (get_mem hj)) (es ▸ Nat.mod_lt _ hM)) fun a ea => ?_
    step as ⟨t, ht⟩
    refine ⟨_, ?_, by rw [ht]⟩
    rw [ea, es, ZMod.val_natCast, nats_at, nats_at, near, ZMod.val_cast_of_lt (hs.2 _ (get_mem (by omega))), Nat.add_mod_mod]
  · rintro it it' y nx
    simp only [batch.add_scaled_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
theorem point_spec (planes : Slice U64) (k t : Usize) (w : ℕ) (hm : Degree k.val) (hp : planes.val.length = k.val * w)
    (hw : w < 2 ^ 20) (ht : t.val < 64 * w) : batch.point planes k t ⦃ b => IsE k.val b (lane k.val w planes.val t.val) ⦄ := by
  have big := big
  have k8 : 0 < k.val ∧ k.val ≤ 8 := by rcases hm with e | e | e <;> omega
  unfold batch.point batch.point_loop
  refine index_loop _ (fun d (b : U8) => b.val < 2 ^ d ∧ ∀ c < d, b.val.testBit c = bit planes.val (64 * (c * w) + t.val)) _ _ _ _
    (by simp) ⟨by simp, fun c hc => by simp at hc⟩ ?_ ?_
  · rintro d it it' b hd nx ⟨lt, p⟩
    have room : d.val * (k.val * w) ≤ 8 * (8 * 2 ^ 20) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul k8.2 hw.le)
    have inside : d.val * w + t.val / 64 < k.val * w := place_lt hd (by omega)
    have small : k.val * w ≤ 8 * 2 ^ 20 := Nat.mul_le_mul k8.2 hw.le
    simp only [batch.point_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have el : (Slice.len planes).val = k.val * w := by simpa using hp
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have e2 : i2.val = d.val * w := by rw [h2, h1, el, Nat.mul_left_comm, Nat.mul_div_cancel_left _ k8.1]
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    have e4 : i4.val = d.val * w + t.val / 64 := by rw [h4, e2, h3]
    simp only [sget planes i4 (by omega), bind_tc_ok]
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    simp only [lift, bind_tc_ok]
    step as ⟨i10, h10⟩
    have one : (UScalar.cast .U8 (i7 &&& 1#u64)).val = (bit planes.val (64 * (d.val * w) + t.val)).toNat := by
      have e : (i7 &&& 1#u64).val = (bit planes.val (64 * (d.val * w) + t.val)).toNat := by
        rw [UScalar.val_and, h7, show (1#u64 : U64).val = 1 from rfl, SeedEngine.Proof.Gr.bit_val, bit_eq, e4, h6,
          show (64 * (d.val * w) + t.val) / 64 = d.val * w + t.val / 64 by omega, show (64 * (d.val * w) + t.val) % 64 = t.val % 64 by omega]
      rw [UScalar.cast_val_eq, e]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Bool.toNat_le _) (by decide))
    have pw : 2 ^ d.val ≤ 2 ^ 7 := Nat.pow_le_pow_right two_pos (by omega)
    have e10 : i10.val = (bit planes.val (64 * (d.val * w) + t.val)).toNat * 2 ^ d.val := by
      rw [h10, one, Nat.shiftLeft_eq]
      refine Nat.mod_eq_of_lt ?_
      have := Nat.mul_le_mul_right (2 ^ d.val) (Bool.toNat_le (bit planes.val (64 * (d.val * w) + t.val)))
      simp only [U8.size, U8.numBits, UScalarTy.numBits]; omega
    refine ⟨_, rfl, ?_, fun c hc => ?_⟩
    · rw [UScalar.val_or]
      refine Nat.or_lt_two_pow (by rw [pow_succ]; omega) ?_
      have := Nat.mul_le_mul_right (2 ^ d.val) (Bool.toNat_le (bit planes.val (64 * (d.val * w) + t.val)))
      rw [e10, pow_succ]; omega
    · rw [UScalar.val_or, Nat.testBit_or, e10, Nat.testBit_mul_two_pow]
      by_cases g : c = d.val
      · subst g
        rw [Nat.testBit_lt_two_pow lt]
        cases bit planes.val (64 * (d.val * w) + t.val) <;> simp
      · rw [p c (by omega)]; simp [show ¬ d.val ≤ c by omega]
  · rintro it it' b nx ⟨lt, p⟩
    simp only [batch.point_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, lt, ?_⟩
    rw [inE, digits_eq _ lt, lane]
    exact Finset.sum_congr rfl fun c hc => by rw [p c (Finset.mem_range.1 hc)]

end Refine.Frazil.Batch
