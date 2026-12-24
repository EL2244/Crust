import Refine.RimeEarned.Proof.Groups.Run.Commit.Tests
/-! # The points of round 3 -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn.Cm
variable {x : groups.run.KeyGen} {u : Run}
/-- The places of f_i, and the values there. -/
def places (u : Run) : List ℕ := 0 :: (u.others.filter (Derives u.d.ρ u.k.i)).map (· + 1)
def value (u : Run) (a : ℕ → ℤ) (w p : ℕ) : ℤ := if w = 0 then a p % prime else u.point u.k.i (w - 1) (w - 1) p
def Fixed (u : Run) (a : ℕ → ℤ) (ps : List U32) (vs : List (alloc.vec.Vec Poly)) : Prop :=
  nats ps = places u ∧ vs.length = ps.length ∧ ∀ c < ps.length, Words 7 (vs[c]!).val (value u a (nats ps)[c]!)
/-- The covered point for j. -/
def sentTo (u : Run) (a : ℕ → ℤ) (j : ℕ) : Bytes :=
  if Derives u.d.ρ u.k.i j then [] else packed 20 u.d.ρ.l fun p => (u.poly a (j + 1) p + u.point u.k.i j j p).val
omit [rime_earned.Ext] in
theorem residue_lt {X : ℕ → ZMod prime} (p : ℕ) : ((X p).val : ℤ) < 2 ^ 20 := by
  have np : NeZero prime := ⟨by decide⟩
  have : (X p).val < 2 ^ 20 := (ZMod.val_lt (X p)).trans (by decide)
  exact_mod_cast this
theorem first_call (v : Slice SignedPoly) {a} (hv : Holds 15 v.val a) (ha : Within 3840 (2 ^ 15) a) (o : alloc.vec.Vec Poly)
    (ho : o.val.length = 7) (n : Usize) (hn : n.val = 1792) :
    groups.run.KeyGen.fixed_points_loop0 ⟨0#usize, n⟩ v o ⦃ r => Words 7 r.val fun p => a p % prime ⦄ := by
  unfold groups.run.KeyGen.fixed_points_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec Poly) => r.val.length = 7 ∧
    ∀ p < k, (((r.val[p / 256]!).val[p % 256]!).val : ℤ) = a p % prime) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro c it it' r hc e ⟨a1, a2⟩
    have l15 := hv.1
    unfold groups.run.KeyGen.fixed_points_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨i, hi⟩; step as ⟨i1, h1⟩
    refine spec_bind (slice_index v i (by omega)) fun y hy => spec_bind (array_index y i1 (by simp; omega)) fun z hz => ?_
    have ez : z.val = a c.val := by rw [hz, hy, hi, h1]; exact hv.2 _ (by omega)
    have := ha c.val (by omega)
    refine spec_bind (reduce_signed_spec _ (by rw [show (core.convert.num.FromI64I32.from z).val = z.val by simp, ez]; push_cast at this; omega)) fun w hw => ?_
    step as ⟨i5, h5⟩
    refine spec_bind (vec_mut r i5 (by omega)) fun ⟨b, back⟩ ⟨hb, hback⟩ => ?_
    dsimp only at hb hback
    step as ⟨i6, h6⟩
    step as ⟨b2, h2⟩
    refine ⟨_, rfl, by simp [hback, a1], fun p hp => ?_⟩
    rw [hback, h2, hb, h5, set_word a1 c.val (by omega) i6 h6]
    split_ifs with q
    · rw [q, hw, ← ez]; simp
    · exact a2 p (by omega)
  · rintro it it' r e ⟨a1, a2⟩
    unfold groups.run.KeyGen.fixed_points_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, a1, fun p hp => a2 p (by omega)⟩
theorem fixed_call (h : Paired x u) (v : Slice SignedPoly) {a} (hv : Holds 15 v.val a) (ha : Within 3840 (2 ^ 15) a) :
    groups.run.KeyGen.fixed_points x v ⦃ ps vs => Fixed u a ps.val vs.val ⦄ := by
  have := @usize_big
  have p := h.party
  unfold groups.run.KeyGen.fixed_points
  refine spec_bind (class_l h.desc.cls) fun l hl => spec_bind (zero_rows l) fun z hz => ?_
  simp only [wipe.Wiped.new, bind_tc_ok, lift]
  step as ⟨i, hi⟩
  refine spec_bind (first_call v hv ha z (hl ▸ hz.1) i (by omega)) fun f hf => spec_bind (class_t h.desc.cls) fun t ht => ?_
  step as ⟨vs, hvs⟩
  · simp; omega
  refine spec_bind (n_call h.desc) fun n ⟨hn, lo, hi⟩ => ?_
  step as ⟨m, hm⟩
  unfold groups.run.KeyGen.fixed_points_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec Poly)) =>
    nats y.1.val = 0 :: (((List.range k).map (other u.k.i)).filter (Derives u.d.ρ u.k.i)).map (· + 1) ∧ y.2.val.length = y.1.val.length ∧
    ∀ c < y.1.val.length, Words 7 (y.2.val[c]!).val (value u a (nats y.1.val)[c]!)) _ _ _ _ (by simp) ⟨rfl, by rw [hvs]; rfl, fun c hc => ?_⟩ ?_ ?_
  · obtain rfl : c = 0 := by have : c < 1 := hc; omega
    rw [hvs]; exact hf
  · rintro b it it' ⟨ps, ws⟩ hb e ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    have hb : b.val < u.d.ρ.N - 1 := by omega
    have o := other_lt (i := u.k.i) hb
    have lp : ps.val.length ≤ b.val + 1 := by
      have := List.length_filter_le (fun j => decide (Derives u.d.ρ u.k.i j)) ((List.range b.val).map (other u.k.i))
      have e := congrArg List.length a1
      simp only [nats_length, List.length_cons, List.length_map, List.length_range] at e this
      omega
    unfold groups.run.KeyGen.fixed_points_loop1.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine spec_bind (other_call _ b (by omega)) fun j hj => ?_
    replace hj : j.val = other u.k.i b.val := p.1 ▸ hj
    refine spec_bind (derives_call h.desc x.i j (by omega) (by omega)) fun q hq => ?_
    rw [p.1, hj] at hq
    rw [List.range_succ, List.map_append, List.filter_append, List.map_singleton, List.filter_singleton]
    split_ifs with c
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by simpa [mt hq.2 c] using a1, a2, a3⟩
    refine spec_bind (other_call _ b (by omega)) fun j1 hj1 => ?_
    replace hj1 : j1.val = other u.k.i b.val := p.1 ▸ hj1
    have e4 : (UScalar.cast .U32 j1).val = j1.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    generalize UScalar.cast .U32 j1 = j4 at e4
    step as ⟨j5, h5⟩
    step as ⟨ps', hps⟩
    refine spec_bind (other_call _ b (by omega)) fun j6 hj6 => ?_
    replace hj6 : j6.val = other u.k.i b.val := p.1 ▸ hj6
    refine spec_bind (derived_call h x.i j6 b hb (.inl ⟨p.1, hj6⟩)) fun w hw => ?_
    step as ⟨ws', hws⟩
    have en : nats ps'.val = nats ps.val ++ [other u.k.i b.val + 1] := by rw [hps]; simp [nats, h5, e4, hj1]
    refine ⟨_, rfl, by dsimp only; rw [en, a1]; simp [hq.1 c], by simp [hps, hws, a2], fun d hd => ?_⟩
    dsimp only at hd ⊢
    rw [hps, List.length_append, List.length_singleton] at hd
    rw [en, hws]
    by_cases z : d = ps.val.length
    · rw [getElem!_pos (_ ++ [w]) d (by simp; omega), getElem!_pos (nats _ ++ _) d (by simp; omega), List.getElem_append_right (by omega),
        List.getElem_append_right (by simp; omega), List.getElem_singleton, List.getElem_singleton]
      rw [p.1, hj6] at hw
      exact hw.1
    · rw [getElem!_pos (_ ++ [w]) d (by simp; omega), getElem!_pos (nats _ ++ _) d (by simp; omega), List.getElem_append_left (by omega),
        List.getElem_append_left (by simp; omega), ← getElem!_pos ws.val d, ← getElem!_pos (nats ps.val) d]
      exact a3 d (by omega)
  · rintro it it' ⟨ps, ws⟩ e ⟨a1, a2, a3⟩
    unfold groups.run.KeyGen.fixed_points_loop1.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [places, Run.others, others_eq p.2, ← hn, ← hm]; exact a1, a2, a3⟩
theorem poly_call (h : Paired x u) {a} (ps : Slice U32) (vs : Slice (alloc.vec.Vec Poly)) (hf : Fixed u a ps.val vs.val) (y : U32) (hy : y.val < 64) :
    groups.points.through ps vs y ⦃ r => Residues 7 r.val (u.poly a y.val) ⦄ := by
  have hN : u.d.ρ.N ≤ 25 := by have := h.desc.cls.three.nums.1; omega
  refine spec_mono (through_call ps vs ?_ ?_ ?_ hf.2.1 (value u a) hf.2.2 y hy) fun r hr => ?_
  · rw [hf.1, places, List.nodup_cons]
    exact ⟨by simp, ((List.nodup_range.erase _).filter _).map fun _ _ e => Nat.succ_injective e⟩
  · rw [hf.1, places]
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · norm_num
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
      have := List.mem_range.1 (List.mem_of_mem_erase (List.mem_filter.1 hj).1)
      omega
  · rw [← nats_length, hf.1]; simp [places]
  · rw [hf.1] at hr
    refine (congrArg (Residues 7 r.val) (funext fun p => ?_)).mp hr
    unfold Run.poly places value
    congr 1
    funext w
    split_ifs
    · exact ZMod.intCast_mod _ _
    · rfl
theorem packed_res (v : Slice Poly) {l X} (e : v.val = l) (h : Residues 7 l X) :
    groups.points.packed v ⦃ r => bytes r.val = packed 20 7 fun p => (X p).val ⦄ := packed_call v (e ▸ h) fun p _ => residue_lt p
theorem covered_call (h : Paired x u) {a} (ps : Slice U32) (vs : Slice (alloc.vec.Vec Poly)) (hf : Fixed u a ps.val vs.val) (b : Usize)
    (hb : b.val < u.d.ρ.N - 1) : groups.run.KeyGen.covered x ps vs b ⦃ r => bytes r.val = sentTo u a (other u.k.i b.val) ⦄ := by
  have p := h.party
  have o := other_lt (i := u.k.i) hb
  have l7 := h.desc.cls.three.nums.2.1
  have hN : u.d.ρ.N ≤ 25 := by have := h.desc.cls.three.nums.1; omega
  unfold groups.run.KeyGen.covered sentTo
  refine spec_bind (other_call _ b (by omega)) fun j hj => ?_
  rw [p.1] at hj
  refine spec_bind (derives_call h.desc x.i j (by omega) (by omega)) fun q hq => ?_
  rw [p.1, hj] at hq
  by_cases c : q = true
  · rw [if_pos c, if_pos (hq.1 c)]; exact (spec_ok _).2 rfl
  rw [if_neg c, if_neg (mt hq.2 c)]
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, to_vec_eq, ct.open_slice, Std.uncurry_apply_pair]
  have e4 : (UScalar.cast .U32 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  generalize UScalar.cast .U32 j = j4 at e4
  step as ⟨j5, h5⟩
  refine spec_bind (poly_call h ps vs hf j5 (by omega)) fun t ht => spec_bind (derived_call h x.i j b hb (.inl ⟨p.1, hj⟩)) fun w hw =>
    spec_bind (add_times_call _ _ 1#u32 (n := 7) ht (by rw [deref_val]; exact hw.1)) fun s hs =>
    spec_bind (packed_res _ (deref_val _) hs) fun z hz => (spec_ok _).2 ?_
  rw [h5, e4, hj, p.1] at hz
  rw [vec_mk_val, deref_val, hz, l7]
  exact packed_congr _ _ fun r _ => by rw [show ((1#u32).val : ZMod prime) = 1 from Nat.cast_one, one_mul]
theorem points_call (h : Paired x u) (v : Slice SignedPoly) {a} (hv : Holds 15 v.val a) (ha : Within 3840 (2 ^ 15) a) :
    groups.run.KeyGen.points x v ⦃ out x' => out.val.length = u.d.ρ.N - 1 ∧
      (∀ b < u.d.ρ.N - 1, bytes (out.val[b]!).val = sentTo u a (other u.k.i b)) ∧ ∃ s, x' = { x with share := s } ∧ Residues 7 s.val fun p =>
        u.poly a (u.k.i + 1) p + ((u.others.filter (Derives u.d.ρ · u.k.i)).map fun j => (u.point j u.k.i j p : ZMod prime)).sum ⦄ := by
  have := @usize_big
  have p := h.party
  unfold groups.run.KeyGen.points
  refine spec_bind (fixed_call h v hv ha) fun ⟨ps, vs⟩ hf => ?_
  have hf : Fixed u a (alloc.vec.Vec.deref ps).val (alloc.vec.Vec.deref vs).val := by rw [deref_val, deref_val]; exact hf
  have hN : u.d.ρ.N ≤ 25 := by have := h.desc.cls.three.nums.1; omega
  simp only [lift, bind_tc_ok, Std.uncurry_apply_pair]
  have e4 : (UScalar.cast .U32 x.i).val = u.k.i := by rw [UScalar.cast_val_eq, ← p.1]; exact Nat.mod_eq_of_lt (by simp; omega)
  generalize UScalar.cast .U32 x.i = j4 at e4
  step as ⟨j5, h5⟩
  refine spec_bind (poly_call h _ _ hf j5 (by omega)) fun t ht => spec_bind (n_call h.desc) fun n ⟨hn, lo, _⟩ => ?_
  rw [h5, e4] at ht
  step as ⟨m, hm⟩
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec Poly × alloc.vec.Vec (alloc.vec.Vec U8) => y.2.val.length = u.d.ρ.N - 1 ∧
    (∀ b < u.d.ρ.N - 1, bytes (y.2.val[b]!).val = sentTo u a (other u.k.i b)) ∧ Residues 7 y.1.val fun p =>
      u.poly a (u.k.i + 1) p + ((u.others.filter (Derives u.d.ρ · u.k.i)).map fun j => (u.point j u.k.i j p : ZMod prime)).sum) ?_
    fun ⟨s, out⟩ hy => (spec_ok _).2 ⟨hy.1, hy.2.1, s, rfl, hy.2.2⟩
  unfold groups.run.KeyGen.points_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec Poly × alloc.vec.Vec (alloc.vec.Vec U8)) => y.2.val.length = k ∧
    (∀ b < k, bytes (y.2.val[b]!).val = sentTo u a (other u.k.i b)) ∧ Residues 7 y.1.val fun p => u.poly a (u.k.i + 1) p +
      ((((List.range k).map (other u.k.i)).filter (Derives u.d.ρ · u.k.i)).map fun j => (u.point j u.k.i j p : ZMod prime)).sum)
    _ _ _ _ (by simp) ⟨rfl, by simp, by simpa using ht⟩ ?_ ?_
  · rintro b it it' ⟨s, out⟩ hb e ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    have hb : b.val < u.d.ρ.N - 1 := by omega
    have o := other_lt (i := u.k.i) hb
    unfold groups.run.KeyGen.points_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (covered_call h _ _ hf b hb) fun w hw => ?_
    step as ⟨out', ho⟩
    have fine : out'.val.length = b.val + 1 ∧ ∀ c < b.val + 1, bytes (out'.val[c]!).val = sentTo u a (other u.k.i c) := by
      refine ⟨by simp [ho, a1], fun c hc => ?_⟩
      rw [ho, getElem!_pos (_ ++ [w]) c (by simp; omega)]
      by_cases z : c = b.val
      · rw [List.getElem_append_right (by omega), List.getElem_singleton, hw, z]
      · rw [List.getElem_append_left (by omega), ← a2 c (by omega), getElem!_pos out.val c]
    refine spec_bind (other_call _ b (by omega)) fun j hj => ?_
    replace hj : j.val = other u.k.i b.val := p.1 ▸ hj
    refine spec_bind (derives_call h.desc j x.i (by omega) (by omega)) fun q hq => ?_
    rw [p.1, hj] at hq
    rw [List.range_succ, List.map_append, List.filter_append, List.map_singleton, List.filter_singleton]
    split_ifs with c
    swap
    · exact (spec_ok _).2 ⟨_, rfl, fine.1, fine.2, by simpa [mt hq.2 c] using a3⟩
    refine spec_bind (other_call _ b (by omega)) fun j1 hj1 => ?_
    replace hj1 : j1.val = other u.k.i b.val := p.1 ▸ hj1
    refine spec_bind (derived_call h j1 x.i b hb (.inr ⟨hj1, p.1⟩)) fun y hy =>
      spec_bind (add_times_call _ _ 1#u32 (n := 7) a3 (by rw [deref_val]; exact hy.1)) fun s' hs' => (spec_ok _).2 ⟨_, rfl, fine.1, fine.2, ?_⟩
    refine (congrArg (Residues 7 s'.val) (funext fun r => ?_)).mp hs'
    simp [hq.1 c, hj1, p.1, add_assoc]
  · rintro it it' ⟨s, out⟩ e hy
    unfold groups.run.KeyGen.points_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [Run.others, others_eq p.2, ← hn, ← hm]; exact hy⟩
end Rn.Cm
end Refine.RimeEarned.Groups
