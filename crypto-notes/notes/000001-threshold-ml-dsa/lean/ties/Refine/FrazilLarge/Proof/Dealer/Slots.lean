import Refine.FrazilLarge.Proof.Dealer.Test
import Refine.FrazilLarge.Proof.Profile.Parts
import Refine.LargeEngine.Proof.Pointed
/-! The slots of the stored wires. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share Vectors)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA)
open Refine.Mldsa (vq AllRed IsMatrix Gives used matrixOf read)
open Refine.SeedEngine.Proof Calls
open Refine.Frazil (publicKey)
open Refine.Frazil.Proof.Keys (publicKey_length publicKey_take matrix_eq reds t_length nats_flat pack_length pack_inj unpackQ_some
  unpackQ_pack flat_inj flat_length flattened flattened_mut nats_inj nats_lt full_slice split_length split_lt pack_split grown)
open Refine.LargeEngine.Calls
namespace Proof.Dealer
open Refine.LargeEngine.Proof

section
variable {ρ : Ring} {Self : Type} {ty : UScalarTy}
theorem plane_set (e : ρ ≠ .Bit) {n i : ℕ} {l : List (UScalar ty)} {f : ℕ → ℤ} (h : Plane ρ n l f) (hi : i < n) {v : UScalar ty} {y : ℤ}
    (lt : v.val < LargeEngine.size ρ) (hv : (v.val : ZMod (LargeEngine.size ρ)) = y) : Plane ρ n (l.set i v) (Function.update f i y) := by
  have l1 : l.length = n := by rw [h.length, wordsFor_of_ne e]
  refine plane_of_see (by simp [h.length]) (h.reduced.set _ fun _ => lt) fun j hj => ?_
  rw [per_of_ne e, wordsFor_of_ne e, Nat.one_mul] at hj
  rw [see_set, per_of_ne e, Nat.div_one, if_pos hj, h.see, if_pos hj]
  by_cases c : j = i
  · subst c
    rw [if_pos ⟨rfl, by omega⟩, Function.update_self, ← hv]
    cases ρ <;> first | rfl | exact absurd rfl e
  · rw [if_neg fun d => c d.1, Function.update_of_ne c]
/-- A word of the first plane is set. -/
theorem holds_set (e : ρ ≠ .Bit) {x : Planes Self (UScalar ty)} {g : Grid} (h : Holds ρ x g) (hp : 0 < g.planes) {i : Usize} (hi : i.val < g.count)
    {v : UScalar ty} {y : ℤ} (lt : v.val < LargeEngine.size ρ) (hv : (v.val : ZMod (LargeEngine.size ρ)) = y) :
    Holds ρ ({ x with data := x.data.set i v } : Planes Self _) (g.setPlane 0 (Function.update (g.val 0) i.val y)) := by
  refine h.setSlice hp (plane_set e (h.plane 0 hp) hi lt hv) rfl rfl ?_
  have := h.length
  have := Nat.mul_le_mul_right (wordsFor ρ g.count) hp
  rw [wordsFor_of_ne e] at *
  rw [setSlice_eq _ _ (by simp)]
  simp only [Nat.zero_mul, List.take_zero, List.drop_zero, List.nil_append, Nat.zero_add, List.length_set, List.length_take,
    alloc.vec.Vec.set_val_eq]
  rw [min_eq_left (by omega), ← List.set_append_left _ _ (by simp; omega), List.take_append_drop]
end
theorem hcast32 (x : I64) : ((IScalar.hcast .U32 x).val : ZMod (LargeEngine.size .Small)) = x.val := by
  rw [← Int.cast_natCast, IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by simp))]
  exact ZMod.intCast_mod _ (2 ^ 32)
theorem hcast64 (x : I64) : ((IScalar.hcast .U64 x).val : ZMod (2 ^ 64)) = x.val := by
  rw [← Int.cast_natCast, IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by simp))]
  exact ZMod.intCast_mod _ (2 ^ 64)
theorem residue_spec (x : I64) (h : |x.val| ≤ 4) : mldsa.ring.from_signed (IScalar.cast .I32 x) ⦃ r => r.val < q ∧ (r.val : Fq) = x.val ⦄ := by
  refine spec_mono (Mldsa.from_signed_spec _ (by rw [narrow x h]; rw [abs_le] at h; show _ < 8380417; omega)) fun r hr => ?_
  rw [narrow x h] at hr
  have := Int.emod_lt_of_pos x.val (show (0 : ℤ) < (q : ℕ) by decide)
  exact ⟨by exact_mod_cast hr.trans_lt this, by rw [← Int.cast_natCast, hr]; exact ZMod.intCast_mod _ _⟩

variable [W : Fact Words64] (key : Slice I64) (s : ℕ → ℤ) (h : IsKey key.val s)
include h
theorem lanes_spec (x : Planes large_engine.base.Small U32) (hx : Holds .Small x (.zero 8 704)) (n : Usize) (hn : n.val = 8 * 2816) :
    dealer.single_loop0 ⟨0#usize, n⟩ key x ⦃ r =>
      Holds .Small r (.ofPoints .Small 704 fun w => ∑ b ∈ Finset.range 4, laneIn .Small b * s (4 * w + b)) ⦄ := by
  unfold dealer.single_loop0
  refine index_loop _ (fun k r => Holds .Small r ⟨8, 704, fun c w => ∑ b ∈ Finset.range 4,
    if 2816 * c + (4 * w + b) < k then entry large_engine.points.IN b c * s (4 * w + b) else 0⟩) _ _ _ _ (by simp)
    (hx.congr_int rfl rfl fun _ _ _ _ => by simp) ?_ ?_
  · intro k it it' x hk e hx
    have := BOTH_val
    simp only [dealer.single_loop0.body, e, bind_tc_ok, lift, large_engine.base.Small.Insts.Large_engineBaseBaseU32.mul]
    step as ⟨c, hc⟩
    step as ⟨i, hi⟩
    rw [BOTH_val] at hc hi
    step with LargeEngine.Calls.Planes.plane_mut_spec onSmall.BaseInst x _ hx c (by show _ < 8; omega) as ⟨l, back, hl, hb⟩
    step as ⟨w, hw⟩
    step as ⟨b, hb'⟩
    step as ⟨a, ha⟩
    step as ⟨u, hu⟩
    step with IsKey.at h as ⟨v, hv, _⟩
    have ll : l.val.length = 704 := hl.length
    step with Base.put_spec onSmall.BaseInst l w _ (by rw [ll]; show _ < 1 * _; omega) as ⟨l', _, hl'⟩
    have eu : (u.val : ℤ) = entry large_engine.points.IN b.val c.val := by
      rw [entry, getElem!_pos _ b.val (by simp; omega), ← ha, nats_getD_of_lt (by simp; omega), hu]
    have ev : ((core.num.U64.wrapping_mul u (IScalar.hcast .U64 v)).val : ZMod (LargeEngine.size .Small)) =
        (entry large_engine.points.IN b.val c.val * s i.val : ℤ) := by
      refine (Int.cast_natCast _).symm.trans (cast_down (ρ := .Small) ?_)
      rw [Int.cast_natCast, core.num.U64.wrapping_mul_val_eq, show UScalar.size .U64 = pub .Small by simp [U64.size, U64.numBits, pub],
        ZMod.natCast_mod, Nat.cast_mul, Int.cast_mul, ← eu, ← hv, Int.cast_natCast]
      exact congrArg _ (hcast64 v)
    refine ⟨_, rfl, (hb l' (fun j => (∑ b ∈ Finset.range 4, if 2816 * c.val + (4 * j + b) < k.val then
      entry large_engine.points.IN b c.val * s (4 * j + b) else 0) + if j = w.val then entry large_engine.points.IN b.val c.val * s i.val else 0)
      (hl.add (hl' hl.reduced nofun) (fun j _ => ?_) fun j hj _ => if_neg (by have : 704 ≤ j := hj; omega))).congr_int rfl rfl fun d _ j _ => ?_⟩
    · rw [Int.cast_add, ev]; split <;> simp
    · rw [setPlane_val]
      split
      · subst d
        have : (if j = w.val then entry large_engine.points.IN b.val c.val * s i.val else 0) = ∑ b ∈ Finset.range 4,
            if 2816 * c.val + (4 * j + b) = k.val then entry large_engine.points.IN b c.val * s (4 * j + b) else 0 := by
          rw [Finset.sum_eq_single b.val (fun _ m _ => if_neg (by have := Finset.mem_range.1 m; omega)) fun m => absurd (Finset.mem_range.2 (by omega)) m]
          split
          · rw [if_pos (by omega), show 4 * j + b.val = i.val by omega]
          · rw [if_neg (by omega)]
        dsimp only
        rw [this, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> first | omega | simp
      · have : j < 704 := ‹_›
        dsimp only
        refine Finset.sum_congr rfl fun _ m => if_congr ?_ rfl rfl
        have := Finset.mem_range.1 m
        omega
  · intro it it' x e hx
    simp only [dealer.single_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hx.congr rfl rfl fun c hc w hw => ?_⟩
    have hc : c < 8 := hc
    have hw : w < 704 := hw
    rw [ofPoints_val, coord_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun b m => ?_
    rw [if_pos (by have := Finset.mem_range.1 m; omega), mul_comm (laneIn ..), coord_scale, laneIn_eq (ρ := .Small) nofun, coord_elem_mod _ hc, Int.cast_mul, mul_comm]
theorem long_spec (x : Planes large_engine.base.Q U32) (hx : Holds .Q x (.zero 1 1280)) :
    dealer.single_loop1 ⟨0#usize, 1280#usize⟩ key x ⦃ r => Holds .Q r ⟨1, 1280, fun _ => s⟩ ⦄ := by
  unfold dealer.single_loop1
  refine index_loop _ (fun k r => Holds .Q r ⟨1, 1280, fun _ i => if i < k then s i else 0⟩) _ _ _ _ (by simp)
    (hx.congr_int rfl rfl fun _ _ _ _ => by simp) ?_ ?_
  · intro k it it' x hk e hx
    have hk : k.val < 1280 := hk
    have l : x.data.val.length = 1280 := by simpa [wordsFor, per] using hx.length
    simp only [dealer.single_loop1.body, e, bind_tc_ok, lift]
    step with IsKey.at h as ⟨v, hv, bv⟩
    step with residue_spec v bv as ⟨r, r1, r2⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, hb ▸ (holds_set (ρ := .Q) nofun hx Nat.one_pos hk r1 r2).congr_int rfl rfl fun c hc i _ => ?_⟩
    rw [show c = 0 from Nat.lt_one_iff.1 hc, setPlane_self, Function.update_apply, hv]
    dsimp only
    split_ifs <;> first | omega | simp [*]
  · intro it it' x e hx
    simp only [dealer.single_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr_int rfl rfl fun _ _ i hi => if_pos hi⟩
theorem single_spec (p : Profile) (a : p.absent = true) :
    dealer.single key ⦃ x y => Holds .Small x (ringSlots p s) ∧ Holds .Q y (turnSlots p s) ⦄ := by
  have := BOTH_val
  have := usize_big
  unfold dealer.single ringSlots turnSlots
  simp only [PLACES_zero, bind_tc_ok, a, if_true]
  step as ⟨i, hi⟩
  have hi : i.val = 704 := by omega
  step with LargeEngine.Calls.Planes.new_spec onSmall.BaseInst 8#usize i (by simp) (by omega) as ⟨x, hx⟩
  step with LargeEngine.Calls.Planes.new_spec onQ.BaseInst 1#usize 1280#usize (by simp) (by simp) as ⟨y, hy⟩
  step as ⟨n, hn⟩
  step with lanes_spec key s h x (hi ▸ hx) n (by omega) as ⟨x', hx'⟩
  step with long_spec key s h y hy as ⟨y', hy'⟩
  exact ⟨hx', hy'⟩
theorem equal_spec (slots : ℕ) (x : Planes large_engine.base.Small U32) (hx : Holds .Small x (.zero (8 * slots) 2816)) (n : Usize)
    (hn : n.val = slots * 2816) : dealer.loaded_loop0 ⟨0#usize, n⟩ key x ⦃ r =>
      Holds .Small r ⟨8 * slots, 2816, fun c i => if c % 8 = 0 then s i else 0⟩ ⦄ := by
  have cap : 8 * slots < 2 ^ 16 := hx.caps.1
  have := usize_big
  unfold dealer.loaded_loop0
  refine index_loop _ (fun k r => Holds .Small r ⟨8 * slots, 2816, fun c i => if c % 8 = 0 ∧ 2816 * (c / 8) + i < k then s i else 0⟩) _ _ _ _
    (by simp) (hx.congr_int rfl rfl fun _ _ _ _ => by simp) ?_ ?_
  · intro k it it' x hk e hx
    have := BOTH_val
    simp only [dealer.loaded_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    rw [BOTH_val] at hi
    step with IsKey.at h as ⟨v, hv, _⟩
    step as ⟨a, ha⟩
    rw [BOTH_val] at ha
    step as ⟨c, hc⟩
    step with LargeEngine.Calls.Planes.plane_mut_spec onSmall.BaseInst x _ hx c (by show _ < 8 * slots; omega) as ⟨l, back, hl, hb⟩
    step as ⟨j, hj⟩
    rw [BOTH_val, ← hi] at hj
    have ll : l.val.length = 2816 := hl.length
    step as ⟨l', hl'⟩
    refine ⟨_, rfl, (hb l' _ ((by simp [hl'] : l'.val = l.val.set j.val (IScalar.hcast .U32 v)) ▸ plane_set (ρ := .Small) nofun hl (show j.val < 2816 by omega) (by show _ < 2 ^ 32; scalar_tac) (hcast32 v))).congr_int rfl rfl
      fun d _ m hm => ?_⟩
    have hm : m < 2816 := hm
    rw [setPlane_val]
    split
    · subst d
      rw [Function.update_apply, hv, hj]
      dsimp only
      split_ifs <;> first | omega | simp [*]
    · exact if_congr (by omega) rfl rfl
  · intro it it' x e hx
    simp only [dealer.loaded_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hx.congr_int rfl rfl fun c hc i hi => if_congr ?_ rfl rfl⟩
    have hc : c < 8 * slots := hc
    have hi : i < 2816 := hi
    omega
theorem turned_spec {p : Profile} (hp : Seated p) (turns each : Usize) (ht : turns.val = turnsOf p) (he : each.val = bundles p)
    (x : Planes large_engine.base.Q U32) (hx : Holds .Q x (.zero p.terms.slots.val 1280)) (n : Usize) (hn : n.val = turnsOf p * 1280) :
    dealer.loaded_loop1 ⟨0#usize, n⟩ key turns each x ⦃ r => Holds .Q r ⟨p.terms.slots.val, 1280, fun c k =>
      if c < turnsOf p then (turned (s ·) (k / bundles p) (k % bundles p * turnsOf p + c)).val else 0⟩ ⦄ := by
  have := usize_big
  have tl := hp.turns_le
  have cases := hp.bundles_cases
  unfold dealer.loaded_loop1
  refine index_loop _ (fun k r => Holds .Q r ⟨p.terms.slots.val, 1280, fun c j =>
    if c < turnsOf p ∧ 1280 * (j / bundles p) + (j % bundles p * turnsOf p + c) < k then
      (turned (s ·) (j / bundles p) (j % bundles p * turnsOf p + c)).val else 0⟩) _ _ _ _
    (by simp) (hx.congr_int rfl rfl fun _ _ _ _ => by simp) ?_ ?_
  · intro k it it' x hk e hx
    simp only [dealer.loaded_loop1.body, e, bind_tc_ok, lift, PLACES_zero]
    step as ⟨turn, h0⟩
    have : turn.val < 16 := by omega
    step as ⟨i, hi⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step with IsKey.at h as ⟨v, hv, bv⟩
    step with residue_spec v bv as ⟨r, r1, r2⟩
    step as ⟨i11, h11⟩
    apply spec_bind (Pₘ := fun y : U32 => y.val < q ∧ (y.val : Fq) = turned (s ·) turn.val i.val)
    · unfold turned
      split
      · refine spec_mono (Mldsa.sub_spec 0#u32 r (by decide) r1) fun y hy => ⟨hy.1, ?_⟩
        rw [if_neg (by scalar_tac), hy.2, r2, hv, show i8.val = i.val + 256 - turn.val by scalar_tac]; simp
      · rw [spec_ok, if_pos (by scalar_tac), r2, hv, show i8.val = i.val - turn.val by scalar_tac]
        exact ⟨r1, rfl⟩
    rintro y ⟨y1, y2⟩
    step as ⟨c, hc⟩
    rw [ht] at hc
    have lc : c.val < turnsOf p := hc ▸ Nat.mod_lt _ (by omega)
    step with LargeEngine.Calls.Planes.plane_mut_spec onQ.BaseInst x _ hx c (by show _ < p.terms.slots.val; omega) as ⟨l, back, hl, hb⟩
    have : turn.val * each.val ≤ 16 * 1280 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i13, h13⟩
    step as ⟨i14, h14⟩
    have : i14.val ≤ i.val := h14 ▸ Nat.div_le_self ..
    step as ⟨j, hj⟩
    rw [h13, h14, ht, he] at hj
    have ll : l.val.length = 1280 := hl.length
    have key : j.val < 1280 ∧ j.val / bundles p = turn.val ∧ j.val % bundles p * turnsOf p + c.val = i.val ∧ ∀ d < turnsOf p, ∀ m < 1280,
        1280 * (m / bundles p) + (m % bundles p * turnsOf p + d) = k.val → d = c.val ∧ m = j.val := by
      rcases cases with e | e | e | e | e <;> rw [e.1] at hc hn <;> rw [e.1, e.2] at hj ⊢ <;> refine ⟨?_, ?_, ?_, fun d hd m hm => ?_⟩ <;> omega
    obtain ⟨k1, k2, k3, k4⟩ := key
    step as ⟨l', hl'⟩
    refine ⟨_, rfl, (hb l' _ ((by simp [hl'] : l'.val = l.val.set j.val y) ▸ plane_set (ρ := .Q) (y := ((turned (s ·) turn.val i.val).val : ℕ)) nofun hl k1 y1 (by rw [← y2, Int.cast_natCast]; exact (ZMod.natCast_zmod_val _).symm))).congr_int rfl rfl
      fun d _ m hm => ?_⟩
    have hm : m < 1280 := hm
    rw [setPlane_val]
    split
    · subst d
      rw [Function.update_apply]
      dsimp only
      split
      · subst m
        rw [if_pos ⟨lc, by omega⟩, k2, k3]
      · have := k4 _ lc m hm
        exact if_congr (by omega) rfl rfl
    · refine if_congr (and_congr_right fun a => ?_) rfl rfl
      have := k4 d a m hm
      omega
  · intro it it' x e hx
    simp only [dealer.loaded_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hx.congr_int rfl rfl fun c hc i hi => if_congr (and_iff_left_of_imp fun a => ?_) rfl rfl⟩
    have hi : i < 1280 := hi
    rcases cases with e | e | e | e | e <;> rw [e.1] at a hn <;> rw [e.1, e.2] <;> omega
theorem loaded_spec {p : Profile} (hp : Seated p) (a : p.absent = false) :
    dealer.loaded p key ⦃ x y => Holds .Small x (ringSlots p s) ∧ Holds .Q y (turnSlots p s) ⦄ := by
  have := BOTH_val
  have := usize_big
  have := hp.sizes
  have := hp.turns_le
  unfold dealer.loaded ringSlots turnSlots
  simp only [PLACES_zero, bind_tc_ok, a, Bool.false_eq_true, if_false]
  step with turns_spec hp as ⟨t, ht⟩
  step with bundles_spec hp as ⟨b, hb⟩
  step as ⟨i, hi⟩
  step with LargeEngine.Calls.Planes.new_spec onSmall.BaseInst i profile.BOTH (by omega) (by omega) as ⟨x, hx⟩
  step with LargeEngine.Calls.Planes.new_spec onQ.BaseInst p.terms.slots 1280#usize (by omega) (by simp) as ⟨y, hy⟩
  have : p.terms.slots.val * profile.BOTH.val ≤ 17 * 2816 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨n, hn⟩
  rw [hi, BOTH_val] at hx
  step with equal_spec key s h _ x hx n (by rw [hn, BOTH_val]) as ⟨x', hx'⟩
  step as ⟨m, hm⟩
  step with turned_spec key s h hp t b ht hb y hy m (by rw [hm, ht]) as ⟨y', hy'⟩
  exact ⟨hx', hy'⟩
omit h in
theorem high_spec (a : zeroize.Zeroizing (Array I64 128#usize)) (ha : IsGamma a.val s 128) (x : Planes large_engine.base.Wide U64)
    (hx : Holds .Wide x (.zero 8 128)) : dealer.dealt_loop2 ⟨0#usize, profile.GAMMA⟩ a x ⦃ r =>
      Holds .Wide r ⟨8, 128, fun c i => if c = 0 then gammaAt s i else 0⟩ ⦄ := by
  unfold dealer.dealt_loop2
  refine index_loop _ (fun k r => Holds .Wide r ⟨8, 128, fun c i => if c = 0 ∧ i < k then gammaAt s i else 0⟩) _ _ _ _ (by simp)
    (hx.congr_int rfl rfl fun _ _ _ _ => by simp) ?_ ?_
  · intro k it it' x hk e hx
    rw [GAMMA_val] at hk
    have l : x.data.val.length = 1024 := by simpa [wordsFor, per] using hx.length
    simp only [dealer.dealt_loop2.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨v, hv⟩
    step as ⟨_, back, _, hb⟩
    have ev := (ha _ hk).1
    rw [getElem!_pos a.val.val _ (by simpa using hk), ← hv] at ev
    refine ⟨_, rfl, hb ▸ (holds_set (ρ := .Wide) nofun hx (by simp) hk (by show _ < 2 ^ 64; scalar_tac) (hcast64 v)).congr_int rfl rfl fun c hc i _ => ?_⟩
    rw [setPlane_val]
    split
    · rw [Function.update_apply, ev]
      dsimp only
      split_ifs <;> first | omega | simp [*]
    · simp [*]
  · intro it it' x e hx
    simp only [dealer.dealt_loop2.body, e, bind_tc_ok]
    rw [GAMMA_val] at hx
    exact (spec_ok _).2 ⟨_, rfl, hx.congr_int rfl rfl fun _ _ i hi => if_congr (and_iff_left hi) rfl rfl⟩

end Proof.Dealer
end Refine.FrazilLarge
