import Refine.MoulinMajorityFull.Proof.FipsHints
import Refine.MoulinMajorityFull.Proof.FipsKey
import Refine.MoulinMajorityFull.Proof.FipsSig
open Common Shared.GamesMoulin
open Rust
namespace Refine.MoulinMajorityFull.Fips
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_majority_full Classical
variable [X : MoulinMajority.Rust.Ext] {k : fips.PublicKey} {rho : Fin 32 → Fin 256} {A : Mat} {T : Vec 6 Fq}

theorem near_spec (h : PublicKeyIs k rho A T) (c : Array U8 48#usize) (full : Full (X.H (bytes c.val)))
    {z : Slice I64} {x : Vec 5 ℤ} (hz : IntsAre z.val x) : fips.PublicKey.near k c z ⦃ r =>
      Rust.Below q r.val (nearOf X.H ⟨rho, A, high T⟩ (bytes c.val) (modq x)) ⦄ := by
  unfold fips.PublicKey.near
  simp only [wire.Vector.integers, secret.Secret.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok,
    uncurry_apply_pair, Array.index_SliceIndexRangeFromUsizeSlice]
  refine spec_bind (residues_spec hz) fun v hv => spec_bind (apply_spec h.1 (by rw [deref_val]; exact hv)) fun az haz => ?_
  step as ⟨n, hn⟩
  have lb : k.bytes.to_slice.length = 1952 := Array.length_to_slice _
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ _ (by rw [lb]; decide)) fun s ⟨e1, e2⟩ => ?_
  refine spec_bind (unpack_spec (n := 6 * 256) n _ s hn (by decide) le_rfl (by rw [show s.val.length = _ from e2, lb]; rfl)) fun t ht => ?_
  rw [e1, Array.val_to_slice, bytes_drop, h.2.2, PK.encode_form, List.drop_left' (by exact List.length_ofFn),
    show (10#u32).val = 10 from rfl, funext (read_bitPack 10 _ rfl fun i => (high T i).isLt)] at ht
  refine spec_bind (raised_spec (by rw [deref_val]; exact ht) fun i => (high T i).isLt) fun t1 h1 => ?_
  refine spec_bind (sample_spec c full) fun ch h2 => ?_
  refine spec_bind (challenge_times_spec h2 (by rw [deref_val]; exact h1)) fun p hp => ?_
  exact spec_bind (take_from_spec (by rw [deref_val]; exact haz) hp) fun r hr => (spec_ok _).2 hr

omit X in
theorem array_eq {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
omit X in
theorem small_iff (p : Fin (5 * 256) → ℕ) (hp : ∀ i, p i < 2 ^ 20) :
    size (centred (modq fun i => 524288 - (p i : ℤ))) < 524288 - 196 ↔ ∀ i, -524092 < 524288 - (p i : ℤ) ∧ 524288 - (p i : ℤ) < 524092 := by
  rw [size, Finset.sup_lt_iff (by decide)]
  refine forall_congr' fun i => ?_
  have := hp i
  have e : centred (modq fun i => 524288 - (p i : ℤ)) i = 524288 - (p i : ℤ) :=
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by rw [show ((q : ℕ) : ℤ) = 8380417 from rfl]; constructor <;> omega⟩
  rw [e, forall_prop_of_true (Finset.mem_univ i)]
  omega

omit X in
theorem sigOf_eq {y : Bytes} (h : y.length = 3309) : sigOf y = if (∀ i < 6, RowOk (y.drop 3248) i) ∧ Filled (y.drop 3248) then
    some ⟨y.take 48, modq fun i => 524288 - (Nat.ofDigits 256 (((y.drop 48).take 3200).map Fin.val) / 2 ^ (20 * i.val) % 2 ^ 20 : ℕ),
      fun c => decide (Marked (y.drop 3248) c)⟩ else none := by
  rw [sigOf, Strong.sigDecode_form, if_pos h, unpackH_eq]
  split_ifs
  · refine congrArg (fun z => some (Sig.mk _ z _)) (funext fun i => ?_)
    rw [Strong.unpackZ, modq, Int.cast_sub, Int.cast_natCast]; rfl
  · rfl

theorem verified_spec (h : PublicKeyIs k rho A T) (mu : Array U8 64#usize)
    (sig : Slice U8) (hl : sig.val.length = 3309) (full : Full (X.H ((bytes sig.val).take 48))) : fips.PublicKey.verified k mu sig ⦃ r =>
      (r = true ↔ ∃ s ∈ sigOf (bytes sig.val), Accepts X.H ⟨rho, A, high T⟩ (bytes mu.val) s) ⦄ := by
  rw [sigOf_eq (by rw [bytes_length, hl])]
  have hl' : sig.length = 3309 := hl
  unfold fips.PublicKey.verified
  simp only [wire.Vector.integers, Array.to_slice_mut, Std.lift, bind_tc_ok,
    uncurry_apply_pair, core.slice.index.Slice.index]
  step as ⟨i0, e0⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have e3 : i3.val = 3248 := by omega
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ _ (by dsimp only; omega)) fun hs ⟨f1, f2⟩ => ?_
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _ (by rw [hl']; decide)) fun s1 ⟨g1, g2⟩ => ?_
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ ((Array.length_to_slice _).trans g2.symm)) ?_
  intro s2 es
  subst s2
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  have e8 : i8.val = 3248 := by omega
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _ (by scalar_tac) (by dsimp only; omega)) fun s3 ⟨j1, j2⟩ => ?_
  dsimp only at f1 f2 j1 j2
  rw [e3] at f1 f2
  rw [e8] at j1 j2
  refine spec_bind (unpack_spec (n := 5 * 256) i4 _ s3 e4 (by decide) (by decide) (by rw [show s3.val.length = _ from j2]; rfl)) fun p hp => ?_
  rw [j1, List.slice, bytes_take, bytes_drop] at hp
  replace hp : nats p.val = .ofFn fun i : Fin (5 * 256) =>
    Nat.ofDigits 256 ((((bytes sig.val).drop 48).take 3200).map Fin.val) / 2 ^ (20 * i.val) % 2 ^ 20 := hp
  refine spec_bind (centred_spec (by rw [deref_val]; exact hp) fun i => Nat.mod_lt _ (by decide)) fun z hz => ?_
  have lh : hs.val.length = 61 := f2.trans (by rw [hl'])
  have yh : bytes hs.val = (bytes sig.val).drop 3248 := by rw [f1, bytes_drop]
  refine spec_bind (hints_spec hs lh) ?_
  rintro (_ | ⟨v, count⟩) hh <;> dsimp only at hh <;> rw [yh] at hh
  · rw [if_neg fun p => hh p.1]
    exact (spec_ok _).2 (by simp)
  obtain ⟨rows, ec, ev⟩ := hh
  simp only [uncurry_apply_pair]
  generalize hc : Array.from_slice (Array.repeat 48#usize 0#u8) s1 = c
  have yc : bytes c.val = (bytes sig.val).take 48 := by rw [← hc, Array.from_slice_val _ _ g2, g1, List.slice, bytes_take]; rfl
  rw [← deref_val] at hz ev
  refine spec_bind (near_spec h c (yc ▸ full) hz) fun w hw => ?_
  rw [← deref_val] at hw
  refine spec_bind (hinted_spec hw ev) fun w1 h1 => ?_
  rw [← deref_val] at h1
  refine spec_bind (zero_spec hs count fips.OMEGA (by rw [ec, omega_val]; exact (rows 5 (by decide)).1.2) (by rw [lh, omega_val]; decide))
    fun b hb => ?_
  rw [yh, ec, omega_val] at hb
  by_cases c1 : b = true
  swap
  · rw [if_neg c1, if_neg fun p => c1 (hb.2 p.2)]
    exact (spec_ok _).2 (by simp)
  rw [if_pos c1, if_pos ⟨rows, hb.1 c1⟩]
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Accepts]
  rw [gamma1_eq, bind_tc_ok]
  have eb := beta_val
  step as ⟨bd, ed⟩
  replace ed : bd.val = 524092 := by rw [ed, eb]; rfl
  refine spec_bind (within_spec hz bd (by omega)) fun b1 h2 => ?_
  rw [ed] at h2
  rw [← small_iff _ fun i => Nat.mod_lt _ (by decide)] at h2
  by_cases c2 : b1 = true
  swap
  · rw [if_neg c2]
    exact (spec_ok _).2 <| iff_of_false (by simp) fun p => c2 (h2.2 p.1)
  rw [if_pos c2]
  refine spec_bind (ctilde_spec mu h1) fun a ha => ?_
  rw [array_eq]
  refine (spec_ok _).2 ?_
  rw [← yc, decide_eq_true_iff, and_iff_right (h2.1 c2)]
  exact ⟨fun e => (congrArg (bytes ·.val) e).symm.trans ha, fun e => Aeneas.Std.Array.ext _ _ (bytes_injective (ha.trans e.symm))⟩

theorem verifies_spec (h : PublicKeyIs k rho A T) (M sig : Slice U8) (full : sig.val.length = 3309 → Full (X.H ((bytes sig.val).take 48))) :
    fips.PublicKey.verifies k M sig ⦃ r =>
      (r = true ↔ ∃ s ∈ sigOf (bytes sig.val), Accepts X.H ⟨rho, A, high T⟩ (muOf X.H ⟨rho, A, high T⟩ (bytes M.val)) s) ⦄ := by
  have eb : fips.SIGNATURE_BYTES.val = 3309 := by unfold fips.SIGNATURE_BYTES; rfl
  unfold fips.PublicKey.verifies
  dsimp only
  split_ifs with c
  · have l := (congrArg UScalar.val c).trans eb
    exact spec_bind (mu_spec h M) fun a ha => ha ▸ verified_spec h a sig l (full l)
  · have : sigOf (bytes sig.val) = none := (Shared.GamesMoulin.Strong.sigDecode_form _).trans (if_neg fun e => c (UScalar.eq_of_val_eq (by rw [eb, ← e, bytes_length]; rfl)))
    rw [this]
    exact (spec_ok _).2 (iff_of_false Bool.false_ne_true fun ⟨_, h, _⟩ => Option.not_mem_none _ h)
end Refine.MoulinMajorityFull.Fips
