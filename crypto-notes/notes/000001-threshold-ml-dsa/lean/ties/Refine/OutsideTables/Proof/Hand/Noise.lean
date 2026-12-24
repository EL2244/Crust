import Refine.OutsideTables.Proof.Hand.Base
import Refine.Frazil.Proof.Commit
/-! # The noise of a maker -/
noncomputable section
namespace Refine.OutsideTables.Proof.Hand
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.key (Share)
open outside_tables.forms (Both)
open outside_tables.batch (Made)
open Refine.SeedEngine.Large (P Fp IsP mulP addP)
open Refine.Frazil (signed residues deg ringBits places Sized)
open Refine.Frazil (squares chainTo spreadOf ceilDiv scaleOf slotAt rounding matrix)
open Refine.Frazil.Proof (scale_le ringBits_le row_eq place_of ceilDiv_le spread_bounds chainTo_eq squares_succ ceil_spec chain_spec)
open Refine.Frazil.Proof.Commit (first_spec rounded_spec prG_mul)
open _root_.Moulin.Sampler (weights w)
set_option linter.unusedSimpArgs false

/-- The chain of part a for h honest makers. -/
def chainFor (p : frazil.profile.Profile) (a h : ℕ) : ℕ × ℕ := chainTo (ceilDiv (spreadOf p a) (17424 * h))
theorem chain_place (p : frazil.profile.Profile) (hrow : p.row = .Three) {a h : ℕ} (ha : a < 2) (h1 : 1 ≤ h) (h2 : h ≤ 25) :
    ∃ i, 1 ≤ i ∧ i ≤ 11 - a ∧ squares i < ceilDiv (spreadOf p a) (17424 * h) ∧ ceilDiv (spreadOf p a) (17424 * h) ≤ squares (i + 1) := by
  obtain ⟨b1, b2, b3, b4⟩ := spread_bounds p
  rw [if_neg (by rw [hrow]; nofun), mul_one] at b2
  rw [mul_one] at b4
  have go (x m : ℕ) (lo : 17424 * 25 < x) (hi : x ≤ 17424 * squares (m + 1)) :
      ∃ i, 1 ≤ i ∧ i ≤ m ∧ squares i < ceilDiv x (17424 * h) ∧ ceilDiv x (17424 * h) ≤ squares (i + 1) :=
    place_of (not_le.1 fun c => by rw [ceilDiv_le (by omega)] at c; omega)
      ((ceilDiv_le (by omega)).2 (hi.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h1))))
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  exacts [go _ 11 b1 b2, go _ 10 b3 b4]
theorem chain_small (p : frazil.profile.Profile) (hrow : p.row = .Three) {a h : ℕ} (ha : a < 2) (h1 : 1 ≤ h) (h2 : h ≤ 25) :
    (chainFor p a h).1 ≤ 11 ∧ (weights (chainFor p a h).1 (chainFor p a h).2).sum * 155 < 2 ^ 45 := by
  obtain ⟨i, -, i2, i3, i4⟩ := chain_place p hrow ha h1 h2
  rw [chainFor, chainTo_eq (by omega) i3 i4]
  refine ⟨by omega, ?_⟩
  generalize ceilDiv _ _ = n at *
  have top : Nat.sqrt (n - squares i - 1) + 1 ≤ w (i + 1) := by
    rw [squares_succ] at i4
    exact Nat.succ_le_of_lt (Nat.sqrt_lt'.2 (by omega))
  have all : ∀ i ≤ 11, (((List.range' 1 i).map w).sum + w (i + 1)) * 155 < 2 ^ 45 := by decide +kernel
  have := all i (by omega)
  simp only [weights, Nat.succ_ne_zero, if_false, List.sum_append, List.sum_cons, List.sum_nil]
  omega
set_option maxHeartbeats 800000 in
theorem chain_of (p : frazil.profile.Profile) (hrow : p.row = .Three) (c : ¬ Frazil.Pulls p 1) (a h : Usize) (ha : a.val < 2) (h1 : 1 ≤ h.val) (h25 : h.val ≤ 25) :
    frazil.commit.noise p a h ⦃ g => (g.draws.val, g.extra.val) = chainFor p a.val h.val ⦄ := by
  obtain ⟨i, -, i2, i3, i4⟩ := chain_place p hrow ha h1 h25
  have hr := ringBits_le p
  have hs := scale_le p
  have key : ∀ n d : U128, n.val = spreadOf p a.val → d.val = 17424 * h.val → (do
      let i17 ← core.num.U128.div_ceil n d
      frazil.commit.chain i17) ⦃ g => (g.draws.val, g.extra.val) = chainFor p a.val h.val ⦄ := fun n d hn hd => by
    refine spec_bind (ceil_spec n d (by omega)) fun c hc => ?_
    rw [hn, hd] at hc
    rw [chainFor, ← hc]
    rw [← hc] at i3 i4
    exact chain_spec c (by omega) i3 i4
  unfold frazil.commit.noise
  have one : (UScalar.cast_fromBool .Usize false).val < 128 := by simp
  rw [row_eq, Frazil.Proof.pulls_half]
  obtain rfl | rfl : a = 0#usize ∨ a = 1#usize := by
    obtain e | e : a.val = 0 ∨ a.val = 1 := by omega
    exacts [.inl (by scalar_tac), .inr (by scalar_tac)]
  all_goals
    have Q : mldsa.ring.Q.val = 8380417 := by unfold mldsa.ring.Q; rfl
    simp only [c, hrow, reduceCtorEq, decide_false, decide_true, bind_tc_ok, Bool.false_eq_true, if_false, if_true, lift]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨k, hk⟩
    simp [scaleOf, Frazil.rowOf, hrow, MoulinTables.Row.k₁, MoulinTables.Row.k₂] at hk
    step as ⟨s0, hs0⟩
    simp [hk, Q] at hs0
    step as ⟨s, hs, _⟩
    simp [hs0, Nat.shiftLeft_eq, U128.size, U128.numBits] at hs
    step as ⟨u, hu⟩
    simp [Array.make] at hu
    step as ⟨v, hv⟩
    simp [hu, hs] at hv
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    simp [Array.make] at hz
    step as ⟨n, hn⟩
    simp [ringBits, Frazil.half, c, Frazil.rowOf, hrow, MoulinTables.Row.n] at hn
    step as ⟨m, hm⟩
    step as ⟨c', hc⟩
    simp [hz, hm, hn, hi, hi1, hi2, hi3, Nat.shiftLeft_eq, U128.size, U128.numBits] at hc
    step as ⟨d, hd⟩
    step as ⟨e, he⟩
    refine key d e ?_ (by scalar_tac)
    simp [hd, hy, hv, hs, hc, Frazil.half, c, spreadOf, scaleOf, ringBits, Frazil.rowOf, hrow, MoulinTables.Row.k₁,
      MoulinTables.Row.k₂, MoulinTables.Row.n, q]
theorem noise_spec [X : Ext] {aes} (A : Standard X aes) (sh : Share) (hs : FitShare sh) (x : Slice U64) (a slot : Usize) (O : Slice Usize) (seed : Digest)
    (ha : a.val < 2) (hslot : slot.val < slots sh.record.profile) (lo : O.val.length = makers sh.record.profile a.val) (hO : ∀ l ∈ nats O.val, l < sh.record.profile.m.val)
    (lx : x.val.length = deg sh.record.profile.inner * places a.val) : hand.noise sh x (a, slot) O seed ⦃ r => Holds (places a.val) r.val fun i =>
      (rounding (ringBits sh.record.profile.inner a.val) (ringShare sh x.val slot.val a.val (nats O.val) i) (noiseAt sh.record.profile (bytes seed.val) a.val i) : Fq) ⦄ := by
  have W := A.words; have row := hs.record.row
  have sz := sizes row; have big := umax W; have me := hs.me
  have hp := row.base.1.toTabled
  have dg := room_E row; have nf := inner_n row; have sl := inner_slots W row
  have rb := ringBits_le sh.record.profile.inner
  have two : a.val = 0 ∨ a.val = 1 := by omega
  have nb : 16 ≤ ringBits sh.record.profile.inner a.val ∧ ringBits sh.record.profile.inner a.val ≤ 19 := by rcases two with e | e <;> rw [e] <;> omega
  have mk : sh.record.profile.h.val < makers sh.record.profile a.val ∧ makers sh.record.profile a.val ≤ 17 := by rcases two with e | e <;> rw [e] <;> omega
  have small := chain_small sh.record.profile.inner (hp.three row.base.2.1).1 ha (h := makers sh.record.profile a.val - sh.record.profile.h.val) (by omega) (by omega)
  have label : moulin_core.hash.labelled (Rust.toStr "core/seed") = text "moulin-core/seed" := by
    have : bytes (Rust.toStr "core/seed").val = text "core/seed" := toStr_text ⟨by decide +kernel, by decide +kernel⟩
    rw [moulin_core.hash.labelled, moulin_core.hash.spelled, this]
    decide +kernel
  have enc (l : List Bytes) : moulin_core.encoded l = l.flatMap Fips204.Keccak.encodeString := by
    rw [show Fips204.Keccak.encodeString = fun s => moulin_core.encoded [s] from funext Refine.MoulinCore.Keccak.encodeString_eq]
    simp only [moulin_core.encoded_form, List.flatMap_singleton]
  unfold hand.noise
  simp only [lift, bind_tc_ok, moulin_core.hash.seeded, label, enc, uncurry_apply_pair]
  have e0 := usize_cast_u64 a
  step as ⟨f, hf⟩
  step as ⟨f1, hf1⟩
  step as ⟨f2, hf2⟩
  step as ⟨f3, hf3⟩
  step as ⟨h, hh⟩
  have eh : h.val = makers sh.record.profile a.val - sh.record.profile.h.val := by rw [hh, ← nf.2, ← lo]; simp
  refine spec_bind (chain_of _ (hp.three row.base.2.1).1 (row.base.1.bare.pulls 1) a h ha (by omega) (by omega)) fun g hg => ?_
  rw [eh] at hg
  have gw : Refine.Moulin.Draw.weightsOf g = weights (chainOf sh.record.profile a.val).1 (chainOf sh.record.profile a.val).2 := by
    rw [show chainOf sh.record.profile a.val = _ from hg.symm]; rfl
  have gd : g.draws.val ≤ 11 := by rw [← hg] at small; exact small.1
  step with Frazil.Proof.places_spec a ha as ⟨len, hlen⟩
  refine spec_bind (Refine.Moulin.Draw.sample_spec _ g len (t := fun l => oracle "moulin-core/seed"
    ([bytes seed.val, [], le 8 (4 * a.val + l)].flatMap Fips204.Keccak.encodeString)) (fun j hj => ?_) (by omega) (by rw [gw]; exact small.2.trans (by norm_num)))
    fun (drawn : alloc.vec.Vec I64) (hd : ints drawn.val = _) => ?_
  · have hj : j < 4 := by simpa using hj
    rw [e0] at hf
    interval_cases j <;> simp [Array.make, moulin_core.hash.opened, oracle, hf, hf1, hf2, hf3, Std.Array.empty] <;>
      exact congrArg (fun Y : moulin_core.Ext => Y.g _ _) A.hashes
  rw [gw, hlen] at hd
  have ld : drawn.val.length = places a.val := by simpa [ints] using congrArg List.length hd
  step with Frazil.Proof.small_on hp as ⟨e, he⟩
  step with Frazil.Proof.ring_spec _ a ha as ⟨n, hn⟩
  step with Frazil.Proof.scale_spec _ a as ⟨s, hs'⟩
  step with Frazil.Proof.places_spec a ha as ⟨len', hlen'⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 len' rfl as ⟨out, ho, lo'⟩
  step with set_spec W row O (fun l hl => by have := hO l hl; omega) as ⟨U, hU⟩
  step with Frazil.Proof.slot_on slot hp (sl ▸ hslot) as ⟨z, hz, hz'⟩
  refine spec_bind (Gr.lagrange_spec (n := n.val) (by omega) he sh.record.profile.m.val U sh.me z (by omega) (hU ▸ setOf_lt hO) hz'.1 me (by omega))
    fun y ⟨_, hy⟩ => ?_
  refine spec_bind (Gr.columns_spec (Gr.root_gr _ (show n.val ≤ 64 by omega)) he y) fun cols ⟨_, hc, _⟩ => ?_
  rw [hy, hz, hU] at hc
  unfold hand.noise_loop
  have lv : out.val.length = places a.val := lo'.trans hlen'
  refine write_loop (ρ := IsQ) (n := places a.val) (fun z : alloc.vec.Vec U32 => z.val) (fun _ _ => True) 0 0 (fun i =>
    (rounding (ringBits sh.record.profile.inner a.val) (ringShare sh x.val slot.val a.val (nats O.val) i) (noiseAt sh.record.profile (bytes seed.val) a.val i) : Fq)) _ _ _ _
    (by simp [lv]) (holdsQ.1 (by rw [ho, hlen']; exact zeros_holds _ rfl _)) trivial ?_ ?_
  · rintro i it it' r hi hb nx - lr -
    simp only [Nat.zero_add] at hi ⊢
    simp only [hand.noise_loop.body, nx, bind_tc_ok, lift, uncurry_apply_pair, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref]
    step with Frazil.Proof.places_spec a ha as ⟨l, hl⟩
    refine spec_bind (show hand.first _ _ _ _ ⦃ _ ⦄ from first_spec dg.1 (n := n.val) (by omega) (by omega) x e.m l i cols _ he.2.1 hc (by rw [hl]; exact lx)
      (by omega)) fun f hf => ?_
    step with alloc.vec.Vec.index_usize_spec drawn i (by simp only [alloc.vec.Vec.length]; omega) as ⟨d, ed⟩
    have ed : d.val = noiseAt sh.record.profile (bytes seed.val) a.val i.val := by
      have := congrArg (·[i.val]?) hd
      simp only [ints, List.getElem?_map, List.getElem?_eq_getElem (show i.val < drawn.val.length by omega),
        List.getElem?_range (show i.val < places a.val by omega), Option.map_some, Option.some.injEq] at this
      rw [ed]; exact this
    refine spec_bind (show hand.rounded _ _ _ ⦃ _ ⦄ from rounded_spec _ d n (by omega) (by omega)
      (ed ▸ (Refine.Moulin.Draw.gaOf_le ..).trans_lt (by exact_mod_cast small.2))) fun g ⟨g1, g2⟩ => ?_
    step as ⟨_, back, _, hb⟩
    refine ⟨_, g, rfl, by simp [hb], g1, ?_⟩
    have share : (core.num.U64.wrapping_mul f s).val % 2 ^ n.val = ringShare sh x.val slot.val a.val (nats O.val) i.val := by
      rw [core.num.U64.wrapping_mul_val_eq, Refine.Mldsa.size64, Nat.mod_mod_of_dvd _ (by
        rw [show 18446744073709551616 = 2 ^ 64 by norm_num]; exact pow_dvd_pow 2 (by omega)), ← Nat.mod_mul_mod, hf, hs',
        ← prG_mul dg.1 (by omega), ringShare, hl, ← hn]
      congr 1; ring
    rw [← hn, ← share, ← ed]; exact g2
  · rintro it it' r nx - h
    simp only [hand.noise_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holdsQ.2 (patch_all (by simpa [lv] using h))⟩
theorem image_spec (sh : Share) (hs : FitShare sh) (y : Slice U32) {v} (hy : Holds 1280 y.val v) :
    hand.image sh.record.group y ⦃ r => r.val.val.length = 6 ∧ Holds 1536 (r.val.val.flatMap (·.val)) (image sh v) ⦄ := by
  let b := asBase sh
  let x : frazil.items.Nonce := ⟨0#usize, Array.repeat 2#usize (.new U64), ⟨y⟩, .new U32, none⟩
  have := Frazil.Proof.Commit.image_spec b x (hs.record.group.1.mono hs.record.group.1.row.served) ⟨Holds.length hy, Holds.lt hy⟩
  rw [show x.mask.deref = y from Slice.ext _ _ (deref_val _)] at this
  rw [show hand.image sh.record.group y = frazil.commit.image b.group y by
    unfold hand.image frazil.commit.image frazil.key.Group.matrix; simp only [bind_tc_ok] <;> rfl]
  refine spec_mono this fun r h => ⟨h.1, h.2.trans ?_⟩
  refine List.ext_getElem (by rw [Frazil.image, List.length_ofFn, residues, List.length_map, List.length_range]) fun i h1 h2 => ?_
  have : i < 6 * 256 := by simpa [residues] using h2
  simp only [Frazil.image, residues, List.getElem_ofFn, List.getElem_map, List.getElem_range, image, dif_pos this]
  congr 2
  exact funext fun k => Holds.cast_eq hy k.isLt

end Refine.OutsideTables.Proof.Hand
