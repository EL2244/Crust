import Refine.FrazilLarge.Proof.List.Base
/-! # A new signer, keys, MACs and tests of equality -/
noncomputable section
namespace Refine.FrazilLarge.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer Position)
open frazil_large.stock (Attempt Kit Load)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.Frazil (Ident Chosen challengeBytes under)

theorem turns : Turns := by
  intro s hs x v n h τ hτ l hl a ha d hd
  have key : ∀ e < n, n * (5 * τ + l) + e < 1280 ∧ 2 * n * ((n * (5 * τ + l) + e) / n) + (n * (5 * τ + l) + e) % n = 2 * n * (5 * τ + l) + e := by
    intro e he
    rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt he, Nat.mod_eq_of_lt he]
    refine ⟨?_, rfl⟩
    have : n * 2 ^ s = 256 := each_turns hs
    have : n * (5 * τ + l + 1) ≤ n * (5 * 2 ^ s) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  split
  · obtain ⟨k1, k2⟩ := key (a - d) (by omega)
    have := (h.2 _ k1).2.2
    rw [k2] at this
    rw [show 2 * n * (5 * τ + l) + n + a - d = 2 * n * (5 * τ + l) + (a - d) + n by omega, this]
    congr 2; omega
  · obtain ⟨k1, k2⟩ := key (a + n - d) (by omega)
    have := (h.2 _ k1).1.2
    rw [k2] at this
    rw [show 2 * n * (5 * τ + l) + n + a - d = 2 * n * (5 * τ + l) + (a + n - d) by omega, this]
    congr 3; omega

theorem ident_inj : Function.Injective ident := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [ident, Prod.mk.injEq] at h
  rw [array_inj h.1, UScalar.eq_of_val_eq h.2]
theorem taken_inj : Function.Injective taken := by
  rintro ⟨s, a, b, c, d, e⟩ ⟨s', a', b', c', d', e'⟩ h
  simp only [taken, Taken.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  rw [alloc.vec.Vec.ext _ _ (nats_inj h0), UScalar.eq_of_val_eq h1, alloc.vec.Vec.ext _ _ (nats_inj h2), array_inj h3,
    Std.Array.ext _ _ (ints_inj h4), Std.Array.ext _ _ (ints_inj h5)]
theorem opened_inj : Function.Injective opened := by
  rintro ⟨a1, ⟨a2⟩, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ ⟨b1, ⟨b2⟩, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ h
  simp only [opened, Opened.mk.injEq, keyList] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  rw [ident_inj h1, faithful_holds.1 h2, alloc.vec.Vec.ext _ _ h3, alloc.vec.Vec.ext _ _ (nats_inj h4), UScalar.eq_of_val_eq h5,
    faithful_holds.1 h6, array_inj h7, array_inj h8, alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 taken_inj h9),
    alloc.vec.Vec.ext _ _ (bytes_injective h10), alloc.vec.Vec.ext _ _ (bytes_injective h11), array_inj h12, array_inj h13,
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => array_inj) h14)]
theorem taken_iff (r : view.Picked) (x : Chosen) : taken r = takenOf x ↔ Below Common.q r.shift.val x.shift ∧ Frazil.IsPick r.pick x := by
  simp only [taken, takenOf, Taken.mk.injEq, Frazil.IsPick, Below, IntsAre]

theorem key_spec (s : Signer) (l : list.List) (use : U8) (i : Usize) :
    Signer.key s use l.d i ⦃ r => bytes r.val.val = (opened l).key s use.val i.val ⦄ := by
  unfold Signer.key
  simp only [lift, bind_tc_ok]
  refine spec_bind (short_spec _ _ _ (by constructor <;> decide +kernel)) fun r hr => (spec_ok _).2 ?_
  rw [hr, Opened.key, ← low_byte, ← low_byte, le_one]
  simp [joined, Rust.parts, opened]

theorem add_mac_spec (sum mac : Array U8 32#usize) : list.add_mac sum mac ⦃ r => bytes r.val = xorBytes (bytes sum.val) (bytes mac.val) ⦄ := by
  unfold list.add_mac list.add_mac_loop
  refine spec_mono (fill_loop _ (fun j v => v = sum.val[j]! ^^^ mac.val[j]!) _ _ _ (by simp) (by simp) ?_ ?_) fun r ⟨h, _⟩ => ?_
  · intro i it it' x _ hi e _ h
    simp only [list.add_mac_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨y, hy⟩
    rw [← h i.val (.inr le_rfl), hy, ha, hb, getElem!_pos x.val i.val (by simpa using hi), getElem!_pos mac.val i.val (by simpa using hi)]
  · intro it it' x e
    simp [list.add_mac_loop.body, e]
  · refine List.ext_getElem (by simp [xorBytes]) fun j h1 h2 => ?_
    have hj : j < 32 := by simpa using h1
    have := h j (by simp) hj
    rw [getElem!_pos r.val j (by simpa), getElem!_pos sum.val j (by simpa), getElem!_pos mac.val j (by simpa)] at this
    simp only [bytes, xorBytes, List.getElem_map, List.getElem_zipWith, this]
    refine Fin.ext ?_
    simp only [byte_val, UScalar.val_xor, Fin.val_ofNat]
    exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (by scalar_tac) (by scalar_tac))).symm

theorem gap_spec (a b : Slice U8) (gap : U8) (h : a.val.length = b.val.length) :
    list.both_loop0 ⟨0#usize, a.len⟩ a b gap ⦃ r => (r.val = 0 ↔ gap.val = 0 ∧ a.val = b.val) ⦄ := by
  unfold list.both_loop0
  refine index_loop _ (fun k x => x.val = 0 ↔ gap.val = 0 ∧ ∀ j < k, a.val[j]! = b.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < a.val.length := by simpa using hi
    simp only [list.both_loop0.body, e, bind_tc_ok, slice_index_eq a i hi, slice_index_eq b i (h ▸ hi), lift, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, hx, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right, and_assoc,
      getElem!_pos a.val _ hi, getElem!_pos b.val _ (h ▸ hi), UScalar.eq_equiv a.val[i.val]]
  · intro it it' x e hx
    simp only [list.both_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨x, rfl, hx.trans (and_congr_right fun _ => ⟨fun H => List.ext_getElem h fun j ja jb => ?_, fun e j _ => by rw [e]⟩)⟩
    have := H j (by simpa using ja)
    rwa [getElem!_pos a.val j ja, getElem!_pos b.val j jb] at this
theorem both_spec (a b c d : Slice U8) (h : a.val.length = b.val.length) (h' : c.val.length = d.val.length) :
    list.both (a, b) (c, d) ⦃ r => (r = true ↔ a.val = b.val ∧ c.val = d.val) ⦄ := by
  unfold list.both
  refine spec_bind (gap_spec a b 0#u8 h) fun g hg => spec_bind (gap_spec c d g h') fun g' hg' => ?_
  simp only [ct.open, spec_ok, decide_eq_true_iff, UScalar.eq_equiv]
  simpa [hg] using hg'

variable [G : Given]
theorem mac_spec (s : Signer) (hs : FitSigner s) (l : list.List) (a b : Usize) (points : Slice U8)
    (h : a = s.share.me ∧ b.val < s.share.group.profile.terms.n.val ∨ b = s.share.me ∧ a.val < s.share.group.profile.terms.n.val) :
    Signer.mac s l.d a b points ⦃ r => bytes r.val = (opened l).mac s a.val b.val (bytes points.val) ⦄ := by
  have := hs.sizes
  have := umax
  have lt : a.val + b.val - s.share.me.val < s.layer.val.val.length ∧ s.share.me.val ≤ a.val + b.val ∧ a.val + b.val < 200 := by
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  unfold Signer.mac
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [index_eq' _ j (by omega), bind_tc_ok]
  refine spec_mono (short_spec _ _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, Opened.mac, ← low_byte, ← low_byte, ← hs.layer, ← hi, ← hj, keyList, getElem!_pos _ _ (by simp; omega)]
  simp [joined, Rust.parts, opened]

theorem load_spec (s : Signer) (b : Slice U8) (h : b.val.length ≤ 64) :
    Signer.load s b ⦃ r => r.map (·.val) = loadAt s.loads.val (bytes b.val) ⦄ := by
  unfold Signer.load Signer.load_loop
  refine index_loop _ (fun k (o : Option Usize) => o.map (·.val) = loadAt (s.loads.val.take k) (bytes b.val)) _ _ _ _ (by simp) (by simp [loadAt]) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < s.loads.val.length := by simpa using hi
    simp only [Signer.load_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ i hi]
    rw [List.take_succ_eq_append_getElem hi, loadAt, List.findIdx?_append, ← loadAt, ← ho]
    cases o with
    | some j => simp [core.option.Option.is_none]
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      refine spec_bind (G.stocks.2.1 _ b h) fun c hc => ?_
      cases c
      · simpa [List.findIdx?_cons] using hc
      · simpa [List.findIdx?_cons, hi.le] using hc
  · intro it it' o e ho
    simp only [Signer.load_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩

theorem new_spec [X : frazil.Ext] (hX : Real X) (P : Picks) (sh : key.Share) (k : large_engine.keys.Keys) (h : FitShare sh)
    (few : sh.group.profile.few = false) (hk : LargeEngine.Fit k) (hm : MadeOn sh k) : Signer.new sh k ⦃ s => FitSigner s ∧ s.share = sh ∧ s.keys = k ∧
    s.without = (0#u64, 0#u64) ∧ if sh.group.profile.absent then s.loads.val = [] else ∃ x, s.loads.val = [x] ∧ bytes x.digest.val = zeros 64 ∧
      x.profile = sh.group.profile ∧ x.ring = sh.vectors.ring ∧ Laid (256 / turnsOf x.profile) sh.vectors.turns.data.val x.turns.val.val ⦄ := by
  unfold Signer.new
  refine spec_bind ((G.derives G.words k hk).2 sh.group.kid).1 fun layer hl => ?_
  refine spec_bind (Pₘ := fun y => y.1 = sh.group.profile.absent ∧ y.2.1 = sh.vectors ∧ (y.2.2.val.length ≤ 8 ∧
    ∀ x ∈ y.2.2.val, FitLoad sh.group.profile x) ∧ if sh.group.profile.absent then y.2.2.val = [] else ∃ x, y.2.2.val = [x] ∧
      bytes x.digest.val = zeros 64 ∧ x.profile = sh.group.profile ∧ x.ring = sh.vectors.ring ∧
      Laid (256 / turnsOf x.profile) sh.vectors.turns.data.val x.turns.val.val) ?_ ?_
  · split <;> rename_i c
    · simp [c]
    · have ring := h.vectors.ring.1
      rw [if_neg c] at ring
      rw [show large_engine.base.Planes.Insts.CoreCloneClone.clone _ _ _ sh.vectors.ring = _ from
        (G.copies.1 large_engine.base.Small.Insts.Large_engineBaseBaseU32 .Small).2.2.2.2 _, bind_tc_ok]
      refine spec_bind ((G.items G.words).2.2.2.2 _ _ _ _ (seated h.group.row) h.vectors.turns) fun x ⟨x1, x2, x3, x4, x5⟩ => ?_
      refine spec_bind (push_at _ _ (by simp)) fun v hv => (spec_ok _).2 ⟨by simp [c], rfl, ⟨by simp [hv], fun y hy => ?_⟩, ?_⟩
      · obtain rfl : y = x := by simpa [hv] using hy
        exact ⟨x2.symm ▸ part_self h.group.row, x3 ▸ ring, x5⟩
      · exact ⟨x, by simp [hv], by rw [x1]; exact zero_bytes _, x2, x3, x2 ▸ x4⟩
  · rintro ⟨_, _, loads⟩ ⟨rfl, rfl, fit, form⟩
    refine spec_bind ((P hX).2 sh.group h.group).1 fun t ht => spec_bind (G.points G.words).1 fun rd hr => (spec_ok _).2 ?_
    exact ⟨⟨⟨h, few⟩, ⟨hk, hm⟩, hl, ht, hr, fit⟩, rfl, rfl, rfl, form⟩

end Refine.FrazilLarge.Lists
