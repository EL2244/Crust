import Refine.NunatakCores.Proof.Batch.Bits.Lists
import Refine.Mldsa.Proof.Basic
/-! # Bits of words: g, void attempts, ranks and the digits of a dealer -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof

theorem nonce_size : profile.NONCE.val = 1280 := by unfold profile.NONCE; rfl
theorem core_eq : profile.CORE.val = 1536 := by unfold profile.CORE; rfl
theorem low_bit (x k : ℕ) : x >>> k &&& 1 = (x.testBit k).toNat := by
  rw [Nat.and_one_is_mod, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
@[step] theorem bit_spec (w : Slice U64) (l : Usize) (h : l.val / 64 < w.val.length) : batch.bit w l ⦃ r => r.val = (bit w.val l.val).toNat ⦄ := by
  unfold batch.bit
  step as ⟨i, a⟩
  step as ⟨x, b⟩
  step as ⟨j, c⟩
  step as ⟨y, d⟩
  simp only [lift, bind_tc_ok, spec_ok, UScalar.cast_val_eq, UScalar.val_and]
  rw [d, show (1#u64).val = 1 from rfl, low_bit, bit_eq, getElem!_pos w.val _ h, b, c]
  simp only [a]
  exact Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans (by decide))

theorem three (a b c : Bool) : (a.toNat ||| b.toNat <<< 1 % 2 ^ 8) ||| c.toNat <<< 2 % 2 ^ 8 = a.toNat + 2 * b.toNat + 4 * c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl
theorem rounding_run (a b c : Slice U64) (part : alloc.vec.Vec U8) (n : ℕ) (hp : part.val.length = n) (ha : a.val.length = (n + 63) / 64)
    (hb : b.val.length = (n + 63) / 64) (hc : c.val.length = (n + 63) / 64) :
    batch.rounding_loop ⟨0#usize, part.len⟩ a b c part ⦃ r => r.val.length = n ∧
      ∀ i < n, (r.val[i]!).val = (bit a.val i).toNat + 2 * (bit b.val i).toNat + 4 * (bit c.val i).toNat ⦄ := by
  unfold batch.rounding_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = n ∧
    ∀ i < k, (r.val[i]!).val = (bit a.val i).toNat + 2 * (bit b.val i).toNat + 4 * (bit c.val i).toNat) _ _ _ _ (by simp)
    ⟨hp, fun _ h => by simp at h⟩ ?_ ?_
  · rintro i it it' y hi en ⟨ly, h⟩
    have hi : i.val < n := by simpa [hp] using hi
    simp only [batch.rounding_loop.body, en, bind_tc_ok]
    step as ⟨x1, e1⟩
    step as ⟨x2, e2⟩
    step as ⟨x3, e3⟩
    simp only [lift, bind_tc_ok]
    step as ⟨x5, e5⟩
    step as ⟨x6, e6⟩
    step as ⟨z, back, hz, hb'⟩
    refine ⟨_, rfl, by simp [hb', ly], fun j hj => ?_⟩
    rw [hb']
    by_cases e : j = i.val
    · subst e
      rw [← three, show ((y.set i ((x1 ||| x3) ||| x6)).val[i.val]!) = (x1 ||| x3) ||| x6 by simp_lists [ly]]
      simp only [UScalar.val_or, e1, e3, e6, e2, e5, U8.size, U8.numBits, UScalarTy.numBits]
    · rw [show ((y.set i ((x1 ||| x3) ||| x6)).val[j]!) = y.val[j]! by simp_lists]
      exact h j (by omega)
  · rintro it it' y en ⟨ly, h⟩
    simp only [batch.rounding_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ly, by simpa [hp] using h⟩

@[step] theorem rounding_spec (W : Words64) {m : ℕ} (p : Profile) (s : ℕ) (l : layout.Slot) (count : Usize) (a b c : Slice U64) (new : Slice U8)
    {x y z : List ℕ} (hp : Row p) (hs : s < p.slots.val) (hr : pairs l.runs.val[0]! = runs p 1280 s)
    (hc : (l.counts.val[0]!).val = (inSlot p 1280 s).length) (h64 : count.val ≤ 64) (hn : new.val.length = count.val * 1280)
    (ha : HoldsBits m a.val x) (hb : HoldsBits m b.val y) (hz : HoldsBits m c.val z)
    (lx : x.length = count.val * (inSlot p 1280 s).length) (ly : y.length = x.length) (lz : z.length = x.length) :
    batch.rounding l count a b c new ⦃ r =>
      nats r.val = fromSlot p 1280 s (weighed 1 [x, y, z] (List.replicate x.length 0)) (nats new.val) ⦄ := by
  have := @usize_big
  have li := inSlot_length p 1280 s
  have big : count.val * (inSlot p 1280 s).length ≤ 64 * 1280 := Nat.mul_le_mul h64 li
  have sp := hp.spread_runs (n := 1280) (.inl rfl) hs
  obtain ⟨a1, a2⟩ := ha.at
  obtain ⟨b1, b2⟩ := hb.at
  obtain ⟨c1, c2⟩ := hz.at
  unfold batch.rounding
  refine spec_bind (Mldsa.read_spec l.counts 0#usize (by simp)) fun i hi => ?_
  have ei : i.val = (inSlot p 1280 s).length := by rw [hi]; exact hc
  step as ⟨n, en⟩
  step as ⟨part, ep⟩
  have lp : part.val.length = x.length := by rw [lx, ← ei, ← en]; simp [ep]
  refine spec_bind (rounding_run a b c part x.length lp a1 (ly ▸ b1) (lz ▸ c1)) fun u ⟨u1, u2⟩ => ?_
  refine spec_bind (Mldsa.read_spec l.runs 0#usize (by simp)) fun v hv => ?_
  have ev : spread (pairs v) = inSlot p 1280 s := by rw [hv]; exact hr ▸ sp
  have wv : Within (pairs v) profile.NONCE.val := by rw [hv, nonce_size]; exact hr ▸ hp.within (.inl rfl) hs
  refine spec_mono (scatter_spec W _ (fun _ => rfl) new profile.NONCE v _ (by rw [ev]; omega) (by rw [nonce_size]; omega) (by omega) wv
    (ev ▸ inSlot_nodup ..) (by rw [ev, nonce_size, hn, deref_val, u1, lx]; simp)) fun r hr => ?_
  rw [hr, nats, scattered_map (fun x : U8 => x.val) rfl, ev, nonce_size, fromSlot, deref_val]
  congr 1
  refine List.ext_getElem (by simp [weighed, u1]) fun j h1 h2 => ?_
  have hj : j < x.length := by simpa [u1] using h1
  have := u2 j hj
  rw [getElem!_pos u.val j (by omega)] at this
  simp only [weighed, List.getElem_map, List.getElem_mapIdx, List.getElem_replicate, List.mapIdx_cons, List.mapIdx_nil, List.sum_cons,
    List.sum_nil, this, a2 j hj, b2 j (by omega), c2 j (by omega)]
  omega

@[step] theorem void_spec {m : ℕ} (w : Slice U64) (signers count k : Usize) {l : List ℕ} (h : HoldsBits m w.val l)
    (hl : l = [] ∨ l.length = count.val * signers.val) (hs : signers.val ≤ 32) (hc : count.val ≤ 64) (hk : k.val < count.val) :
    batch.void w signers count k ⦃ r => (r = true ↔ Void l signers.val count.val k.val) ⦄ := by
  have := @usize_big
  obtain ⟨a1, a2⟩ := h.at
  have run : ∀ e : Usize, (e.val = 0 ∨ e = signers ∧ l.length = count.val * signers.val) → batch.void_loop ⟨0#usize, e⟩ w count k 0#u64 ⦃ r =>
      (r.val.testBit 0 = true ↔ ∃ s < e.val, l[s * count.val + k.val]! = 1) ⦄ := by
    intro e he
    unfold batch.void_loop
    refine index_loop _ (fun n (r : U64) => (r.val.testBit 0 = true ↔ ∃ s < n, l[s * count.val + k.val]! = 1)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro s it it' y hi en hy
      obtain ⟨rfl, he⟩ := he.resolve_left (by omega)
      have b1 : (s.val + 1) * count.val ≤ count.val * e.val := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hi
      have b2 : count.val * e.val ≤ 64 * 32 := Nat.mul_le_mul hc hs
      have b3 : (s.val + 1) * count.val = s.val * count.val + count.val := by ring
      simp only [batch.void_loop.body, en, bind_tc_ok]
      step as ⟨i, e0⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      simp only [lift, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, ?_⟩
      have e8 : i7.val.testBit 0 = bit w.val (s.val * count.val + k.val) := by
        rw [e7, Nat.testBit_shiftRight, bit_eq, getElem!_pos w.val _ (by omega), e3, e6, e5, e4]
        simp only [e2, e1, e0, Nat.add_zero]
      have e9 := a2 (s.val * count.val + k.val) (by omega)
      rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hy, e8, Nat.exists_lt_succ_right, e9]
      cases bit w.val (s.val * count.val + k.val) <;> simp
    · rintro it it' y en hy
      simp only [batch.void_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hy⟩
  have last : ∀ y : U64, decide (y &&& 1#u64 = 1#u64) = true ↔ y.val.testBit 0 = true := fun y => by
    rw [decide_eq_true_iff, UScalar.eq_equiv, UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit_zero,
      decide_eq_true_iff]
  unfold batch.void
  step as ⟨b, hb⟩
  by_cases c : l = []
  · have : b = true := by rw [hb]; simp [c] at a1; simp [a1]
    simp only [this, if_true, bind_tc_ok]
    refine spec_bind (run _ (.inl rfl)) fun y hy => ?_
    simp only [lift, bind_tc_ok, spec_ok, last, hy, Void]
    simp [c]
  · have pos : 0 < l.length := List.length_pos_iff.2 c
    have : b = false := by
      rw [Bool.eq_false_iff, ne_eq, hb]
      intro z
      have : w.val.length = 0 := by simpa using z
      omega
    simp only [this, Bool.false_eq_true, if_false, bind_tc_ok]
    refine spec_bind (run _ (.inr ⟨rfl, hl.resolve_left c⟩)) fun y hy => ?_
    simp only [lift, bind_tc_ok, spec_ok, last, hy, Void]
    simp [c]

@[step] theorem rank_of_spec (S : U32) (j : Usize) : batch.rank_of S j ⦃ r => r.map (·.val) = rankOf S.val j.val ⦄ := by
  unfold batch.rank_of batch.rank_of_loop
  step as ⟨all, ha⟩
  have la : all.val.length = (listed S.val).length := by rw [← ha, nats_length]
  refine index_loop _ (fun k (r : Option Usize) => r.map (·.val) =
    if j.val ∈ (listed S.val).take k then some ((listed S.val).idxOf j.val) else none) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi en hy
    have hi : i.val < (listed S.val).length := by simpa [la] using hi
    simp only [batch.rank_of_loop.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    have ex : (listed S.val)[i.val] = x.val := by simp only [← ha, nats, List.getElem_map, hx]
    rw [List.take_succ_eq_append_getElem hi, ex]
    split
    · rename_i c
      subst c
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_pos (by simp), ← ex, (listed_nodup _).idxOf_getElem]; rfl
    · rename_i c
      have : j.val ≠ x.val := fun e => c (by scalar_tac)
      exact (spec_ok _).2 ⟨_, rfl, by simp [hy, this]⟩
  · rintro it it' y en hy
    simp only [batch.rank_of_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hy, vec_len_val, la, List.take_length, rankOf]
    refine if_congr (mem_listed.trans ⟨And.right, fun h => ⟨?_, h⟩⟩) rfl rfl
    by_contra c
    rw [Nat.testBit_lt_two_pow (S.hBounds.trans_le (Nat.pow_le_pow_right (by norm_num) (by simpa using c)))] at h
    cases h

theorem word_eq (x a : ℕ) (hx : x < q) (ha : a = min (x + x / 1023) (2 ^ 23 - 1)) :
    a ||| ((2 ^ 32 - x) % 2 ^ 32) <<< 23 % 2 ^ 32 = word (x : Fq) := by
  have hq : q = 8380417 := rfl
  rw [word, ZMod.val_natCast, Nat.mod_eq_of_lt hx, ← ha, Nat.shiftLeft_eq,
    show (2 ^ 32 - x) % 2 ^ 32 * 2 ^ 23 % 2 ^ 32 = 2 ^ 23 * ((2 ^ 23 - x) % 2 ^ 9) by omega, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.add_comm]
@[step] theorem digits_of_spec (W : Words64) (xi : Slice U32) (count : Usize) (hl : xi.val.length < 2 ^ 32) (hr : Red xi.val) (hc : count.val ≤ 32) :
    batch.digits_of xi count ⦃ r => r.val.val.length = count.val ∧ ∀ x ∈ r.val.val.zipIdx, x.1.val.length = (xi.val.length + 63) / 64 ∧
      ∀ i, bit x.1.val i = (((xi.val.map res).map word)[i]!).testBit x.2 ⦄ := by
  unfold batch.digits_of batch.digits_of_loop
  step as ⟨v, hv⟩
  step as ⟨both, hb⟩
  refine spec_bind (index_loop _ (fun k (y : zeroize.Zeroizing (alloc.vec.Vec U32)) => y.val.val.length = xi.val.length ∧
    ∀ i < k, (y.val.val[i]!).val = word (res xi.val[i]!)) (fun y => y.val.val.length = xi.val.length ∧
    ∀ i < xi.val.length, (y.val.val[i]!).val = word (res xi.val[i]!)) _ _ _ (by simp) ⟨by simp [hb, hv], fun _ h => by simp at h⟩ ?_ ?_) ?_
  · rintro i it it' y hi en ⟨ly, h⟩
    have hi : i.val < xi.val.length := by simpa using hi
    have red := hr _ (List.getElem_mem hi)
    simp only [batch.digits_of_loop.body, en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨x, hx⟩
    step as ⟨a, ha⟩
    step as ⟨x', hx'⟩
    step as ⟨n, hn⟩
    step as ⟨t, ht⟩
    step as ⟨z, back, hz, hb'⟩
    simp only [lift, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, by simp [hb', ly], fun j hj => ?_⟩
    dsimp only
    rw [hb']
    by_cases e : j = i.val
    · subst e
      rw [show ((y.val.set i (a ||| t)).val[i.val]!) = a ||| t by simp_lists [ly], getElem!_pos xi.val _ hi, UScalar.val_or, ht, hn, hx',
        res, ← word_eq _ _ red (hx ▸ ha)]
      simp only [U32.size, U32.numBits, UScalarTy.numBits]
    · rw [show ((y.val.set i (a ||| t)).val[j]!) = y.val.val[j]! by simp_lists]
      exact h j (by omega)
  · rintro it it' y en ⟨ly, h⟩
    simp only [batch.digits_of_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ly, by simpa using h⟩
  · rintro y ⟨ly, h⟩
    step as ⟨u, hu⟩
    have e : nats (alloc.vec.Vec.deref u).val = (xi.val.map res).map word := by
      rw [deref_val, hu]
      refine List.ext_getElem (by simp [ly]) fun j h1 h2 => ?_
      have hj : j < xi.val.length := by simpa using h2
      have := h j hj
      rw [getElem!_pos y.val.val j (by omega), getElem!_pos xi.val j hj] at this
      simpa [nats] using this
    refine spec_bind (planes_spec W _ count (by rw [deref_val, hu, ly]; exact hl) hc) fun r ⟨r1, r2⟩ => ?_
    step as ⟨o, ho⟩
    rw [ho]
    refine ⟨r1, fun x hx => ?_⟩
    rw [← e, ← ly, ← hu, ← deref_val u]
    exact r2 x hx

end Refine.NunatakCores.Prep
