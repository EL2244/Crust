import Refine.Nunatak.Proof.Wire
import Refine.Nunatak.Proof.Values
import Refine.Nunatak.Proof.Tags
import Refine.Nunatak.Proof.Wipe
/-! # The messages of an attempt: what is read from them and what is written into them -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open nunatak

theorem unpack_at (x : Slice U8) (a count : Usize) (bits : U32) (n b a' : ℕ) (hn : count.val = n) (hb : bits.val = b)
    (ha : a.val = a') (h32 : b ≤ 32) (hl : 8 * a' + n * b ≤ 8 * x.val.length) :
    online.unpack x a count bits ⦃ r => nats r.val = List.ofFn fun i : Fin n => bitsAt b (bytes x.val) a' i ⦄ := by
  subst hn hb ha; exact unpack_spec x a count bits h32 hl

theorem pack_at {n : ℕ} (values : alloc.vec.Vec U32) (bits : U32) (out : alloc.vec.Vec U8) (v : Fin n → ℕ) (b : ℕ)
    (hb : bits.val = b) (hn : nats values.val = List.ofFn v) (hv : ∀ i, v i < 2 ^ b) (h : b ≤ 32 ∧ 8 ∣ n * b ∧ n ≤ 1536)
    (hm : out.val.length < 2 ^ 20) : online.pack values.deref bits out ⦃ r => bytes r.val = bytes out.val ++ bitPack b v ⦄ := by
  subst hb
  have := usize_room
  have : n * bits.val ≤ 1536 * 32 := Nat.mul_le_mul h.2.2 h.1
  exact pack_spec _ bits out v (by rwa [deref_val]) h.1 hv h.2.1 (by omega)

theorem all_of_nats {ty : UScalarTy} {n : ℕ} {l : List (UScalar ty)} {f : Fin n → ℕ} (h : nats l = List.ofFn f) (m : ℕ) :
    (∀ x ∈ l, x.val < m) ↔ ∀ i, f i < m := by
  rw [← List.forall_mem_ofFn_iff (P := (· < m)), ← h]; simp [nats]

theorem below_of_nats {ty : UScalarTy} {n m : ℕ} [NeZero m] {l : List (UScalar ty)} {f : Fin n → ℕ}
    (h : nats l = List.ofFn f) (hf : ∀ i, f i < m) : Below m l fun i => (f i : ZMod m) := by
  unfold Below; rw [h]; congr 1; funext i; rw [ZMod.val_cast_of_lt (hf i)]

theorem residues_some {b n a : ℕ} {x : Bytes} (h : ∀ i : Fin n, bitsAt b x a i < q) :
    residuesAt b n x a = some fun i : Fin n => (bitsAt b x a i : Fq) := if_pos fun i hi => h ⟨i, hi⟩
theorem residues_none {b n a : ℕ} {x : Bytes} (h : ¬ ∀ i : Fin n, bitsAt b x a i < q) : residuesAt b n x a = none :=
  if_neg fun h' => h fun i => h' i i.isLt

theorem nats_len {ty : UScalarTy} {n : ℕ} {l : List (UScalar ty)} {f : Fin n → ℕ} (h : nats l = List.ofFn f) :
    l.length = n := by simpa using congrArg List.length h
theorem nats_get {ty : UScalarTy} {n : ℕ} {l : List (UScalar ty)} {f : Fin n → ℕ} (h : nats l = List.ofFn f) (i : ℕ)
    (hi : i < n) : (l[i]!).val = f ⟨i, hi⟩ := by
  have hl : l.length = n := by simpa using congrArg List.length h
  have := congrArg (·[i]?) h
  simp only [nats, List.getElem?_map, List.getElem?_ofFn, dif_pos hi] at this
  rw [getElem!_pos _ _ (by omega)]
  rw [List.getElem?_eq_getElem (by omega)] at this
  simpa using this
theorem ints_get {ty : IScalarTy} {n : ℕ} {l : List (IScalar ty)} {f : Fin n → ℤ} (h : IntsAre l f) (i : ℕ)
    (hi : i < n) : (l[i]!).val = f ⟨i, hi⟩ := by
  have hl : l.length = n := h.length
  have := congrArg (·[i]?) h
  simp only [ints, List.getElem?_map, List.getElem?_ofFn, dif_pos hi] at this
  rw [getElem!_pos _ _ (by omega)]
  rw [List.getElem?_eq_getElem (by omega)] at this
  simpa using this
theorem nats_of_get {ty : UScalarTy} {n : ℕ} {l : List (UScalar ty)} {f : Fin n → ℕ} (hl : l.length = n)
    (h : ∀ i : Fin n, (l[i.val]!).val = f i) : nats l = List.ofFn f := by
  refine List.ext_getElem (by simpa) fun i h1 h2 => ?_
  have := h ⟨i, by simpa using h2⟩
  rw [getElem!_pos _ _ (by simpa using h1)] at this
  simpa [nats] using this
theorem ints_of_get {ty : IScalarTy} {n : ℕ} {l : List (IScalar ty)} {f : Fin n → ℤ} (hl : l.length = n)
    (h : ∀ i : Fin n, (l[i.val]!).val = f i) : IntsAre l f := by
  refine List.ext_getElem (by simpa) fun i h1 h2 => ?_
  have := h ⟨i, by simpa using h2⟩
  rw [getElem!_pos _ _ (by simpa using h1)] at this
  simpa [ints] using this

/-- A loop that writes place i of a vector in turn i. -/
theorem write_loop {T : Type} [Inhabited T] (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T)
      (alloc.vec.Vec T))) (P : ℕ → T → Prop) (b : Usize) (s : alloc.vec.Vec T) (hb : s.val.length = b.val)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < b.val → nextOf it = ok (some i, it') → x.val.length = b.val →
      body (it, x) ⦃ r => ∃ v, P i.val v ∧ r = .cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => r.val.length = b.val ∧ ∀ j < b.val, P j r.val[j]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = b.val ∧ ∀ j < k, P j x.val[j]!) _ _ b s (by simp) ⟨hb, by simp⟩ ?_ ?_
  · intro i it it' x hi e ⟨hl, hx⟩
    refine WP.spec_mono (hs i it it' x hi e hl) fun r ⟨v, hv, er⟩ => ⟨_, er, by simp [hl], fun j hj => ?_⟩
    by_cases hji : j = i.val
    · subst hji; simp_lists; exact hv
    · have := hx j (by omega); simp_lists; rwa [getElem!_pos _ _ (by omega)] at this
  · intro it it' x e hx
    exact WP.spec_mono (hd it it' x e) fun r er => ⟨_, er, hx⟩

theorem first_of {T : Type} [Inhabited T] (a : Std.Array T 2#usize) : Array.index_usize a 0#usize = ok a.val[0]! := by
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (Array.index_usize_spec a 0#usize (by simp))
  rw [e, hr, getElem!_pos _ _ (by simp)]; rfl

variable [nunatak.Ext]

@[step] theorem eta_passes_spec (d b : field.Gf256) (eta : Slice U32) (x : Slice U8) (η : Eta)
    (he : Below 16 eta.val η) (hx : 800 ≤ x.val.length) :
    online.eta_passes d b eta x ⦃ r => r = true ↔ fieldAt (bytes x.val) 768 = etaMac.tag (gf d, gf b) η ⦄ := by
  unfold online.eta_passes
  simp only [wiped_new, wiped_read, bind_tc_ok]
  step as ⟨v, hv⟩
  step as ⟨i, hi⟩
  step as ⟨g, hg⟩
  have hb : Below 16 (alloc.vec.Vec.deref v).val η := by
    unfold Below at he ⊢
    rw [deref_val, hv, he, List.map_ofFn]
    congr 1; funext k
    exact Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by norm_num))
  refine WP.spec_mono (eta_matches_spec d b _ g hb) fun r hr => ?_
  rw [hr, hg, hi]

/-- The other signer's values after message 3. -/
def IsOpening (o : online.Other) (m : Msg3) : Prop := IsPair o.nonce.val o.commit.val m.1 ∧ IsTag o.tag m.2

theorem opening_spec (x : Slice U8) (hx : 8123 ≤ x.val.length) : online.opening x ⦃ r =>
    match read3 (bytes x.val) with
    | some m => ∃ o, r = .Ok o ∧ IsOpening o m
    | none => r = .Err .Malformed ⦄ := by
  unfold online.opening
  step
  step with unpack_at x 0#usize _ _ (6 * 256) 23 0 commit_len wide_val rfl (by norm_num) (by omega) as ⟨c, hc⟩
  step as ⟨i, hi⟩
  step with unpack_at x _ _ _ (5 * 256) 23 4416 nonce_len wide_val hi (by norm_num) (by omega) as ⟨n, hn⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have := usize_room
  step as ⟨i3, hi3⟩
  step as ⟨t, ht⟩
  rw [show i3.val = 8096 by omega] at ht
  unfold read3
  cases h3 : residuesAt 24 9 (bytes x.val) 8096 with
  | none =>
    cases t with
    | some t => simp [h3] at ht
    | none => simp
  | some τ =>
    cases t with
    | none => simp [h3] at ht
    | some t =>
      simp only [h3] at ht
      step as ⟨b, hb⟩
      rw [deref_val, ring_q, all_of_nats hc] at hb
      split
      · rename_i h1
        step as ⟨b1, hb1⟩
        rw [deref_val, ring_q, all_of_nats hn] at hb1
        rw [residues_some (hb.1 h1)]
        split
        · rename_i h2
          rw [residues_some (hb1.1 h2)]
          simp only [WP.spec_ok, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          exact ⟨_, rfl, ⟨below_of_nats hn (hb1.1 h2), below_of_nats hc (hb.1 h1)⟩, ht⟩
        · rename_i h2
          rw [residues_none (mt hb1.2 h2)]
          simp
      · rename_i h1
        rw [residues_none (mt hb.2 h1)]
        simp

/-- The other signer's values after a release. -/
def IsReleased (o : online.Other) (hi : Vec 6 (Fin (2 ^ 16))) (m : Msg4) : Prop :=
  IsPair o.nonce.val o.commit.val (m.2.1, joinBits hi m.1) ∧ IsTag o.tag m.2.2.1 ∧ Below 8 o.dither.val m.2.2.2.1 ∧
  IntsAre o.mask.val m.2.2.2.2 ∧ ∀ j, -171 ≤ m.2.2.2.2 j ∧ m.2.2.2.2 j ≤ 170

theorem released_values_spec (x : Slice U8) (high : Slice U32) (hi : Vec 6 (Fin (2 ^ 16))) (hh : Fins high.val hi)
    (hx : 6972 ≤ x.val.length) : online.released_values x high ⦃ r =>
    match read4 hi (bytes x.val) with
    | some m => ∃ o, r = .Ok o ∧ IsReleased o hi m
    | none => r = .Err .Malformed ⦄ := by
  unfold online.released_values
  have := usize_room
  have hhl : high.val.length = 1536 := nats_len hh
  step with unpack_at x 1#usize _ _ (6 * 256) 7 1 commit_len late_bits rfl (by norm_num) (by omega) as ⟨low, hlow⟩
  have hll : low.val.length = 1536 := nats_len hlow
  step as ⟨c0, hc0⟩
  have l0 : online.released_values_loop0 ⟨0#usize, params.COMMIT_LEN⟩ high low c0 ⦃ c =>
      nats c.val = List.ofFn fun k : Fin (6 * 256) => 128 * (hi k).val + bitsAt 7 (bytes x.val) 1 k ⦄ := by
    unfold online.released_values_loop0
    refine WP.spec_mono (write_loop _ (fun j v => ∀ hj : j < 6 * 256,
      v.val = 128 * (hi ⟨j, hj⟩).val + bitsAt 7 (bytes x.val) 1 j) _ c0 (by simp [hc0]) ?_ ?_) ?_
    · intro i it it' y hi' e hy
      rw [commit_len] at hi' hy
      simp only [online.released_values_loop0.body, e, bind_tc_ok]
      have := late_bits
      step as ⟨u, hu⟩
      step as ⟨w, hw⟩
      step as ⟨z, hz⟩
      step as ⟨_, back, _, hback⟩
      step as ⟨v, hv⟩
      refine ⟨v, fun hj => ?_, by rw [hback]⟩
      have e1 := nats_get hh i.val hj
      have e2 := nats_get hlow i.val hj
      rw [getElem!_pos _ _ (by omega)] at e1 e2
      have hlt := bitsAt_lt 7 (bytes x.val) 1 i.val
      have h16 := (hi ⟨i.val, hj⟩).isLt
      have hw' : w.val = 2 ^ 7 * (hi ⟨i.val, hj⟩).val := by
        rw [hw, hu, e1, late_bits, Nat.shiftLeft_eq, Nat.mul_comm]
        exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
      rw [hv, UScalar.val_or, hw', hz, e2, ← Nat.two_pow_add_eq_or_of_lt hlt]
    · intro it it' y e
      simp [online.released_values_loop0.body, e]
    · intro r ⟨hl, hr⟩
      rw [commit_len] at hl hr
      exact nats_of_get hl fun k => hr k k.isLt k.isLt
  step with l0 as ⟨c, hc⟩
  step as ⟨i, hi1⟩
  step as ⟨a0, ha0⟩
  step with unpack_at x a0 _ _ (5 * 256) 23 1345 nonce_len wide_val (by omega) (by norm_num) (by omega) as ⟨n, hn⟩
  step as ⟨i1, hi1⟩
  step as ⟨a1, ha1⟩
  step as ⟨t, ht⟩
  rw [show a1.val = 5025 by omega] at ht
  step as ⟨i2, hi2⟩
  step as ⟨a2, ha2⟩
  step with unpack_at x a2 _ _ (5 * 256) 3 5052 nonce_len dither_bits (by omega) (by norm_num) (by omega) as ⟨d, hd⟩
  step as ⟨i3, hi3⟩
  step as ⟨a3, ha3⟩
  step with unpack_at x a3 _ _ (5 * 256) 9 5532 nonce_len mask_bits (by omega) (by norm_num) (by omega) as ⟨raw, hraw⟩
  have hrl : raw.val.length = 1280 := nats_len hraw
  step as ⟨m0, hm0⟩
  have l1 : online.released_values_loop1 ⟨0#usize, params.NONCE_LEN⟩ raw m0 ⦃ m =>
      IntsAre m.val fun k : Fin (5 * 256) => (bitsAt 9 (bytes x.val) 5532 k : ℤ) - 171 ⦄ := by
    unfold online.released_values_loop1
    refine WP.spec_mono (write_loop _ (fun j v => v.val = (bitsAt 9 (bytes x.val) 5532 j : ℤ) - 171) _ m0
      (by simp [hm0]) ?_ ?_) ?_
    · intro i it it' y hi' e hy
      rw [nonce_len] at hi' hy
      simp only [online.released_values_loop1.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨w, hw⟩
      step as ⟨v, hv⟩
      step as ⟨_, back, _, hback⟩
      refine ⟨v, ?_, by rw [hback]⟩
      have e2 := nats_get hraw i.val hi'
      rw [getElem!_pos _ _ (by omega), ← hu] at e2
      have hlt := bitsAt_lt 9 (bytes x.val) 5532 i.val
      dsimp only at e2
      have hl : params.MASK_LOW.val = -171 := by simp [global_simps]
      have hw' : w.val = u.val := by
        rw [hw]; simp only [UScalar.hcast_val_eq, Int.bmod_def, IScalarTy.I32_numBits_eq]; split_ifs <;> omega
      rw [hv]
      simp only [core.num.I32.wrapping_add, IScalar.wrapping_add_val_eq, Int.bmod_def, IScalarTy.I32_numBits_eq, hl, hw']
      split_ifs <;> omega
    · intro it it' y e
      simp [online.released_values_loop1.body, e]
    · intro r ⟨hl, hr⟩
      rw [nonce_len] at hl hr
      exact ints_of_get hl fun k => hr k k.isLt
  step with l1 as ⟨m, hm⟩
  have hmv : params.MASK_VALUES.val = 342 := by simp [global_simps]
  unfold read4
  cases h3 : residuesAt 24 9 (bytes x.val) 5025 with
  | none =>
    cases t with
    | some t => simp [h3] at ht
    | none => simp
  | some τ =>
    cases t with
    | none => simp [h3] at ht
    | some t =>
      simp only [h3] at ht
      step as ⟨b, hb⟩
      rw [deref_val, ring_q, all_of_nats hc] at hb
      split
      · rename_i h1
        step as ⟨b1, hb1⟩
        rw [deref_val, ring_q, all_of_nats hn] at hb1
        split
        · rename_i h2
          step as ⟨b2, hb2⟩
          rw [deref_val, hmv, all_of_nats hraw] at hb2
          rw [residues_some (hb1.1 h2)]
          split
          · rename_i h4
            rw [if_pos ⟨hb.1 h1, fun i hi => hb2.1 h4 ⟨i, hi⟩⟩]
            simp only [WP.spec_ok, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
            refine ⟨_, rfl, ⟨below_of_nats hn (hb1.1 h2), ?_⟩, ht, below_of_nats hd fun i => bitsAt_lt .., hm, fun j => ?_⟩
            · convert below_of_nats hc (hb.1 h1) using 1
              funext k
              have := bitsAt_lt 7 (bytes x.val) 1 k
              simp only [joinBits, Fin.val_ofNat, Nat.mod_eq_of_lt (show bitsAt 7 (bytes x.val) 1 k < 128 from this)]
            · have := hb2.1 h4 j
              dsimp only; omega
          · rename_i h4
            rw [if_neg fun h => h4 (hb2.2 fun i => h.2 i i.isLt)]
            simp
        · rename_i h2
          rw [residues_none (mt hb1.2 h2)]
          simp
      · rename_i h1
        rw [if_neg fun h => h1 (hb.2 h.1)]
        simp

theorem release_spec (S : Setting) (L : Link) (b : online.BatchHeld) (h : online.Held) (own : online.Responses)
    (c : Mldsa.Poly) (x : Fin 256 → ℤ) (hb : HoldsBatch 1 S L b) (hh : HoldsAttempt 1 S h) (ho : IsOwn 1 S own x)
    (hc : IsChallenge c x) : online.release b h own c ⦃ r => bytes r.val = body4
      (some (lowBits7 (S.v x 1).2, (S.v x 1).1, proverTag S.r x 1, dither (S.n.X 1), maskOf (S.r.P 1))) ⦄ := by
  unfold online.release
  simp only [wiped_new, wiped_read, bind_tc_ok]
  have := usize_room
  step with plus_spec _ _ hh.tags.1 hh.tags.2.1 as ⟨a, ha⟩
  step with combine_spec c b.key_tags.deref hc (U := S.r.batch.keyTag 1) (by rw [deref_val]; exact hb.tags) as ⟨a1, ha1⟩
  step with plus_spec _ _ ha ha1 as ⟨tau, htau⟩
  step as ⟨i, hi⟩
  step as ⟨b1, hb1⟩
  case h => simp; omega
  simp only [first_of, bind_tc_ok]
  step with lows_spec (own.commit.val[0]!).deref (S.v x 1).2 (by rw [deref_val]; exact ho.1.2) as ⟨v1, hv1⟩
  step with pack_at _ _ b1 _ 7 late_bits hv1 (fun i => Fin.isLt _) (by norm_num)
    (by simp [hb1]) as ⟨b2, hb2⟩
  have l2 : b2.val.length = 1345 := by simpa [hb1] using congrArg List.length hb2
  step with pack_at _ _ b2 _ 23 wide_val ho.1.1
    (fun i => (ZMod.val_lt _).trans (by norm_num [q])) (by norm_num) (by omega) as ⟨b3, hb3⟩
  have l3 : b3.val.length = 5025 := by simpa [l2] using congrArg List.length hb3
  step with encode_spec tau b3 htau (by omega) as ⟨b4, hb4⟩
  have l4 : b4.val.length = 5052 := by simpa [l3] using congrArg List.length hb4
  step as ⟨v4, hv4⟩
  step with pack_at v4 _ b4 _ 3 dither_bits (by rw [hv4, deref_val]; exact hh.own.dither)
    (fun i => ZMod.val_lt _) (by norm_num) (by omega) as ⟨b5, hb5⟩
  have l5 : b5.val.length = 5532 := by simpa [l4] using congrArg List.length hb5
  step as ⟨raw, hraw⟩
  have hm : IntsAre (h.mask.val[0]!).val (maskOf (S.r.P 1)) := hh.own.mask
  have l1 : online.release_loop ⟨0#usize, params.NONCE_LEN⟩ h.mask raw ⦃ r =>
      nats r.val = List.ofFn fun k => (maskOf (S.r.P 1) k + 171).toNat ⦄ := by
    unfold online.release_loop
    refine WP.spec_mono (write_loop _ (fun j v => ∀ hj : j < 5 * 256, v.val = (maskOf (S.r.P 1) ⟨j, hj⟩ + 171).toNat) _ raw
      (by simp [hraw]) ?_ ?_) ?_
    · intro i it it' y hi' e hy
      rw [nonce_len] at hi' hy
      have := hm.length
      simp only [online.release_loop.body, e, bind_tc_ok, first_of, Std.uncurry_apply_pair]
      step as ⟨u, hu⟩
      step as ⟨w, hw⟩
      step as ⟨_, back, _, hback⟩
      step as ⟨v, hv⟩
      refine ⟨v, fun hj => ?_, by rw [hback]⟩
      have e2 := ints_get hm i.val hj
      rw [getElem!_pos _ _ (by omega), ← hu] at e2
      have hlt := ((S.r.P 1).1 ⟨i.val, hj⟩).isLt
      unfold maskOf at e2 ⊢
      have hl : params.MASK_LOW.val = -171 := by simp [global_simps]
      have hw' : w.val = u.val + 171 := by
        rw [hw]
        simp only [core.num.I32.wrapping_sub, IScalar.wrapping_sub_val_eq, Int.bmod_def, IScalarTy.I32_numBits_eq, hl]
        split_ifs <;> omega
      rw [hv, IScalar.hcast_val_eq, hw', e2]
      simp only [UScalarTy.numBits]
      omega
    · intro it it' y e
      simp [online.release_loop.body, e]
    · intro r ⟨hl, hr⟩
      rw [nonce_len] at hl hr
      exact nats_of_get hl fun k => hr k k.isLt k.isLt
  step with l1 as ⟨raw1, hraw1⟩
  step with pack_at _ _ b5 _ 9 mask_bits hraw1
    (fun i => by have := ((S.r.P 1).1 i).isLt; unfold maskOf; omega) (by norm_num) (by omega) as ⟨b6, hb6⟩
  step
  rw [hb6, hb5, hb4, hb3, hb2, hb1]
  simp only [body4, capacity_val, List.nil_append, bytes_cons, bytes_nil, List.append_assoc, List.cons_append]
  rfl

end Refine.Nunatak
