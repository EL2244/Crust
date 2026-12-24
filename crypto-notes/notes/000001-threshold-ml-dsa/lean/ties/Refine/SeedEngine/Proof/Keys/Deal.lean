import Refine.SeedEngine.Proof.Keys.Terms
import Refine.SeedEngine.Proof.Keys.Covers
import Refine.SeedEngine.Proof.Keys.Misses
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngine.Proof.Keys.Lists
import Refine.SeedEngine.Proof.Keys.Blank
/-! # Streams under pair keys, and the dealer -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Refine.Mldsa (Gives read with_spec kmac256_spec finish_kmac_xof_spec kmac_eq)

namespace Deal
theorem low_byte (x : Usize) (h : x.val < 256) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq, Nat.mod_eq_of_lt (show _ < 2 ^ UScalarTy.U8.numBits from h)]
theorem ends_spec (a b : Usize) (ha : a.val < 256) (hb : b.val < 256) :
    keys.ends a b ⦃ r => bytes r.val = le 1 (min a.val b.val) ++ le 1 (max a.val b.val) ⦄ := by
  unfold keys.ends
  split
  · have : a.val < b.val := by scalar_tac
    rw [min_eq_left this.le, max_eq_right this.le, ← low_byte a ha, ← low_byte b hb]
    simp [lift]
  · have : b.val ≤ a.val := by scalar_tac
    rw [min_eq_right this, max_eq_left this, ← low_byte a ha, ← low_byte b hb]
    simp [lift]
theorem keyList_get (v : alloc.vec.Vec (Array U8 32#usize)) {l : ℕ} (h : l < v.val.length) : (keyList v)[l]! = bytes v.val[l].val := by
  simp [keyList, h]
end Deal
open Deal

@[step] theorem stream_spec (k : keys.Keys) (l : Usize) (s : String) (p : Slice (Slice U8)) (hs : Label s) (hm : k.me.val < 256)
    (hl : l.val < 256) (hp : l.val < k.pairs.val.length) (ne : l ≠ k.me) (hk : Marked k) :
    keys.Keys.stream k l (toStr s) p ⦃ r => Gives r (tape k l.val s (joined p)) 0 ⦄ := by
  obtain ⟨-, h2, -⟩ := label_facts hs
  unfold keys.Keys.stream
  rw [show massert ((l != k.me) = true) = ok () by simp [massert, ne], bind_tc_ok]
  step with ends_spec k.me l hm hl as ⟨e, he⟩
  step as ⟨a, ha⟩
  step as ⟨c, hc⟩
  step with as_bytes_spec as ⟨b, hb⟩
  step with kmac256_spec c b (by simp [hc]) (hb ▸ h2) as ⟨x, hx⟩
  step as ⟨n, hn⟩
  step with with_spec x n hx as ⟨x1, h1⟩
  step as ⟨d, hd⟩
  step with with_spec x1 d h1 as ⟨x2, h2⟩
  have mark {r n d M} (h : Refine.Mldsa.Took x2 r n d M) : sealed.Keys.mark k l x2 ⦃ y => Refine.Mldsa.Took y r n d (M ++ markOf k l.val) ⦄ := by
    unfold sealed.Keys.mark markOf
    cases e : k.«seal» with
    | none => simpa using h
    | some z =>
      have hz : l.val < z.marks.val.length := hk z e ▸ hp
      step as ⟨a, ha⟩
      simp only [lift, bind_tc_ok]
      refine spec_mono (Refine.Mldsa.absorb_spec x2 _ h) fun y hy => ?_
      simpa [ha, hz] using hy
  step with mark h2 as ⟨x3, h3⟩
  step with absorb_parts_spec x3 p h3 as ⟨y, hy⟩
  step with finish_kmac_xof_spec y hy as ⟨z, hz⟩
  rw [tape, padTape, pairTape, prf, ← kmac_eq, keyList_get _ hp, ← ha]
  rw [hb, toStr_text hs, hc, hn, hd, to_slice_val, to_slice_val, to_slice_val, he] at hz
  simpa only [List.append_assoc] using hz
theorem streams : Streams := fun k l s p hs hm hl hp ne hk => stream_spec k l s p hs hm hl hp ne hk

namespace Deal
theorem joined_two (a b : Slice U8) : joined (Array.make 2#usize [a, b]).to_slice = bytes a.val ++ bytes b.val := by
  simp [joined, Rust.parts]
theorem joined_one (a : Slice U8) : joined (Array.make 1#usize [a]).to_slice = bytes a.val := by simp [joined, Rust.parts]

/-- One key of the dealer, for the set U. -/
theorem dealt_key (id : Array U8 64#usize) (key : Array U8 32#usize) (s : String) (h : Label s) (U : U32) :
    hash.short key (toStr s) (Array.make 2#usize [id.to_slice, (core.num.U32.to_le_bytes U).to_slice]).to_slice
      ⦃ r => bytes r.val = short (bytes key.val) s (bytes id.val ++ le 4 U.val) ⦄ := by
  refine spec_mono (short_spec key s _ h) fun r hr => ?_
  rw [hr, joined_two, to_slice_val, to_slice_val, u32_to_le]

theorem one_shl (j : Usize) (h : j.val < 32) : (1#u32 <<< j : Result U32) ⦃ r => r.val = 2 ^ j.val ⦄ := by
  have p : 2 ^ j.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) h
  step as ⟨i, hi⟩
  rw [hi, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega)

theorem dealt_pairs (id : Array U8 64#usize) (key : Array U8 32#usize) (me n : Usize) (v : alloc.vec.Vec (Array U8 32#usize))
    (hm : me.val < n.val) (hn : n.val ≤ 31) (hv : v.val.length = n.val) :
    keys.dealt_loop0_loop0 ⟨0#usize, n⟩ id key me v ⦃ r => r.val.length = n.val ∧ (keyList r)[me.val]! = (keyList v)[me.val]! ∧
      ∀ l < n.val, l ≠ me.val →
        (keyList r)[l]! = short (bytes key.val) "seed-engine/dealt-pair" (bytes id.val ++ le 4 (2 ^ me.val + 2 ^ l)) ⦄ := by
  unfold keys.dealt_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (Array U8 32#usize)) => r.val.length = n.val ∧
    (keyList r)[me.val]! = (keyList v)[me.val]! ∧ ∀ l < k, l ≠ me.val →
      (keyList r)[l]! = short (bytes key.val) "seed-engine/dealt-pair" (bytes id.val ++ le 4 (2 ^ me.val + 2 ^ l))) _ _ _ _ (by simp)
    ⟨hv, rfl, by simp⟩ ?_ ?_
  · rintro l it it' x hl e ⟨h1, h2, h3⟩
    simp only [keys.dealt_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · have ne : l.val ≠ me.val := by scalar_tac
      step with one_shl me (by omega) as ⟨i, hi⟩
      step with one_shl l (by omega) as ⟨j, hj⟩
      simp only [lift, bind_tc_ok]
      step with dealt_key id key "seed-engine/dealt-pair" (by unfold Label; decide +kernel) (i ||| j) as ⟨a, ha⟩
      rw [UScalar.val_or, hi, hj, ← add_two_pow (by simp [ne.symm])] at ha
      step as ⟨old, back, ho, hb⟩
      have put : ∀ m, (keyList (back a))[m]! = if m = l.val then bytes a.val else (keyList x)[m]! := fun m => by
        rw [hb]
        by_cases c : m = l.val
        · simp [keyList, c, h1, hl]
        · simp [keyList, c, List.getElem?_set_ne (Ne.symm c)]
      refine ⟨_, rfl, by simp [hb, h1], by rw [put, if_neg ne.symm, h2], fun m hm' c => ?_⟩
      rw [put]
      split
      · subst m; exact ha
      · exact h3 m (by omega) c
    · have : l.val = me.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, fun m hm' c => h3 m (by omega) c⟩
  · rintro it it' x e h
    simp only [keys.dealt_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

abbrev Key32 := Array U8 32#usize
theorem keys_next {g : ℕ → Common.Bytes} {held : List U32} (a : Key32) (x y : alloc.vec.Vec Key32) {i : ℕ}
    (hi : i < held.length) (h : keyList x = ((nats held).take i).map g) (hy : y.val = x.val ++ [a]) (ha : bytes a.val = g (held[i]'hi).val) :
    keyList y = ((nats held).take (i + 1)).map g := by
  rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append, ← h, keyList, hy, List.map_append]
  simp [keyList, nats, ha]

theorem dealt_seeds (id : Array U8 64#usize) (key : Array U8 32#usize) (held : alloc.vec.Vec U32) (v : alloc.vec.Vec (Array U8 32#usize))
    (hv : v.val = []) : keys.dealt_loop0_loop1 ⟨0#usize, held.len⟩ id key held v
      ⦃ r => keyList r = (nats held.val).map fun U => short (bytes key.val) "seed-engine/dealt-seed" (bytes id.val ++ le 4 U) ⦄ := by
  unfold keys.dealt_loop0_loop1
  refine index_loop _ (fun k r => keyList r = ((nats held.val).take k).map fun U =>
    short (bytes key.val) "seed-engine/dealt-seed" (bytes id.val ++ le 4 U)) _ _ _ _ (by simp) (by simp [keyList, hv]) ?_ ?_
  · rintro l it it' x hl e h
    have hl : l.val < held.val.length := by simpa using hl
    have len := congrArg List.length h
    simp only [keyList, List.length_map, List.length_take, nats_length] at len
    simp only [keys.dealt_loop0_loop1.body, e, bind_tc_ok, lift]
    step as ⟨U, hU⟩
    step with dealt_key id key "seed-engine/dealt-seed" (by unfold Label; decide +kernel) U as ⟨a, ha⟩
    step as ⟨y, hy⟩
    exact ⟨_, rfl, keys_next a x y hl h hy (hU ▸ ha)⟩
  · rintro it it' x e h
    simp only [keys.dealt_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩

theorem dealt_covers (id : Array U8 64#usize) (key : Array U8 32#usize) (held : alloc.vec.Vec U32) (v : alloc.vec.Vec (Array U8 32#usize))
    (hv : v.val = []) : keys.dealt_loop0_loop2 ⟨0#usize, held.len⟩ id key held v
      ⦃ r => keyList r = (nats held.val).map fun U => short (bytes key.val) "seed-engine/dealt-cover" (bytes id.val ++ le 4 U) ⦄ := by
  unfold keys.dealt_loop0_loop2
  refine index_loop _ (fun k r => keyList r = ((nats held.val).take k).map fun U =>
    short (bytes key.val) "seed-engine/dealt-cover" (bytes id.val ++ le 4 U)) _ _ _ _ (by simp) (by simp [keyList, hv]) ?_ ?_
  · rintro l it it' x hl e h
    have hl : l.val < held.val.length := by simpa using hl
    have len := congrArg List.length h
    simp only [keyList, List.length_map, List.length_take, nats_length] at len
    simp only [keys.dealt_loop0_loop2.body, e, bind_tc_ok, lift]
    step as ⟨U, hU⟩
    step with dealt_key id key "seed-engine/dealt-cover" (by unfold Label; decide +kernel) U as ⟨a, ha⟩
    step as ⟨y, hy⟩
    exact ⟨_, rfl, keys_next a x y hl h hy (hU ▸ ha)⟩
  · rintro it it' x e h
    simp only [keys.dealt_loop0_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩

/-- The keys of the holders a to b - 1. -/
theorem dealt_range (W : Words64) (t : keys.Terms) (on) (kin : ∀ F ∈ on, Kin.Ok F) (h : Kin.Serves t on) (seed : Common.Bytes)
    (dealer salt id : Array U8 64#usize) (key : Array U8 32#usize)
    (hsalt : bytes salt.val = digest "seed-engine/dealt-salt" (termBytes t ++ seed))
    (hid : bytes id.val = dealtName (bytes dealer.val) t (bytes salt.val) (Kin.familyOf on))
    (hkey : bytes key.val = read (oracle "seed-engine/dealt-key" seed) 0 32) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ t.n.val)
    (v : alloc.vec.Vec keys.Keys) (hv : v.val = []) : keys.dealt_loop0 ⟨a, b⟩ t.n t.f t.holders t.long t.slots on dealer salt id v key
      ⦃ r => r.val.length = b.val - a.val ∧ ∀ j (h : j < r.val.length), DealtBy on t dealer seed (a.val + j) r.val[j] ⦄ := by
  have ⟨h1, h2, h3, _⟩ := h.valid
  have big := @usize_big
  unfold keys.dealt_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec keys.Keys) => a.val ≤ k ∧ r.val.length = k - a.val ∧
    ∀ j (h : j < r.val.length), DealtBy on t dealer seed (a.val + j) r.val[j]) _ _ _ _ hab ⟨le_rfl, by simp [hv], by simp [hv]⟩ ?_ ?_
  · rintro me it it' x hm e ⟨g1, g2, g3⟩
    simp only [keys.dealt_loop0.body, e, bind_tc_ok]
    refine spec_bind (lists_spec W t on kin h me (by omega)) ?_
    rintro ⟨held, crews, tag⟩ ⟨hheld, hc, htag⟩
    step with alloc.vec.from_elem_spec as ⟨z, hz, lz⟩
    · exact array_clone _
    step with dealt_pairs id key me t.n z (by omega) h3 (by simpa using lz) as ⟨pairs, p1, p2, p3⟩
    step with dealt_seeds id key held _ (with_capacity_val _) as ⟨seeds, hs⟩
    step with dealt_covers id key crews _ (with_capacity_val _) as ⟨covers, hcov⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by omega, by rw [hy, List.length_append, g2]; simp; omega, fun j hj => ?_⟩
    simp only [hy, List.getElem_append]
    split
    · exact g3 j _
    · have ej : a.val + j = me.val := by
        rw [hy, List.length_append, List.length_singleton] at hj
        omega
      have l1 := congrArg List.length hs
      have l2 := congrArg List.length hcov
      simp only [keyList, List.length_map, nats_length] at l1 l2
      rw [ej, List.getElem_singleton, DealtBy, ← hsalt, ← hid, ← hkey]
      refine ⟨⟨kin, h, by dsimp only; omega, p1, p2.trans ?_, hheld, l1, hc, l2, htag, by rw [NameFits]; dsimp only; rw [hid, htag.1], rfl⟩,
        rfl, rfl, rfl, p3, hs, hcov, rfl, rfl⟩
      have : me.val < t.n.val := by omega
      simp [keyList, hz, this, bytes]
      rfl
  · rintro it it' x e h
    simp only [keys.dealt_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.2⟩

theorem wipe_each (l : List U8) : ∃ m, zeroize.each (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize l = ok m := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons x l ih =>
    obtain ⟨m, e⟩ := ih
    rw [zeroize.each, e]
    exact ⟨_, by simp [zeroize.Zeroize.Blanket.zeroize]; rfl⟩
end Deal

theorem dealt_name_spec (dealer salt : Array U8 64#usize) (t : keys.Terms) (h : Valid t) (f : Slice U8) :
    keys.dealt_name dealer t salt f ⦃ r => bytes r.val = dealtName (bytes dealer.val) t (bytes salt.val) (bytes f.val) ⦄ := by
  unfold keys.dealt_name
  simp only [lift, bind_tc_ok]
  step with encodeTerms_spec t h as ⟨v, hv⟩
  refine spec_mono (digest_spec "seed-engine/dealt-name" _ (by unfold Label; decide +kernel)) fun r hr => ?_
  rw [hr, dealtName, ← hv]
  simp [joined, Rust.parts]
theorem dealt_spec (W : Words64) (t : keys.Terms) (on) (kin : ∀ F ∈ on, Kin.Ok F) (dealer seed : Array U8 64#usize) :
    keys.dealt t on dealer seed ⦃ r => match r with
      | some all => (Kin.Serves t on ∧ ∃ x ∈ seed.val, x.val ≠ 0) ∧ all.val.length = t.n.val ∧
          ∀ j (h : j < all.val.length), DealtBy on t dealer (bytes seed.val) j all.val[j]
      | none => ¬ (Kin.Serves t on ∧ ∃ x ∈ seed.val, x.val ≠ 0) ⦄ := by
  unfold keys.dealt
  step with keys_serves_spec W t on as ⟨b, hb⟩
  split
  · have h := hb.1 ‹_›
    simp only [lift, bind_tc_ok]
    step with blank_spec seed.to_slice as ⟨z, hz⟩
    rw [to_slice_val] at hz
    split
    · exact (spec_ok _).2 fun ⟨_, x, hx, n⟩ => n (hz.1 ‹_› x hx)
    have nz : ∃ x ∈ seed.val, x.val ≠ 0 := by
      by_contra c
      exact ‹¬ z = true› (hz.2 fun x hx => not_not.1 fun n => c ⟨x, hx, n⟩)
    step with encodeTerms_spec t h.valid as ⟨v, hv⟩
    step with digest_spec "seed-engine/dealt-salt" _ (by unfold Label; decide +kernel) as ⟨salt, hsalt⟩
    rw [joined_two, deref_val, hv, to_slice_val] at hsalt
    step as ⟨salt', e⟩
    subst salt'
    refine spec_bind (Pₘ := fun f : alloc.vec.Vec U8 => bytes f.val = Kin.familyOf on) ?_ fun f hf => ?_
    · cases on
      · exact (spec_ok _).2 rfl
      · simp only [family.Family.impl.digest, bind_tc_ok, to_vec_eq]
        exact (spec_ok _).2 (by simp [Kin.familyOf])
    step with dealt_name_spec dealer salt t h.valid f.deref as ⟨id, hid⟩
    rw [deref_val, hf] at hid
    step with oracle_spec "seed-engine/dealt-key" _ (by unfold Label; decide +kernel) as ⟨st, hst⟩
    rw [joined_one, to_slice_val] at hst
    simp only [Array.to_slice_mut]
    step with squeeze_array st (Array.repeat 32#usize 0#u8) hst as ⟨st', y, hy, _⟩
    step with dealt_range W t on kin h _ dealer salt id _ hsalt hid hy 0#usize t.n (by simp) le_rfl _ (with_capacity_val _) as ⟨r, r1, r2⟩
    obtain ⟨m, e⟩ := wipe_each ((Array.repeat 32#usize 0#u8).from_slice y).val
    simp only [Array.Insts.ZeroizeZeroize.zeroize, e, bind_tc_ok, spec_ok]
    exact ⟨h, nz, by simpa using r1, fun j hj => by simpa using r2 j hj⟩
  · exact (spec_ok _).2 fun c => mt hb.2 ‹_› c.1
theorem ones_differ : ∃ x ∈ (Array.repeat 64#usize 1#u8).val, x.val ≠ 0 := ⟨1#u8, by simp, by simp⟩
theorem deals : Deals := fun W t dealer seed => spec_mono (dealt_spec W t none (by simp) dealer seed) fun r h => by
  cases r with
  | none => exact h
  | some all => exact ⟨h.1, h.2.1, fun j hj => ⟨(Store.fit_iff _).2 (h.2.2 j hj).1, h.2.2 j hj⟩⟩
theorem dealsOn : DealsOn := fun W t F dealer seed K => dealt_spec W t (some F) (by simpa using K) dealer seed

end Refine.SeedEngine.Proof
