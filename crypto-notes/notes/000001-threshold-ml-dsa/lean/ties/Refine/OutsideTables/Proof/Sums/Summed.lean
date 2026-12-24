import Refine.OutsideTables.Proof.Sums.Helper
import Refine.OutsideTables.Proof.Keys.Macs
import Refine.Frazil.Proof.View.Pick
/-! # The sums after each helper -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open outside_tables.order (Order)
open seed_engine (Abort)

/-- The commitments after k helpers, from part number i. -/
def shownTo (part : ℕ → ℕ → Bytes) (i k a : ℕ) : Bytes := if a < k ∧ (part a i).length = 64 then part a i else zeros 64
theorem shownTo_length (part i k a) : (shownTo part i k a).length = 64 := by unfold shownTo; split <;> simp [*, zeros]
theorem clone_words (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
abbrev IsBytes (v : alloc.vec.Vec U8) (x : Bytes) : Prop := bytes v.val = x
/-- The sums after k helpers. -/
structure Summed (p : Profile) (o : Order) (part : ℕ → ℕ → Bytes) (k : ℕ) (x : hand.Handed) (D : List (alloc.vec.Vec U32)) : Prop where
  kept : Each (HoldsKept p) (count o 0) x.attempts.val fun y => (∑ a ∈ Finset.range k, (stepA p o a (part a) y).getD 0,
    (keepersOf p o.turn.val y).flatMap (shownTo part (shownAt p o + y) k))
  digits : Each EachDigits (count o 0) D fun y => (∑ a ∈ Finset.range k, (stepA p o a (part a) y).getD 0).1
  kits : Each (HasKit p) (count o 1) x.kits.val fun y => ∑ a ∈ Finset.range k, (stepK p o a (part a) y).getD 0
  coins : Each IsBytes (count o 2) x.coins.val fun i => (keepersOf p o.turn.val i).flatMap (shownTo part (6 * count o 0 + 2 * bundles p o + i) k)
  macs : owned x.macs.val = (List.range k).map fun a => part a (macsAt p o)
/-- The message of helper a has its length, and all its parts are read. -/
def Sound (p : Profile) (o : Order) (a : ℕ) (b : Bytes) : Prop := b.length = (handLens p o a).sum ∧
  (∀ y < count o 0, (stepA p o a (partOf (handLens p o a) b) y).isSome) ∧ ∀ y < count o 1, (stepK p o a (partOf (handLens p o a) b) y).isSome
theorem shown_next {O : List ℕ} {part : ℕ → ℕ → Bytes} {i a : ℕ} (h : a ∈ O → (part a i).length = 64) :
    O.flatMap (Function.update (shownTo part i a) a (part a i)) = O.flatMap (shownTo part i (a + 1)) := by
  refine List.flatMap_congr fun x hx => ?_
  by_cases c : x = a
  · subst c; rw [Function.update_self, shownTo, if_pos ⟨by omega, h hx⟩]
  · rw [Function.update_of_ne c]; exact if_congr (and_congr_left fun _ => by omega) rfl rfl

variable (W : Words64) {p : Profile} (h : Row p) {o : Order} (f : Fits p o)
include W h f
section
variable (a : Usize) (b : Slice U8) (ha : a.val < p.m.val) (hb : b.val.length = (handLens p o a.val).sum) {part : ℕ → ℕ → Bytes}
  (hp : part a.val = partOf (handLens p o a.val) (bytes b.val))
include ha hb hp
theorem shown_loop (K : alloc.vec.Vec hand.Kept) (n : Usize) {v : ℕ → Acc} (hn : n.val = off (handLens p o a.val) (shownAt p o))
    (hK : Each (HoldsKept p) (count o 0) K.val fun y => (v y, (keepersOf p o.turn.val y).flatMap (shownTo part (shownAt p o + y) a.val))) :
    hand.add_helper_loop2 ⟨0#usize, K.len⟩ a b K p o n ⦃ K' o' n' => o' = o ∧ n'.val = off (handLens p o a.val) (6 * count o 0 + 2 * bundles p o) ∧
      Each (HoldsKept p) (count o 0) K'.val fun y => (v y, (keepersOf p o.turn.val y).flatMap (shownTo part (shownAt p o + y) (a.val + 1))) ⦄ := by
  have c := counts_le f; have ht := turn_lt h f; have len := lens_length p o a.val
  unfold hand.add_helper_loop2
  refine write_loop (ρ := HoldsKept p) (fun x : alloc.vec.Vec hand.Kept × Usize => x.1.val) (fun k x => x.2.val = off (handLens p o a.val) (shownAt p o + k)) 0 _
    (fun y => (v y, (keepersOf p o.turn.val y).flatMap (shownTo part (shownAt p o + y) (a.val + 1)))) _ _ _ _ (by simp [hK.1]) hK hn ?_ ?_
  · rintro y it it' ⟨K', n⟩ hi hy e hn lK ⟨k1, k2, k3, k4⟩
    simp only [Nat.zero_add] at hi k1 k2 k3 k4 ⊢
    have hy : y.val < count o 0 := lK ▸ hi
    simp only [hand.add_helper_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (index_mut_at K' y hi) ?_
    rintro ⟨k, back⟩ ⟨rfl, rfl⟩
    refine spec_bind (lend _) ?_
    rintro ⟨t, back⟩ ⟨et, eb⟩
    have lt : shownAt p o + y.val < (handLens p o a.val).length := by unfold macsAt shownAt at *; omega
    refine spec_bind (add_shown_spec W h a b ha o.turn y n t ht (by omega) hb lt (lens_shown p a.val hy) hn (shownTo_length _ _ _) (et ▸ k4)) ?_
    rintro ⟨n', t'⟩ ⟨en, et'⟩
    refine (spec_ok _).2 ⟨_, _, rfl, alloc.vec.Vec.set_val_eq .., ⟨k1, k2, k3, ?_⟩, en⟩
    rw [eb, et', ← hp]
    exact shown_next fun m => by rw [hp, part_length (by simpa using hb) lt, lens_shown p a.val hy, ifIn, if_pos m]
  · rintro it it' ⟨K', n⟩ e hn hI
    simp only [hand.add_helper_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [show K.len.val = count o 0 by simp [hK.1]] at hn hI
    exact (spec_ok _).2 ⟨_, rfl, rfl, hn.trans (congrArg _ (by unfold shownAt; omega)), patch_all hI⟩
theorem coins_loop (K : alloc.vec.Vec (alloc.vec.Vec U8)) (n : Usize) (hn : n.val = off (handLens p o a.val) (6 * count o 0 + 2 * bundles p o))
    (hK : Each IsBytes (count o 2) K.val fun i => (keepersOf p o.turn.val i).flatMap (shownTo part (6 * count o 0 + 2 * bundles p o + i) a.val)) :
    hand.add_helper_loop3 ⟨0#usize, K.len⟩ a b K p o n ⦃ K' n' => n'.val = off (handLens p o a.val) (macsAt p o) ∧
      Each IsBytes (count o 2) K'.val fun i => (keepersOf p o.turn.val i).flatMap (shownTo part (6 * count o 0 + 2 * bundles p o + i) (a.val + 1)) ⦄ := by
  have c := counts_le f; have ht := turn_lt h f; have len := lens_length p o a.val
  unfold hand.add_helper_loop3
  refine write_loop (ρ := IsBytes) (fun x : alloc.vec.Vec (alloc.vec.Vec U8) × Usize => x.1.val)
    (fun k x => x.2.val = off (handLens p o a.val) (6 * count o 0 + 2 * bundles p o + k)) 0 _
    (fun i => (keepersOf p o.turn.val i).flatMap (shownTo part (6 * count o 0 + 2 * bundles p o + i) (a.val + 1))) _ _ _ _ (by simp [hK.1]) hK hn ?_ ?_
  · rintro y it it' ⟨K', n⟩ hi hy e hn lK k
    simp only [Nat.zero_add] at hi k ⊢
    have hy : y.val < count o 2 := lK ▸ hi
    simp only [hand.add_helper_loop3.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (index_mut_at K' y hi) ?_
    rintro ⟨k, back⟩ ⟨rfl, rfl⟩
    refine spec_bind (lend _) ?_
    rintro ⟨t, back⟩ ⟨et, eb⟩
    have lt : 6 * count o 0 + 2 * bundles p o + y.val < (handLens p o a.val).length := by unfold macsAt at *; omega
    refine spec_bind (add_shown_spec W h a b ha o.turn y n t ht (by omega) hb lt (lens_coin p a.val hy) hn (shownTo_length _ _ _) (by rw [et]; exact k)) ?_
    rintro ⟨n', t'⟩ ⟨en, et'⟩
    refine (spec_ok _).2 ⟨_, _, rfl, alloc.vec.Vec.set_val_eq .., ?_, en⟩
    rw [IsBytes, eb, et', ← hp]
    exact shown_next fun m => by rw [hp, part_length (by simpa using hb) lt, lens_coin p a.val hy, ifIn, if_pos m]
  · rintro it it' ⟨K', n⟩ e hn hI
    simp only [hand.add_helper_loop3.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [show K.len.val = count o 2 by simp [hK.1]] at hn hI
    exact (spec_ok _).2 ⟨_, rfl, hn, patch_all hI⟩
omit hb in
theorem add_helper_spec (x : hand.Handed) (D : Slice (alloc.vec.Vec U32)) (hx : Summed p o part a.val x D.val) :
    hand.add_helper (.Ok ()) (p, o) a b x D ⦃ r x' D' => (r = .Ok () ∧ Sound p o a.val (bytes b.val) ∧ Summed p o part (a.val + 1) x' D'.val) ∨
      (r = .Err .Malformed ∧ ¬ Sound p o a.val (bytes b.val)) ⦄ := by
  have z := sizes h; have M := umax W; have len := lens_length p o a.val
  simp only [hand.add_helper, branch_ok, bind_tc_ok]
  refine spec_bind (sent_bytes_spec W h f a) fun n en => ?_
  split <;> rename_i c
  · exact (spec_ok _).2 (.inr ⟨rfl, fun s => by have := s.1; rw [bytes_length] at this; scalar_tac⟩)
  have hb : b.val.length = (handLens p o a.val).sum := by scalar_tac
  refine spec_bind (slots_spec W h) fun κ eκ => spec_bind (attempts_loop W h f a b ha hb _ D hx.kept hx.digits) ?_
  rintro ⟨K, D', o', r⟩ ⟨eo, h1⟩
  obtain rfl : o = o' := eo.symm
  simp only [uncurry_apply_pair]
  step as ⟨nb, enb⟩
  refine spec_bind (bundles_loop W h f a b ha hb x.kits nb κ r (Bad := ∃ y < count o 0, stepA p o a.val (partOf (handLens p o a.val) (bytes b.val)) y = none)
    (by rw [enb, eκ]; simp [hx.kits.1]) eκ hx.kits (h1.imp (fun ⟨n, e, en, ok, _⟩ => ⟨n, e, en, fun ⟨y, hy, c⟩ => by simpa [c] using ok y hy⟩) id)) ?_
  rintro ⟨K', o', r'⟩ ⟨eo, h2⟩
  obtain rfl : o = o' := eo.symm
  rcases h2 with ⟨m, rfl, em, good, ok, hk⟩ | ⟨rfl, bad⟩ <;> simp only [uncurry_apply_pair, branch_ok, branch_err, bind_tc_ok, Take.passed_on]
  swap
  · refine (spec_ok _).2 (.inr ⟨rfl, fun s => ?_⟩)
    rcases bad with ⟨y, hy, c⟩ | ⟨y, hy, c⟩
    exacts [by simpa [c] using s.2.1 y hy, by simpa [c] using s.2.2 y hy]
  obtain ⟨_, -, -, fine, u, w⟩ := h1.resolve_right fun c => good c.2
  refine spec_bind (shown_loop W h f a b ha hb hp K m em u) ?_
  rintro ⟨K'', o', n1⟩ ⟨eo, e1, u'⟩
  obtain rfl : o = o' := eo.symm
  refine spec_bind (coins_loop W h f a b ha hb hp x.coins n1 e1 hx.coins) ?_
  rintro ⟨C, n2⟩ ⟨e2, hC⟩
  have := off_le (handLens p o a.val) (macsAt p o)
  have lm : x.macs.val.length = a.val := by simpa [owned] using congrArg List.length hx.macs
  simp only [uncurry_apply_pair]
  step as ⟨s, es⟩
  step as ⟨t, et⟩
  step as ⟨l, el⟩
  refine .inl ⟨⟨by simpa using hb, fine, ok⟩, ?_, ?_, ?_, hC, ?_⟩
  · simpa only [Finset.sum_range_succ, hp] using u'
  · simpa only [Finset.sum_range_succ, hp] using w
  · simpa only [Finset.sum_range_succ, hp] using hk
  · have last := off_succ (lens := handLens p o a.val) (k := macsAt p o) (by omega)
    rw [off_all (by omega)] at last
    rw [List.range_succ, List.map_append, ← hx.macs, el, List.map_singleton, hp, partOf, piece, List.take_of_length_le (by simp [off] at *; omega)]
    simp [owned, et, es, e2, off, bytes_drop]
end
theorem blank_spec (part : ℕ → ℕ → Bytes) : hand.blank p o ⦃ x => ∀ D, (Each EachDigits (count o 0) D fun _ => 0) → Summed p o part 0 x D ⦄ := by
  have z := sizes h; have M := umax W; have c := counts_le f
  have zero (n : Usize) (hn : n.val = 64 * keepers p) (τ y i) : bytes (List.replicate n.val 0#u8) = (keepersOf p τ y).flatMap (shownTo part i 0) := by
    rw [List.flatMap_congr (f := shownTo part i 0) (g := fun _ => zeros 64) fun _ _ => if_neg (by simp), hn]
    rw [List.flatMap, List.map_const', zeros, List.flatten_replicate_replicate, bytes, List.map_replicate, keepersOf, arc_length, mul_comm]
    rfl
  unfold hand.blank hand.blank_loop0 hand.blank_loop1
  refine spec_bind (keepers_spec W h) fun n en => spec_bind (counts_at o _ 0 rfl (by omega)) fun c0 e0 => ?_
  refine spec_bind (counts_at o _ 1 rfl (by omega)) fun c1 e1 => spec_bind (counts_at o _ 2 rfl (by omega)) fun c2 e2 => ?_
  step as ⟨i, ei⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 i rfl as ⟨v, ev⟩
  refine spec_bind (strings_spec v c2) fun C eC => ?_
  refine spec_bind (index_loop _ (fun k (K : alloc.vec.Vec hand.Kept) => Each (HoldsKept p) k K.val fun y => (0, (keepersOf p o.turn.val y).flatMap (shownTo part (shownAt p o + y) 0)))
    (fun K : alloc.vec.Vec hand.Kept => Each (HoldsKept p) (count o 0) K.val fun y => (0, (keepersOf p o.turn.val y).flatMap (shownTo part (shownAt p o + y) 0)))
    _ _ _ (by simp) ⟨rfl, fun _ h => absurd h (by simp)⟩ ?_ ?_) fun K hK => ?_
  · intro y it it' K hy e hI
    have := hI.1
    simp only [hand.blank_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (alloc.vec.from_elem_spec _ 0#u64 _ rfl) fun u0 ⟨g0, _⟩ => spec_bind (alloc.vec.from_elem_spec _ 0#u64 _ rfl) fun u1 ⟨g1, _⟩ => ?_
    step as ⟨j, ej⟩
    refine spec_bind (zeros_has _ (isLens_make 0#usize j)) fun w hw => spec_bind long_place fun l el => ?_
    refine spec_bind (alloc.vec.from_elem_spec _ 0#u32 _ rfl) fun y0 ⟨g2, _⟩ => ?_
    step as ⟨k, ek⟩
    refine spec_bind (alloc.vec.from_elem_spec _ 0#u8 _ rfl) fun s ⟨g3, _⟩ => ?_
    step as ⟨K', eK⟩
    refine ⟨_, rfl, eK ▸ hI.push ⟨?_, ⟨u0, u1, rfl, ?_, ?_⟩, ?_, ?_⟩⟩
    · dsimp only; rw [g2, el]; exact zeros_holds _ rfl _
    · rw [g0]; exact zeros_holds _ rfl _
    · rw [g1]; exact zeros_holds _ rfl _
    · rw [ej, en] at hw; exact hw
    · dsimp only; rw [g3]; exact zero k (by omega) ..
  · intro it it' K e hI
    simp only [hand.blank_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, e0 ▸ hI⟩
  refine spec_bind (index_loop _ (fun k (K : alloc.vec.Vec (Array Both 2#usize)) => Each (HasKit p) k K.val fun _ => 0)
    (fun K : alloc.vec.Vec (Array Both 2#usize) => Each (HasKit p) (count o 1) K.val fun _ => 0) _ _ _ (by simp) ⟨rfl, fun _ h => absurd h (by simp)⟩ ?_ ?_)
    fun K' hK' => (spec_ok _).2 fun D hD => ⟨hK, hD, hK', ?_, rfl⟩
  · intro y it it' K hy e hI
    have := hI.1
    simp only [hand.blank_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (wires_spec W h) fun w hw => spec_bind (zeros_has _ hw) fun x hx => spec_bind (products_spec W h) fun w' hw' => ?_
    refine spec_bind (zeros_has _ hw') fun x' hx' => ?_
    step as ⟨K', eK⟩
    exact ⟨_, rfl, eK ▸ hI.push ⟨x, x', rfl, hx, hx'⟩⟩
  · intro it it' K e hI
    simp only [hand.blank_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, e1 ▸ hI⟩
  · rw [eC, e2]
    exact ⟨by simp, fun j _ => by rw [List.getElem_replicate, IsBytes, ev]; exact zero i (by omega) ..⟩
omit f in
theorem commitment_spec [Ext] (d : Slice U32) {J : ℕ → ℕ} (hd : HoldsDigits d J) (hJ : ∀ i, J i < q) : hand.commitment p d ⦃ w _ => Frazil.IsDigits w.val
    (_root_.Moulin.phase fun i => ((q * (2 * (J i.val % 2 ^ p.digits.val) + makers p 1) + 2 ^ p.digits.val) / 2 ^ (p.digits.val + 1) : ℕ)) ⦄ := by
  have z := sizes h; have M := umax W
  have two : 2 ^ p.digits.val ≤ 2 ^ 13 := Nat.pow_le_pow_right two_pos (by omega)
  have pos := Nat.two_pow_pos p.digits.val
  have m1 : ∀ h, (p.makers.val[1]'h).val = makers p 1 := fun h => by simp [makers, nats]
  unfold hand.commitment hand.commitment_loop
  refine spec_bind narrow_place fun n en => ?_
  let new (i : ℕ) : Fq := ((q * (2 * (J i % 2 ^ p.digits.val) + makers p 1) + 2 ^ p.digits.val) / 2 ^ (p.digits.val + 1) : ℕ)
  refine spec_bind (write_loop (ρ := IsQ) (n := 1536) (fun z : Slice U32 => z.val) (fun _ _ => True) 0 (fun i => J i) new _
    (fun z : Slice U32 => Each IsQ 1536 z.val new) _ _ (by omega) (holdsQ.1 hd) trivial ?_ ?_) fun v hv => ?_
  · rintro i it it' y hi hb e - ly hy
    simp only [Nat.zero_add] at hi hy ⊢
    simp only [hand.commitment_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨u, eu⟩
    have eu : u.val = J i.val := by
      rw [← eu] at hy
      have := congrArg ZMod.val hy.2
      rwa [res, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy.1, Nat.mod_eq_of_lt (hJ _)] at this
    step as ⟨i2, e2, _⟩
    have e2 : i2.val = 2 ^ p.digits.val := by rw [e2, Nat.one_shiftLeft, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    step as ⟨i3, e3⟩
    have e4 : (UScalar.cast .U64 (u &&& i3)).val = J i.val % 2 ^ p.digits.val := by
      rw [U32.cast_U64_val_eq, UScalar.val_and, eu, e3, e2, Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.mod_lt (J i.val) pos
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    have e8 : (UScalar.cast .U64 i7).val = makers p 1 := by rw [usize_cast_u64, e7, m1]
    step as ⟨tw, etw⟩
    have e9 : (UScalar.cast .U64 mldsa.ring.Q).val = 8380417 := by rw [U32.cast_U64_val_eq]; simp [mldsa.ring.Q]
    step as ⟨i10, e10⟩
    step as ⟨i11, e11, _⟩
    have e11 : i11.val = 2 ^ p.digits.val := by rw [e11, Nat.one_shiftLeft, U64.size, U64.numBits]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    rw [e9] at e10
    step as ⟨i12, e12⟩
    step as ⟨i13, e13⟩
    step as ⟨i14, e14, _⟩
    rw [Nat.shiftRight_eq_div_pow] at e14
    refine spec_bind (Refine.Mldsa.reduce_spec i14 (by rw [e14]; exact (Nat.div_le_self ..).trans_lt (by omega))) fun r hr => ?_
    step as ⟨y', ey⟩
    refine ⟨y', r, rfl, by simp [ey], hr ▸ Nat.mod_lt _ (by decide), ?_⟩
    rw [res, hr, ZMod.natCast_mod, e14, e12, e10, e11, e13, etw, e6, e4, e8]
  · rintro it it' y e - hy
    simp only [hand.commitment_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, patch_all (en ▸ hy)⟩
  refine spec_bind (Frazil.Proof.phases_spec v (fun i => new i.val) ?_) fun w hw => (spec_ok _).2 hw
  rw [Below, holdsQ.2 hv]
  exact List.ext_getElem (by rw [residues, List.length_map, List.length_range, List.length_ofFn]) fun i _ _ => by
    simp only [residues, List.getElem_map, List.getElem_range, List.getElem_ofFn]

end Refine.OutsideTables.Proof
