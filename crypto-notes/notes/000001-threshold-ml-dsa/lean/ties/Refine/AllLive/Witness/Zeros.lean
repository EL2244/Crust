import Refine.AllLive.Proof.All
import Refine.AllLive.Witness.Calls
import AllLive.Witness.Played
/-! # Functions that give zeros, and the steps of the model on them

All hashes give zeros, but for H, ExpandS and the bytes of the sampler, which give a challenge that passes the filter, the
zero key and values of zero. The KEM hides nothing. The row is stock 3 of 5. -/
noncomputable section
namespace AllLive.Tie.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust all_live
open Common hiding fixed
open AllLive hiding Claim
open AllLive.Witness (row nonce_zero pad_zero fine_filter cells_zero choose_zero accept_zero shift_zero mix_zero high_zero
  low_zero head₀ group₀ signer₀ committed₀ session₀ pick₀ flagged₀ whole_zero cell_zero passes_zero window_zero ok)
open Rime (B Key Strings gaussianSample)
open Rime.Live (fine)
attribute [local irreducible] gaussianSample AllLive.pack AllLive.unpack Row.Passes Rime.cells Row.choose
  Row.accept w1Encode Common.sampleInBall fine

def streamOf (X : Strings) : Stream := fun p => if h : p / 136 < 320 then X ⟨p / 136, h⟩ ⟨p % 136, Nat.mod_lt _ (by decide)⟩ else 0
theorem streamOf_cut (X : Strings) : (fun m : Fin 320 => (streamOf X).cut (136 * m.val) 136) = X := by
  funext m i
  have := m.isLt; have := i.isLt
  have a : (136 * m.val + i.val) / 136 = m.val := by omega
  have b : (136 * m.val + i.val) % 136 = i.val := by omega
  simp only [Stream.cut, streamOf, a, b, dif_pos m.isLt]
def φ₀ : Fns := ⟨fun d _ => d 0, fun _ => true, fun _ _ => (0, 0), fun _ _ => 0⟩
def O₀ : Oracles where
  h label _ := if label = "nonce" then streamOf nonce_zero.choose else if label = "score-pad" then streamOf pad_zero.choose else 0
  fips _ := fine
  mat _ := 0
  key _ := AllLive.Witness.fours
theorem computes₀ : Computes (X := calls φ₀ O₀) φ₀ O₀ := calls_compute φ₀ O₀
theorem row_mem : row ∈ rows := by simp [rows]

abbrev g₀ : (z : Ora row φ₀.kem) → z.Ans := oracle O₀
theorem quiet {l : String} (h1 : l ≠ "nonce") (h2 : l ≠ "score-pad") (x : Bytes) : O₀.h l x = 0 := by
  simp only [O₀, if_neg h1, if_neg h2]
theorem cut_zero (a n : ℕ) : Stream.cut 0 a n = 0 := rfl
section
variable (l : String) (h1 : l ≠ "nonce") (h2 : l ≠ "score-pad") (x : Bytes) (a n : ℕ)
include h1 h2
theorem quiet_cut : (O₀.h l x).cut a n = 0 := by rw [quiet h1 h2]; rfl
end
@[simp] theorem at_expandA (a) : value (α := Mat) g₀ (H (.expandA a)) = 0 := rfl
@[simp] theorem at_parcelPad (a) : value (α := Share row) g₀ (H (.parcelPad a)) = 0 :=
  Prod.ext (quiet_cut "parcel-pad" (by decide) (by decide) (bs a) ..) (funext fun _ => quiet_cut "parcel-pad" (by decide) (by decide) (bs a) ..)
@[simp] theorem at_parcelTag (a b c d) : value (α := Key) g₀ (H (.parcelTag a b c d)) = 0 := quiet_cut "parcel-tag" (by decide) (by decide) ..
@[simp] theorem at_parcel (a) : value (α := Key) g₀ (H (.parcel a)) = 0 := quiet_cut "parcel" (by decide) (by decide) ..
@[simp] theorem at_group (a) : value (α := Dig) g₀ (H (.group a)) = 0 := quiet_cut "group" (by decide) (by decide) ..
@[simp] theorem at_token (a b c d) : value (α := Dig) g₀ (H (.token a b c d)) = 0 := quiet_cut "token" (by decide) (by decide) ..
@[simp] theorem at_seed (a) : value (α := Seed) g₀ (H (.seed a)) = 0 := quiet_cut "seed" (by decide) (by decide) ..
@[simp] theorem at_commit (a b c) : value (α := Dig) g₀ (H (.commit a b c)) = 0 := quiet_cut "commit" (by decide) (by decide) ..
@[simp] theorem at_commitPad (a b c d) : value (α := Pad row.bits) g₀ (H (.commitPad a b c d)) = 0 := by
  funext i
  show (((O₀.h "commit-pad" (bs a ++ num b ++ bs c ++ le16 d.val)).unpack row.bits i.val : ℕ) : ZMod (2 ^ row.bits)) = 0
  rw [quiet (by decide) (by decide)]; simp [Stream.unpack]
@[simp] theorem at_session (a b c d) : value (α := Dig) g₀ (H (.session a b c d)) = 0 := quiet_cut "session" (by decide) (by decide) ..
@[simp] theorem at_label (a b) : value (α := Dig) g₀ (H (.label a b)) = 0 := quiet_cut "label" (by decide) (by decide) ..
@[simp] theorem at_coin (a b) : value (α := Fin row.K → B 8) g₀ (H (.coin a b)) = 0 :=
  funext fun _ => quiet_cut "coin" (by decide) (by decide) ..
@[simp] theorem at_mask (a b c) : value (α := Vec 5 (B 10)) g₀ (H (.mask a b c)) = 0 :=
  funext fun _ => quiet_cut "mask" (by decide) (by decide) ..
@[simp] theorem at_rho (b) : value (α := Rho) g₀ (dealt φ₀ row b .rho) = 0 := quiet_cut "deal" (by decide) (by decide) ..
@[simp] theorem at_key (b i j) : value (α := Key) g₀ (dealt φ₀ row b (.key i j)) = 0 := quiet_cut "deal" (by decide) (by decide) ..
@[simp] theorem at_nonce (a b) : value (α := Strings) g₀ (H (.nonce a b)) = nonce_zero.choose := streamOf_cut _
@[simp] theorem at_scorePad (a b c) : value (α := Strings) g₀ (H (.scorePad a b c)) = pad_zero.choose := streamOf_cut _
theorem at_fips (y : Bytes) : value g₀ (fips y : Code row φ₀.kem Out) = fine := rfl

/-! ## The steps -/
def record₀ : Record row := ⟨head₀, 0⟩
def parcel₀ : Parcel row φ₀.kem := ((0 : B 1568), (AllLive.pack 0, 0), 0)
def dealt₀ : Dealt row φ₀.kem := ⟨record₀, fun _ => parcel₀, 0, 0⟩
theorem fits₀ : Fits record₀.toHead := fun _ => ⟨by show (-4096 : ℤ) < 0; omega, by show (0 : ℤ) ≤ 4096; omega⟩
theorem run_piece (b i) : value g₀ (firstPiece (dealt φ₀ row b) i (List.finRange 32)) = some 0 := by
  have : value g₀ (drawPiece (κ := φ₀.kem) (dealt φ₀ row b) i 0) = 0 := window_zero i
  rw [List.finRange_succ, firstPiece, value_bind, this, if_pos (passes_zero ok)]; rfl
theorem deal₀ (b) {ek : row.Party → B 1568} (fit : Function.Injective ek) :
    value g₀ (deal (dealt φ₀ row b) (encapsulate (dealt φ₀ row b) ek) ek) = some dealt₀ := by
  unfold deal
  rw [if_pos ⟨fun _ => rfl, fit⟩]
  simp only [value_bind, value_each, run_piece, Option.isSome_some, implies_true, if_true, Option.getD_some, Finset.sum_const_zero,
    Rime.Live.Sign.image_zero, high_zero, low_zero, wrap, value_pure, encapsulate, value_map, mix_zero, at_rho, at_key, at_parcelPad,
    at_parcelTag, at_parcel]
  rfl
theorem tOf₀ : tOf record₀ = 0 := by funext p; simp [tOf, record₀, head₀, scaleUp, modq]
theorem load₀ (i dk) : value g₀ (load record₀ i dk parcel₀) = some (signer₀ i) := by
  have u : AllLive.unpack (AllLive.pack 0) = 0 := Proof.packs row 0 ok (passes_zero ok)
  have g : value g₀ (groupOf record₀) = group₀ := by
    have := tOf₀
    simp only [groupOf, value_bind, value_pure, at_group, at_expandA]
    exact congrArg (AllLive.Group.mk 0 ⟨0, 0, 0⟩) this
  unfold load
  rw [value_bind, at_parcel, if_pos (by rfl), value_bind, at_parcelTag, if_pos (by rfl), value_bind, at_parcelPad]
  simp only [mix_zero, parcel₀, u, if_pos (passes_zero ok), value_map]
  exact congrArg (fun g => some (⟨g, i, 0, 0⟩ : Signer row)) g
theorem commit₀ (i f) : value g₀ (commit (signer₀ i) f) = some (committed₀, 0) := by
  have e : gaussianSample (32 * row.V, 1) (row.V, 1) nonce_zero.choose = some 0 := nonce_zero.choose_spec
  simp only [commit, value_bind, value_each, value_map, value_pure, at_token, at_seed, at_commit, at_nonce, at_commitPad, e, whole_zero,
    Option.map_some, Pi.zero_apply, Rime.Live.Sign.image_zero, cell_zero, add_zero]
  rfl
theorem reveal₀ (i) : value g₀ (reveal (signer₀ i) committed₀ [] [] 0 0) = some session₀ := by
  unfold reveal; rw [if_pos ⟨Nat.zero_lt_succ _, rfl⟩]
  simp only [value_bind, value_pure, at_session]; rfl
theorem steer₀ (mu) : value g₀ (row.steer fips 0 0 mu (row.opened 0)) = some pick₀ := by
  simp only [Row.steer, value_bind, value_each, value_map, value_pure, at_fips,
    choose_zero (ρ := row) (by decide) cells_zero.2 fine_filter, Option.map_some, pick₀]
theorem flag₀ (i) : value g₀ (flag (signer₀ i) committed₀ session₀ 0) = some flagged₀ := by
  have e : gaussianSample (2 ^ 31, 1) (1, 1) pad_zero.choose = some 0 := pad_zero.choose_spec
  have hp (k) : value g₀ (row.steer fips (signer₀ i).g.pk.A (signer₀ i).g.t session₀.mu (row.opened (session₀.sum k -
      ∑ j, value (α := Pad row.bits) g₀ (H (.commitPad (signer₀ i).g.gid j ((0 : row.Party → Seed) j) k))))) = some pick₀ := by
    simp only [at_commitPad, Finset.sum_const_zero, sub_zero]; exact steer₀ _
  unfold flag
  rw [value_bind, if_pos (by rw [value_each]; exact funext fun _ => at_commit ..)]
  simp only [value_bind, value_each, value_map, hp, at_label, at_scorePad, e, at_coin]
  rw [value_pure, whole_zero, Option.map_some]
  exact congrArg (fun b => some (⟨0, 0, fun _ => some pick₀, b⟩ : Flagged row)) (funext fun k => (Option.any_some ..).trans (accept_zero _))

/-! ## Strings of zeros, and values of the code that hold given bytes -/
theorem part_zeros (m a n : ℕ) : part (List.replicate m 0) a n = 0 := by
  funext i
  simp only [part, fix, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_replicate]
  split <;> rfl
theorem unpackAt_zeros (m a w i : ℕ) : unpackAt (List.replicate m 0) a w i = 0 := by
  simp [unpackAt, Stream.unpack]
theorem wrapsAt_zeros (r : Row) (m a : ℕ) : wrapsAt r (List.replicate m 0) a = 0 := by
  funext k i; simp [wrapsAt, unpackAt_zeros]
theorem holds (b : Bytes) (h : b.length ≤ 2 ^ 20) : ∃ v : alloc.vec.Vec U8, bytes v.val = b :=
  ⟨.from (unbytes b) (by have := usize_big; rw [unbytes_length]; omega), by simp⟩
theorem holds_slice (b : Bytes) (h : b.length ≤ 2 ^ 20) : ∃ s : Slice U8, bytes s.val = b :=
  let ⟨v, e⟩ := holds b h; ⟨v.deref, by rw [deref_val, e]⟩
theorem holds_each (f : Fin 5 → Bytes) (h : ∀ i, (f i).length ≤ 2 ^ 20) :
    ∃ s : Slice (alloc.vec.Vec U8), s.length = 5 ∧ owned s.val = List.ofFn f := by
  choose v hv using fun i => holds (f i) (h i)
  refine ⟨.from (List.ofFn v) (by have := usize_big; rw [List.length_ofFn]; omega), by simp [Slice.length], ?_⟩
  simp only [owned, Slice.from_val, List.map_ofFn]
  exact congrArg _ (funext hv)
end AllLive.Tie.Witness
