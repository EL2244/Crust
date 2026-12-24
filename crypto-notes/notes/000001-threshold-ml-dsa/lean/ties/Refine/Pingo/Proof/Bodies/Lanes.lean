import Refine.Pingo.Proof.Base
import Refine.Pingo.Proof.Stream
import Refine.Pingo.Proof.Wire.Bits
import Refine.Glaze.Proof.Draw.Stream
/-! # The hash and the starts of four lanes -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Fips204.Keccak (xorBlock)
open Mldsa.Sponge (xorAt)
open Glaze (Fed fed_string fed_labelled fed_finish)
namespace Bd
open Four

theorem absorb_spec {l} (x : Slice (Slice U8)) (hx : ∀ b ∈ x.val, b.length < 2 ^ 61) (n : ℕ) :
    ∀ (y) (i : Usize) (ps), i.val + n = x.val.length → Fed y l ps →
      pingo.hash.absorb y x i ⦃ z => Fed z l (ps ++ (parts x.val).drop i.val) ⦄ := by
  induction n with
  | zero =>
    intro y i ps hi h
    rw [pingo.hash.absorb]
    rw [if_neg (by scalar_tac), List.drop_eq_nil_of_le (by simp [parts]; omega)]
    simpa using h
  | succ n ih =>
    intro y i ps hi h
    have hlt : i.val < x.val.length := by omega
    rw [pingo.hash.absorb]
    rw [if_pos (by scalar_tac)]
    step as ⟨s, hs⟩
    step
    step with fed_string h s (by rw [hs]; exact hx _ (List.getElem_mem hlt)) as ⟨y1, h1⟩
    step as ⟨j, hj⟩
    refine spec_mono (ih y1 j _ (by omega) h1) fun z hz => ?_
    rw [List.drop_eq_getElem_cons (by simpa [parts] using hlt)]
    simpa [parts, hs, hj] using hz
theorem xof_spec {s l} (h : Named s l) (x : Slice (Slice U8)) (hx : ∀ b ∈ x.val, b.length < 2 ^ 61) :
    pingo.hash.xof s x ⦃ d => Gives d (stream cshake l (parts x.val)) 0 ⦄ := by
  unfold pingo.hash.xof
  have e : core.str.Str.as_bytes s ⦃ r => bytes r.val = label l ⦄ := (spec_ok _).2 h.1
  step with e as ⟨t, ht⟩
  step with fed_labelled l t ht h.2.1 (h.2.2.trans (by norm_num)) as ⟨y, hy⟩
  step with absorb_spec x hx x.val.length y 0#usize [] (by simp) hy as ⟨z, hz⟩
  simpa using fed_finish hz

theorem seed_spec (x : pingo.stream.Four) (l : Usize) (hl : l.val < 4) (seed : Std.Array U8 32#usize) (g : U64) :
    pingo.stream.Four.seed x l seed g ⦃ y => ∀ m,
      lane y.state m = if m = l.val then xorBlock (lane x.state m) (bytes seed.val ++ le 8 g.val) else lane x.state m ⦄ := by
  unfold pingo.stream.Four.seed
  have hb : (bytes seed.val).length = 32 := by simp
  have a : pingo.stream.Four.seed_loop ⟨0#usize, 4#usize⟩ x l seed ⦃ y => ∀ m,
      lane y.state m = if m = l.val then xorAt (lane x.state m) 0 (bytes seed.val) else lane x.state m ⦄ := by
    unfold pingo.stream.Four.seed_loop
    refine index_loop _ (fun k (y : pingo.stream.Four) => ∀ m,
      lane y.state m = if m = l.val then xorAt (lane x.state m) 0 ((bytes seed.val).take (8 * k)) else lane x.state m) _ _ _ _ (by simp)
      (fun m => by split <;> rfl) ?_ ?_
    · intro i it it' y hi e h
      have hi : i.val < 4 := hi
      simp only [pingo.stream.Four.seed_loop.body, e, bind_tc_ok, lift]
      refine spec_bind (word_spec seed.to_slice i (by simp; omega)) fun w hw => ?_
      have h25 : i.val < 25 := by omega
      refine head (idx y.state i h25) (head (idx _ l hl) (head2 (idx_mut y.state i h25) (head (upd _ l _ hl) ((spec_ok _).2 ⟨_, rfl, fun m => ?_⟩))))
      refine (lane_xor y.state i l w m h25 hl).trans ?_
      rw [h m]
      split_ifs
      · have l8 : (((bytes seed.val).drop (8 * i.val)).take 8).length = 8 := by simp; omega
        rw [hw, to_slice_val, Nat.mul_succ, List.take_add, xorAt_append, List.length_take, min_eq_left (by omega), Nat.zero_add]
        have := le_number (((bytes seed.val).drop (8 * i.val)).take 8)
        rw [l8] at this
        rw [this]
      · rfl
    · intro it it' y e h
      simp only [pingo.stream.Four.seed_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨y, rfl, fun m => by rw [h m, List.take_of_length_le (by simp)]⟩
  refine spec_bind a fun y h => ?_
  have h25 : (4#usize).val < 25 := by simp
  refine head (idx y.state _ h25) (head (idx _ l hl) (head (lift_eq _) (head2 (idx_mut y.state _ h25) (head (upd _ l _ hl)
    ((spec_ok _).2 fun m => ?_)))))
  refine (lane_xor y.state _ l g m h25 hl).trans ?_
  rw [h m]
  split_ifs
  · rw [show xorBlock (lane x.state m) (bytes seed.val ++ le 8 g.val) = xorAt _ 0 _ from rfl, xorAt_append, hb]; rfl
  · rfl

theorem start_spec (x : pingo.stream.Four) (st : Std.Array U64 25#usize) (seeds groups) :
    pingo.stream.Four.start x st seeds groups ⦃ y => ∀ l < 4,
      lane y.state l = xorBlock (Mldsa.st st) (bytes (seeds.val[l]!).val ++ le 8 (groups.val[l]!).val) ⦄ := by
  unfold pingo.stream.Four.start
  have a : pingo.stream.Four.start_loop ⟨0#usize, 25#usize⟩ x st ⦃ y => ∀ l < 4, lane y.state l = Mldsa.st st ⦄ := by
    unfold pingo.stream.Four.start_loop
    refine index_loop _ (fun k (y : pingo.stream.Four × pingo.stream.Start) => y.2 = st ∧
      ∀ j < k, ∀ l < 4, get y.1.state j l = st.val[j]!) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨y, z⟩ hi e ⟨rfl, h⟩
      have hi : i.val < 25 := hi
      simp only [pingo.stream.Four.start_loop.body, e, bind_tc_ok]
      refine head (idx z i hi) (head (upd y.state i _ hi) ((spec_ok _).2 ⟨_, rfl, rfl, fun j hj l hl => ?_⟩))
      show ((y.state.set i _).val[j]!).val[l]! = _
      rw [get_set y.state i _ j hi]
      split_ifs with c
      · rw [c, getElem!_pos _ l (by simpa using hl)]; simp only [Array.repeat_val, List.getElem_replicate]
      · exact h j (by omega) l hl
    · rintro it it' ⟨y, _⟩ e ⟨rfl, h⟩
      simp only [pingo.stream.Four.start_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨y, rfl, fun l hl => lane_of fun j hj => ?_⟩
      rw [h j hj l hl]; simp [Fips204.Keccak.lane, Mldsa.st, hj]
  refine spec_bind a fun y0 h0 => ?_
  refine head (idx seeds 0#usize (by simp)) (head (idx groups 0#usize (by simp)) ?_)
  refine spec_bind (seed_spec _ _ (by simp) _ _) fun y1 h1 => ?_
  refine head (idx seeds 1#usize (by simp)) (head (idx groups 1#usize (by simp)) ?_)
  refine spec_bind (seed_spec _ _ (by simp) _ _) fun y2 h2 => ?_
  refine head (idx seeds 2#usize (by simp)) (head (idx groups 2#usize (by simp)) ?_)
  refine spec_bind (seed_spec _ _ (by simp) _ _) fun y3 h3 => ?_
  refine head (idx seeds 3#usize (by simp)) (head (idx groups 3#usize (by simp)) ?_)
  refine spec_mono (seed_spec _ _ (by simp) _ _) fun y4 h4 l hl => ?_
  rw [h4, h3, h2, h1, h0 l hl]
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp

end Bd

end Refine.Pingo
