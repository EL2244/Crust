import Refine.MoulinCore.Proof.Sponge.FourWords
open Refine.Moulin.Turns
namespace Refine.MoulinCore.Keccak
open Refine.Moulin
open Rust
open moulin_core (Xof encoded laneInput wordOfFour)
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core_hash Refine.Moulin.Turns
open Common (Bytes)
open Fips204.Keccak

theorem heldAt_set {a : List U64} (ha : a.length = 100) {i l m : ℕ} (hl : l < 4) (hm : m < 4) (v : U64) :
    heldAt (a.set (4 * i + l) v) 0 m = if m = l then (heldAt a 0 m).setIfInBounds i v.bv else heldAt a 0 m := by
  refine lane_ext fun j hj => ?_
  rw [lane_heldAt _ _ _ hj, Nat.zero_add]
  by_cases c : m = l ∧ i = j
  · rw [if_pos c.1, lane_set, if_pos ⟨c.2, hj⟩, c.1, c.2, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
    split
    · rw [lane_set, if_neg (by omega), lane_heldAt _ _ _ hj, Nat.zero_add]
    · rw [lane_heldAt _ _ _ hj, Nat.zero_add]
theorem xorAt_append (A : State) (p : ℕ) (w u : Bytes) : xorAt A p (w ++ u) = xorAt (xorAt A p w) (p + w.length) u := by
  simp [xorAt, List.zipIdx_append]
theorem xorAt_word (A : State) (i : ℕ) (a : Std.Array U8 8#usize) :
    xorAt A (8 * i) (Rust.bytes a.val) = A.setIfInBounds i (lane A i ^^^ (core.num.U64.from_le_bytes a).bv) := by
  obtain ⟨u, h1, h2⟩ := xorAt_word_aux A i (Rust.bytes a.val) (by simp)
  rw [h1, show u = (core.num.U64.from_le_bytes a).bv from BitVec.eq_of_getLsbD_eq fun j hj => by rw [h2 j hj, word_bit a j hj]]
theorem word_read (b : Slice U8) (i : Usize) (h : i.val + 8 ≤ b.val.length) : hash.word_at b i ⦃ x =>
    ∃ a : Std.Array U8 8#usize, a.val = b.val.slice i.val (i.val + 8) ∧ x = core.num.U64.from_le_bytes a ⦄ := by
  unfold hash.word_at
  have := b.property
  step as ⟨o, back, o1, o2⟩
  step as ⟨j, hj⟩
  step as ⟨s1, e1, e2⟩
  have hl : s1.val.length = 8 := e2.trans (by omega)
  have : o.length = s1.length := (congrArg List.length o1).trans ((Array.length_eq _).trans hl.symm)
  step as ⟨s2, e3⟩
  exact ⟨_, by rw [o2, Array.from_slice_val _ _ (e3 ▸ hl), e3, e1, hj], rfl⟩
theorem add_block_spec (a : Std.Array U64 100#usize) (l : Usize) (hl : l.val < 4) (b : Slice U8) (hb : b.val.length = 136) :
    hash.add_block a l b ⦃ r => ∀ m < 4, heldAt r.val 0 m =
      if m = l.val then xorAt (heldAt a.val 0 m) 0 (Rust.bytes b.val) else heldAt a.val 0 m ⦄ := by
  unfold hash.add_block hash.add_block_loop
  refine Moulin.Turns.span_loop _ (fun k (r : Std.Array U64 100#usize) => ∀ m < 4, heldAt r.val 0 m =
    if m = l.val then xorAt (heldAt a.val 0 m) 0 (Rust.bytes (b.val.take (8 * k))) else heldAt a.val 0 m) _ _ _ _ (Nat.zero_le _)
    (fun m _ => (ite_self _).symm) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < 17 := hi
    have lr : r.val.length = 100 := r.property
    simp only [hash.add_block_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, e1⟩
    refine spec_bind (word_read b i1 (by omega)) ?_
    rintro _ ⟨w, hw, rfl⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨x, hx⟩
    simp only [Std.lift, bind_tc_ok]
    step as ⟨r', er⟩
    refine ⟨_, rfl, fun m hm => ?_⟩
    rw [er, Array.set_val_eq, show i4.val = 4 * i.val + l.val by omega, heldAt_set lr hl hm, h m hm]
    split
    · next c =>
      have := h m hm
      rw [if_pos c] at this
      rw [Nat.mul_add_one, List.take_add, Rust.bytes_append, xorAt_append, show 0 + (Rust.bytes (b.val.take (8 * i.val))).length = 8 * i.val by
        simp; omega, show (b.val.drop (8 * i.val)).take 8 = w.val by rw [hw, e1]; simp [List.slice], xorAt_word, ← this,
        lane_heldAt _ _ _ (by omega), getElem!_pos _ _ (by omega), hx]
      congr 1
      exact congrArg₂ (fun a b : BitVec 64 => a ^^^ b) (by congr 2; omega) rfl
    · rfl
  · intro it it' r e h
    simp only [hash.add_block_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (show b.val.length ≤ 8 * (17#usize).val from hb.le)] at h⟩

theorem laneInput_succ (y : Bytes) (r l : ℕ) : laneInput y (r + 1) l = laneInput y r l ++ (y.drop (136 * (4 * r + l))).take 136 := by
  simp [laneInput, List.range_succ]
theorem laneInput_place {y : Bytes} {l : ℕ} (hl : l < 4) : ∀ r, 544 * r ≤ y.length → (laneInput y r l).length = 136 * r
  | 0, _ => rfl
  | r + 1, h => by rw [laneInput_succ, List.length_append, laneInput_place hl r (by omega)]; simp; omega
theorem taken_lane {y : Bytes} {l r : ℕ} (hl : l < 4) (h : 544 * r ≤ y.length) : (taken 136 (laneInput y r l)).2 = 0 := by
  rw [taken_place (by decide), laneInput_place hl r h, Nat.mul_mod_right]
theorem taken_round {y : Bytes} {l r : ℕ} (hl : l < 4) (h : 544 * (r + 1) ≤ y.length) : (taken 136 (laneInput y (r + 1) l)).1 =
    keccakF (xorAt (taken 136 (laneInput y r l)).1 0 ((y.drop (136 * (4 * r + l))).take 136)) := by
  rw [laneInput_succ, taken_append, ← Prod.eta (taken 136 (laneInput y r l)), taken_lane hl (by omega),
    soak_end _ (by simp; omega) (by decide)]
def Soaked (y : Bytes) (k : ℕ) (a : List U64) : Prop := ∀ l < 4, heldAt a 0 l = let A := (taken 136 (laneInput y (k / 4) l)).1
  if l < k % 4 then xorAt A 0 ((y.drop (136 * (4 * (k / 4) + l))).take 136) else A
theorem permute_four (a b : Std.Array U64 100#usize) : hash.permute 4#usize a.to_slice b.to_slice ⦃ r =>
    r.1.val.length = 100 ∧ r.2.val.length = 100 ∧ ∀ l < 4, heldAt r.1.val 0 l = keccakF (heldAt a.val 0 l) ⦄ :=
  spec_mono (permute_spec 4#usize (by decide) _ _ (by simp) (by simp)) fun r c => ⟨c.1, c.2.1, fun l hl => by
    have := c.2.2 l hl
    rwa [show (4#usize).val = 4 from rfl, stateOf_four, stateOf_four, Array.val_to_slice] at this⟩
theorem blocks_spec (y : Slice U8) (n : Usize) (rounds : ℕ) (hn : n.val = 4 * rounds) (h : 544 * rounds ≤ y.val.length)
    (a b : Std.Array U64 100#usize) (ha : Soaked (Rust.bytes y.val) 0 a.val) :
    hash.lanes_loop0 ⟨0#usize, n⟩ y a b ⦃ r => Soaked (Rust.bytes y.val) n.val r.1.val ⦄ := by
  unfold hash.lanes_loop0
  refine Moulin.Turns.span_loop _ (fun k (r : Std.Array U64 100#usize × Std.Array U64 100#usize) => Soaked (Rust.bytes y.val) k r.1.val) _ _ _ _
    (Nat.zero_le _) ha ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e h'
    have := y.property
    simp only [hash.lanes_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨l, el⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨s, es, ls⟩
    refine spec_bind (add_block_spec a l (by omega) s (ls.trans (by omega))) fun a' h1 => ?_
    have h2 : ∀ m < 4, heldAt a'.val 0 m = let A := (taken 136 (laneInput (Rust.bytes y.val) (i.val / 4) m)).1
        if m < i.val % 4 + 1 then xorAt A 0 (((Rust.bytes y.val).drop (136 * (4 * (i.val / 4) + m))).take 136) else A := fun m hm => by
      rw [h1 m hm, h' m hm]
      dsimp only
      split
      · rw [if_neg (by omega), if_pos (by omega), es, vb_slice, List.slice, show i3.val - i1.val = 136 by omega,
          show i1.val = 136 * (4 * (i.val / 4) + m) by omega]
      · exact if_congr (by omega) rfl rfl
    step as ⟨l', el'⟩
    split
    · next c =>
      have c : i.val % 4 = 3 := el' ▸ congrArg UScalar.val c
      simp only [Std.lift, Array.to_slice_mut, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (permute_four a' b) ?_
      rintro ⟨p, q⟩ ⟨c1, c2, c3⟩
      refine (spec_ok _).2 ⟨_, rfl, fun m hm => ?_⟩
      dsimp only at c1 c3 ⊢
      rw [Array.from_slice_val _ _ c1, c3 m hm, h2 m hm]
      dsimp only
      rw [if_pos (by omega), if_neg (by omega), show (i.val + 1) / 4 = i.val / 4 + 1 by omega,
        taken_round (r := i.val / 4) hm (by rw [Rust.bytes_length]; omega)]
    · next c =>
      have c : i.val % 4 ≠ 3 := fun c' => c (UScalar.eq_of_val_eq (el'.trans c'))
      refine (spec_ok _).2 ⟨_, rfl, fun m hm => ?_⟩
      rw [show (i.val + 1) / 4 = i.val / 4 by omega, show (i.val + 1) % 4 = i.val % 4 + 1 by omega]
      exact h2 m hm
  · rintro it it' ⟨a, b⟩ e h'
    simp only [hash.lanes_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h'⟩

theorem padded_spec (a : Std.Array U64 100#usize) : hash.lanes_loop1 ⟨0#usize, 4#usize⟩ a ⦃ r =>
    ∀ l < 4, heldAt r.val 0 l = xorByte (xorByte (heldAt a.val 0 l) 0 0x1F) 135 0x80 ⦄ := by
  unfold hash.lanes_loop1
  refine Moulin.Turns.span_loop _ (fun k (r : Std.Array U64 100#usize) => ∀ l < 4, heldAt r.val 0 l =
    if l < k then xorByte (xorByte (heldAt a.val 0 l) 0 0x1F) 135 0x80 else heldAt a.val 0 l) _ _ _ _ (Nat.zero_le _)
    (fun _ _ => rfl) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < 4 := hi
    have lr : r.val.length = 100 := r.property
    simp only [hash.lanes_loop1.body, e, Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨r1, e1⟩
    have l1 : r1.val.length = 100 := r1.property
    step as ⟨top, _, ht⟩
    step as ⟨j, hj⟩
    step as ⟨z, hz⟩
    step as ⟨r2, e2⟩
    refine ⟨_, rfl, fun m hm => ?_⟩
    have one (m : ℕ) (hm : m < 4) : heldAt r1.val 0 m = if m = i.val then xorByte (heldAt r.val 0 m) 0 0x1F else heldAt r.val 0 m := by
      rw [e1, Array.set_val_eq, show i.val = 4 * 0 + i.val by omega, heldAt_set lr hi hm, Nat.mul_zero, Nat.zero_add]
      refine if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl
      rw [xorByte, lane_heldAt _ _ _ (by decide), getElem!_pos _ _ (by omega), hx]
      congr 1
      exact congrArg₂ (fun a b : BitVec 64 => a ^^^ b) (by congr 2; omega) (by decide)
    rw [e2, Array.set_val_eq, show j.val = 4 * 16 + i.val by omega, heldAt_set l1 hi hm]
    split
    · next c =>
      have := (one m hm).trans (if_pos c)
      rw [h m hm, if_neg (by omega)] at this
      rw [if_pos (by omega), ← this, xorByte, lane_heldAt _ _ _ (by decide), getElem!_pos _ _ (by omega), hz]
      congr 1
      exact congrArg₂ (fun a b : BitVec 64 => a ^^^ b) (by congr 2; omega) (ht.trans (by decide))
    · next c => rw [one m hm, if_neg c, h m hm]; exact if_congr (by omega) rfl rfl
  · intro it it' r e h
    simp only [hash.lanes_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, fun l hl => (h l hl).trans (if_pos hl)⟩
theorem output_spec (a : Std.Array U64 100#usize) (v : alloc.vec.Vec U8) (hv : v.val = []) :
    hash.lanes_loop2 ⟨0#usize, 32#usize⟩ a v ⦃ r => Rust.bytes r.val = (List.range 32).flatMap fun j => le 8 a.val[j]!.val ⦄ := by
  unfold hash.lanes_loop2
  refine Moulin.Turns.span_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = 8 * k ∧
    Rust.bytes r.val = (List.range k).flatMap fun j => le 8 a.val[j]!.val) _ _ _ _ (Nat.zero_le _) (by simp [hv]) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < 32 := hi
    simp only [hash.lanes_loop2.body, e, Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    refine spec_bind (Code.extend_spec r _ (by have := Code.usize_big; simp; omega)) fun r' er => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [er]; simp; omega
    · rw [er, Rust.bytes_append, h2, List.range_succ, List.flatMap_append, Array.val_to_slice, Rust.u64_to_le, List.flatMap_singleton,
        getElem!_pos a.val _ (by simp; omega), hx]
  · rintro it it' r e ⟨-, h⟩
    simp only [hash.lanes_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
theorem lanes_code (y : Slice U8) (rounds : Usize) (h : 544 * rounds.val ≤ y.val.length) : hash.lanes y rounds ⦃ r =>
    Rust.bytes r.val = (List.range 32).flatMap fun j => le 8 (wordOfFour (fun l => shake256 (laneInput (Rust.bytes y.val) rounds.val l)) j) ⦄ := by
  unfold hash.lanes
  have := y.property
  step as ⟨n, hn⟩
  refine spec_bind (blocks_spec y n rounds.val hn h _ _ fun l hl => ?_) ?_
  · refine lane_ext fun j hj => ?_
    rw [lane_heldAt _ _ _ hj, Array.repeat_val, List.getElem!_replicate _ (show 0 + 4 * j + l < (100#usize).val from show _ < 100 by omega)]
    show _ = lane (Vector.replicate 25 0) j
    simp [lane, hj]
  rintro ⟨a, b⟩ h1
  refine spec_bind (padded_spec a) fun a' h2 => ?_
  simp only [Std.lift, Array.to_slice_mut, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (permute_four a' b) ?_
  rintro ⟨p, q⟩ ⟨c1, -, c3⟩
  refine spec_mono (output_spec _ _ rfl) fun r er => er.trans (List.flatMap_congr fun j hj => congrArg (le 8) ?_)
  have hj := List.mem_range.1 hj
  have m := Nat.mod_lt j (show 0 < 4 by decide)
  have e := h1 _ m
  dsimp only at c1 c3 e
  rw [hn, Nat.mul_mod_right, if_neg (by omega), Nat.mul_div_cancel_left _ (by decide)] at e
  rw [wordOfFour, shake256, sponge_flow (by decide) _ (by decide), taken_lane m (by rwa [Rust.bytes_length]), ← e, ← h2 _ m,
    show ∀ A, flow 136 A = stream (keccakF A) from fun A => funext fun i => by rw [flow, Function.iterate_succ_apply]; rfl,
    ← c3 _ m, lead_lane _ (by omega), lane_heldAt _ _ _ (by omega), Array.from_slice_val _ _ c1]
  congr 2; omega
end Refine.MoulinCore.Keccak
