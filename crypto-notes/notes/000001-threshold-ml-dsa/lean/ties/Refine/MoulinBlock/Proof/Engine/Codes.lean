import Refine.MoulinBlock.Proof.Engine.Params
import Refine.MoulinUnaided.Proof.Engine.Codes
import Refine.MoulinUnaided.Proof.Engine.Sample
import Refine.MoulinUnaided.Proof.Answers
import Refine.MoulinUnaided.Proof.WireCode
/-! # src/engine/project.rs: the codes of a matrix, in the long build -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinBlock.Engine
export Refine.MoulinUnaided.Engine (byteOf byteOf_succ byteOf_lt byteOf_sum byteOf_two byteOf_wrap byteOf_and byteOf_bit
  byteOf_lead digitOf dig horner bit_lt dig_le digitOf_le horner_lt horner_digit digitOf_lead dig_past array_at set_get Codes
  codeAt Filled Filled.weaken Filled.put byte_cast entryAt spanOf span_cases codeOf Lanes four_spec toss_stream code_facts)
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open engine.long.project

/-! ## Bytes of words -/
variable [X : Ext]
theorem codes_of_spec (w : Array U64 4#usize) : codes_of w ⦃ r => ∀ s < 4, ∀ b < 8,
    byteOf r.val[s]!.val b = horner (fun l => digitOf w.val[l]!.val (4 * b + s)) 4 ⦄ := by
  have zero (b) : byteOf 0 b = 0 := by simp [byteOf]
  unfold codes_of codes_of_loop0
  refine index_loop _ (fun t (r : Array U64 4#usize) => ∀ s < 4, ∀ b < 8,
    byteOf r.val[s]!.val b = horner (fun l => digitOf w.val[l]!.val (4 * b + s)) (if s < t then 4 else 0)) _ _ _ _ (by decide)
    (fun s hs b _ => ?_) ?_ ?_
  · obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    all_goals exact zero b
  · intro s it it' r hs e h
    have hs : s.val < 4 := hs
    simp only [codes_of_loop0.body, e, bind_tc_ok]
    unfold codes_of_loop0_loop0
    refine spec_bind (index_loop _ (fun k (r : Array U64 4#usize) => ∀ s' < 4, ∀ b < 8, byteOf r.val[s']!.val b =
        horner (fun l => digitOf w.val[l]!.val (4 * b + s')) (if s' < s.val then 4 else if s' = s.val then k else 0))
      (fun r => ∀ s' < 4, ∀ b < 8, byteOf r.val[s']!.val b =
        horner (fun l => digitOf w.val[l]!.val (4 * b + s')) (if s' < s.val + 1 then 4 else 0)) _ _ _ (by decide)
      (fun s' h1 b h2 => by rw [h s' h1 b h2]; simp) ?_ ?_) fun r' h' => spec.ret ⟨r', rfl, h'⟩
    · intro k jt jt' r hk e' h
      have hk : k.val < 4 := hk
      simp only [codes_of_loop0_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨i, hi⟩
      rw [array_at w (by show _ < 4; omega), bind_tc_ok]
      step as ⟨i2, h2⟩
      step as ⟨word, hw⟩
      simp only [Std.lift, bind_tc_ok, array_at r (i := s) hs]
      step as ⟨i6, h6⟩
      refine spec_bind (Array.update_spec r s _ (by simpa using hs)) fun a ha => spec.ret ⟨a, rfl, fun s' h1 b hb => ?_⟩
      rw [show a.val = r.val.set s.val _ by rw [ha, Array.set_val_eq], set_get]
      by_cases q : s.val = s'
      · subst q
        have low (c) (hc : c < 8) : byteOf (word &&& 72340172838076673#u64).val c = w.val[i.val]!.val / 2 ^ (2 * (4 * c + s.val)) % 2 := by
          rw [UScalar.val_and, byteOf_and, show byteOf (72340172838076673#u64).val c = 1 by interval_cases c <;> decide, Nat.and_one_is_mod,
            ← Nat.div_one (byteOf _ _), ← pow_zero 2, byteOf_bit _ _ (by omega), hw, h2, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← pow_add]
          congr 3; omega
        have both (c) (hc : c < 8) : byteOf (word &&& 72340172838076673#u64).val c +
            byteOf ((word &&& 72340172838076673#u64) &&& i6).val c = digitOf w.val[i.val]!.val (4 * c + s.val) := by
          have next : byteOf i6.val c % 2 = w.val[i.val]!.val / 2 ^ (2 * (4 * c + s.val) + 1) % 2 := by
            rw [← Nat.div_one (byteOf _ _), ← pow_zero 2, byteOf_bit _ _ (by omega), h6, hw, h2, Nat.shiftRight_eq_div_pow,
              Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add]
            congr 3; omega
          rw [UScalar.val_and _ i6, byteOf_and, low c hc, digitOf, ← next]
          rcases Nat.mod_two_eq_zero_or_one (w.val[i.val]!.val / 2 ^ (2 * (4 * c + s.val))) with z | z <;> rw [z]
          · simp
          · rw [Nat.and_comm, Nat.and_one_is_mod, one_mul]
        have old (c) (hc : c < 8) := h s.val hs c hc
        simp only [lt_irrefl, if_false, if_true] at old ⊢
        rw [if_pos ⟨trivial, by simpa using hs⟩, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_add_val_eq,
          core.num.U64.wrapping_mul_val_eq, show UScalar.size .U64 = 2 ^ 64 by simp only [UScalar.size, UScalarTy.numBits],
          Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod, ← Nat.add_assoc, byteOf_wrap _ hb, show (3#u64).val = 3 from rfl,
          byteOf_sum 8 _ _ _ (fun c hc => ?_) b hb, Nat.add_assoc, both b hb, old b hb, horner, hi]
        have := horner_lt (d := fun l => digitOf w.val[l]!.val (4 * c + s.val)) (fun _ => digitOf_le _ _) k.val
        have : 3 ^ k.val ≤ 3 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
        have := digitOf_le w.val[i.val]!.val (4 * c + s.val)
        rw [Nat.add_assoc, both c hc, old c hc]; omega
      · rw [if_neg fun z => q z.1, h s' h1 b hb, if_neg (Ne.symm q), if_neg (Ne.symm q)]
    · intro jt jt' r e' h
      simp only [codes_of_loop0_loop0.body, e', bind_tc_ok]
      refine spec.ret ⟨r, rfl, fun s' h1 b h2 => ?_⟩
      rw [h s' h1 b h2]
      congr 1
      split_ifs <;> first | rfl | omega
  · intro it it' r e h
    simp only [codes_of_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨r, rfl, fun s hs b hb => by rw [h s hs b hb, if_pos (show s < (4#usize).val from hs)]⟩

/-! ## Matrices -/
theorem block16 : BLOCK.val = 16 := by unfold BLOCK; rfl
theorem groups_eq : GROUPS ⦃ r => r.val = 64 ⦄ := by
  unfold GROUPS engine.params.ROWS
  step*
theorem pair_spec {v : Codes} {n T D} (h : Filled v n T D) {g p : Usize} (hg : g.val < 64) (hp : 2 * p.val + 1 < n)
    {w : Array U64 4#usize} (hw : ∀ e < 2, ∀ c < 16, byteOf w.val[c % 4]!.val (4 * e + c / 4) = T (2 * p.val + e) g c) :
    Matrix.next_span_loop0_loop0_loop0 ⟨0#usize, BLOCK⟩ v g p w ⦃ v' =>
      Filled v' n T fun b g' c => D b g' c ∨ b / 2 = p.val ∧ g' = g.val ⦄ := by
  have len := h.1
  unfold Matrix.next_span_loop0_loop0_loop0
  refine index_loop _ (fun t v' => Filled v' n T fun b g' c => D b g' c ∨ b / 2 = p.val ∧ g' = g.val ∧ c < t) _ _ _ _ (by simp)
    (h.weaken fun _ _ _ _ _ _ d => d.elim id fun z => absurd z.2.2 (Nat.not_lt_zero _)) ?_ ?_
  · intro c it it' v1 hc e h1
    rw [block16] at hc
    simp only [Matrix.next_span_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    rw [array_at w (by show _ < 4; omega), bind_tc_ok]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    rw [← alloc.vec.Vec.index_mut_slice_index]
    refine h1.put (by omega) hg hc (spec.ret ?_) fun back back1 a2 f1 => ?_
    · rw [byte_cast h4 (h3.trans (congrArg _ h2)), hi, h5]; simpa using hw 0 (by omega) c hc
    step as ⟨i7, h7⟩
    rw [array_at w (by show _ < 4; omega), bind_tc_ok]
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    step as ⟨i12, h12⟩
    step as ⟨i13, h13⟩
    step as ⟨i14, h14⟩
    rw [← alloc.vec.Vec.index_mut_slice_index]
    refine f1.put (by omega) hg hc (spec.ret ?_) fun back' back1' a6 f2 => spec.ret ⟨_, rfl, f2.weaken fun b _ g' _ c' _ d => ?_⟩
    · rw [byte_cast h12 (b := 4 * 1 + c.val / 4) (by omega), h7, h14, h13]; exact hw 1 (by omega) c hc
    · rcases d with d | ⟨d1, d2, d3⟩
      · exact .inl (.inl (.inl d))
      · by_cases q : c' = c.val
        · by_cases q' : b = i5.val
          · exact .inl (.inr ⟨q', d2, q⟩)
          · exact .inr ⟨by omega, d2, q⟩
        · exact .inl (.inl (.inr ⟨d1, d2, by omega⟩))
  · intro it it' v1 e h1
    simp only [Matrix.next_span_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, h1.weaken fun _ _ _ _ c hc d => d.imp id fun z => ⟨z.1, z.2, block16 ▸ hc⟩⟩
/-- The matrix of list i has the rows f, has read pos columns, and holds the codes of the last span if pos is not 0. -/
def MatrixAt (m : engine.long.project.Matrix) (f : ℕ → Stream) (i pos : ℕ) : Prop :=
  4 ∣ pos ∧ Lanes m.streams.val f (fun _ => pos) ∧
    Filled m.codes (spanOf i / 16) (fun b g c => codeOf f g (pos - spanOf i + 16 * b + c)) fun _ _ _ => spanOf i ≤ pos
variable {H : Calls} {f : ℕ → Stream} {i pos : ℕ}
theorem matrix_next {m} (h : MatrixAt m f i pos) : Matrix.next_span m ⦃ m => MatrixAt m f i (pos + spanOf i) ⦄ := by
  obtain ⟨four, lanes, fill⟩ := h
  have sp := span_cases i
  let T (b g c : ℕ) := codeOf f g (pos + 16 * b + c)
  unfold Matrix.next_span Matrix.next_span_loop0
  refine spec_bind groups_eq fun n hn => ?_
  refine index_loop _ (fun t (m : engine.long.project.Matrix) => Lanes m.streams.val f (fun g => if g < t then pos + spanOf i else pos) ∧
    Filled m.codes (spanOf i / 16) T fun _ g _ => g < t) _ _ _ _ (by simp) ⟨lanes, fill.1, fun _ _ _ _ _ _ => nofun⟩ ?_ ?_
  · rintro g it it' m hg e ⟨l0, f0⟩
    rw [hn] at hg
    simp only [Matrix.next_span_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨pairs, hp⟩
    have hp : pairs.val = spanOf i / 32 := by rw [hp]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, f0.1]; omega
    unfold Matrix.next_span_loop0_loop0
    let I (p : ℕ) (z : alloc.vec.Vec moulin_core.hash.Four × Codes) :=
      Lanes z.1.val f (fun g' => if g' < g.val then pos + spanOf i else if g' = g.val then pos + 32 * p else pos) ∧
        Filled z.2 (spanOf i / 16) T fun b g' _ => g' < g.val ∨ b / 2 < p ∧ g' = g.val
    refine spec_bind (index_loop _ I (I (spanOf i / 32)) _ _ _ (by simp) ⟨⟨l0.1, fun g' h1 k h2 => by rw [l0.2 g' h1 k h2]; simp⟩,
      f0.weaken fun _ _ _ _ _ _ d => d.elim id fun z => absurd z.1 (Nat.not_lt_zero _)⟩ ?_ ?_) ?_
    · rintro p jt jt' ⟨s, v⟩ lt e' ⟨l1, f1⟩
      dsimp only at l1 f1
      simp only [Matrix.next_span_loop0_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
      refine spec_bind (alloc.vec.Vec.index_mut_usize_spec s g (show g.val < s.val.length from l1.1 ▸ hg)) ?_
      rintro ⟨x, back⟩ ⟨hx, hback⟩
      have hx : x = s.val[g.val]! := by rw [getElem!_pos s.val _ (l1.1 ▸ hg)]; exact hx
      have now (k) (hk : k < 4) : x.lanes k = moulin_core.Xof.past (f (4 * g.val + k)) ((pos + 32 * p.val) / 4) := by
        rw [hx, l1.2 g hg k hk]; simp
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (four_spec x) ?_
      rintro ⟨a, x1⟩ ⟨ha, h1⟩
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (codes_of_spec a) fun w hw => ?_
      refine spec_bind (pair_spec f1 hg (by omega) fun e he c hc => ?_) fun v1 f2 => spec.ret ⟨(back x1, v1), rfl, ⟨?_, ?_⟩,
        f2.weaken fun b _ g' _ _ _ d => ?_⟩
      · rw [hw _ (by omega) _ (by omega)]
        simp only [T, codeOf, horner]
        rw [ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), ha 3 (by omega), now 0 (by omega), now 1 (by omega), now 2 (by omega),
          now 3 (by omega)]
        simp only [digitOf_lead _ (show 4 * (4 * e + c / 4) + c % 4 < 32 by omega), dig_past _ (show 4 ∣ pos + 32 * p.val by omega),
          show pos + 32 * p.val + (4 * (4 * e + c / 4) + c % 4) = pos + 16 * (2 * p.val + e) + c by omega]
      · rw [show back = _ from hback, alloc.vec.Vec.set_val_eq, List.length_set, l1.1]
      · intro g' h2 k h3
        rw [show back = _ from hback, alloc.vec.Vec.set_val_eq, set_get]
        by_cases q : g.val = g'
        · subst q
          rw [if_pos ⟨rfl, l1.1 ▸ hg⟩, show x1.lanes k = _ from h1 k, now k h3]
          simp only [lt_irrefl, if_false, if_true]
          exact funext fun j => by simp only [moulin_core.Xof.past]; congr 1; omega
        · rw [if_neg fun z => q z.1, l1.2 g' h2 k h3]; simp only [if_neg (Ne.symm q)]
      · rcases d with d | d
        · exact .inl (.inl d)
        · by_cases q : b / 2 = p.val
          · exact .inr ⟨q, d.2⟩
          · exact .inl (.inr ⟨by omega, d.2⟩)
    · rintro jt jt' ⟨s, v⟩ e' b
      simp only [Matrix.next_span_loop0_loop0.body, e', bind_tc_ok]
      exact spec.ret ⟨_, rfl, hp ▸ b⟩
    · rintro ⟨s, v⟩ ⟨l1, f1⟩
      refine spec.ret ⟨_, rfl, ⟨l1.1, fun g' h1 k h2 => ?_⟩, f1.weaken fun b hb g' _ _ _ d => by omega⟩
      rw [l1.2 g' h1 k h2]
      congr 2
      dsimp only
      split_ifs <;> omega
  · rintro it it' m e ⟨l0, f0⟩
    simp only [Matrix.next_span_loop0.body, e, bind_tc_ok]
    rw [hn] at l0 f0
    exact spec.ret ⟨_, rfl, by omega, ⟨l0.1, fun g h1 k h2 => by rw [l0.2 g h1 k h2]; simp only [if_pos h1]⟩,
      by simpa only [Nat.add_sub_cancel] using f0.weaken fun _ _ _ h _ _ _ => h⟩
theorem matrix_new (hH : Serves H) (t) (k : Usize) (hk : k.val < 3) :
    Matrix.new t k ⦃ m => MatrixAt m ((coinOf t).stream H (k + 1)) k 0 ⦄ := by
  unfold Matrix.new Matrix.new_loop
  refine spec_bind groups_eq fun _ _ => spec_bind groups_eq fun n hn => ?_
  refine spec_bind (push_loop (fun (s : moulin_core.hash.Four) (g : ℕ) => ∀ j < 4, s.lanes j = (coinOf t).stream H (k + 1) (4 * g + j))
    (fun v : alloc.vec.Vec _ => v.val) (fun g : Fin 64 => g.val) _ hn rfl (fun g it it' v hg e hv => ?_) fun it it' v e => ?_)
    fun v hv => ?_
  · simp only [Matrix.new_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨k1, h1⟩
    step as ⟨r, hr⟩
    rw [toss_stream hH t (by omega) (by omega), bind_tc_ok]
    step as ⟨r1, hr1⟩
    rw [toss_stream hH t (by omega) (by omega), bind_tc_ok]
    step as ⟨r2, hr2⟩
    rw [toss_stream hH t (by omega) (by omega), bind_tc_ok]
    step as ⟨r3, hr3⟩
    rw [toss_stream hH t (by omega) (by omega), bind_tc_ok, moulin_core.hash.Four.new]
    simp only [Std.lift, bind_tc_ok]
    rw [moulin_core.hash.Four.join, if_pos (by simp [moulin_core.hash.opened]), bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v' h' => spec.ret ⟨v', _, rfl, h', fun j hj => ?_⟩
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals simp [moulin_core.hash.opened, h1, hr, hr1, hr2, hr3]
  · simp only [Matrix.new_loop.body, e, bind_tc_ok]; rfl
  have spans : SPANS ⦃ a => a.val[k.val]!.val = spanOf k ⦄ := by
    unfold SPANS ring.ESCROW ring.N
    step as ⟨x, hx⟩
    obtain e | e | e : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    all_goals rw [e]
    exacts [rfl, rfl, hx]
  refine spec_bind spans fun a ha => ?_
  rw [array_at a (show k.val < 3 from hk), bind_tc_ok]
  have := block16
  step as ⟨i4, h4⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ i4 ?_) fun c hc => spec.ret ⟨by simp, ⟨hv.1, fun g h1 j h2 => ?_⟩,
    by rw [hc.1, List.length_replicate, h4, ha, block16], fun _ _ _ _ _ _ d => by have := span_cases k; omega⟩
  · have inner (y : Array U8 16#usize) : (core.clone.CloneArray 16#usize core.clone.CloneU8).clone y = ok y := by
      obtain ⟨z, e1, e2⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 y fun _ _ => rfl)
      exact e1.trans (e2 ▸ rfl)
    obtain ⟨z, e1, e2⟩ := spec_imp_exists (core.array.CloneArray.clone_spec (core.clone.CloneArray 16#usize core.clone.CloneU8)
      (Array.repeat 64#usize (Array.repeat 16#usize 0#u8)) fun y _ => inner y)
    exact e1.trans (e2 ▸ rfl)
  · rw [hv.2 ⟨g, h1⟩ h1 j h2]; exact funext fun _ => by simp [moulin_core.Xof.past]
/-- What the codes of the last span say. -/
theorem MatrixAt.codes {m} (h : MatrixAt m f i (pos + spanOf i)) : m.codes.val.length = spanOf i / 16 ∧
    ∀ b < spanOf i / 16, ∀ g < 64, ∀ c < 16, let code := (((m.codes.val[b]!).val[g]!).val[c]!).val
      code < 81 ∧ ∀ k < 4, ![0, 1, -1] (Fin.ofNat 3 (code / 3 ^ k)) = entryAt (f (4 * g + k)) (pos + 16 * b + c) := by
  refine ⟨h.2.2.1, fun b hb g hg c hc => ?_⟩
  have := h.2.2.2 b hb g hg c hc (Nat.le_add_left _ _)
  simp only [codeAt, Nat.add_sub_cancel] at this
  dsimp only
  rw [this]; exact code_facts _ _ _
end Refine.MoulinBlock.Engine
