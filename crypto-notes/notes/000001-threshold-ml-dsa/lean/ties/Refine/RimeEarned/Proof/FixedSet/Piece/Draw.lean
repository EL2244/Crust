import Refine.RimeEarned.Proof.Bits
import Refine.RimeEarned.Proof.FixedSet.Base
import Refine.Gauss.Main
import Refine.Mldsa.Proof.Basic
/-! # Sets, labels and the draw of a piece -/
noncomputable section
namespace Refine.RimeEarned.FixedSet
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

theorem le_take (n m k : ℕ) (h : m ≤ n) : (le n k).take m = le m k := by
  simp only [le, ← List.map_take, List.take_range, min_eq_left h]
theorem others_xor : ∀ t ≤ 17, ∀ i ≤ t, 1 ≤ i → (2 ^ t - 1) ^^^ 2 ^ (i - 1) = 2 ^ t - 1 - 2 ^ (i - 1) := by decide +kernel
theorem others_spec (t : Usize) (i : U16) (h : 1 ≤ i.val ∧ i.val ≤ t.val ∧ t.val ≤ 17) :
    piece.others t i ⦃ r => Same r (others t.val i.val) ∧ r.length ≤ 3 ⦄ := by
  unfold piece.others
  have p1 : 2 ^ t.val ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) h.2.2
  have p0 : 0 < 2 ^ t.val := by positivity
  have p2 : 2 ^ (i.val - 1) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) (by omega)
  step as ⟨i1, h1⟩
  have e1 : i1.val = 2 ^ t.val := by
    rw [h1, Nat.shiftLeft_eq, U64.size, U64.numBits]; simp only [UScalarTy.U64_numBits_eq]
    rw [one_mul]; exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  have e4 : i4.val = 2 ^ (i.val - 1) := by
    rw [h4, h3, Nat.shiftLeft_eq, U64.size, U64.numBits]; simp only [UScalarTy.U64_numBits_eq]
    rw [one_mul]; exact Nat.mod_eq_of_lt (by omega)
  simp only [lift, bind_tc_ok]
  step as ⟨i5, h5⟩
  have l5 : i5.val ≤ 3 := by rw [h5]; show (t.val + 8 - 1) / 8 ≤ 3; omega
  step as ⟨s, hs⟩
  step as ⟨r, hr⟩
  have e : (i2 ^^^ i4).val = 2 ^ t.val - 1 - 2 ^ (i.val - 1) := by
    rw [UScalar.val_xor, h2, e1, e4]; exact others_xor _ h.2.2 _ h.2.1 h.1
  have b : bytes r.val = others t.val i.val := by
    rw [hr, hs, to_slice_val, List.slice_zero_j, bytes_take, u64_to_le, e, le_take _ _ _ (by omega), h5, others]
    rfl
  exact ⟨b, by have := congrArg List.length b; simp only [bytes_length, others, le_length] at this; show r.val.length ≤ 3; omega⟩
theorem shape_spec (h : IsRow x ρ) (hk : ρ.kind = .fixed) : piece.shape x ⦃ s => Gauss.IsShape s (ρ.X1, 1) (ρ.X2, 1) ρ.l ρ.k ⦄ := by
  unfold piece.shape
  refine spec_bind (l1_spec h) fun l hl => spec_bind (k2_spec h) fun k hk' => ?_
  have := (rows_fit ρ h.1 hk).1
  rw [← h.x1, ← h.x2, ← hl, ← hk'] at this ⊢
  exact Gauss.new_spec (x.x1, 1#u64) (x.x2, 1#u64) l k this
theorem shape_returns (h : IsRow x ρ) (hk : ρ.kind = .fixed) : ∃ s, piece.shape x = ok s :=
  (spec_imp_exists (shape_spec h hk)).imp fun _ => And.left
theorem one_byte (r : U8) : bytes (Array.make 1#usize [r]).to_slice.val = le 1 r.val := by rw [le_one]; rfl
theorem piece_key_spec (C : Computes φ) (hx : IsRow x ρ) (seed : Slice U8) (sid) (set : Slice U8) (h : seed.length + set.length ≤ 2 ^ 20) :
    piece.piece_key x seed sid set ⦃ k => bytes k.val = pieceKey φ ρ.P (bytes seed.val) (bytes sid.val) (bytes set.val) ⦄ := by
  have := usize_big
  unfold piece.piece_key
  simp only [lift, bind_tc_ok]
  refine spec_bind (hr_spec _ _ "piece/key" (by decide) (by decide)) fun f ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by omega)) fun f ⟨h1, l1⟩ => ?_
  have ls : sid.to_slice.length = 64 := by simp
  refine spec_bind (part_spec h1 _ (by omega)) fun f ⟨h2, l2⟩ => ?_
  refine spec_bind (part_spec h2 _ (by omega)) fun f ⟨h3, l3⟩ => ?_
  rw [to_slice_val, hx.set] at h3
  exact secret_spec C h3 _
/-- The frame of a label on sid, the set and the number of a draw. -/
theorem label_spec (hx : IsRow x ρ) (tag : Slice U8) (t : String) (ht : bytes tag.val = ascii t) (hl : tag.length ≤ 40)
    (sid : Array U8 64#usize) (set : Slice U8) (r : U8) (h : set.length ≤ 2 ^ 20) {β : Type} {k : frame.Framed → Result β} {P : β → Prop}
    (hk : ∀ f, IsFrame f (.hr ρ.P t) [bytes sid.val, bytes set.val, le 1 r.val] → k f ⦃ P ⦄) : (do
      let f ← frame.hr x.set tag
      let f1 ← frame.Framed.part f sid.to_slice
      let f2 ← frame.Framed.part f1 set
      let f3 ← frame.Framed.part f2 (Array.make 1#usize [r]).to_slice
      k f3) ⦃ P ⦄ := by
  have := usize_big
  have ls : sid.to_slice.length = 64 := by simp
  have lr : (Array.make 1#usize [r]).to_slice.length = 1 := rfl
  refine spec_bind (hr_spec _ _ t ht hl) fun f ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by omega)) fun f ⟨h1, l1⟩ => ?_
  refine spec_bind (part_spec h1 _ (by omega)) fun f ⟨h2, l2⟩ => ?_
  refine spec_bind (part_spec h2 _ (by omega)) fun f ⟨h3, l3⟩ => hk f ?_
  rwa [one_byte, to_slice_val, hx.set] at h3
theorem check_label_spec (C : Computes φ) (hx : IsRow x ρ) (sid) (set : Slice U8) (r : U8) (h : set.length ≤ 2 ^ 20) :
    piece.check_label x sid set r ⦃ l => bytes l.val = φ.HR ρ.P "check" [bytes sid.val, bytes set.val, le 1 r.val] ⦄ := by
  unfold piece.check_label
  simp only [lift, bind_tc_ok]
  exact label_spec hx _ "check" (by decide) (by decide) sid set r h fun f hf => public_spec C hf _
theorem clone_poly {T : Type} {N : Usize} (inst : core.clone.Clone T) (hc : ∀ y, inst.clone y = ok y) (a : Array T N) :
    (core.clone.CloneArray N inst).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun _ _ => hc _)
  exact e
theorem piece_draw_spec (C : Computes φ) (h : IsRow x ρ) (hk : ρ.kind = .fixed) {s} (hs : piece.shape x = ok s) (key sid) (set : Slice U8)
    (r : U8) (hl : set.length ≤ 2 ^ 20) : piece.draw x s key sid set r ⦃ (Option.Rel (fun v X => Holds (ρ.l + ρ.k) v.val X ∧
      Within (256 * (ρ.l + ρ.k)) (2 ^ 19) X) · (piece φ ρ (bytes key.val) (bytes sid.val) (bytes set.val) r.val)) ⦄ := by
  have S : Gauss.IsShape s (ρ.X1, 1) (ρ.X2, 1) ρ.l ρ.k := by have := shape_spec h hk; rwa [hs, spec_ok] at this
  have big := usize_big
  have hk8 := h.sizes.k
  unfold piece.draw
  simp only [lift, bind_tc_ok]
  refine label_spec h _ "piece" (by decide) (by decide) sid set r hl fun f hf => spec_bind (public_spec C hf _) fun label hlab => ?_
  refine spec_bind (Gauss.blocks_spec S) fun n hn => ?_
  step as ⟨v, hv, hv'⟩
  · exact array_clone _
  simp only [wipe.Wiped.new, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have lv : v.slice.length = 64 * ((ρ.l + ρ.k) / 2) := hv'.trans hn
  refine spec_bind (C.f key frame.PIECE 0#u32 label v.slice (by rw [lv]; show 0 + _ ≤ _; omega) (by rw [lv]; omega)) fun B hB => ?_
  have lB : B.val.length = 64 * ((ρ.l + ρ.k) / 2) := by simpa [lv] using congrArg List.length hB
  refine spec_bind (l1_spec h) fun i1 h1 => ?_
  step as ⟨v1, _, l1⟩
  · exact clone_poly _ (fun _ => rfl) _
  refine spec_bind (k2_spec h) fun i2 h2 => ?_
  step as ⟨v2, _, l2⟩
  · exact clone_poly _ (fun _ => rfl) _
  refine spec_bind (Gauss.sample_spec S _ _ _ (by simpa using lB) (l1.trans h1) (l2.trans h2)) ?_
  rintro ⟨good, one, two⟩ D
  simp only [deref_val, vec_mk_val] at D
  refine spec_bind (both_spec h) fun i3 _ => ?_
  refine spec_bind (extend_spec' _ (clone_poly _ fun _ => rfl) _ _ (by simp [D.lengths.1]; omega)) fun v6 h6 => ?_
  refine spec_bind (extend_spec' _ (clone_poly _ fun _ => rfl) _ _ (by simp [h6, D.lengths.1, D.lengths.2]; omega)) fun v8 h8 => ?_
  step as ⟨b, hb⟩
  have e : Gauss.bit ((ρ.l + ρ.k) / 2) B.val = fun i p => decide (i < 64 ∧ p < 1088 * ((ρ.l + ρ.k) / 2)) &&
      (φ.F (bytes key.val) 7 ((ρ.l + ρ.k) / 2 * i + p / 1088) (φ.HR ρ.P "piece" [bytes sid.val, bytes set.val, le 1 r.val])
        (p / 8 % 136)).val.testBit (p % 8) := by
    funext i p
    unfold Gauss.bit
    by_cases c : i < 64 ∧ p < 1088 * ((ρ.l + ρ.k) / 2)
    swap
    · simp only [c, decide_false, Bool.false_and]
    generalize (ρ.l + ρ.k) / 2 = per at *
    have lm : per * i + p / 1088 < 64 * per := by
      have : per * (i + 1) ≤ per * 64 := Nat.mul_le_mul_left _ c.1
      rw [Nat.mul_succ] at this; omega
    generalize per * i + p / 1088 = m at *
    have e1 := congrArg (·[m]?) hB
    simp only [List.getElem?_map, lv, List.getElem?_range lm, List.getElem?_eq_getElem (lB ▸ lm),
      Option.map_some, Option.some.injEq] at e1
    have e2 := congrArg (·[p / 8 % 136]!) e1
    have lt : p / 8 % 136 < 136 := Nat.mod_lt _ (by norm_num)
    simp only [Basics.bytes_get, Fns.block, first] at e2
    rw [getElem!_pos B.val _ (lB ▸ lm)]
    congr 2
    rw [getElem!_pos (List.map _ _) _ (by simpa using lt), List.getElem_map, List.getElem_range, hlab,
      show frame.PIECE.val = 7 by unfold frame.PIECE; rfl, show (0#u32 : U32).val = 0 from rfl, Nat.zero_add] at e2
    exact congrArg Fin.val e2
  have fit := rows_fit ρ h.1 hk
  have flag := congrArg (!·) D.flag
  simp only [Bool.not_not] at flag
  simp only [piece, Sample, ← e, hb, ← flag]
  cases good with
  | false => exact (spec_ok _).2 .none
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_true, if_false]
    have e8 : v8.val = one.val ++ two.val := by simp [h8, h6]
    have c1 (p) (hp : p < 256 * ρ.l) : ((v8.val[p / 256]!).val[p % 256]!).val = Gauss.coeff one.val (p / 256) (p % 256) := by
      rw [e8, Gauss.coeff, getElem!_pos one.val _ (by rw [D.lengths.1]; omega), getElem!_pos (one.val ++ two.val) _
        (by simp [D.lengths.1, D.lengths.2]; omega), List.getElem_append_left]
    have c2 (p) (hp : 256 * ρ.l ≤ p) (hp' : p < 256 * (ρ.l + ρ.k)) :
        ((v8.val[p / 256]!).val[p % 256]!).val = Gauss.coeff two.val (p / 256 - ρ.l) (p % 256) := by
      rw [e8, Gauss.coeff, getElem!_pos two.val _ (by rw [D.lengths.2]; omega), getElem!_pos (one.val ++ two.val) _
        (by simp [D.lengths.1, D.lengths.2]; omega), List.getElem_append_right (by rw [D.lengths.1]; omega)]
      simp only [D.lengths.1]
    refine (spec_ok _).2 (.some ⟨⟨by simp [e8, D.lengths.1, D.lengths.2], fun p hp => ?_⟩, fun p hp => ?_⟩)
    · dsimp only; split_ifs with c
      · rw [c1 p c, D.one_eq _ (by omega) _ (by omega)]
      · rw [c2 p (by omega) hp, D.two_eq _ (by omega) _ (by omega)]
    · dsimp only; split_ifs with c
      · rw [← D.one_eq _ (by omega) _ (by omega)]
        exact (D.one_le.2 _ (by omega) _ (by omega)).trans (by exact_mod_cast fit.2.1)
      · rw [← D.two_eq _ (by omega) _ (by omega)]
        exact (D.two_le.2 _ (by omega) _ (by omega)).trans (by exact_mod_cast fit.2.2)
end Refine.RimeEarned.FixedSet
