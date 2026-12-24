import Refine.Yedoma.Proof.Keygen.FollowSteps
/-! # The code of step 4 follows it -/
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Deal
open yedoma.seed_engine.program
open _root_.seed_engine.program (Wire Public Place Tie Picks Early Check Ring Form View Dot Family Factors Parties)
open Builder (on)
variable [X : Engine] (W : SeedEngine.Words64) (B : Below) {c : gates.Builder} {b : Builder}

theorem again_follows {ring slots} (n r : Usize) {y} (run : again ring n.val r.val slots (.of c) = some (y, b)) :
    keygen.again c ring n r slots ⦃ a c' => a.1 = y.1 ∧ a.2.val = y.2 ∧ Builder.of c' = b ⦄ := by
  simp only [again, run_bind, run_get, run_pure, Prod.mk.injEq, Option.some.injEq] at run
  obtain ⟨a, b1, e1, b1, b1, ⟨rfl, rfl⟩, k, b2, e2, rfl, rfl⟩ := run
  unfold keygen.again
  step with given_call e1 n r rfl rfl as ⟨a', p, ea, eb⟩
  cases ea; cases eb
  have k2 := keepIn_call (c := { c with program := p }) e2
  dsimp only [Builder.of] at k2
  rw [linear_eq, bind_tc_ok]
  step with k2 as ⟨v, p1, ev, eb⟩
  exact ⟨ev, eb.symm⟩

omit X in
theorem by_slot_spec (l : Slice Wire) (s : Usize) (h : s.val < l.val.length) :
    keygen.by_slot l s ⦃ v => v.val = (l.val.drop 1).take s.val ++ l.val.take 1 ++ l.val.drop (s.val + 1) ⦄ := by
  have := l.property
  unfold keygen.by_slot
  step as ⟨i, hi⟩
  step as ⟨s1, hs1, _⟩
  step with alloc.slice.Slice.to_vec_spec Wire.Insts.CoreCloneClone s1 (fun _ _ => rfl) as ⟨o, ho⟩
  have eo : o.val = (l.val.drop 1).take s.val := by
    rw [show o.val = s1.val from (congrArg (·.val) ho).symm, hs1, hi]; simp [List.slice]
  step as ⟨w, hw⟩
  step as ⟨o1, ho1⟩
  step as ⟨i1, hi1⟩
  step as ⟨s2, hs2, _⟩
  have e1 : o1.val = (l.val.drop 1).take s.val ++ l.val.take 1 := by
    rw [ho1, eo, hw, List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  refine spec_mono (extend_spec' Wire.Insts.CoreCloneClone (fun _ => rfl) o1 s2 (by simp [e1, hs2, hi1]; omega)) fun v hv => ?_
  rw [hv, e1, hs2, hi1]

include W B
theorem low_follows (digits : Slice Wire) (picks : Picks) (tops : Usize) {l}
    (run : ((List.range 6).mapM fun i => do Builder.open (← on (Build.pick [← entry digits.val i] picks)) tops.val) (.of c) = some (l, b)) :
    keygen.low_digits c digits picks tops ⦃ v c' => v.val = l ∧ Builder.of c' = b ⦄ := by
  unfold keygen.low_digits keygen.low_digits_loop
  refine map_follows _ _ _ (fun x y t => x.2.val = y ∧ Builder.of x.1 = t) _ _ _ (by simp) run ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨c, out⟩ y t z u hi e hy ⟨rfl, rfl⟩ run
    simp only [List.getElem_range, run_bind, run_entry] at run
    obtain ⟨w, _, ⟨h, e0⟩, d, b1, e1, e2⟩ := run
    injection e0 with e0 e0'
    subst e0 e0'
    simp only [List.length_range] at hi
    have big := usize_big
    simp only [keygen.low_digits_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨s, hs⟩
    step with pick_call e1 s (by simp [hs, hw]) as ⟨d', p, ed, eb⟩
    cases ed; cases eb
    step with (B.builder W).1.open { c with program := p } _ d tops rfl z u e2 as ⟨o, c', eo, ec⟩
    step as ⟨v, hv⟩
    exact ⟨_, rfl, by simp [hv, eo], ec⟩
  · rintro it it' ⟨c, out⟩ e h
    simpa [keygen.low_digits_loop.body, e] using h

theorem fourth_follows (p : profile.Profile) (s tops : Usize) (f : keygen.First) (made : alloc.vec.Vec Wire × alloc.vec.Vec Public) {x}
    (hp : p.slots.val < 32) (hs : s.val < 32) (ht : tops.val + 2 < late) (hm : made.2.val.length ≤ 32)
    (run : fourth (.of p) tops.val s.val (firstOf f) made.1.val made.2.val (.of c) = some (x, b)) :
    keygen.fourth c p s f made tops ⦃ y c' => Slot.of y = x ∧ Builder.of c' = b ⦄ := by
  simp only [fourth, run_bind] at run
  obtain ⟨_, b1, e1, picks, b2, e2, l, b3, e3, run⟩ := run
  obtain ⟨v, v1⟩ := made
  have big := usize_big
  have len := mapM_length e3
  simp only [late] at ht
  unfold keygen.fourth
  step with turn_call W B s e1 as ⟨c1, ec⟩
  cases ec
  step with picks_call e2 f.count tops rfl rfl as ⟨a', p1, ea, eb⟩
  cases ea; cases eb
  step with low_follows W B (c := { c1 with program := p1 }) v.deref picks tops (by simpa using e3) as ⟨dg, c2, ed, ec⟩
  cases ed; cases ec
  step with extend_spec' Public.Insts.CoreCloneClone (fun _ => rfl) dg v1.deref (by simp at len hm ⊢; omega) as ⟨d1, hd1⟩
  by_cases h : 1 < p.slots.val
  · rw [if_pos (by scalar_tac)]
    rw [if_pos (by simpa [Profile.of] using h)] at run
    simp only [run_bind, run_entry, run_need, run_pure, Prod.mk.injEq, Option.some.injEq] at run
    obtain ⟨⟨here, kept⟩, b4, e4, last, b4, ⟨hl, el⟩, ⟨here', kept'⟩, b5, e5, _, b5, ⟨hk, -, rfl⟩, rfl, rfl⟩ := run
    obtain ⟨rfl, rfl⟩ := el
    dsimp only at *
    step as ⟨i, hi⟩
    have ei : i = word32 (if 0 < s.val then 1 else 0) := by
      apply UScalar.eq_of_val_eq
      rw [hi, word32_val (by split <;> omega)]
      by_cases k : 0 < s.val <;> simp [k]
    step with again_follows (c := c2) f.count tops (slots := i) (ei ▸ e4) as ⟨a1, k1, c3, ea, ek, ec⟩
    cases ea; cases ek; cases ec
    have : 1 ≤ k1.val.length := by simp only [] at hl; omega
    step as ⟨i2, hi2, _⟩
    step as ⟨w, hw⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4, _⟩
    have p4 : i4.val = 2 ^ p.slots.val := by
      rw [hi4, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U32.size, U32.numBits]
      exact Nat.pow_lt_pow_right (by omega) hp |>.trans_le (by norm_num)
    have pos : 0 < 2 ^ p.slots.val := Nat.two_pow_pos _
    step as ⟨i5, hi5, _⟩
    step as ⟨i6, hi6, _⟩
    have p6 : i6.val = 2 ^ s.val := by
      rw [hi6, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U32.size, U32.numBits]
      exact Nat.pow_lt_pow_right (by omega) hs |>.trans_le (by norm_num)
    have e7 : i5 ^^^ i6 = word32 (2 ^ p.slots.val - 1) ^^^ word32 (2 ^ s.val) := by
      rw [← p6, ← p4, show i4.val - 1 = i5.val by simp [hi5], word32_of_val, word32_of_val]
    simp only [lift, bind_tc_ok]
    step with again_follows (c := c3) f.count i3 (slots := i5 ^^^ i6) (by rw [e7, hi3]; exact e5) as ⟨a2, k2, c4, ea, ek, ec⟩
    cases ea; cases ek; cases ec
    step with by_slot_spec k2.deref s (by simpa using hk) as ⟨v2, hv2⟩
    simp [Slot.of, firstOf, hd1, hv2, hw, hi2]
  · rw [if_neg (by scalar_tac)]
    rw [if_neg (by simpa [Profile.of] using h)] at run
    cases run
    simp [Slot.of, firstOf, hd1]

end Refine.Yedoma.Keygen
