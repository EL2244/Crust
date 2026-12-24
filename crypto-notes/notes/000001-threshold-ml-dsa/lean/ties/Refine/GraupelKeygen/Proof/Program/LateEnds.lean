import Refine.GraupelKeygen.Proof.Program.LateMask
/-! # The two tests: the ends of the intervals, and the bits -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program.Late
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
variable {R : Prog.Run} {p p' : program.Program} {ls ms : List Line} {h c c' d n k : ℕ} {u : program.Wires} {X : ℕ → Val}
  {kt : graupel_keygen.program.Tests}
variable [graupel_keygen.Ext] (s : St R p ls h c) (w : p.waiting.val = []) (at' : kt.masked.first.val = Line.masked.start)
  (back : Line.masked.start + 2 ≤ shown.length + h)
include s w at' back
theorem test_ends (a : Each R p kt.candidates.val 6 44 (bitOf R.vals)) (b : Each R p kt.pairs.val 6 22 (pair R.vals))
    (ch : nats kt.chosen.val = [chosen R.vals 0, chosen R.vals 1]) (c0 : chosen R.vals 0 < 6) (c1 : chosen R.vals 1 < 6)
    (none : CmpsAre R p kt.ends [] True) (hc : c + 2 ^ 16 < 2 ^ 31) :
    kt.compare_with_ends p ⦃ y => Go R p y.2 ls [] h c (2 ^ 16) ∧ ∃ C, y.1 = { kt with ends := C } ∧
      CmpsAre R y.2 C ((List.range 4).map (ends R.vals · 0)) True ⦄ := by
  unfold graupel_keygen.program.Tests.compare_with_ends graupel_keygen.program.Tests.compare_with_ends_loop
  refine index_loop _ (fun k (y : graupel_keygen.program.Tests × program.Program) => Go R p y.2 ls [] h c (1024 * k) ∧
      ∃ C, y.1 = { kt with ends := C } ∧ CmpsAre R y.2 C ((List.range (2 * k)).map (ends R.vals · 0)) True) _
    _ _ _ (by simp) ⟨Go.refl s, kt.ends, rfl, none⟩ ?_ ?_
  · rintro i it it' ⟨_, p1⟩ hi e ⟨g, C, rfl, hC⟩
    replace hi : i.val < 2 := hi
    dsimp only at g hC
    simp only [graupel_keygen.program.Tests.compare_with_ends_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    replace hj : j.val = chosen R.vals i := by
      have := congrArg (·[i.val]?) ch
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with e | e <;> simp only [e] at hj this ⊢ <;>
        simpa [nats, hj, List.getElem?_eq_getElem] using this
    have j6 : j.val < 6 := by rw [hj]; rcases (show i.val = 0 ∨ i.val = 1 by omega) with e | e <;> rw [e] <;> assumption
    have := p1.values.property
    have hd := g.st0.heard
    step as ⟨n, hn⟩
    refine spec_bind (told_spec g.st0 (l := .masked) (i := i.val) (by rw [hn, at']) (by omega)) fun o ho => ?_
    have small : o.val < 16476570255361 := ho.lt
    have push {p2 c2 C cs} (s2 : St R p2 ls h c2) (l : Later R p p2) (hC : CmpsAre R p2 C cs True) (few : cs.length < 100)
        {k : U64} (hk : k.val < 4 ^ 22) (hc : c2 + 2 ^ 9 < 2 ^ 31) :
        C.push p2 kt.candidates.val[j.val]! kt.pairs.val[j.val]! k ⦃ z => Go R p2 z.2 ls [] h c2 (2 ^ 9) ∧
          CmpsAre R z.2 z.1 (cs ++ [digits R.vals j.val k.val]) True ⦄ :=
      spec_mono (push_spec s2.good s2.one hC few ((a.2 j j6).mono l) ((all_rdy w _).mono (a.2 j j6).valid l) ((b.2 j j6).mono l)
        ((all_rdy w _).mono (b.2 j j6).valid l) hk (s2.room hc)) fun z ⟨q, m⟩ => ⟨s2.quiet q, m⟩
    refine spec_bind (vec_read _ (by rw [a.1]; exact j6)) ?_
    rintro _ rfl
    refine spec_bind (vec_read _ (by rw [b.1]; exact j6)) ?_
    rintro _ rfl
    simp only [fp_value, bind_tc_ok]
    step as ⟨k, hk⟩
    refine spec_bind (push g.st0 g.later hC (by simp; omega) (by omega) (by omega)) ?_
    rintro ⟨C1, p2⟩ ⟨g2, hC1⟩
    refine spec_bind (vec_read _ (by rw [a.1]; exact j6)) ?_
    rintro _ rfl
    refine spec_bind (vec_read _ (by rw [b.1]; exact j6)) ?_
    rintro _ rfl
    refine caps_spec hi fun x hx => spec_bind (fp_reduce x) fun f hf => spec_bind (fp_sub ho hf) fun f1 hf1 => ?_
    have : f1.val < 16476570255361 := hf1.lt
    refine spec_bind (push g2.st0 (g.later.trans g2.later) hC1 (by simp; omega) (by omega) (by omega)) ?_
    rintro ⟨C2, p3⟩ ⟨g3, hC2⟩
    refine spec.ret ⟨_, rfl, go0 ((g.later.trans g2.later).trans g3.later) g3.st0 (by omega), C2, rfl, ?_⟩
    have e0 : ends R.vals (2 * i.val) 0 = digits R.vals j.val k.val := by
      simp only [ends, segments, Nat.mul_div_cancel_left _ (show 0 < 2 by decide), Nat.mul_mod_right, if_true]
      rw [hj, hk, show o.val = _ from ho]
    have e1 : ends R.vals (2 * i.val + 1) 0 = digits R.vals j.val f1.val := by
      simp only [ends, segments, show (2 * i.val + 1) / 2 = i.val by omega, show (2 * i.val + 1) % 2 = 1 by omega, one_ne_zero, if_false]
      rw [hj, show f1.val = _ from hf1, hx]
    rw [show 2 * (i.val + 1) = 2 * i.val + 1 + 1 by omega, List.range_succ, List.range_succ, List.map_append, List.map_append,
      List.map_singleton, List.map_singleton, e0, e1]
    exact hC2
  · rintro it it' ⟨_, p1⟩ e ⟨g, b⟩
    simp only [graupel_keygen.program.Tests.compare_with_ends_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, g.weaken (by norm_num), b⟩
omit w in
theorem test_bits (a : CmpsAre R p kt.ends ((List.range 4).map (ends R.vals · 5)) True) (hc : c + 2 ^ 16 < 2 ^ 31) :
    kt.bits p ⦃ y => Go R p y.2 ls [] h c (2 ^ 16) ∧ Has R y.2 y.1 2 (passes R.vals) ∧ Rdys y.2 y.1 ⦄ := by
  unfold graupel_keygen.program.Tests.bits graupel_keygen.program.Tests.bits_loop
  refine spec_bind (index_loop _ (fun k (y : program.Program × alloc.vec.Vec U32) => Go R p y.1 ls [] h c (5 * k) ∧
      Wired R y.1 y.2.val k (passes R.vals))
    (fun y => Go R p y.1 ls [] h c 10 ∧ Wired R y.1 y.2.val 2 (passes R.vals))
    _ _ _ (by simp) ⟨Go.refl s, rfl, by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨p1, v⟩ hi e ⟨g, hv⟩
    replace hi : i.val < 2 := hi
    dsimp only at g hv
    simp only [graupel_keygen.program.Tests.bits_loop.body, e, bind_tc_ok]
    have := p1.values.property
    have hd := g.st0.heard
    step as ⟨n, hn⟩
    refine spec_bind (told_spec g.st0 (l := .masked) (i := i.val) (by rw [hn, at']) (by omega)) fun o ho => ?_
    simp only [fp_value, bind_tc_ok]
    refine caps_spec hi fun x hx => ?_
    have at4 {t : ℕ} (ht : t < 4) : ((List.range 4).map (ends R.vals · 5))[t]? = some (ends R.vals t 5) := by simp [ht]
    have len (t : ℕ) : (ends R.vals t 5).length = 1 := segments_length _ _ _ (by simp [digits]) le_rfl
    step as ⟨j, hj⟩
    refine spec_bind (result_spec (a.mono g.later) (at4 (by omega)) (len _)) fun up hup => ?_
    step as ⟨j1, hj1⟩
    step as ⟨j2, hj2⟩
    refine spec_bind (result_spec (a.mono g.later) (at4 (by omega)) (len _)) fun down hdown => ?_
    rw [hj] at hup
    rw [hj2, hj1] at hdown
    refine spec_bind (one_spec g.st0.good.toFormed) fun w hw => ?_
    refine spec_bind (show _ ⦃ (f : U64) => Word f (if (told R.vals .masked i).val < cap i then 1 else 0 : Fp) ⦄ from ?_) fun f hf => ?_
    · by_cases z : o < x
      · rw [if_pos z, if_pos (by rw [← ho, ← hx]; exact z)]; exact spec.ret fp_one
      · rw [if_neg z, if_neg (by rw [← ho, ← hx]; exact z)]; exact spec.ret fp_zero
    simp only [program.Wire.times, bind_tc_ok]
    refine spec_bind (fp_neg fp_one) fun f2 hf2 => ?_
    step as ⟨sl, hsl⟩
    have base := g.st0.good.toFormed.den_base (le_refl (oneAt p1))
    refine spec_bind (v_sum g.st0 (n := 3) (x := fun j => if j = 0 then 1 else if j = 1 then -1 else
        if (told R.vals .masked i).val < cap i then 1 else 0)
      (X := fun j => if j = 0 then less (ends R.vals (2 * i) 5) else if j = 1 then less (ends R.vals (2 * i + 1) 5) else unit)
      ⟨by simp [hsl], fun j hj => ?_⟩ (by omega)) ?_
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp only [hsl, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one]
      · exact ⟨fp_one, hup.1, hup.2 trivial⟩
      · exact ⟨hf2, hdown.1, hdown.2 trivial⟩
      · exact ⟨hf, ⟨hw ▸ base.2.2, by rw [← g.st0.unit]; exact hw ▸ base.1⟩, hw ▸ base.2.1⟩
    rintro ⟨w1, p2⟩ ⟨g2, hw1, r⟩
    have lv := hv.1
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v' ev => spec.ret ⟨_, rfl,
      go0 (g.later.trans g2.later) g2.st0 (by omega), by simp [ev, lv],
      ev ▸ snoc (P := fun i (z : U32) => Is R p2 z (passes R.vals i) ∧ Rdy p2 z.val) lv (hv.mono g2.later).2 ⟨⟨hw1.1, hw1.2.trans ?_⟩, r⟩⟩
    rw [passes]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      one_smul, neg_smul, sub_eq_add_neg]
    split_ifs <;> simp
  · rintro it it' ⟨p1, v⟩ e b
    simp only [graupel_keygen.program.Tests.bits_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, b⟩
  rintro ⟨p1, v⟩ ⟨g, hv⟩
  exact spec_mono (v_list g.st0 (l := v.deref) (by simpa using hv) (by omega)) fun y ⟨g2, m, r⟩ =>
    ⟨go0 (g.later.trans g2.later) g2.st0 (by omega), m, r⟩
end Refine.GraupelKeygen.Program.Late
