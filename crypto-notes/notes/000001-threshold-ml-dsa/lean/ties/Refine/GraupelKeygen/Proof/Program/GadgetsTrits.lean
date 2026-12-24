import Refine.GraupelKeygen.Proof.Program.GadgetsBase
import Refine.MoulinUnaided.Proof.Program.Trits
/-! # Trits and the key of FIPS 204's distribution -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
variable {R : Prog.Run} {p p' p'' : program.Program} {ls ms ms' : List Line} {l : Line} {h c d d' n : ℕ}
  {u v r r' : program.Wires} {X Y : ℕ → Val} {a b : ℕ → ℕ}
variable {m : gadgets.Masks} {used : ℕ} {C : gadgets.Comparisons} {xs : List (List (Val × Val))} {rdy : Prop} {t : gadgets.Trits}
open Gad
variable [graupel_keygen.Ext]
theorem fips_key_spec (g : Good R p) (a : Has R p u 5632 (trit R.vals)) (rdy : Rdys p u) (room : Room p (2 ^ 12)) :
    gadgets.fips_key p u ⦃ y => Quiet R p y.2 (2 ^ 12) ∧ Rdys y.2 y.1 ∧ Has R y.2 y.1 2816 (signing R.vals) ⦄ := by
  unfold gadgets.fips_key
  simp only [Second.len_l, Second.len_k, bind_tc_ok]
  step as ⟨n, hn⟩
  refine spec_bind (h_slice g.toFormed a (by simp) (by scalar_tac)) fun u ⟨hu, ru⟩ => ?_
  step as ⟨m, hm⟩
  refine spec_bind (h_slice g.toFormed a (by scalar_tac) (by scalar_tac)) fun v ⟨hv, rv⟩ => ?_
  refine spec_bind (fp_from_i64 _) fun f hf => ?_
  have en : n.val = 2816 := by scalar_tac
  rw [show n.val - (0#usize : Usize).val = 2816 by scalar_tac] at hu
  rw [show m.val - n.val = 2816 by scalar_tac, en] at hv
  replace hf : Word f (3 : Fp) := hf.congr (by simp)
  refine spec_mono (combine_spec g hu hv fp_one hf (room_le room (by norm_num))) fun y ⟨q, b, r⟩ =>
    ⟨quiet_le q (by norm_num), r (ru rdy) (rv rdy), b.congr fun i hi => ?_⟩
  rw [one_smul, show (0#usize : Usize).val + i = i from Nat.zero_add i, signing]
theorem TritsAre.squares_has (s : St R p ls h c) (a : TritsAre R p t) :
    Has R p t.squares 5632 (value R.vals .trits) ∧ Rdys p t.squares :=
  s.base a.squares fun i hi => (meets_trit (by omega) (by omega)).lt.le
theorem twin_base (s : St R p ls h c) {side : ℕ} (hs : side < 2) (hu : At p u 5632 fun i => twin (153728 + i) side) :
    Has R p u 5632 (fun i => cell (twin (153728 + i) side)) ∧ Rdys p u :=
  s.base hu fun i hi => by have := twin_lt (t := 153728 + i) (by omega) hs; unfold Layout.one; omega
variable (s : St R p ls h c)
include s
theorem trits_new (hp : ls ++ [.trits] <+: order) (hu : At p u 5632 fun i => twin (153728 + i) 1)
    (hv : At p v 5632 fun i => twin (153728 + i) 0) (hc : c + 2 ^ 16 < 2 ^ 31) :
    gadgets.Trits.new p u v ⦃ y => Go R p y.2 ls [.trits] h c (2 ^ 16) ∧ TritsAre R y.2 y.1 ⦄ := by
  unfold gadgets.Trits.new
  refine spec_bind (products_of_spec s.good s.layout hu hu
    (joined_of fun i hi => meets_trit (t := 153728 + i) (by omega) (by omega)).1 (s.room (by omega))) ?_
  rintro ⟨sq, p1⟩ ⟨q1, hsq, lt⟩
  have g1 := s.quiet q1
  obtain ⟨hs, rs⟩ := g1.st0.base hsq fun i hi => (meets_trit (t := 153728 + i) (by omega) (by omega)).lt.le
  refine spec_bind (masked_line g1.st0 hp (l := .trits) hs rs (hv.mono g1.later) (fun _ _ => rfl) (by simp only [Line.len]; omega)) ?_
  rintro ⟨o, p2⟩ ⟨g2, o1, o2⟩
  have l2 := g1.later.trans g2.later
  simp only [Line.len] at g2
  refine spec_bind (products_of_spec g2.st.good g2.st.layout (hu.mono l2) (hv.mono l2)
    (joined_of fun i hi => meets_twin (t := 153728 + i) (by omega)).2 (g2.st.room (by omega))) ?_
  rintro ⟨pr, p3⟩ ⟨q3, hpr, -⟩
  have g3 := g2.st.quiet q3
  have l3 := l2.trans g3.later
  have cnt : p3.count.val = Line.trits.start + 5632 := by
    rw [g3.st0.count, start_eq hp]; simp [total, Line.len, Nat.add_assoc]
  have small := g3.st0.good.toFormed.count_lt
  dsimp only at o1 o2 small
  refine spec_bind (factor_opened R p3 (m := p3.count.val) (len := 5632) fp_one ⟨by omega, by omega, fun _ => by rw [o2]; omega⟩)
    fun f hf => ?_
  refine spec_bind (factor_one R p3 p3.count.val 5632) fun f1 ⟨hf1, _⟩ => ?_
  step as ⟨sl, hsl⟩
  refine spec_bind (lanes_spec g3.st0.good (m := 2) (n := 5632) (top := p3.count.val)
    (F := fun j i => if j = 0 then told R.vals .trits i else 1)
    (Y := fun j i => if j = 0 then cell (twin (153728 + i) 1) else cell (prod (twin (153728 + i) 0) (twin (153728 + i) 1)))
    (by simp [hsl]) (by decide) le_rfl (fun j hj => ?_) (g3.st0.room (by omega))) ?_
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp only [hsl]
    · refine ⟨(twin_base g3.st0 (by decide) (hu.mono l3)).1, hf.1, fun i hi => ?_⟩
      refine (hf.2 i hi).trans ?_
      show 1 * R.vals _ = told _ _ _
      rw [o1, o2, one_mul, one_mul, told]
    · exact ⟨(g3.st0.base hpr fun i hi => (meets_twin (t := 153728 + i) (by omega)).lt.le).1, hf1⟩
  rintro ⟨cu, p4⟩ ⟨q4, hcu, -⟩
  have g4 := g3.st0.quiet q4
  have l := (g2.later.trans g3.later).trans g4.later
  exact spec.ret ⟨goOf (l3.trans g4.later) g4.st0 (by omega), hu.mono (l3.trans g4.later), hsq.mono l,
    hcu.congr fun i _ => by simp [sum_range_succ, cube]⟩
theorem trits_open (hp : ls ++ [.cubes] <+: order) (a : TritsAre R p t) (rdy : Rdys p t.cubes) (hc : c + 2 ^ 13 < 2 ^ 31) :
    gadgets.Trits.open t p ⦃ y => Go R p y.2 ls [.cubes] h c (2 ^ 13) ∧ TritsAre R y.2 y.1 ∧
      y.1.opened.first.val = Line.cubes.start ⦄ := by
  unfold gadgets.Trits.open
  refine spec_bind (show_line s hp (l := .cubes) (fun _ => rfl) a.cubes rdy (by simp only [Line.len]; omega)) ?_
  rintro ⟨o, p1⟩ ⟨g, o1, -⟩
  have := a.mono g.later
  exact spec.ret ⟨g.weaken (by simp [Line.len]), ⟨this.a, this.squares, this.cubes⟩, o1⟩
theorem trits_spec (a : TritsAre R p t) (e : t.opened.first.val = Line.cubes.start)
    (back : Line.cubes.start + 5632 ≤ shown.length + h) (hc : c + 2 ^ 15 < 2 ^ 31) :
    gadgets.Trits.trits t p ⦃ y => if ∀ i < 5632, (∃ z, z ^ 3 = told R.vals .cubes i) ∧ told R.vals .cubes i ≠ 0 then
      ∃ w, y.1 = .Ok w ∧ Go R p y.2 ls [] h c (2 ^ 15) ∧ Has R y.2 w 5632 (trit R.vals) ∧ Rdys y.2 w
      else y.1 = .Err .OpenedValue ⦄ := by
  unfold gadgets.Trits.trits
  refine spec_bind (fp_from_i64 _) fun f hf => ?_
  simp only [cubes_eq, bind_tc_ok]
  replace hf : Word f (7 : Fp) := hf.congr (by simp)
  refine spec_bind (fp_pow hf _) fun w hw => ?_
  rw [show (5492190085120#u64 : U64).val = 5492190085120 from rfl, omega_eq] at hw
  refine spec_bind (fp_mul hw hw) fun f1 hf1 => spec_bind (fp_sub hw hf1) fun f2 hf2 => spec_bind (Prog.fp_inv hf2) fun sc hsc => ?_
  refine spec_bind (len_spec _) fun n hn => ?_
  rw [a.a.len] at hn
  refine spec_bind (trits_loop_spec s.good.toFormed (y := told R.vals .cubes) (by omega) fun i hi =>
    ⟨by rw [e, s.heard]; omega, by rw [e]; rfl⟩) ?_
  rintro ⟨u, v, all⟩ ⟨hu, hv, hall⟩
  rw [hn] at hu hv hall
  have iff : all = true ↔ ∀ i < 5632, (∃ z, z ^ 3 = told R.vals .cubes i) ∧ told R.vals .cubes i ≠ 0 := by
    rw [hall]; simp only [cube_iff]
  refine spec_bind (formed_is all) ?_
  rintro _ rfl
  by_cases ok : ∀ i < 5632, (∃ z, z ^ 3 = told R.vals .cubes i) ∧ told R.vals .cubes i ≠ 0
  · have one := hall.1 (iff.2 ok)
    obtain rfl := iff.2 ok
    simp only [if_pos ok]
    refine spec_bind (branch_ok ()) ?_
    rintro _ rfl
    refine spec_bind (store_spec s.good (s := u.deref) (by simpa using hu) (s.room (by omega))) ?_
    rintro ⟨k1, p1⟩ ⟨q1, h1⟩
    have g1 := s.quiet q1
    refine spec_bind (store_spec q1.good (s := v.deref) (by simpa using hv) (g1.st0.room (by omega))) ?_
    rintro ⟨k2, p2⟩ ⟨q2, h2⟩
    have g2 := g1.st0.quiet q2
    have l := g1.later.trans g2.later
    refine spec_bind (factor_stored R 0 hsc (h1.mono g2.later)) fun f3 hf3 => spec_bind (fp_neg hsc) fun f4 hf4 => ?_
    refine spec_bind (factor_stored R 0 hf4 h2) fun f5 hf5 => ?_
    step as ⟨sl, hsl⟩
    have names := twin_base g2.st0 (by decide) (a.a.mono l)
    have sqs := (a.mono l).squares_has g2.st0
    have ez : ∀ i < 5632, told R.vals .cubes i ^ 1830730028373 = (MoulinUnaided.Box.cubeRoot (told R.vals .cubes i))⁻¹ :=
      fun i hi => root_inv (one i hi)
    generalize hz : (fun i => told R.vals .cubes i ^ 1830730028373) = z at hf3
    have hz' (i) : told R.vals .cubes i ^ 1830730028373 = z i := congrFun hz i
    simp only [hz'] at hf3 hf5 ez
    generalize ha' : (MoulinUnaided.Box.unity - MoulinUnaided.Box.unity * MoulinUnaided.Box.unity)⁻¹ = a' at hf3 hf5
    refine spec_bind (lanes_spec g2.st0.good (m := 2) (n := 5632) (top := 0)
      (F := fun j i => if j = 0 then a' * z i else -a' * (z i * z i))
      (Y := fun j i => if j = 0 then cell (twin (153728 + i) 1) else value R.vals .trits i)
      (by simp [hsl]) (by decide) (Nat.zero_le _) (fun j hj => ?_) (g2.st0.room (by omega))) ?_
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp only [hsl, ↓reduceIte, one_ne_zero]
      · exact ⟨names.1, hf3⟩
      · exact ⟨sqs.1, hf5⟩
    rintro ⟨w1, p3⟩ ⟨q3, hw1, -, -, r⟩
    have g3 := g2.st0.quiet q3
    refine spec.ret ⟨w1, rfl, goOf0 (l.trans g3.later) g3.st0 (by omega), hw1.congr fun i hi => ?_, r (Nat.zero_le _) fun j hj => ?_⟩
    · simp only [sum_range_succ, range_zero, sum_empty, zero_add, if_true, one_ne_zero, if_false, ez i hi, trit, value, pow_two, ha',
        smul_sub, smul_smul, neg_mul, neg_smul]
      rw [sub_eq_add_neg]
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp only [hsl]
      · exact names.2
      · exact sqs.2
  · obtain rfl : all = false := by simpa using mt iff.1 ok
    simp only [if_neg ok]
    refine spec_bind (branch_err error.Abort.OpenedValue) ?_
    rintro _ rfl
    exact spec_bind (residual_err _) fun _ e => spec.ret e
end Refine.GraupelKeygen.Program
