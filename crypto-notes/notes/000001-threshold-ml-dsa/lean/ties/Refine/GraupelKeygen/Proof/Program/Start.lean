import Refine.GraupelKeygen.Proof.Program.Rows
import Refine.GraupelKeygen.Proof.Program.Gadgets
import Refine.GraupelKeygen.Proof.Program.Points
import Refine.GraupelKeygen.Proof.Program.Place
import Refine.GraupelKeygen.Proof.Program.Matrices
/-! # The start of the program -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
open Refine.MoulinUnaided.Prog.Pl (add_is mul_is div_is array_at)
variable {R : Prog.Run} {p p' p'' : program.Program} {n h c d d' : ℕ} {ls : List Line} {u : program.Wires}

theorem ThinIs.mono {t j} (a : ThinIs R p t j) (e : Later R p p') : ThinIs R p' t j :=
  ⟨a.sources.mono e, a.masks.mono e, a.inverses.mono e⟩
theorem Each.valid {v len} {Z : ℕ → ℕ → Val} (a : Each R p v n len Z) {w} (hw : w ∈ v) : Valid p w := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hw
  have := (a.2 k (a.1 ▸ hk)).valid
  rwa [getElem!_pos v k hk] at this
theorem AllRdy.later {v len} {Z : ℕ → ℕ → Val} (r : AllRdy p v) (a : Each R p v n len Z) (e : Later R p p') : AllRdy p' v :=
  fun w hw => (r w hw).mono (a.valid hw) e
theorem Inv.mono {s} (a : Inv R p n s) (e : Later R p p') : Inv R p' n s where
  round := a.round
  sets := a.sets
  maps := a.maps
  squares := a.squares.mono e
  products := ⟨a.products.1.mono e, a.products.2.mono e⟩
  thinning j hj := let ⟨t, x, y⟩ := a.thinning j hj; ⟨t, x, y.mono e⟩
  trit_twins := ⟨a.trit_twins.1.mono e, a.trit_twins.2.mono e⟩
  sk := a.sk.mono e
  okey := a.okey.mono e
  lockKey := a.lockKey.mono e
  candidates := ⟨a.candidates.1.mono e, a.candidates.2⟩
  start x := let ⟨b1, b2, b3, b4, b5⟩ := a.start x
    ⟨b1.mono a.sk.valid e, b2.mono a.okey.valid e, b3.mono a.lockKey.valid e, b4.later a.candidates.1 e, b5⟩
  pairs x := (a.pairs x).mono e
  trits x := (a.trits x).mono e
  cubes := a.cubes
  locks x := (a.locks x).mono e
  mirror x := (a.mirror x).mono e
  points x := (a.points x).mono e
  gram x := ⟨(a.gram x).1.mono e, (a.gram x).2.mono e⟩
  norm x := (a.norm x).mono e
  ranges := a.ranges.mono e
  good := a.good
  chosen := a.chosen
  ends := a.ends.mono e

theorem Go.then (g : Go R p p' ls [] h c d) (g' : Go R p' p'' ls [] h (c + d) d') : Go R p p'' ls [] h c (d + d') := by
  simpa using g.trans (ms' := []) (by simpa using g')
/-- The squares of the n sources a are squares other than 0. -/
abbrev Sound (V : ℕ → Fp) (n : ℕ) (a : ℕ → ℕ) : Prop := ∀ i < n, Sq (sq V (a i))
theorem squares_iff {V : ℕ → Fp} : Squares V ↔ (((((Sound V (2 * 61440) (fun i => free (0 + i)) ∧
    Sound V (2 * 15360) fun i => free (122880 + i)) ∧ Sound V (2 * 4800) fun i => free (153600 + i)) ∧
    Sound V 264 fun i => free (163200 + i)) ∧ Sound V 61440 fun i => twin (159360 + 61440 * 0 + i) 0) ∧
    Sound V 61440 fun i => twin (159360 + 61440 * 1 + i) 0) ∧ Sound V 61440 fun i => twin (159360 + 61440 * 2 + i) 0 := by
  refine ⟨fun a => ?_, fun ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, b1⟩, b2⟩, b3⟩ x hx => ?_⟩
  · refine ⟨⟨⟨⟨⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩, fun i hi => ?_⟩, fun i hi => ?_⟩, fun i hi => ?_⟩, fun i hi => ?_⟩
    iterate 4 exact a _ (.inr ⟨_, by omega, rfl⟩)
    iterate 3 exact a _ (.inl ⟨_, by omega, by omega, rfl⟩)
  · rcases hx with ⟨t, t1, t2, rfl⟩ | ⟨m, hm, rfl⟩
    · by_cases c1 : t < 220800
      · have := b1 (t - 159360) (by omega); beta_reduce at this; rwa [show 159360 + 61440 * 0 + (t - 159360) = t by omega] at this
      by_cases c2 : t < 282240
      · have := b2 (t - 220800) (by omega); beta_reduce at this; rwa [show 159360 + 61440 * 1 + (t - 220800) = t by omega] at this
      · have := b3 (t - 282240) (by omega); beta_reduce at this; rwa [show 159360 + 61440 * 2 + (t - 282240) = t by omega] at this
    · by_cases c1 : m < 122880
      · have := a1 m (by omega); beta_reduce at this; rwa [Nat.zero_add] at this
      by_cases c2 : m < 153600
      · have := a2 (m - 122880) (by omega); beta_reduce at this; rwa [show 122880 + (m - 122880) = m by omega] at this
      by_cases c3 : m < 163200
      · have := a3 (m - 153600) (by omega); beta_reduce at this; rwa [show 153600 + (m - 153600) = m by omega] at this
      · have := a4 (m - 163200) (by omega); beta_reduce at this; rwa [show 163200 + (m - 163200) = m by omega] at this

variable [graupel_keygen.Ext]
theorem half_sums_spec (s : St R p ls h c) {first : ℕ} (hu : At p u (2 * n) fun i => free (first + i))
    (hf : first + 2 * n ≤ 163464) (sound : Bool) (hc : c + (5 * n + 7) < 2 ^ 31) :
    graupel_keygen.program.half_sums p u sound ⦃ y => Go R p y.2.1 ls [] h c (5 * n + 7) ∧ Rdys y.2.1 y.1 ∧
      (y.2.2 = true ↔ sound = true ∧ Sound R.vals (2 * n) fun i => free (first + i)) ∧
      (Sound R.vals (2 * n) (fun i => free (first + i)) → Has R y.2.1 y.1 n (half R.vals first n)) ⦄ := by
  unfold graupel_keygen.program.half_sums
  refine spec_bind (bits_spec s hu (fun i hi => .inr ⟨_, by omega, rfl⟩) sound (by omega)) ?_
  rintro ⟨w, q, b⟩ ⟨g1, r1, -, hb, ⟨Z, hZ⟩, hs⟩
  dsimp only at g1 r1 hb hZ hs
  simp only [Std.uncurry_apply_pair]
  have s1 := g1.st0; have f1 := s1.good.toFormed; have len := hZ.len
  refine spec_bind (len_spec u) fun i hi => ?_
  rw [hu.len] at hi
  refine spec_bind (div_is (d := 2) rfl (by decide)) fun k hk => ?_
  have hk : k.val = n := by omega
  refine spec_bind (ones_spec f1 (by omega)) fun o ⟨o1, o2⟩ => ?_
  refine spec_bind (slice_spec f1 hZ.valid (by simp) (by omega)) fun w0 ⟨a0, _⟩ => ?_
  refine spec_bind (factor_one R q 0 n) fun e0 ⟨e0', _⟩ => ?_
  refine spec_bind (mul_is (n := 2 * n) (by simp [hk]) (by omega)) fun k2 hk2 => ?_
  refine spec_bind (slice_spec f1 hZ.valid (by omega) (by omega)) fun w1 ⟨a1, _⟩ => ?_
  refine spec_bind (factor_one R q 0 n) fun e1 ⟨e1', _⟩ => ?_
  refine spec_bind (fp_neg fp_one) fun m hm => ?_
  refine spec_bind (factor_number R q 0 n hm) fun e2 e2' => ?_
  step as ⟨l, hl⟩
  have e : l.val = [⟨w0, e0⟩, ⟨w1, e1⟩, ⟨o, e2⟩] := by simp [hl]
  have a0 : At q w0 n fun i => wireAt q w i := by simpa [hk] using a0
  have a1 : At q w1 n fun i => wireAt q w (n + i) := by simpa [hk, hk2, two_mul] using a1
  rw [hk, s1.unit] at o1
  refine spec_bind (lanes_spec s1.good (n := n) (m := 3) (by rw [e]; rfl) (by decide) (F := fun j _ => if j < 2 then 1 else -1)
    (Y := fun j => if j = 0 then Z else if j = 1 then fun i => Z (n + i) else fun _ => unit) (top := 0) (Nat.zero_le _)
    (fun j hj => ?_) (s1.room (by omega))) ?_
  · rw [e]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact ⟨a0.has fun i hi => hZ.den i (by omega), e0'⟩
    · exact ⟨a1.has fun i hi => hZ.den _ (by omega), e1'⟩
    · exact ⟨o1, e2'⟩
  rintro ⟨v, q2⟩ ⟨h1, h2, -, -, h3⟩
  refine spec.ret ⟨(g1.then (s1.quiet h1)).weaken (by omega), h3 (Nat.zero_le _) fun j hj => ?_, hb, fun all => h2.congr fun i hi => ?_⟩
  · rw [e]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact show Rdys q w0 from fun i hi => by rw [a0.len] at hi; rw [a0.wire i hi]; exact r1 i (by omega)
    · exact show Rdys q w1 from fun i hi => by rw [a1.len] at hi; rw [a1.wire i hi]; exact r1 _ (by omega)
    · exact o2
  · have z (j) (hj : j < 2 * n) : Z j = bit R.vals (free (first + j)) := (hZ.den j hj).symm.trans ((hs all).den j hj)
    simp only [sum_range_succ, range_zero, sum_empty, half]
    simp [z i (by omega), z (n + i) (by omega), Nat.add_assoc, sub_eq_add_neg]

theorem tests_new (s : St R p ls h c) (hu : At p u 264 fun i => free (163200 + i)) (sound : Bool) (hc : c + 531 < 2 ^ 31) :
    graupel_keygen.program.Tests.new p u sound ⦃ y => Go R p y.2.1 ls [] h c 531 ∧
      (y.2.2 = true ↔ sound = true ∧ Sound R.vals 264 fun i => free (163200 + i)) ∧
      y.1.pairs.val = [] ∧ y.1.ranges.lists.val = [] ∧ y.1.ends.lists.val = [] ∧
      (Sound R.vals 264 (fun i => free (163200 + i)) → Each R y.2.1 y.1.candidates.val 6 44 (bitOf R.vals) ∧
        AllRdy y.2.1 y.1.candidates.val ∧ ∀ w ∈ y.1.candidates.val, InRow w) ⦄ := by
  unfold graupel_keygen.program.Tests.new
  refine spec_bind (bits_spec s hu (fun i hi => .inr ⟨_, by omega, rfl⟩) sound (by omega)) ?_
  rintro ⟨w, q, b⟩ ⟨g1, r1, row, hb, ⟨Z, hZ⟩, hs⟩
  dsimp only at g1 r1 hb hZ hs row
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (runs_spec (n := 6) (len := 44) g1.st0.good.toFormed hZ
    (by unfold graupel_keygen.program.CANDIDATE_BITS; rfl) (by decide)) fun v ⟨v1, v2, v3⟩ => ?_
  simp only [gadgets.Comparisons.new, bind_tc_ok]
  refine spec.ret ⟨g1, hb, rfl, rfl, rfl, fun all => ⟨⟨v1.1, fun k hk => (v1.2 k hk).congr fun i hi => ?_⟩, v2 r1, v3 row⟩⟩
  beta_reduce
  rw [← hZ.den _ (by omega), (hs all).den _ (by omega), bitOf, Nat.add_assoc]

variable {pl : graupel_keygen.placement.Placement} (hp : PlacementIs pl)
include hp
theorem thinning_new (s : St R p ls h c) {j : Usize} (hj : j.val < 3) (sound : Bool) (hc : c + 2 ^ 18 < 2 ^ 31) :
    graupel_keygen.program.Thinning.new p pl j sound ⦃ y => Go R p y.2.1 ls [] h c (2 ^ 18) ∧
      (y.2.2 = true ↔ sound = true ∧ Sound R.vals 61440 fun i => twin (159360 + 61440 * j.val + i) 0) ∧
      (Sound R.vals 61440 (fun i => twin (159360 + 61440 * j.val + i) 0) → ThinIs R y.2.1 y.1 j.val) ⦄ := by
  have main : graupel_keygen.draws.places.MAIN.val = 61440 := by unfold graupel_keygen.draws.places.MAIN; rfl
  unfold graupel_keygen.program.Thinning.new
  refine spec_bind (mul_is (n := 61440 * j.val) (by rw [main]) (by omega)) fun i hi => ?_
  refine spec_bind (twins_spec hp s.good s.one main (st := 159360) (by unfold graupel_keygen.layout.BY_SIGNS; rfl) (by omega)
    (s.room (by omega))) ?_
  rintro ⟨t, q⟩ ⟨l1, a0, a1⟩
  dsimp only at l1 a0 a1
  simp only [Std.uncurry_apply_pair]
  rw [hi] at a0 a1
  have g1 := s.quiet l1.quiet
  refine spec_bind (array_at t (by decide)) ?_
  rintro _ rfl
  refine spec_bind (array_at t (by decide)) ?_
  rintro _ rfl
  refine spec_bind (array_at t (by decide)) ?_
  rintro _ rfl
  refine spec_bind (roots_spec g1.st0 a0 (fun i hi => .inl ⟨_, by omega, by omega, rfl⟩) sound (by omega)) ?_
  rintro ⟨k, q2, b⟩ ⟨g2, hk, hb⟩
  refine spec.ret ⟨(g1.then g2).weaken (by omega), hb, fun all => ⟨a0.mono g2.later, a1.mono g2.later, hk.1, fun i hi => ?_⟩⟩
  exact (hk.2 i hi).trans (if_pos (all i hi))
/-- Sources of signs from the free value number first on. -/
theorem sources_spec (s : St R p ls h c) {first count : Usize} {f : ℕ} (hf : first.val = f) (hn : count.val = n)
    (le : f + n ≤ 163464) (hc : c + (n + 1) < 2 ^ 31) :
    graupel_keygen.placement.Placement.impl.free pl p graupel_keygen.layout.SOURCES first count ⦃ y =>
      Go R p y.2 ls [] h c (n + 1) ∧ At y.2 y.1 n fun i => free (f + i) ⦄ :=
  spec_mono (free_spec hp s.good s.one hn (st := 0) (by unfold graupel_keygen.layout.SOURCES; rfl) (by omega) (s.room hc))
    fun _ ⟨l, a⟩ => ⟨s.quiet l.quiet, by simpa [hf] using a⟩

omit hp in
theorem new_spec {pl} (h : PlacementIs pl) (s : St R p [] 0 (2 ^ 24)) :
    graupel_keygen.program.Secrets.new p pl ⦃ y => if Squares R.vals then
      ∃ x, y.1 = .Ok x ∧ Go R p y.2 [] [] 0 (2 ^ 24) (2 ^ 24) ∧ Inv R y.2 4 x else y.1 = .Err .OpenedValue ⦄ := by
  have main : graupel_keygen.draws.places.MAIN.val = 61440 := by unfold graupel_keygen.draws.places.MAIN; rfl
  have opening : graupel_keygen.draws.places.OPENING.val = 15360 := by unfold graupel_keygen.draws.places.OPENING; rfl
  have keys : graupel_keygen.draws.places.LOCK_KEYS.val = 5 := by unfold graupel_keygen.draws.places.LOCK_KEYS; rfl
  have key : graupel_keygen.draws.places.LOCK_KEY.val = 960 := by unfold graupel_keygen.draws.places.LOCK_KEY; rfl
  have gamma : graupel_keygen.draws.places.GAMMA.val = 128 := by unfold graupel_keygen.draws.places.GAMMA; rfl
  have cands : graupel_keygen.program.CANDIDATES.val = 6 := by unfold graupel_keygen.program.CANDIDATES; rfl
  have bits : graupel_keygen.program.CANDIDATE_BITS.val = 44 := by unfold graupel_keygen.program.CANDIDATE_BITS; rfl
  have polys : graupel_keygen.program.POLYNOMIALS.val = 11 := by unfold graupel_keygen.program.POLYNOMIALS; rfl
  have points : graupel_keygen.slots.POINTS.val = 119 := by unfold graupel_keygen.slots.POINTS; rfl
  have row : graupel_keygen.slots.ROW.val = 256 := by unfold graupel_keygen.slots.ROW; rfl
  have two : (2#usize).val = 2 := rfl
  unfold graupel_keygen.program.Secrets.new
  refine spec_bind (mul_is (n := 4800) (by rw [keys, key]) (by norm_num)) fun locks hl => ?_
  refine spec_bind (mul_is (n := 2 * 61440) (by rw [two, main]) (by norm_num)) fun i hi => ?_
  refine spec_bind (sources_spec h s (f := 0) rfl hi (by norm_num) (by norm_num)) ?_
  rintro ⟨u1, p1⟩ ⟨g1, a1⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (half_sums_spec g1.st0 a1 (by norm_num) true (by norm_num)) ?_
  rintro ⟨sk, p2, b1⟩ ⟨g2, r1, c1, x1⟩
  simp only [Std.uncurry_apply_pair]
  replace g2 := g1.then g2
  refine spec_bind (mul_is (n := 122880) (by rw [two, main]) (by norm_num)) fun i1 hi1 => ?_
  refine spec_bind (mul_is (n := 2 * 15360) (by rw [two, opening]) (by norm_num)) fun i2 hi2 => ?_
  refine spec_bind (sources_spec h g2.st0 hi1 hi2 (by norm_num) (by norm_num)) ?_
  rintro ⟨u2, p3⟩ ⟨g3, a2⟩
  simp only [Std.uncurry_apply_pair]
  have l3 := g3.later
  replace g3 := g2.then g3
  refine spec_bind (half_sums_spec g3.st0 a2 (by norm_num) b1 (by norm_num)) ?_
  rintro ⟨ok', p4, b2⟩ ⟨g4, r2, c2, x2⟩
  simp only [Std.uncurry_apply_pair]
  have l4 := g4.later
  replace g4 := g3.then g4
  refine spec_bind (add_is (n := 76800) (by rw [main, opening]) (by norm_num)) fun i3 hi3 => ?_
  refine spec_bind (mul_is (n := 153600) (by rw [two, hi3]) (by norm_num)) fun i4 hi4 => ?_
  refine spec_bind (mul_is (n := 2 * 4800) (by rw [two, hl]) (by norm_num)) fun i5 hi5 => ?_
  refine spec_bind (sources_spec h g4.st0 hi4 hi5 (by norm_num) (by norm_num)) ?_
  rintro ⟨u3, p5⟩ ⟨g5, a3⟩
  simp only [Std.uncurry_apply_pair]
  have l5 := g5.later
  replace g5 := g4.then g5
  refine spec_bind (half_sums_spec g5.st0 a3 (by norm_num) b2 (by norm_num)) ?_
  rintro ⟨lk, p6, b3⟩ ⟨g6, r3, c3, x3⟩
  simp only [Std.uncurry_apply_pair]
  have l6 := g6.later
  replace g6 := g5.then g6
  refine spec_bind (add_is (n := 76800) (by rw [main, opening]) (by norm_num)) fun i6 hi6 => ?_
  refine spec_bind (add_is (n := 81600) (by rw [hi6, hl]) (by norm_num)) fun i7 hi7 => ?_
  refine spec_bind (mul_is (n := 163200) (by rw [two, hi7]) (by norm_num)) fun i8 hi8 => ?_
  refine spec_bind (mul_is (n := 264) (by rw [cands, bits]) (by norm_num)) fun i9 hi9 => ?_
  refine spec_bind (sources_spec h g6.st0 hi8 hi9 (by norm_num) (by norm_num)) ?_
  rintro ⟨u4, p7⟩ ⟨g7, a4⟩
  simp only [Std.uncurry_apply_pair]
  have l7 := g7.later
  replace g7 := g6.then g7
  refine spec_bind (tests_new g7.st0 a4 b3 (by norm_num)) ?_
  rintro ⟨tests, p8, b4⟩ ⟨g8, c4, e1, e2, e3, x4⟩
  simp only [Std.uncurry_apply_pair]
  have l8 := g8.later
  replace g8 := g7.then g8
  refine spec_bind (thinning_new h g8.st0 (j := 0#usize) (by decide) b4 (by norm_num)) ?_
  rintro ⟨t0, p9, b5⟩ ⟨g9, c5, x5⟩
  simp only [Std.uncurry_apply_pair]
  have l9 := g9.later
  replace g9 := g8.then g9
  refine spec_bind (thinning_new h g9.st0 (j := 1#usize) (by decide) b5 (by norm_num)) ?_
  rintro ⟨t1, p10, b6⟩ ⟨g10, c6, x6⟩
  simp only [Std.uncurry_apply_pair]
  have l10 := g10.later
  replace g10 := g9.then g10
  refine spec_bind (thinning_new h g10.st0 (j := 2#usize) (by decide) b6 (by norm_num)) ?_
  rintro ⟨t2, p11, b7⟩ ⟨g11, c7, x7⟩
  simp only [Std.uncurry_apply_pair]
  have l11 := g11.later
  replace g11 := g10.then g11
  have all : b7 = true ↔ Squares R.vals := by
    rw [squares_iff]
    exact c7.trans (and_congr_left' (c6.trans (and_congr_left' (c5.trans (and_congr_left' (c4.trans (and_congr_left'
      (c3.trans (and_congr_left' (c2.trans (and_congr_left' (c1.trans (and_iff_right rfl)))))))))))))
  rw [formed_spec, bind_tc_ok]
  by_cases sqs : Squares R.vals
  swap
  · rw [if_neg (mt all.1 sqs)]
    refine spec_bind (branch_err error.Abort.OpenedValue) ?_
    rintro _ rfl
    exact spec_bind (residual_err _) fun _ e => spec.ret (by rw [if_neg sqs]; exact e)
  rw [if_pos (all.2 sqs)]
  refine spec_bind (branch_ok ()) ?_
  rintro _ rfl
  obtain ⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩ := squares_iff.1 sqs
  dsimp only
  unfold graupel_keygen.program.LOCK_PRODUCTS
  refine spec_bind (mul_is (n := 30464) (by rw [points, row]) (by norm_num)) fun i10 hi10 => ?_
  refine spec_bind (mul_is (n := 152320) (by rw [keys, hi10]) (by norm_num)) fun i11 hi11 => ?_
  refine spec_bind (mul_is (n := 1408) (by rw [polys, gamma]) (by norm_num)) fun i12 hi12 => ?_
  refine spec_bind (add_is (n := 153728) (by rw [hi11, hi12]) (by norm_num)) fun count hcount => ?_
  rw [rows_spec, bind_tc_ok]
  refine spec_bind maps_spec fun m hm => ?_
  refine spec_bind (free_spec h g11.st0.good g11.st0.one (n := 183945) (st := 163464) (first := 0#usize)
    (by unfold graupel_keygen.layout.SQUARE_MASKS; rfl) (by unfold graupel_keygen.layout.SQUARES; rfl) (by decide)
    (g11.st0.room (by norm_num))) ?_
  rintro ⟨w, p12⟩ ⟨k12, a12⟩
  simp only [Std.uncurry_apply_pair, gadgets.Masks.new, bind_tc_ok]
  have l12 := k12.later
  have g12 := g11.then (g11.st0.quiet k12.quiet)
  refine spec_bind (twins_spec h g12.st0.good g12.st0.one (st := 0) (first := 0#usize) hcount
    (by unfold graupel_keygen.layout.PRODUCTS; rfl) (by decide) (g12.st0.room (by norm_num))) ?_
  rintro ⟨pr, p13⟩ ⟨k13, a13, a13'⟩
  simp only [Std.uncurry_apply_pair]
  have l13 := k13.later
  have g13 := g12.then (g12.st0.quiet k13.quiet)
  refine spec_bind (twins_spec h g13.st0.good g13.st0.one (n := 5632) (st := 153728) (first := 0#usize)
    (by unfold graupel_keygen.layout.TRIT_TWINS; rfl) (by unfold graupel_keygen.layout.TRITS; rfl) (by decide)
    (g13.st0.room (by norm_num))) ?_
  rintro ⟨tw, p14⟩ ⟨k14, a14, a14'⟩
  have l14 := k14.later
  have g14 := g13.then (g13.st0.quiet k14.quiet)
  have m11 := l12.trans (l13.trans l14)
  have m10 := l11.trans m11; have m9 := l10.trans m10; have m8 := l9.trans m9
  have m6 := l7.trans (l8.trans m8); have m4 := l5.trans (l6.trans m6); have m2 := l3.trans (l4.trans m4)
  obtain ⟨y1, y2, y3⟩ := x4 q4
  refine spec.ret ?_
  rw [if_pos sqs]
  refine ⟨_, rfl, g14.weaken (by norm_num), {
    round := rfl, sets := h.sets, maps := hm
    squares := ⟨(a12.mono (l13.trans l14)).congr fun i _ => rfl, rfl⟩
    products := ⟨(a13.mono l14).congr fun i _ => by simp, (a13'.mono l14).congr fun i _ => by simp⟩
    thinning := fun j hj => ?_
    trit_twins := ⟨a14.congr fun i _ => rfl, a14'.congr fun i _ => rfl⟩
    sk := (x1 q1).mono m2, okey := (x2 q2).mono m4, lockKey := (x3 q3).mono m6
    candidates := ⟨y1.mono m8, y3⟩
    start := fun _ => ⟨r1.mono (x1 q1).valid m2, r2.mono (x2 q2).valid m4, r3.mono (x3 q3).valid m6, y2.later y1 m8, rfl, e1⟩
    pairs := nofun, trits := by omega, cubes := nofun, locks := nofun, mirror := nofun, points := nofun
    gram := by omega, norm := by omega
    ranges := by unfold CmpsAre; rw [if_pos (by decide)]; exact e2 ▸ .nil
    good := nofun, chosen := by omega
    ends := by unfold CmpsAre; rw [if_pos (by decide)]; exact e3 ▸ .nil }⟩
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  exacts [⟨t0, rfl, (x5 q5).mono m9⟩, ⟨t1, rfl, (x6 q6).mono m10⟩, ⟨t2, rfl, (x7 q7).mono m11⟩]
end Refine.GraupelKeygen.Program
