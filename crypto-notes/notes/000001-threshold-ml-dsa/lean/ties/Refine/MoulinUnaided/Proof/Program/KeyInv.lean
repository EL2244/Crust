import Refine.MoulinUnaided.Proof.Program.KeySteps
import Refine.MoulinUnaided.Proof.Program.Follow
import Refine.MoulinUnaided.Proof.Append
/-! # src/keygen/program.rs: the state between rounds, its start and its end -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
open keygen.program
variable {V : View} {R : Run} {p p' : program.Program} {n c : ℕ} {y : KeygenProgram}

/-- The masks of squares that the rounds before n take. -/
def usedBy (n : ℕ) : ℕ := [0, 132, 258, 318, 475, 487, 493, 493, 493, 577, 617, 637, 645].getD (n - 4) 649
/-- What does not change from round to round. -/
structure Fixed (V : View) (R : Run) (y : KeygenProgram) (p : program.Program) : Prop where
  params : ∃ size, ParamsAre y.params size
  caps : ∀ i : Fin 2, y.params.caps.val[i.val]!.val = V.cap i
  dealt : Names V p y.dealt 5895 fun i => V.k.base (.inl (spotAt (.ofNat _ i)))
  sums : Names V p y.sum_masks 6 fun l => V.k.base (.inr (.ofNat _ l))
  sources : Names V p y.trit_sources.val[0]! 5632 fun i => .source (tritAt i)
  twMasks : Names V p y.trit_sources.val[1]! 5632 fun i => .mask (.tw (tritAt i))
  quotient : Means V R p y.quotient_masks 1536 (quotient V) ∧ Rdys p y.quotient_masks
  left : Names V p y.gram_masks.val[0]! 1408 fun t => .mask (.left (gmTwin t))
  right : Names V p y.gram_masks.val[1]! 1408 fun t => .mask (.right (gmTwin t))
  cands : CandsAre V R p y.test.candidates.val 6
/-- What the steps on the key have left before round n. -/
structure KeyPart (V : View) (R : Run) (n : ℕ) (y : KeygenProgram) (p : program.Program) : Prop where
  trits : 5 ≤ n → TritsAre V R p y.trits
  cubes : 6 ≤ n → y.trits.opened.first.val = next V (before V 5)
  s : 7 ≤ n → (Means V R p y.s 2816 (MoulinUnaided.Layout.whole V.s) ∧ Rdys p y.s) ∧ Means V R p y.gram_products 1408 (gmProd V)
  vector : 8 ≤ n → (Means V R p y.key_vector 2946 V.v.at ∧ Rdys p y.key_vector) ∧
    (Means V R p y.unscaled 128 (fun i => V.gm (.ofNat _ i)) ∧ Rdys p y.unscaled) ∧
    Means V R p y.squares 127 fun i => V.square (.gram (.ofNat _ i))
/-- What the key test has left before round n. -/
structure TestPart (V : View) (R : Run) (n : ℕ) (t : KeyTest) (p : program.Program) : Prop where
  noPairs : n ≤ 4 → t.pairs.val = []
  pairs : 5 ≤ n → PairsAre V R p t.pairs.val 6
  noRanges : n ≤ 5 → t.ranges.lists.val = []
  ranges : 6 ≤ n → CmpsAre V R p t.ranges keyRanges (min (n - 5) 5) False
  inRange : 11 ≤ n → t.in_range.first.val = next V (before V 10)
  chosen : 12 ≤ n → (∀ i : Fin 2, t.chosen.val[i.val]!.val = (V.goods.getD i 0).val) ∧ t.masked.first.val = next V (before V 11)
  noTests : n ≤ 12 → t.tests.lists.val = []
  tests : 13 ≤ n → CmpsAre V R p t.tests keyCaps (min (n - 12) 5) False
structure KeyInv (V : View) (R : Run) (n : ℕ) (y : KeygenProgram) (p : program.Program) : Prop where
  round : y.round.val + 4 = n
  fixed : Fixed V R y p
  key : KeyPart V R n y p
  test : TestPart V R n y.test p
  sets : AllCarried V y.sets.val (before V n)
  masks : MasksAt V p y.masks 649 30984 (usedBy n)
  shift : 18 ≤ n → y.shift.first.val = next V (before V 17)
theorem Fixed.mono (a : Fixed V R y p) (l : Later R p p') : Fixed V R y p' :=
  ⟨a.params, a.caps, a.dealt.mono l, a.sums.mono l, a.sources.mono l, a.twMasks.mono l,
    ⟨a.quotient.1.mono l, a.quotient.2.mono a.quotient.1.valid l⟩, a.left.mono l, a.right.mono l, a.cands.mono l⟩
theorem KeyPart.mono (a : KeyPart V R n y p) (l : Later R p p') : KeyPart V R n y p' :=
  ⟨fun h => (a.trits h).mono l, a.cubes, fun h => let ⟨⟨x, r⟩, z⟩ := a.s h; ⟨⟨x.mono l, r.mono x.valid l⟩, z.mono l⟩,
    fun h => let ⟨⟨x, r⟩, ⟨x', r'⟩, z⟩ := a.vector h; ⟨⟨x.mono l, r.mono x.valid l⟩, ⟨x'.mono l, r'.mono x'.valid l⟩, z.mono l⟩⟩
theorem TestPart.mono {t} (a : TestPart V R n t p) (l : Later R p p') : TestPart V R n t p' :=
  ⟨a.noPairs, fun h => (a.pairs h).mono l, a.noRanges, fun h => (a.ranges h).mono l, a.inRange, a.chosen, a.noTests,
    fun h => (a.tests h).mono l⟩
theorem KeyInv.mono (a : KeyInv V R n y p) (l : Later R p p') : KeyInv V R n y p' :=
  ⟨a.round, a.fixed.mono l, a.key.mono l, a.test.mono l, a.sets, a.masks.mono l, a.shift⟩
theorem squares_iff (hk : V.k = .keygen) : V.Squares ↔ (∀ i < 30720, Sq (V.sq (.qm (.ofNat _ (i / 20)) (.ofNat _ i)))) ∧
    ∀ x : Fin 6, ∀ j < 44, Sq (V.sq (.bit (cand x) (.ofNat _ (j / 2)) (.ofNat _ j))) := by
  refine ⟨fun a => ⟨fun _ _ => a _ hk, fun _ _ _ => a _ hk⟩, fun ⟨a, b⟩ s hs => ?_⟩
  rcases s with ⟨i, j⟩ | ⟨⟨t, j⟩ | ⟨t, c⟩ | c, i, e⟩ | ⟨t, j⟩ | ⟨t, g, j⟩ | ⟨t, g, j⟩ | ⟨t, g⟩
  · have := a (20 * i + j) (by omega)
    rwa [Ord.ofNat_eq i (by omega), Ord.ofNat_eq j (by omega)] at this
  rotate_left 2
  · have hi : i.val < 22 := i.2
    have := b c (2 * i + e) (by omega)
    rwa [Ord.ofNat_eq (n := 22) i (by omega), Ord.ofNat_eq e (by omega)] at this
  all_goals simp [Sign.Uses, NumId.Uses, Cand.Uses, Kind.Block, hk] at hs
/-- The labels at the head of round m have returned before a later round n. -/
theorem back_of (T : Told V R) {m k : ℕ} (s : St V R p (before V n) (before V n).length c) (hn : n ≤ V.k.last + 1) (hm : 4 ≤ m)
    (lt : m < n) {f : ℕ → Lab} (e : ∀ i < k, (round V m)[i]? = some (f i)) : Back V R p (next V (before V m)) k f := fun i hi => by
  obtain ⟨t, ht⟩ := before_prefix (V := V) (show m + 1 ≤ n from lt)
  have at' : (before V n)[(before V m).length + i]? = some (f i) := by
    rw [← ht, before_succ hm, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.1 (e i hi)).1, e i hi]
  simpa only [next, Nat.add_assoc] using s.value T (before_prefix hn) at' (List.getElem?_eq_some_iff.1 at').1
theorem round_make (hk : V.k = .keygen) (n : ℕ) : round V n = keygenRound n := by unfold round; rw [hk]

variable [Ext] (T : Told V R) (hk : V.k = .keygen)
include T hk
theorem new_inv {pl params} (hl : PlacementIs V.k pl) (hr : RowIs params V.r) (s : St V R p [] 0 (2 ^ 27)) :
    KeygenProgram.new p pl params ⦃ y => match y.1 with
      | .Err e => e = .OpenedValue ∧ ¬ V.Squares
      | .Ok s => V.Squares ∧ St V R y.2 [] 0 (2 ^ 26 * 4) ∧ KeyInv V R 4 s y.2 ∧ y.2.layout = p.layout ⦄ := by
  obtain ⟨size, hs, -, -, c0, c1⟩ := hr
  obtain ⟨key, caps, -⟩ := key_params hs
  unfold KeygenProgram.new
  simp only [moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq, key, bind_tc_ok]
  rw [if_neg (by simp [read_discriminant, moulin_core.params.KeyDist.read_discriminant])]
  simp only [bind_assoc_eq]
  refine spec_bind (trit_sources_spec T.valid hl s.good s.oneAt hk (s.room (by norm_num))) ?_
  rintro ⟨ts, p1⟩ ⟨q1, t0, t1⟩
  have g1 := s.quiet q1.quiet
  refine spec_bind (spec.ret rfl) ?_
  rintro _ rfl
  refine spec_bind (quotient_bits_spec T.valid hl g1.st0.good g1.st0.oneAt hk (g1.st0.room (by norm_num))) ?_
  rintro ⟨qs, p2⟩ ⟨q2, hqs⟩
  have g2 := g1.st0.quiet q2.quiet
  refine spec_bind (bits_spec T g2.st0 hqs true (by norm_num)) ?_
  rintro ⟨qb, p3, b1⟩ ⟨g3, rqb, -, i1, hqb⟩
  refine spec_bind (test_new T g3.st0 hl hk b1 (by norm_num)) ?_
  rintro ⟨kt, p4, b2⟩ ⟨g4, i2, cands, n1, n2, n3⟩
  dsimp only at i1 i2 cands
  have iff : b2 = true ↔ V.Squares := by rw [i2, i1, squares_iff hk]; simp
  refine spec_bind (formed_is b2) ?_
  rintro _ rfl
  cases b2
  · refine spec_bind (branch_err error.Abort.OpenedValue) ?_
    rintro _ rfl
    refine spec_bind (residual_err _) ?_
    rintro _ rfl
    exact spec.ret ⟨rfl, mt iff.2 (by simp)⟩
  refine spec_bind (branch_ok ()) ?_
  rintro _ rfl
  simp only [rows_spec hl, bind_tc_ok]
  refine spec_bind (dealt_masks_spec T.valid hl g4.st0.good g4.st0.oneAt hk (g4.st0.room (by norm_num))) ?_
  rintro ⟨dm, p5⟩ ⟨q5, hdm⟩
  have g5 := g4.st0.quiet q5.quiet
  refine spec_bind (sum_masks_spec T.valid hl g5.st0.good g5.st0.oneAt (.inl hk) (g5.st0.room (by norm_num))) ?_
  rintro ⟨sm, p6⟩ ⟨q6, hsm⟩
  have g6 := g5.st0.quiet q6.quiet
  refine spec_bind (test_masks_spec T.valid hl g6.st0.good g6.st0.oneAt hk (g6.st0.room (by norm_num))) ?_
  rintro ⟨tm, p7⟩ ⟨q7, htm⟩
  have g7 := g6.st0.quiet q7.quiet
  simp only [gadgets.Masks.new, bind_tc_ok]
  have l37 := ((g4.later.trans g5.later).trans g6.later).trans g7.later
  have mq := hqb (i1.1 (i2.1 rfl).1).2
  have e20 : placement.QUOTIENT_BITS.val = 20 := by unfold placement.QUOTIENT_BITS; rfl
  refine spec_bind (numbers_spec T g7.st0 (n := 1536) (X := fun i => V.bit (.qm (.ofNat _ (i / 20)) (.ofNat _ i)))
    (by rw [e20]; decide) (by rw [e20]; exact mq.mono l37) (rqb.mono mq.valid l37) (by rw [e20]; norm_num)) ?_
  rintro ⟨qm, p8⟩ ⟨g8, rqm, hqm⟩
  rw [e20] at g8 hqm
  refine spec_bind (gram_masks_spec T.valid hl g8.st0.good g8.st0.oneAt hk (g8.st0.room (by norm_num))) ?_
  rintro ⟨gm, p9⟩ ⟨q9, m0, m1⟩
  have g9 := g8.st0.quiet q9.quiet
  have l79 := g8.later.trans g9.later
  have l69 := g7.later.trans l79
  have l59 := g6.later.trans l69
  have l49 := g5.later.trans l59
  have l19 := ((g2.later.trans g3.later).trans g4.later).trans l49
  replace hqm : Means V R p8 qm 1536 (quotient V) := Means.ext hqm fun i hi => sum_congr rfl fun j hj => by
    rw [mem_range] at hj
    rw [show (20 * i + j) / 20 = i by omega, Ord.ofNat_eq (a := 20 * i + j) (.ofNat 20 j) (by simp only [Fin.val_ofNat]; omega)]
  refine spec.ret ⟨iff.1 rfl, g9.st0.weaken (by norm_num), ⟨rfl, ⟨⟨size, hs⟩, fun i => ?_, hdm.mono l59, hsm.mono l69, t0.mono l19,
    t1.mono l19, ⟨hqm.mono g9.later, rqm.mono hqm.valid g9.later⟩, m0, m1, (cands rfl).mono l49⟩,
    ⟨by omega, by omega, by omega, by omega⟩, ⟨fun _ => n1, by omega, fun _ => n2, by omega, by omega, by omega, fun _ => n3, by omega⟩,
    hl.carried ⟨by simp [before], by simp [before]⟩, ⟨htm.mono l79, rfl⟩, by omega⟩, (g1.later.trans l19).layout⟩
  show params.caps.val[i.val]!.val = _
  rw [caps, View.cap, c0, c1]
  fin_cases i <;> rfl
theorem keep_spec {least : Bool} (hl : R.σ (oneOf V.k) = least.toNat) (s : St V R p (plan V) (plan V).length c)
    (sets : AllCarried V y.sets.val (plan V)) (shift : y.shift.first.val = next V (before V 17)) : y.keep p ⦃ y =>
      Stores y.conversion least (rowsAt V R 7 1283 fun r => .tie (.ofNat _ r)) ∧
      Stores y.seed least (rowsAt V R 4 3 fun r => .omega (.ofNat _ r)) ∧
      Stores y.test_bits least (rowsAt V R 1 2 fun _ => .bits) ∧
      Stores y.t least (rowsAt V R 512 8 fun r => .tz (.ofNat _ (r / 2), .ofNat _ r)) ∧
      Fps y.shift.val 5895 fun i => V.sh (.Δ (spotAt (.ofNat _ i))) ⦄ := by
  have one {n w ρ} {j : Usize} {k : ℕ} (e : j.val = k) (hj : (setsOf V.k)[k]? = some (n, w, ρ)) {β} {f : mac.Rows → Result β} {Q}
      (h : ∀ r, Stores r least (rowsAt V R n w ρ) → f r ⦃ Q ⦄) : (do
        let S ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mac.Placed) y.sets j
        let r ← mac.Placed.keep S p
        f r) ⦃ Q ⦄ := by
    subst e
    refine spec_bind (vec_read _ (sets.get hj).1) ?_
    rintro _ rfl
    refine spec_bind (placed_keep T s (sets.get hj).2 List.prefix_rfl (fun r _ => ?_) hl) h
    simp only [List.take_length, mem_plan T.valid]
    exact ⟨fun _ => id, fun _ _ => id⟩
  unfold KeygenProgram.keep
  refine one (k := 0) (by unfold placement.CONVERSION; rfl) (by rw [hk]; rfl) fun r0 h0 => ?_
  refine one (k := 1) (by unfold placement.SEED; rfl) (by rw [hk]; rfl) fun r1 h1 => ?_
  refine one (k := 2) (by unfold placement.TEST_BITS; rfl) (by rw [hk]; rfl) fun r2 h2 => ?_
  refine one (k := 3) (by unfold placement.T; rfl) (by rw [hk]; rfl) fun r3 h3 => ?_
  have back : Back V R p y.shift.first.val 5895 fun i => .Δ (spotAt (.ofNat _ i)) := by
    rw [shift]
    refine back_of T (n := V.k.last + 1) s le_rfl (by decide) (by rw [hk]; decide) fun i hi => ?_
    rw [round_make hk, keygenRound, List.getElem?_append_left (by simpa using hi), ofNat_lt hi]; simp [hi]
  refine spec_bind with_macs_val fun n hn => ?_
  refine spec_bind (opened_run_spec s.good.toFormed (by have := (back 5894 (by decide)).1; omega)) fun x hx => ?_
  refine spec_bind (Wire.to_vec_spec' _ (fun _ => rfl) x) fun v hv => spec.ret ⟨h0, h1, h2, h3, ?_⟩
  show Fps v.val _ _
  rw [hv]; exact (hn ▸ hx).congr fun i hi => (back i hi).2
end Refine.MoulinUnaided.Prog
