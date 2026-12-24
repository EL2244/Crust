import Refine.MoulinUnaided.Proof.Program.NoiseRounds
import Refine.MoulinBlock.Proof.Program.NoiseStart
/-! # src/gadgets.rs: the pairs of bits and the comparisons of an attempt's noise -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
open _root_.Block.Joined (Tn Coord)

variable {V : View} {R : Run} {p p' : program.Program} {ls : List Lab} {h c a r level : ℕ} {rw rc : Prop} {N : gadgets.Noise}

theorem CmpsAre.none {C} (n : CmpsAre V R p C [] r rc) : CmpsAre V R p C [] 0 True := by
  unfold CmpsAre at *
  rw [List.forall₂_nil_right_iff.1 n]; exact .nil

theorem noise_val {th} (h : suite.NOISE = ok th) : ∀ r < 13, (th.val[r]!).val = MoulinTracked.Signer.lines18.threshold (.ofNat 13 r) ∧
    MoulinTracked.Signer.lines18.threshold (.ofNat 13 r) < 4 ^ 23 := by
  have e : suite.NOISE ⦃ x => ∀ r < 13, (x.val[r]!).val = MoulinTracked.Signer.lines18.threshold (.ofNat 13 r) ⦄ := by
    unfold suite.NOISE moulin_lines.suite.SUITE_18 moulin_core.gauss.Gaussian.plus
    step*
    decide
  rw [h] at e
  exact fun r hr => ⟨(spec_ok _).1 e r hr, by revert r; decide⟩

variable [moulin_unaided.Ext] (T : Told V R) (s : St V R p ls h c)
include s in
theorem concat_flat {v : alloc.vec.Vec program.Wires} {f : ℕ → ℕ → ℕ} (hl : Fill (fun u w => At p w (gOf u) (f u)) 14 v.val)
    (hc : c + 321 < 2 ^ 31) : p.concat v.deref ⦃ y => Go V R p y.2 ls [] h c 321 ∧
      At y.2 y.1 320 fun i => f (uOf i) (i - offOf (uOf i)) ⦄ := by
  refine spec_mono (concat_spec s.good (parts := v.deref) (n := 320) (fun w hw => ?_) (by simp [flat_wires hl]) (s.room hc))
    fun y ⟨q, a⟩ => ⟨s.quiet q, a.congr fun i hi => by simp [flat_wires hl, hi]⟩
  obtain ⟨_, _, x⟩ := hl.mem (Rust.deref_val v ▸ hw)
  exact x.valid
include T s
variable (ha : a < 238) (hc : c + 2 ^ 14 < 2 ^ 31)
include ha hc
theorem noise_pairs (n : NoiseIs V R p N a false [] 0 0 rw rc ls) (hp : ls ++ each 14 (fun u => pairTies (numOf a u)) <+: plan V) :
    gadgets.Noise.impl.pairs N p ⦃ y => let ms := each 14 fun u => pairTies (numOf a u)
      Go V R p y.2 ls ms h c (2 ^ 14) ∧ NoiseIs V R y.2 y.1 a true [] 0 0 False rc (ls ++ ms) ⦄ := by
  rw [pair_ties] at hp ⊢
  have g := s.good.toFormed
  have num (u) (hu : u < 14) := n.numbers.2 u hu
  have len (u) (hu : u < 14) : N.numbers.val[u]!.len.val = 2 * gOf u := numOf_g a u ▸ (num u hu).1.len
  have pos (u) : 0 < gOf u := by unfold gOf; split_ifs <;> omega
  unfold gadgets.Noise.impl.pairs
  refine spec_bind (Pₘ := fun y => Fill (fun u w => At p w (gOf u) fun t => wireAt p N.numbers.val[u]! (1 + 2 * t)) 14 y.1.val ∧
    Fill (fun u w => At p w (gOf u) fun t => wireAt p N.numbers.val[u]! (2 * t)) 14 y.2.val) ?_ ?_
  · unfold gadgets.Noise.impl.pairs_loop0
    refine index_loop _ (fun k (y : alloc.vec.Vec program.Wires × alloc.vec.Vec program.Wires) =>
      Fill (fun u w => At p w (gOf u) fun t => wireAt p N.numbers.val[u]! (1 + 2 * t)) k y.1.val ∧
      Fill (fun u w => At p w (gOf u) fun t => wireAt p N.numbers.val[u]! (2 * t)) k y.2.val) _ _ _ _ (by simp)
      ⟨Fill.nil, Fill.nil⟩ ?_ ?_
    · rintro u it it' ⟨high, low⟩ hu e ⟨fh, fl⟩
      have hu : u.val < 14 := by simpa [n.numbers.1] using hu
      obtain ⟨m, -, row⟩ := num u hu
      have := len u hu; have := pos u
      simp only [gadgets.Noise.impl.pairs_loop0.body, e, bind_tc_ok]
      refine spec_bind (vec_gives _ (n.numbers.1 ▸ hu)) ?_; rintro _ rfl
      refine spec_bind (len_spec _) fun i hi => spec_bind (slice_spec g m.valid (by simp; omega) hi.le) fun w ⟨hw, e0, e1⟩ => ?_
      refine spec_bind (every_other_spec g hw.valid (e0 ▸ row.1) (e1 ▸ row.2.le)) fun w1 h1 => ?_
      refine spec_bind (vec_push high w1 (by rw [fh.1]; omega)) fun high' eh => ?_
      refine spec_bind (every_other_spec g m.valid row.1 row.2.le) fun w2 h2 => ?_
      refine spec_bind (vec_push low w2 (by rw [fl.1]; omega)) fun low' el => spec.ret ⟨_, rfl, ?_, ?_⟩
      · have l := hw.len
        simp only [UScalar.ofNatCore_val_eq] at l hw
        rw [show (w.len.val + 1) / 2 = gOf u by omega] at h1
        rw [eh]; exact fh.push (h1.congr fun t ht => hw.wire _ (by omega))
      · rw [show (N.numbers.val[u.val]!.len.val + 1) / 2 = gOf u by omega] at h2
        rw [el]; exact fl.push h2
    · rintro it it' ⟨high, low⟩ e hI
      simp only [gadgets.Noise.impl.pairs_loop0.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, by simpa [n.numbers.1] using hI⟩
  rintro ⟨high, low⟩ ⟨fh, fl⟩
  refine spec_bind (concat_flat s fh (by omega)) ?_
  rintro ⟨x, p2⟩ ⟨g2, hx⟩
  refine spec_bind (concat_flat g2.stays (fl.imp fun _ _ _ a => a.mono g2.later) (by omega)) ?_
  rintro ⟨y, p3⟩ ⟨g3', hy⟩
  have g3 := g2.then0 g3'
  have s3 := g3.stays
  have hx := hx.mono g3'.later
  refine spec_bind (len_spec _) fun i hi => ?_
  have hi : i.val = 320 := hi.trans hx.len
  refine spec_bind (take_spec s3.good.toFormed (n.masks.mono g3.later) (by simp [hi])) ?_
  rintro ⟨masks, m⟩ ⟨hm, hm'⟩
  rw [hi] at hm hm'
  have part {w : program.Wires} {f : ℕ → ℕ} (hf : ∀ t u, t < gOf u → f t < 2 * gOf u)
      (hw : At p3 w 320 fun i => wireAt p N.numbers.val[uOf i]! (f (i - offOf (uOf i)))) :
      Means V R p3 w 320 (fun i => bitOf V (numOf a (uOf i)) (f (i - offOf (uOf i)))) ∧ Rdys p3 w := by
    have one (i) (hi : i < 320) := let x := uOf_lt hi; And.intro (num _ x.1) (len _ x.1 ▸ hf _ _ x.2.2)
    refine ⟨hw.has fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨⟨m, -, -⟩, lt⟩ := one i hi
      rw [g3.later.den _ (m.valid.below _ lt), m.den _ (m.len ▸ lt)]
    · obtain ⟨⟨m, r, -⟩, lt⟩ := one i (hw.len ▸ hi)
      rw [hw.wire i (hw.len ▸ hi)]
      exact g3.later.rdy _ (m.valid.below _ lt) (r _ lt)
  obtain ⟨mx, rx⟩ := part (f := fun t => 1 + 2 * t) (fun _ _ _ => by omega) hx
  obtain ⟨my, ry⟩ := part (f := fun t => 2 * t) (fun _ _ _ => by omega) hy
  refine spec_bind (and_ties T s3 mx my rx ry (FreeAt.blinds (β := pairBlind a) hm fun i hi =>
    ⟨numOf_uses T.valid _, pairBlind_no hi⟩) hp (fun i _ => by rw [bit_high, bit_low]; rfl) (by omega)) ?_
  rintro ⟨z, p4⟩ ⟨g4', hz⟩
  have g4 := g3.then0 g4'
  refine spec_bind (Pₘ := fun y => Fill (fun u w => Means V R p4 w (numOf a u).g (pairOf V (numOf a u))) 14 y.val) ?_ fun v fv => ?_
  · unfold gadgets.Noise.impl.pairs_loop1
    refine index_loop _ (fun k (y : alloc.vec.Vec program.Wires × Usize) =>
      Fill (fun u w => Means V R p4 w (numOf a u).g (pairOf V (numOf a u))) k y.1.val ∧ y.2.val = offOf k) _ _ _ _ (by simp)
      ⟨List.length_eq_zero_iff.1 n.pairs.1 ▸ Fill.nil, rfl⟩ ?_ ?_
    · rintro u it it' ⟨v, o⟩ hu e ⟨fv, ho⟩
      have hu : u.val < 14 := by simpa [n.numbers.1] using hu
      have := len u hu; have := off_succ hu; have := hz.len
      simp only at ho
      simp only [gadgets.Noise.impl.pairs_loop1.body, e, bind_tc_ok]
      refine spec_bind (vec_gives _ (n.numbers.1 ▸ hu)) ?_; rintro _ rfl
      refine spec_bind (len_spec _) fun i hi => ?_
      step as ⟨count, h1⟩
      step as ⟨i1, h2⟩
      refine spec_bind (slice_spec g4'.st.good.toFormed hz.valid (by omega) (by simp only at *; omega)) fun w ⟨hw, _⟩ => ?_
      refine spec_bind (vec_push v w (by rw [fv.1]; omega)) fun v' ev => ?_
      step as ⟨o', h3⟩
      refine ⟨_, rfl, ?_, by simp only; omega⟩
      rw [ev]
      rw [show i1.val - o.val = (numOf a u).g by rw [numOf_g]; omega] at hw
      refine fv.push (hw.has fun t ht => ?_)
      rw [numOf_g] at ht
      rw [hz.den _ (by omega), ho]
      simp only [pairBlind_off hu ht, uOf_off hu ht, Nat.add_sub_cancel_left, bit_high, bit_low]
      rfl
    · rintro it it' ⟨v, o⟩ e hI
      simp only [gadgets.Noise.impl.pairs_loop1.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, by simpa [n.numbers.1] using hI.1⟩
  have n4 := (n.mono g4.later).more (ms := ties 320 fun i => .blind (pairBlind a i)) good_not_ties
  exact spec.ret ⟨g4.weaken (by norm_num), n4.numbers, n4.low, ⟨fv.1, fun u hu => ⟨fv.2 u (fv.1 ▸ hu), False.elim⟩⟩,
    hm'.mono g4'.later, n4.cmps, ⟨n4.sets.1, fun _ _ _ f => f.elim⟩, n4.range⟩

theorem noise_compare (n : NoiseIs V R p N a true [] 0 0 True rc ls) {th} (hth : suite.NOISE = ok th) :
    gadgets.long.Noise.compare_under N p th ⦃ y => Go V R p y.2 ls [] h c (2 ^ 14) ∧ NoiseIs V R y.2 y.1 a true (cmpsOf a) 0 0 True True ls ⦄ := by
  let I (k : ℕ) (y : gadgets.Noise × program.Program) := Go V R p y.2 ls [] h c (k * 512) ∧
    y.1 = { N with comparisons := y.1.comparisons } ∧ CmpsAre V R y.2 y.1.comparisons ((cmpsOf a).take k) 0 True
  have turn {k : ℕ} {C q x} {u : Usize} {t : U64} (hk : k < 15) (hu : u.val < 14) (g : Go V R p q ls [] h c (k * 512))
      (hC : CmpsAre V R q C ((cmpsOf a).take k) 0 True) (hx : (cmpsOf a)[k]? = some x) (ht : t.val < 4 ^ (numOf a u).g)
      (hy : V.start x = (List.finRange (numOf a u).g).reverse.map ((V.num (numOf a u)).segment t.val)) :
      C.push q N.numbers.val[u.val]! N.pairs.val[u.val]! t ⦃ z => I (k + 1) ({ N with comparisons := z.1 }, z.2) ⦄ := by
    have n' := n.mono g.later
    have m := n'.numbers.2 u hu; have w := n'.pairs.2 u (by rw [n.pairs.1]; exact hu)
    refine spec_mono (push_spec T g.stays hC (by simp; omega) m.1 m.2.1 w.1 (w.2 trivial) ht hy (by omega)) fun z ⟨g', hz⟩ =>
      ⟨(g.then0 g').weaken (by omega), rfl, take_more hx ▸ hz⟩
  have lp : N.pairs.val.length = 14 := n.pairs.1
  unfold gadgets.long.Noise.compare_under
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Pₘ := I 13) ?_ ?_
  · unfold gadgets.long.Noise.compare_under_loop0
    refine index_loop _ I _ _ _ _ (by simp) ⟨by simpa using Go.refl s, rfl, n.cmps.none⟩ ?_ ?_
    · rintro i it it' ⟨M, q⟩ hi e ⟨g, hM, hC⟩
      have hi : i.val < 13 := by simpa using hi
      simp only at hM
      rw [hM]
      simp only [gadgets.long.Noise.compare_under_loop0.body, e, bind_tc_ok]
      refine spec_bind (threshold_at hi) ?_; rintro ⟨u, _, _⟩ ⟨t1, -⟩
      obtain ⟨t2, t3⟩ := noise_val hth i hi
      simp only at t1
      refine spec_bind (vec_gives _ (by rw [n.numbers.1]; omega)) ?_; rintro _ rfl
      refine spec_bind (vec_gives _ (by rw [lp]; omega)) ?_; rintro _ rfl
      refine spec_bind (array_gives _ hi) ?_; rintro _ rfl
      refine spec_bind (turn (by omega) (by omega) g hC (cmps_th hi) ?_ ?_) fun z hz => spec.ret ⟨_, rfl, hz⟩
      · rw [numOf_lt (by omega), t2]; exact t3
      · rw [numOf_lt (by omega), t1, t2, View.start, Fin.val_ofNat, Nat.mod_eq_of_lt hi]
    · rintro it it' ⟨M, q⟩ e hI
      simp only [gadgets.long.Noise.compare_under_loop0.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, by simpa using hI⟩
  rintro ⟨M, q⟩ hI
  have := numbers_val; have := candidates_val
  step as ⟨e, he⟩
  unfold gadgets.long.Noise.compare_under_loop1
  refine span_loop stepsSize _ (fun k => I (k + 1)) _ _ _ _ (numbers_val ▸ hI) ?_ ?_
  · rintro i it it' ⟨M, q⟩ lo hi e ⟨g, hM, hC⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, i.val = 12 + j := ⟨⟨i.val - 12, by omega⟩, by simp only; omega⟩
    simp only at hM
    rw [hM]
    simp only [gadgets.long.Noise.compare_under_loop1.body, e, bind_tc_ok]
    refine spec_bind (vec_gives _ (by rw [n.numbers.1]; omega)) ?_; rintro _ rfl
    refine spec_bind (vec_gives _ (by rw [lp]; omega)) ?_; rintro _ rfl
    refine spec_bind p_spec fun t ht => ?_
    refine spec_bind (turn (x := .good (.try (tn a) j)) (by omega) (by omega) g hC ?_ ?_ ?_) fun z hz => spec.ret (.inl ⟨_, rfl, hz⟩)
    · rw [show i.val + 1 = 13 + j by omega]; exact cmps_good j
    · rw [hj, numOf_cand, ht]; exact (by decide : Moulin.P < 4 ^ 22)
    · rw [hj, numOf_cand, ht]; rfl
  · rintro it it' ⟨M, q⟩ e' ⟨g, hM, hC⟩
    simp only [gadgets.long.Noise.compare_under_loop1.body, e', bind_tc_ok]
    rw [show max moulin_core.dist.NUMBERS.val e.val = 14 by omega] at g hC
    have n' := n.mono g.later
    simp only at hM
    rw [hM]
    exact spec.ret ⟨_, rfl, g.weaken (by norm_num), n'.numbers, n'.low, n'.pairs, n'.masks, hC, n'.sets, n'.range⟩

theorem noise_round (hr : r < 5) (hl : level = min r 2) (n : NoiseIs V R p N a true (cmpsOf a) r level rw True ls)
    (hp : ls ++ roundTies (cmpsOf a) r <+: plan V) : N.round p ⦃ y => Go V R p y.2 ls (roundTies (cmpsOf a) r) h c (2 ^ 14) ∧
      NoiseIs V R y.2 y.1 a true (cmpsOf a) (r + 1) level rw False (ls ++ roundTies (cmpsOf a) r) ⦄ := by
  subst hl
  obtain ⟨e, e1, e2, e3⟩ := round_numbers (a := a) hr
  unfold gadgets.Noise.round
  refine spec_bind (round_spec T s n.cmps hr n.masks e (e1 ▸ e2) hp (by omega)) ?_
  rintro ⟨C, q, m⟩ ⟨g, hC, hm⟩
  have n' := (n.mono g.later).more (ms := roundTies (cmpsOf a) r) fun x => by
    obtain ⟨_, _, y⟩ := List.mem_flatMap.1 x
    exact good_not_ties y
  exact spec.ret ⟨g.weaken (by omega), n'.numbers, n'.low, n'.pairs, e1 ▸ hm, hC, n'.sets, n'.range⟩
end Refine.MoulinBlock.Prog
