import Refine.GraupelKeygen.Proof.Program.MiddleBase
/-! # The steps on keys in rounds 6 to 8 -/
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Refine.GraupelKeygen.Program.Mid
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Layout
open Refine.MoulinUnaided.Prog hiding St Go cell unit Val MasksAt SegsAre CmpsAre Wired take_spec round_spec numbers_spec bits_spec result_spec push_spec
open Refine.MoulinUnaided.Wire (Abort)
open graupel_keygen (draws.places.MAIN draws.places.GAMMA slots.ROW slots.POINTS program.POLYNOMIALS program.Secrets)
variable {R : Prog.Run} {p p' : program.Program} {ls ms : List Line} {l : Line} {h c d n : ℕ} {u v : program.Wires} {X : ℕ → Val}
  {m : gadgets.Masks} {C : gadgets.Comparisons} {x : program.Secrets}
variable [graupel_keygen.Ext] (s : St R p ls h c)
include s

theorem mirror_spec (hp : ls ++ [.mirror] <+: order) (hu : Has R p u 2816 (signing R.vals)) (ru : Rdys p u)
    {k : Array program.Wires 2#usize} (k0 : At p k.val[0]! 1408 fun i => twin (152320 + i) 0)
    (k1 : At p k.val[1]! 1408 fun i => twin (152320 + i) 1) (hc : c + 2 ^ 15 < 2 ^ 31) :
    graupel_keygen.program.correlation_products p u k ⦃ y => Go R p y.2 ls [.mirror] h c (2 ^ 15) ∧
      Has R y.2 y.1 1408 fun i => times R.vals .mirror (152320 + i) i ⦄ := by
  unfold graupel_keygen.program.correlation_products graupel_keygen.program.correlation_products_loop
  refine spec_bind (ntt_spec s.good hu (by decide) (s.room (by omega))) ?_
  rintro ⟨sl, p0⟩ ⟨q, hs, rs⟩
  have g0 := s.quiet q
  replace rs := rs ru
  dsimp only at hs rs g0
  have := gamma_is; have := polys_is; have := row_is
  refine spec_bind (Pl.mul_is (n := 1408) (by rw [polys_is, gamma_is]) (by norm_num)) fun n hn => ?_
  let I (j : ℕ) (l : alloc.vec.Vec U32 × alloc.vec.Vec U32) : Prop :=
    Wired R p0 l.1.val j (fun i => ntt (signing R.vals) (256 * (i / 128) + i % 128)) ∧
    Wired R p0 l.2.val j (fun i => ntt (signing R.vals) (256 * (i / 128) + (255 - i % 128)))
  refine spec_bind (index_loop _ I (I 1408) _ _ _ (by simp) ⟨.nil, .nil⟩ ?_ ?_) ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨ha, hb⟩
    have la : a.val.length = i.val := ha.1
    have lb : b.val.length = i.val := hb.1
    simp only [graupel_keygen.program.correlation_products_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
    rw [gamma_is] at h1 h3; rw [row_is] at h2
    refine spec_bind (h_at g0.st0.good.toFormed hs rs (by omega)) fun w hw => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun a' ea => ?_
    step as ⟨i5, h5⟩; step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step as ⟨i8, h8⟩; step as ⟨i9, h9⟩
    rw [gamma_is] at h5 h9; rw [row_is] at h6 h7
    step as ⟨i10, h10⟩
    refine spec_bind (h_at g0.st0.good.toFormed hs rs (by omega)) fun w' hw' => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun b' eb => spec.ret ⟨_, rfl,
      ea ▸ ha.push ⟨?_, hw.2⟩, eb ▸ hb.push ⟨?_, hw'.2⟩⟩
    · rw [show 256 * (i.val / 128) + i.val % 128 = i4.val by omega]; exact hw.1
    · rw [show 256 * (i.val / 128) + (255 - i.val % 128) = i10.val by omega]; exact hw'.1
  · rintro it it' ⟨a, b⟩ e hl
    simp only [graupel_keygen.program.correlation_products_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, hn ▸ hl⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  refine spec_bind (h_list g0.st0 (w := a.deref) (deref_is a ▸ ha) (by omega)) ?_
  rintro ⟨l, p1⟩ ⟨g1, hl, rl⟩
  refine spec_bind (h_list g1.st0 (w := b.deref) (deref_is b ▸ hb.mono g1.later) (by omega)) ?_
  rintro ⟨r, p2⟩ ⟨g2, hr, rr⟩
  have l2 := (g0.later.trans g1.later).trans g2.later
  refine spec_bind (Pl.array_at _ (by simp)) ?_
  rintro _ rfl
  refine spec_bind (Pl.array_at _ (by simp)) ?_
  rintro _ rfl
  refine spec_mono (product_line g2.st0 hp (n := 1408) (t := 152320) rfl (by norm_num) (fun _ _ => rfl) (hl.mono g2.later) hr
    (rl.mono hl.valid g2.later) rr (fun i hi => ?_) (k0.mono l2) (k1.mono l2) (by omega))
    fun y ⟨g3, hy⟩ => ⟨go_of (l2.trans g3.later) g3.st (by omega), hy⟩
  simp only [value]
  rw [if_pos (by omega), if_neg (by omega), show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]
  exact ⟨rfl, rfl⟩

theorem gram_spec (hu : Has R p u 1408 fun i => times R.vals .mirror (152320 + i) i) (ru : Rdys p u) (hc : c + 2 ^ 12 < 2 ^ 31) :
    graupel_keygen.program.correlation p u ⦃ y => Go R p y.2 ls [] h c (2 ^ 12) ∧ Has R y.2 y.1 128 (gram R.vals) ∧ Rdys y.2 y.1 ⦄ := by
  unfold graupel_keygen.program.correlation graupel_keygen.program.correlation_loop0
  let T (i : ℕ) := times R.vals .mirror (152320 + i) i
  let I (k : ℕ) (l : alloc.vec.Vec program.Input) : Prop := l.val.length = k ∧ ∀ j < k,
    (Has R p l.val[j]!.wires 128 (fun i => T (128 * j + i)) ∧
      Scales R p l.val[j]!.factor 0 128 fun _ => if j < 5 then 1 else 36) ∧ Rdys p l.val[j]!.wires
  refine spec_bind (index_loop _ I (I 11) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun ins ⟨len, hins⟩ => ?_
  · rintro b it it' l hb e ⟨len, hl⟩
    rw [polys_is] at hb
    simp only [graupel_keygen.program.correlation_loop0.body, e, bind_tc_ok]
    have five : graupel_keygen.program.FIRST_PART.val = 5 := by unfold graupel_keygen.program.FIRST_PART; rfl
    refine spec_bind (show _ ⦃ (i : I64) => (i.val : Fp) = if b.val < 5 then 1 else 36 ⦄ from ?_) fun k hk => ?_
    · by_cases z : b < graupel_keygen.program.FIRST_PART
      · rw [if_pos z, if_pos (five ▸ z)]; exact spec.ret (by simp)
      · rw [if_neg z, if_neg (five ▸ z)]; unfold graupel_keygen.program.SECOND_WEIGHT; exact spec.ret (by simp)
    refine spec_bind (fp_from_i64 k) fun f hf => ?_
    rw [hk] at hf
    have := gamma_is
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [gamma_is] at hi hi2
    refine spec_bind (h_slice s.good.toFormed hu (by omega) (by omega)) fun x ⟨hx, rx⟩ => ?_
    rw [show i2.val - i.val = 128 by omega, hi] at hx
    refine spec_bind (factor_number R p 0 128 hf) fun fa hfa => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' el => spec.ret ⟨_, rfl, by simp [el, len], fun j hj => ?_⟩
    rw [el]
    exact snoc_get (P := fun j (a : program.Input) => (Has R p a.wires 128 (fun i => T (128 * j + i)) ∧
      Scales R p a.factor 0 128 fun _ => if j < 5 then 1 else 36) ∧ Rdys p a.wires) len hj (hl j) ⟨⟨hx, hfa⟩, rx ru⟩
  · rintro it it' l e hl
    simp only [graupel_keygen.program.correlation_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, polys_is ▸ hl⟩
  refine spec_bind (lanes_spec s.good (inputs := ins.deref) (m := 11) (top := 0) (by simpa using len) (by decide) (Nat.zero_le _)
    (n := 128) (F := fun j _ => if j < 5 then 1 else 36) (Y := fun j i => T (128 * j + i))
    (fun j hj => deref_is ins ▸ (hins j hj).1) (s.room (by omega))) ?_
  rintro ⟨half, p1⟩ ⟨q, hh, -, -, rh⟩
  have g1 := s.quiet q
  replace rh := rh (Nat.zero_le _) fun j hj => deref_is ins ▸ (hins j hj).2
  dsimp only at hh rh g1
  unfold graupel_keygen.program.correlation_loop1
  let Z (k : ℕ) : Val := ∑ b ∈ range 11, (if b < 5 then 1 else 36 : Fp) • T (128 * b + if k < 128 then k else 255 - k)
  refine spec_bind (index_loop _ (fun k (l : alloc.vec.Vec U32) => Wired R p1 l.val k Z) (fun l => Wired R p1 l.val 256 Z) _ _ _
    (by simp) .nil (fun k it it' l hk e hl => ?_) fun it it' l e hl => ?_) fun l hl => ?_
  · have len : l.val.length = k.val := hl.1
    rw [row_is] at hk
    simp only [graupel_keygen.program.correlation_loop1.body, e, bind_tc_ok]
    show spec (if k < draws.places.GAMMA then _ else _) _
    by_cases z : k < draws.places.GAMMA
    · have z' : k.val < 128 := gamma_is ▸ z
      rw [if_pos z]
      exact spec_bind (h_at g1.st0.good.toFormed hh rh z') fun a ha =>
        spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' el => spec.ret ⟨l', rfl, el ▸ hl.push
          ⟨by simp only [Z, if_pos z']; exact ha.1, ha.2⟩⟩
    · have z' : ¬ k.val < 128 := gamma_is ▸ z
      rw [if_neg z]
      have := row_is
      step as ⟨i, hi⟩
      step as ⟨k1, hk1⟩
      refine spec_bind (h_at g1.st0.good.toFormed hh rh (by omega)) fun a ha =>
        spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' el => spec.ret ⟨l', rfl, el ▸ hl.push ⟨?_, ha.2⟩⟩
      simp only [Z, if_neg z']
      rw [show 255 - k.val = k1.val by omega]; exact ha.1
  · simp only [graupel_keygen.program.correlation_loop1.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, row_is ▸ hl⟩
  refine spec_bind (h_list g1.st0 (w := l.deref) (deref_is l ▸ hl) (by omega)) ?_
  rintro ⟨sl, p2⟩ ⟨g2, hs, rs⟩
  refine spec_bind (intt_spec g2.st0.good hs (dvd_refl 256) (g2.st0.room (by omega))) ?_
  rintro ⟨x, p3⟩ ⟨q3, hx, rx⟩
  have g3 := g2.st0.quiet q3
  refine spec_bind (h_slice g3.st0.good.toFormed hx (by simp) (by rw [gamma_is]; decide)) fun y ⟨hy, ry⟩ => ?_
  rw [gamma_is] at hy
  exact spec.ret ⟨go_of ((g1.later.trans g2.later).trans g3.later) g3.st (by omega),
    hy.congr fun i _ => by rw [show (0#usize : Usize).val + i = i from Nat.zero_add i]; rfl, ry (rx rs)⟩

theorem signing_spec (a : SetsAre x.sets.val ls) (tr : TritsAre R p x.trits) (e : x.trits.opened.first.val = Line.cubes.start)
    (back : Line.cubes.start + 5632 ≤ shown.length + h)
    (pr : At p x.products.val[0]! 153728 (twin · 0) ∧ At p x.products.val[1]! 153728 (twin · 1))
    (hp : ls ++ [.tie 219840 2816] ++ [.mirror] <+: order) (hc : c + 2 ^ 17 < 2 ^ 31) :
    graupel_keygen.program.Secrets.tie_signing_key x p ⦃ y =>
      if ∀ i < 5632, (∃ z, z ^ 3 = told R.vals .cubes i) ∧ told R.vals .cubes i ≠ 0 then
        y.1 = .Ok () ∧ Go R p y.2.2 ls [.tie 219840 2816, .mirror] h c (2 ^ 17) ∧ ∃ z w, y.2.1 = { x with sets := z, correlation := w } ∧
          SetsAre z.val (ls ++ [.tie 219840 2816] ++ [.mirror]) ∧ Has R y.2.2 w 1408 fun i => times R.vals .mirror (152320 + i) i
      else y.1 = .Err .OpenedValue ⦄ := by
  unfold graupel_keygen.program.Secrets.tie_signing_key
  refine spec_bind (trits_spec s tr e back (by omega)) ?_
  rintro ⟨r, p1⟩ b
  dsimp only at b
  split_ifs at b ⊢
  swap
  · subst b
    refine spec_bind (branch_err _) ?_
    rintro _ rfl
    refine spec_bind (residual_err _) ?_
    rintro _ rfl
    exact spec.ret rfl
  obtain ⟨t, rfl, g1, ht, rt⟩ := b
  refine spec_bind (branch_ok t) ?_
  rintro _ rfl
  refine spec_bind (fips_key_spec g1.st0.good ht rt (g1.st0.room (by omega))) ?_
  rintro ⟨k, p2⟩ ⟨q, rk, hk⟩
  have g2 := g1.st0.quiet q
  refine spec_bind s_at fun r hr => ?_
  refine spec_bind (tie_spec g2.st0 a (front hp) hr.1 (hk.congr fun i hi => (secret_signing _ hi).symm) rk (by omega)) ?_
  rintro ⟨_, p3⟩ ⟨g3, z, rfl, hz⟩
  have l3 := (g1.later.trans g2.later).trans g3.later
  have lp : graupel_keygen.program.LOCK_PRODUCTS ⦃ i => i.val = 30464 ⦄ := by
    unfold graupel_keygen.program.LOCK_PRODUCTS; exact Pl.mul_is (by rw [points_is, row_is]) (by norm_num)
  refine spec_bind lp fun i hi => ?_
  refine spec_bind (Pl.mul_is (n := 152320) (by rw [hi]; unfold graupel_keygen.draws.places.LOCK_KEYS; rfl) (by norm_num)) fun i1 h1 => ?_
  refine spec_bind (Pl.mul_is (n := 1408) (by rw [polys_is, gamma_is]) (by norm_num)) fun i2 h2 => ?_
  refine spec_bind (product_masks_spec g3.st.good.toFormed (by exact ⟨pr.1.mono l3, pr.2.mono l3⟩) h2 (by omega)) fun k' hk' => ?_
  rw [h1] at hk'
  refine spec_bind (mirror_spec g3.st hp (hk.mono g3.later) (rk.mono hk.valid g3.later) hk'.1 hk'.2 (by omega)) ?_
  rintro ⟨w, p4⟩ ⟨g4, hw⟩
  exact spec.ret ⟨rfl, go_of (l3.trans g4.later) (by simpa using g4.st) (by omega), z, w, rfl,
    hz.frame (by simp), hw⟩

theorem square_keys_spec (w : p.waiting.val = []) (a : SetsAre x.sets.val ls) (hm : MapsAre x.maps) (sq : MasksAt p x.squares (taken ls))
    (hk : Has R p x.sk 61440 (sk R.vals 3)) (hu : Has R p x.correlation 1408 fun i => times R.vals .mirror (152320 + i) i)
    (hp : ls ++ [.tie 0 61440] ++ [.points] ++ [.tie 222656 128] ++ [.squares] <+: order) (hc : c + 2 ^ 21 < 2 ^ 31) :
    graupel_keygen.program.Secrets.square_keys x p ⦃ y => let ms := ls ++ [.tie 0 61440] ++ [.points] ++ [.tie 222656 128] ++ [.squares]
      Go R p y.2 ls [.tie 0 61440, .points, .tie 222656 128, .squares] h c (2 ^ 21) ∧
      ∃ z m pts g gs, y.1 = { x with sets := z, squares := m, square_points := pts, a := g, a_squares := gs } ∧ SetsAre z.val ms ∧
        MasksAt y.2 m (taken ms) ∧ Has R y.2 pts 121856 (square R.vals .points) ∧ Has R y.2 g 128 (gram R.vals) ∧
        Has R y.2 gs 127 (square R.vals .squares) ⦄ := by
  unfold graupel_keygen.program.Secrets.square_keys
  have hp3 := front hp; have hp2 := front hp3
  refine spec_bind (tie_spec s a (front hp2) sk_at (hk.congr fun i hi => (secret_sk _ hi).symm) (all_rdy w _) (by omega)) ?_
  rintro ⟨_, p1⟩ ⟨g1, z, rfl, hz⟩
  refine spec_bind (points_main_spec g1.st.good hm (hk.mono g1.later) ((all_rdy w _).mono hk.valid g1.later) (g1.st.room (by omega))) ?_
  rintro ⟨pts, p2⟩ ⟨q, hpts, rpts⟩
  have g2 := g1.st.quiet q
  refine spec_bind (concat_each g2.st0.good (v := pts.deref) (deref_is pts ▸ hpts) (g2.st0.room (by omega))) ?_
  rintro ⟨all, p3⟩ ⟨q, hall, rall⟩
  have g3 := g2.st0.quiet q
  replace rall := rall (deref_is pts ▸ rpts)
  have l3 := (g1.later.trans g2.later).trans g3.later
  refine spec_bind (len_spec all) fun i hi => ?_
  refine spec_bind (take_line g3.st0.good.toFormed hp2 rfl (by rw [taken_skip rfl]; exact sq.mono l3) (hi.trans hall.len)) ?_
  rintro ⟨k, m1⟩ ⟨hk1, hm1⟩
  refine spec_bind (square_line g3.st0 hp2 rfl (hall.congr fun i _ => by rw [Nat.div_add_mod]; rfl) rall hk1
    (by show _ + (4 * 121856 + 9) < _; omega)) ?_
  rintro ⟨sqs, p4⟩ ⟨g4, hsq⟩
  have l4 := l3.trans g4.later
  have s4 := g4.st.weaken (d := c + 2 ^ 20 + 2 ^ 19) (by show _ + (4 * 121856 + 9) ≤ _; omega)
  refine spec_bind (gram_spec s4 (hu.mono l4) ((all_rdy w _).mono hu.valid l4) (by omega)) ?_
  rintro ⟨g, p5⟩ ⟨g5, hg, rg⟩
  refine spec_bind a_at fun r hr => ?_
  refine spec_bind (tie_spec g5.st0 (by exact hz.frame (ms := [.points]) (by simp)) hp3 hr (hg.congr fun i hi => (secret_gram _ hi).symm) rg
    (by omega)) ?_
  rintro ⟨_, p6⟩ ⟨g6, z', rfl, hz'⟩
  have l46 := g5.later.trans g6.later
  refine spec_bind (Pl.sub_is (n := 127) (by rw [gamma_is]; rfl)) fun j hj => ?_
  refine spec_bind (take_line g6.st.good.toFormed hp rfl (by rw [taken_skip rfl]; exact (hm1.mono g4.later).mono l46) hj) ?_
  rintro ⟨k2, m2⟩ ⟨hk2, hm2⟩
  refine spec_bind (h_slice g6.st.good.toFormed (hg.mono g6.later) (by rw [gamma_is]; decide) gamma_is.le) fun y ⟨hy, ry⟩ => ?_
  rw [gamma_is] at hy
  refine spec_bind (square_line g6.st hp rfl (hy.congr fun i _ => by rw [Nat.add_comm]; rfl) (ry (rg.mono hg.valid g6.later)) hk2
    (by show _ + (4 * 127 + 9) < _; omega)) ?_
  rintro ⟨gs, p7⟩ ⟨g7, hgs⟩
  exact spec.ret ⟨go_of ((l4.trans l46).trans g7.later) (by simpa using g7.st) (by show _ + (4 * 127 + 9) ≤ _; omega),
    z', m2, sqs, g, gs, rfl, hz'.frame (by simp), hm2.mono g7.later, hsq.mono (l46.trans g7.later),
    hg.mono (g6.later.trans g7.later), hgs⟩

theorem tie_square_spec (w : p.waiting.val = []) (a : SetsAre x.sets.val ls) (hm : MapsAre x.maps) (sq : MasksAt p x.squares (taken ls))
    (hu : Has R p x.square_points 121856 (square R.vals .points)) (hp : ls ++ [.tie 61440 61440] ++ [.norm] <+: order)
    (hc : c + 2 ^ 21 < 2 ^ 31) :
    graupel_keygen.program.Secrets.tie_square x p ⦃ y => let ms := ls ++ [.tie 61440 61440] ++ [.norm]
      Go R p y.2 ls [.tie 61440 61440, .norm] h c (2 ^ 21) ∧ ∃ z m ns, y.1 = { x with sets := z, squares := m, norm_squares := ns } ∧
        SetsAre z.val ms ∧ MasksAt y.2 m (taken ms) ∧ Has R y.2 ns 61440 (square R.vals .norm) ⦄ := by
  unfold graupel_keygen.program.Secrets.tie_square
  refine spec_bind (len_spec _) fun i hi => ?_
  refine spec_bind (Pl.div_is points_is (by decide)) fun j hj => ?_
  rw [hi, hu.len] at hj
  refine spec_bind (runs_spec (n := 119) (len := 1024) s.good.toFormed hu hj (by decide)) fun v ⟨hv, rv, _⟩ => ?_
  refine spec_bind (from_main_spec s.good hm (v := v.deref) (X := square R.vals .points) (deref_is v ▸ hv)
    (deref_is v ▸ rv (all_rdy w _)) (s.room (by omega))) ?_
  rintro ⟨y, p1⟩ ⟨q, hy, ry⟩
  have g1 := s.quiet q
  refine spec_bind sk2_at fun r hr => ?_
  refine spec_bind (tie_spec g1.st0 a (front hp) hr (hy.congr fun i hi => (secret_square _ hi).symm) ry (by omega)) ?_
  rintro ⟨_, p2⟩ ⟨g2, z, rfl, hz⟩
  have l2 := g1.later.trans g2.later
  refine spec_bind (take_line g2.st.good.toFormed hp rfl (by rw [taken_skip rfl]; exact sq.mono l2) main_is) ?_
  rintro ⟨k, m1⟩ ⟨hk, hm1⟩
  refine spec_bind (square_line g2.st hp rfl (hy.mono g2.later) (ry.mono hy.valid g2.later) hk
    (by show _ + (4 * 61440 + 9) < _; omega)) ?_
  rintro ⟨ns, p3⟩ ⟨g3, hns⟩
  exact spec.ret ⟨go_of (l2.trans g3.later) (by simpa using g3.st) (by show _ + (4 * 61440 + 9) ≤ _; omega),
    z, m1, ns, rfl, hz.frame (by simp), hm1.mono g3.later, hns⟩
end Refine.GraupelKeygen.Program.Mid
