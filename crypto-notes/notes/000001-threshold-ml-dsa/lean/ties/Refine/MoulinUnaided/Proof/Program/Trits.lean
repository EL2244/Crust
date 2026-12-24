import Refine.MoulinUnaided.Proof.Program.Steps
import Refine.MoulinUnaided.Proof.Program.Bits
import Refine.MoulinUnaided.Proof.Scalar
import Refine.MoulinUnaided.Proof.OpenV
/-! # src/gadgets.rs: trits and the key of FIPS 204's distribution -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable {V : View} {R : Run} {p : program.Program} {ls : List Lab} {h c : ℕ}

theorem cube_iff (y : Fp) : y ^ 5492190085120 = 1 ↔ (∃ a, a ^ 3 = y) ∧ y ≠ 0 := by
  refine ⟨fun e => ⟨⟨y ^ 3661460056747, ?_⟩, ?_⟩, ?_⟩
  · rw [← pow_mul, show 3661460056747 * 3 = 5492190085120 * 2 + 1 by norm_num, pow_succ, pow_mul, e, one_pow, one_mul]
  · rintro rfl; rw [zero_pow (by norm_num)] at e; exact zero_ne_one e
  · rintro ⟨⟨a, rfl⟩, ne⟩
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one (p := Moulin.P) (a := a) fun z => ne (by rw [z]; norm_num)
theorem root_inv {y : Fp} (e : y ^ 5492190085120 = 1) : y ^ 1830730028373 = (MoulinUnaided.Box.cubeRoot y)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [MoulinUnaided.Box.cubeRoot, ← pow_add]; exact e)
theorem omega_eq : (7 : Fp) ^ 5492190085120 = MoulinUnaided.Box.unity := by
  show (7 : ZMod 16476570255361) ^ 5492190085120 = 15615747618011
  reduce_mod_char
theorem pow_inv (x : Fp) : x ^ (Moulin.P - 2) = x⁻¹ := by
  by_cases z : x = 0
  · rw [z, inv_zero, zero_pow (by norm_num)]
  · exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact ZMod.pow_card_sub_one_eq_one (p := Moulin.P) z)
/-- The labels of the two rounds on trits. -/
abbrev twTies : List Lab := ties 5632 fun i => .tw (tritAt i)
abbrev cubeLabs : List Lab := (List.range 5632).map fun i => .cube (tritAt i)
structure TritsAre (V : View) (R : Run) (p : program.Program) (t : gadgets.Trits) : Prop where
  a : Names V p t.a 5632 fun i => .source (tritAt i)
  squares : Means V R p t.squares 5632 fun i => prod (.sq (tritAt i))
  ready : Rdys p t.squares
  cubes : Means V R p t.cubes 5632 fun i => V.cube (tritAt i)
theorem TritsAre.mono {t p'} (a : TritsAre V R p t) (l : Later R p p') : TritsAre V R p' t :=
  ⟨a.a.mono l, a.squares.mono l, a.ready.mono a.squares.valid l, a.cubes.mono l⟩

variable [Ext]
theorem fp_inv {a : U64} {x : Fp} (ha : Word a x) : moulin_core.field.Fp.inv a ⦃ r => Word r x⁻¹ ⦄ := by
  unfold moulin_core.field.Fp.inv
  refine spec_bind p_spec fun i hi => ?_
  have : 2 ≤ i.val := by rw [hi]; norm_num
  step as ⟨j, hj⟩
  exact spec_mono (fp_pow ha j) fun r hr => hr.congr (by rw [hj, hi, pow_inv])
theorem formed_is (b : Bool) : gadgets.formed b ⦃ r => r = if b then .Ok () else .Err .OpenedValue ⦄ := by
  rw [formed_spec]; exact spec.ret rfl
theorem cubes_eq : gadgets.CUBES = ok 5492190085120#u64 := Second.eq_ok (by
  unfold gadgets.CUBES
  refine spec_bind p_spec fun i hi => ?_
  have hi : i.val = 16476570255361 := hi
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  scalar_tac)
theorem cube_root_eq : gadgets.CUBE_ROOT = ok 3661460056747#u64 := Second.eq_ok (by
  unfold gadgets.CUBE_ROOT
  simp only [cubes_eq, bind_tc_ok]
  step as ⟨j, hj⟩
  rw [if_pos (by scalar_tac)]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨k, hk⟩
  scalar_tac)
theorem trits_loop_spec (g : Formed R p) {o : program.Opened} {n : Usize} {y : ℕ → Fp} (small : n.val < 2 ^ 31)
    (hy : ∀ i < n.val, o.first.val + i < p.values.val.length ∧ R.vals (o.first.val + i) = y i) :
    gadgets.Trits.trits_loop ⟨0#usize, n⟩ o p (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) true ⦃ r =>
      Fps r.1.val n.val (fun i => y i ^ 1830730028373) ∧ Fps r.2.1.val n.val (fun i => y i ^ 1830730028373 * y i ^ 1830730028373) ∧
      (r.2.2 = true ↔ ∀ i < n.val, y i ^ 5492190085120 = 1) ⦄ := by
  unfold gadgets.Trits.trits_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U64 × alloc.vec.Vec U64 × Bool) =>
    Fps r.1.val k (fun i => y i ^ 1830730028373) ∧ Fps r.2.1.val k (fun i => y i ^ 1830730028373 * y i ^ 1830730028373) ∧
      (r.2.2 = true ↔ ∀ i < k, y i ^ 5492190085120 = 1)) _ _ _ _ (by simp) (by simp [Fps]) ?_ ?_
  · rintro i it it' ⟨a, b, all⟩ hi e ⟨ha, hb, hall⟩
    obtain ⟨lt, val⟩ := hy i hi
    have := p.values.property
    simp only [gadgets.Trits.trits_loop.body, e, bind_tc_ok, cubes_eq, cube_root_eq]
    step as ⟨j, hj⟩
    refine spec_bind (opened_spec g (hj ▸ lt)) fun w hw => ?_
    rw [hj, val] at hw
    step as ⟨d, hd⟩
    refine spec_bind (fp_pow hw d) fun inv hinv => ?_
    rw [show d.val = 1830730028373 by scalar_tac] at hinv
    refine spec_bind (show _ ⦃ (z : Bool) => z = true ↔ ∀ k < i.val + 1, y k ^ 5492190085120 = 1 ⦄ from ?_) fun all' hall' => ?_
    · rw [Nat.forall_lt_succ_right, ← hall]
      cases all
      · simp
      · simp only [if_true, true_and]
        refine spec_bind (fp_pow hw _) fun f hf => ?_
        refine spec.ret ?_
        rw [decide_eq_true_iff]
        exact ⟨fun z => hf.cast.symm.trans (by rw [z]; exact fp_one.cast), fun z => UScalar.eq_of_val_eq (by
          rw [show f.val = _ from hf, show moulin_core.field.Fp.ONE.val = _ from fp_one]; exact congrArg ZMod.val z)⟩
    · have la := ha.1; have lb := hb.1
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun a' ea => ?_
      refine spec_bind (fp_mul hinv hinv) fun f hf => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun b' eb => ?_
      exact spec.ret ⟨_, rfl, ea ▸ Fps.push ha hinv, eb ▸ Fps.push hb hf, hall'⟩
  · rintro it it' ⟨a, b, all⟩ e hr
    simp only [gadgets.Trits.trits_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, hr⟩

variable (T : Told V R) (s : St V R p ls h c)
include T s
theorem trits_new {a m : program.Wires} (ha : Names V p a 5632 fun i => .source (tritAt i))
    (hm : Names V p m 5632 fun i => .mask (.tw (tritAt i))) (hp : ls ++ twTies <+: plan V) (hc : c + 2 ^ 16 < 2 ^ 31) :
    gadgets.Trits.new p a m ⦃ y => Go V R p y.2 ls twTies h c (2 ^ 16) ∧ TritsAre V R y.2 y.1 ⦄ := by
  unfold gadgets.Trits.new
  refine spec_bind (products_spec' T s (x := fun i => .sq (tritAt i)) ha ha (fun _ _ => .inl rfl) (by omega)) ?_
  rintro ⟨sq, p1⟩ ⟨g1, hsq, rsq⟩
  refine spec_bind (tie_spec T g1.st0 hsq rsq (hm.mono g1.later) hp (fun _ _ => rfl) (by omega)) ?_
  rintro ⟨o, p2⟩ ⟨g2, o1, o2⟩
  have l2 := g1.later.trans g2.later
  refine spec_bind (products_spec' T g2.st (x := fun i => .tw (tritAt i)) (ha.mono l2) (hm.mono l2) (fun _ _ => .inr rfl)
    (by omega)) ?_
  rintro ⟨pr, p3⟩ ⟨g3, hpr, -⟩
  have l3 := l2.trans g3.later
  have cnt : p3.count.val = next V ls + 5632 := by rw [g3.st0.count]; simp [next, ties_length, Nat.add_assoc]
  have small : p3.count.val < 2 ^ 31 := by have := g3.st0.good.small.2.2; unfold size at this; dsimp only at this; omega
  dsimp only at o1 o2
  refine spec_bind (factor_opened R p3 (m := p3.count.val) (len := 5632) fp_one ⟨by omega, by omega, fun _ => by rw [o2]; omega⟩)
    fun f hf => ?_
  refine spec_bind (factor_one R p3 p3.count.val 5632) fun f1 ⟨hf1, _⟩ => ?_
  step as ⟨sl, hsl⟩
  refine spec_bind (m_lanes g3.st0 (m := 2) (n := 5632) (top := p3.count.val)
    (F := fun j i => if j = 0 then V.tie (.tw (tritAt i)) else 1)
    (Z := fun j i => if j = 0 then atom (.cell (.source (tritAt i))) else prod (.tw (tritAt i)))
    (by simp [hsl]) (by decide) le_rfl (fun j hj => ?_) (by omega)) ?_
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp only [hsl]
    · refine ⟨((ha.mono l3).means T g3.st0).1, hf.1, fun i hi => ?_⟩
      refine (hf.2 i hi).trans ?_
      show 1 * R.vals _ = V.tie _
      rw [o1, o2, one_mul, one_mul, T.value hp (ties_at hi)]
    · exact ⟨hpr, hf1⟩
  rintro ⟨cu, p4⟩ ⟨g4, hcu, -⟩
  have l := (g2.later.trans g3.later).trans g4.later
  exact spec.ret ⟨.of (l3.trans g4.later) g4.st0 (by omega), ha.mono (l3.trans g4.later), hsq.mono l,
    rsq.mono hsq.valid l, hcu.ext fun i _ => by simp [sum_range_succ, View.cube]⟩
theorem trits_open {t} (a : TritsAre V R p t) (rdy : Rdys p t.cubes) (hp : ls ++ cubeLabs <+: plan V) (hc : c + 2 ^ 16 < 2 ^ 31) :
    gadgets.Trits.open t p ⦃ y => Go V R p y.2 ls cubeLabs h c (2 ^ 16) ∧ TritsAre V R y.2 y.1 ∧
      y.1.opened.first.val = next V ls ⦄ := by
  unfold gadgets.Trits.open
  refine spec_bind (show_spec T s a.cubes rdy (by simp) hp (fun i l e => ?_) (by omega)) ?_
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
    simp only [List.getElem_map, List.getElem_range]; rfl
  rintro ⟨o, p1⟩ ⟨g, o1, -⟩
  have := a.mono g.later
  exact spec.ret ⟨g.weaken (by norm_num), ⟨this.a, this.squares, this.ready, this.cubes⟩, o1⟩
theorem trits_spec {t} (a : TritsAre V R p t) (hk : V.k = .keygen)
    (back : ∀ i < 5632, t.opened.first.val + i < p.values.val.length ∧ R.vals (t.opened.first.val + i) = V.sh (.cube (tritAt i)))
    (hc : c + 2 ^ 16 < 2 ^ 31) : t.trits p ⦃ y => if V.Cubes then ∃ w, y.1 = .Ok w ∧ Go V R p y.2 ls [] h c (2 ^ 16) ∧
      Means V R y.2 w 5632 (fun i => V.trit (tritAt i)) ∧ Rdys y.2 w else y.1 = .Err .OpenedValue ⦄ := by
  unfold gadgets.Trits.trits
  refine spec_bind (fp_from_i64 _) fun f hf => ?_
  simp only [cubes_eq, bind_tc_ok]
  replace hf : Word f (7 : Fp) := hf.congr (by simp)
  refine spec_bind (fp_pow hf _) fun w hw => ?_
  rw [show (5492190085120#u64 : U64).val = 5492190085120 from rfl, omega_eq] at hw
  refine spec_bind (fp_mul hw hw) fun f1 hf1 => spec_bind (fp_sub hw hf1) fun f2 hf2 => spec_bind (fp_inv hf2) fun sc hsc => ?_
  refine spec_bind (len_spec _) fun n hn => ?_
  rw [a.a.wires.len] at hn
  refine spec_bind (trits_loop_spec s.good.toFormed (y := fun i => V.sh (.cube (tritAt i))) (by omega) (hn ▸ back)) ?_
  rintro ⟨u, v, all⟩ ⟨hu, hv, hall⟩
  rw [hn] at hu hv hall
  have iff : all = true ↔ V.Cubes := by
    rw [hall]; simp only [cube_iff]
    exact ⟨fun x _ i => by have := x _ (MoulinUnaided.Proof.Placing.tritNo_lt i); rwa [Ord.trit_of] at this, fun x i _ => x hk _⟩
  refine spec_bind (formed_is all) ?_
  rintro _ rfl
  by_cases ok : V.Cubes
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
    have names := (a.a.mono l).means T g2.st0
    have ez : ∀ i < 5632, V.sh (.cube (tritAt i)) ^ 1830730028373 = (MoulinUnaided.Box.cubeRoot (V.sh (.cube (tritAt i))))⁻¹ :=
      fun i hi => root_inv (one i hi)
    generalize hz : (fun i => V.sh (.cube (tritAt i)) ^ 1830730028373) = z at hf3
    have hz' (i) : V.sh (.cube (tritAt i)) ^ 1830730028373 = z i := congrFun hz i
    simp only [hz'] at hf3 hf5 ez
    generalize ha' : (MoulinUnaided.Box.unity - MoulinUnaided.Box.unity * MoulinUnaided.Box.unity)⁻¹ = a' at hf3 hf5
    refine spec_bind (m_lanes g2.st0 (m := 2) (n := 5632) (top := 0)
      (F := fun j i => if j = 0 then a' * z i else -a' * (z i * z i))
      (Z := fun j i => if j = 0 then atom (.cell (.source (tritAt i))) else prod (.sq (tritAt i)))
      (by simp [hsl]) (by decide) (Nat.zero_le _) (fun j hj => ?_) (by omega)) ?_
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp only [hsl, ↓reduceIte, one_ne_zero]
      · exact ⟨names.1, hf3⟩
      · exact ⟨a.squares.mono l, hf5⟩
    rintro ⟨w1, p3⟩ ⟨g3, hw1, r⟩
    refine spec.ret ⟨w1, rfl, .of0 (l.trans g3.later) g3.st0 (by omega), hw1.ext fun i hi => ?_, r (Nat.zero_le _) fun j hj => ?_⟩
    · simp only [sum_range_succ, range_zero, sum_empty, zero_add, if_true, one_ne_zero, if_false, ez i hi, View.trit, pow_two, ha',
        smul_sub, smul_smul, neg_mul, neg_smul]
      rw [sub_eq_add_neg]
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp only [hsl]
      · exact names.2
      · exact a.ready.mono a.squares.valid l
  · obtain rfl : all = false := by simpa using mt iff.1 ok
    simp only [if_neg ok]
    refine spec_bind (branch_err error.Abort.OpenedValue) ?_
    rintro _ rfl
    exact spec_bind (residual_err _) fun _ e => spec.ret e
omit T in
theorem fips_key_spec {w} (a : Means V R p w 5632 fun i => V.trit (tritAt i)) (rdy : Rdys p w) (hc : c + 2 ^ 16 < 2 ^ 31) :
    gadgets.fips_key p w ⦃ y => Go V R p y.2 ls [] h c (2 ^ 16) ∧ Means V R y.2 y.1 2816 (MoulinUnaided.Layout.whole V.s) ∧ Rdys y.2 y.1 ⦄ := by
  unfold gadgets.fips_key
  simp only [Second.len_l, Second.len_k, bind_tc_ok]
  step as ⟨n, hn⟩
  refine spec_bind (m_slice s.good.toFormed a (by simp) (by scalar_tac)) fun u ⟨hu, ru⟩ => ?_
  step as ⟨m, hm⟩
  refine spec_bind (m_slice s.good.toFormed a (by scalar_tac) (by scalar_tac)) fun v ⟨hv, rv⟩ => ?_
  refine spec_bind (fp_from_i64 _) fun f hf => ?_
  have en : n.val = 2816 := by scalar_tac
  rw [show n.val - (0#usize : Usize).val = 2816 by scalar_tac] at hu
  rw [show m.val - n.val = 2816 by scalar_tac, en] at hv
  refine spec_mono (m_combine s hu hv fp_one hf (by omega)) fun y ⟨g, b, r⟩ => ⟨g.weaken (by norm_num), b.ext fun i hi => ?_, r (ru rdy) (rv rdy)⟩
  have e0 : tritAt ((0#usize : Usize).val + i) = ((tritAt i).1, 0) := by
    simp only [tritAt, show (0#usize : Usize).val + i = i from Nat.zero_add i, Nat.div_eq_of_lt hi]; rfl
  have e1 : tritAt (2816 + i) = ((tritAt i).1, 1) := by
    simp only [tritAt, Nat.add_mod_left, Nat.add_div_left _ (show 0 < 2816 by decide), Nat.div_eq_of_lt hi]; rfl
  rw [e0, e1, one_smul, MoulinUnaided.Layout.whole, tritAt, Nat.mod_eq_of_lt hi]
  split_ifs with z
  · rw [MoulinUnaided.Box.nth, dif_pos z, Ord.ofNat_eq ⟨i, z⟩ (Nat.mod_eq_of_lt z)]; rfl
  · rw [MoulinUnaided.Box.nth, dif_pos (by omega), Ord.ofNat_eq ⟨i - 1280, by omega⟩ (Nat.mod_eq_of_lt (by omega))]; rfl
end Refine.MoulinUnaided.Prog
