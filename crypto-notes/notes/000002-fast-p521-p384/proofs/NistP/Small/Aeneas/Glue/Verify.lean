import NistP.Small.Aeneas.Glue.Pick
/-! # verify and verify_prepared -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}

open Expect Classical

abbrev branch {α : Type} := @core.result.Result.Insts.CoreOpsTry.branch α curve.Error
theorem branch_ok {α : Type} (x : α) : branch (.Ok x) = ok (.Continue x) := rfl
theorem branch_err {α : Type} (e) : branch (α := α) (.Err e) = ok (.Break (.Err ())) := rfl
theorem residual {α : Type} (e) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame curve.Error) (.Err e) = ok (.Err ()) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem Below.slot {a m m'} (h : Below K a m m') {i} (l : i < 24) : slotOf m' i = slotOf m i := Only.slot (a := 504) (b := 7704) (fun c hc => hc.elim (fun a => h c (.inl a)) fun a => by
  rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]) (.inl (by omega))
theorem Below.el (p : Picky K.D) {a m m' c e v} (h : Below K a m m') (l : e < 16 ∧ e ≠ a ∧ e ≠ a + 1) (x : El K m c e v) : El K m' c e v :=
  Same.el (fun a ha => h a (.inr (by rw [p.own _ (by omega) a ha]; exact l))) (fun _ h => h) x
theorem Below.constant (f : Fine K) {a m m' u} (h : Below K a m m') (x : Constant K.D m K.free u) : Constant K.D m' K.free u := x.of f.constants fun c hc => h c (.inl (by omega))
theorem Below.both (p : Picky K.D) {a m m'} (h : Below K a m m') (l : 2 ≤ a) (x : Both K m) : Both K m' := ⟨h.el p (by omega) x.1, h.el p (by omega) x.2⟩
theorem Below.scale (p : Picky K.D) {m m' Z q} (h : Below K 6 m m') (x : Scale K m Z q) : Scale K m' Z q :=
  ⟨h.el p (by decide) x.1, h.el p (by decide) x.2.1, h.el p (by decide) x.2.2.1, h.el p (by decide) x.2.2.2⟩
theorem Only.scale {a b m m' Z q} (h : Only a b m m') (s : b ≤ 504) (x : Scale K m Z q) : Scale K m' Z q := ⟨h.el s x.1, h.el s x.2.1, h.el s x.2.2.1, h.el s x.2.2.2⟩

theorem step_by {c : curve.Curve L} {j m tb} {Q} (h : ∀ a b out : Slice U8, out.length = 0 → curve.Curve.call c j m tb (a, b) out ⦃ Q ⦄) :
    curve.Curve.step c j m tb ⦃ m' => ∃ b o, Q (b, m', o) ⦄ :=
  step_of fun a b out _ _ o => spec_mono (h a b out (by simp [o])) fun y q => ⟨y.1, y.2.2, q⟩

/-! Calls without effects, as equations. -/
theorem ok_of {α} {x : Result α} {a} (h : x ⦃ y => y = a ⦄) : x = ok a := by obtain ⟨_, e, rfl⟩ := spec_imp_exists h; exact e
theorem named : machine.T0 = ok 17#usize ∧ machine.T1 = ok 18#usize ∧ machine.T2 = ok 19#usize ∧ machine.T3 = ok 20#usize ∧ comb.ONCE = ok 2#usize ∧ comb.ALONE = ok 3#usize ∧ curve.PREPARED = ok 5#usize ∧ curve.PREPARED_SUM = ok 6#usize ∧ curve.ONCE_BOTH = ok 7#usize ∧ curve.ONCE_BOTH_SUM = ok 8#usize ∧ curve.ONCE_KEY = ok 9#usize ∧ curve.ONCE_G = ok 10#usize ∧ curve.ONCE_G_SUM = ok 11#usize ∧ curve.COMPARE = ok 12#usize ∧ curve.KEY_WORDS = ok 28199#usize := by
  refine ⟨ok_of (spec_mono T0_val ?_), ok_of (spec_mono T1_val ?_), ok_of (spec_mono T2_val ?_), ok_of (spec_mono T3_val ?_), ok_of (spec_mono ONCE_val ?_), ok_of (spec_mono ALONE_val ?_), ok_of (spec_mono PREPARED_val ?_), ok_of (spec_mono PREPARED_SUM_val ?_), ok_of (spec_mono ONCE_BOTH_val ?_), ok_of (spec_mono ONCE_BOTH_SUM_val ?_), ok_of (spec_mono ONCE_KEY_val ?_), ok_of (spec_mono ONCE_G_val ?_), ok_of (spec_mono ONCE_G_SUM_val ?_), ok_of (spec_mono COMPARE_val ?_), ok_of (spec_mono KEY_WORDS_val ?_)⟩ <;>
    exact fun _ h => UScalar.eq_of_val_eq (h.trans (by simp))
theorem named' : machine.P = 0#usize ∧ machine.N = 4#usize ∧ comb.PUBLIC = 0#usize := ⟨by unfold machine.P; rfl, by unfold machine.N; rfl, by unfold comb.PUBLIC; rfl⟩
def nine (m : machine.Memory) (i : Fin 24) : Nine := .from ((m.val.drop (10 * i.val)).take 9) (by have := m.property; have := i.isLt; simp; omega)
theorem nine_num (m i) : num (nine m i).val = slotOf m i.val := by rw [slot_eq m (by omega), nine, Std.Array.from_val]
theorem slot_ok (m) (i : Usize) (h : i.val < 24) : machine.Memory.slot m i = ok (nine m ⟨i.val, h⟩) :=
  ok_of (spec_mono (slot_words m i (by omega)) fun _ e => by apply Std.Array.ext; rw [e, nine, Std.Array.from_val])
theorem slots_ok (m) : machine.Memory.slot m 0#usize = ok (nine m 0) ∧ machine.Memory.slot m 4#usize = ok (nine m 4) ∧ machine.Memory.slot m 17#usize = ok (nine m 17) ∧ machine.Memory.slot m 18#usize = ok (nine m 18) ∧ machine.Memory.slot m 19#usize = ok (nine m 19) ∧ machine.Memory.slot m 20#usize = ok (nine m 20) :=
  ⟨slot_ok m _ (by decide), slot_ok m _ (by decide), slot_ok m _ (by decide), slot_ok m _ (by decide), slot_ok m _ (by decide), slot_ok m _ (by decide)⟩
theorem zero_ok (m i) : curve.is_zero (nine m i) = ok (decide (slotOf m i.val = 0)) := nine_num m i ▸ ok_of (is_zero_spec _)
theorem check_ok (b) : curve.check b = ok (if b then .Ok () else .Err ()) := ok_of (check_spec b)
macro "plain" : tactic => `(tactic| simp only [named, named', slots_ok, zero_ok, check_ok, Std.lift, uncurry_apply_pair, Std.Array.to_slice_mut, bind_tc_ok, branch_ok, branch_err, residual, if_true, if_false, Bool.false_eq_true, decide_eq_true_eq, decide_true, decide_false, show ((17 : Fin 24) : ℕ) = 17 from rfl,
  show ((18 : Fin 24) : ℕ) = 18 from rfl, show ((19 : Fin 24) : ℕ) = 19 from rfl, show ((20 : Fin 24) : ℕ) = 20 from rfl])

theorem plus_spec (x y m : Nine) (hx : num x.val < num m.val) (hy : num y.val < num m.val) (hm : num m.val < 2 ^ 575) : modulus.plus x y m ⦃ r => num r.val = (num x.val + num y.val) % num m.val ⦄ := by
  unfold modulus.plus
  apply spec_bind (add_spec _ _); intro a h1
  refine spec_mono (reduce_spec _ _) fun r h2 => ?_
  rw [Nat.mod_eq_of_lt (by omega)] at h1
  rw [h2, h1]; split
  · rwa [Nat.mod_eq_of_lt]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem status_of {x : Res Unit} {Q : Prop} [Decidable Q] (h : x = .Ok () ↔ Q) : [status x] = [[if Q then 0 else 1]] := by
  cases x <;> simp_all [status]

/-- PACE / 16 = u suits the runs that all verifications share. -/
def Public (D : Dump) (u : ℕ) : Prop := ∀ i ∈ [3, 8, 16, 100], u ∈ D.highs i
theorem Public.zero {D : Dump} : Public D 0 := fun _ h => zero_high (by revert h; simp; omega)

/-- What scalars leaves alone -/
def Held (K : Kit C) (m m' : machine.Memory) : Prop := (∀ Z q, Scale K m Z q → Scale K m' Z q) ∧ Pt m m'

variable (g : K.Good) (f : Fine K) {c : curve.Curve L} (r : Ready K c)
include g f r

theorem scalars_spec {m u} (hc : Constant K.D m K.free u) (h : Slice U8) (rs : curve.Signature L) (hu : Public K.D u := by exact .zero) : curve.Curve.scalars c m h rs ⦃ y => Constant K.D y.2 K.free u ∧ Held K m y.2 ∧
    if InRange C (half rs 0) ∧ InRange C (half rs 1) then y.1 = .Ok () ∧ Both K y.2 ∧ slotOf y.2 17 = beNat (half rs 0) ∧
      Halves C (Exec.bits2int C.toParams (bl h.val)) (beNat (half rs 0)) (beNat (half rs 1)) (slotOf y.2 19) (slotOf y.2 18) else y.1 = .Err () ⦄ := by
  unfold curve.Curve.scalars
  apply spec_bind (digest_spec g f r.params hc h (hu _ (by simp))); intro m1 ⟨e, c1, o⟩
  have := rs.property
  step*
  have a0 : bl s1.val = half rs 0 := by simp_all [half]
  have a1 : bl s2.val = half rs 1 := by simp_all [half]
  apply spec_bind (run_of (run3 g f r (tb := s) (a := s1) (b := s2) c1 (out := s3) (by simp_all) i_post (e ▸ bits2int_lt C _)
    (by simp_all [← r.size]) (by simp_all [← r.size]) (hu _ (by simp))))
  rintro ⟨x, m2, _⟩ ⟨b, -, rfl, k, sc, z⟩
  rw [a0, a1, e] at z
  refine (spec_ok _).2 ⟨k, ⟨fun Z q t => sc.1 Z q (o.scale (by decide) t), (o.pt le_rfl).trans sc.2⟩, ?_⟩
  split at z <;> rename_i v <;> simp only [v, if_true, if_false, and_self] <;> simp_all

omit r in
theorem slots {m u} (hc : Constant K.D m K.free u) : num (nine m 0).val = C.p ∧ num (nine m 4).val = C.n :=
  ⟨(nine_num ..).trans ((hc.slot f (i := 0) (by omega)).trans (g.ok.of false).p), (nine_num ..).trans ((hc.slot f (i := 4) (by omega)).trans (g.ok.of false).n)⟩

omit r in
theorem compare_out {m u} (hc : Constant K.D m K.free u) (h : C.p ≤ slotOf m 17) : curve.Curve.compare c m ⦃ y => y.1 ≠ .Ok () ⦄ := by
  unfold curve.Curve.compare; plain
  apply spec_bind (in_range_spec _ _); intro v hv
  rw [(slots g f hc).1, nine_num, if_neg fun c => not_lt.2 h c.2] at hv
  rw [show (v != 0#u64) = false by rw [show v = 0#u64 from UScalar.eq_of_val_eq hv]; rfl]
  plain; simp

theorem compare_turn {X ZZ : C.F} (z : ZZ ≠ 0) {m u} (hu : Public K.D u) (hc : Constant K.D m K.free u) (hX : El K m 2 2 X) (hZ : El K m 1 4 ZZ) (h0 : 0 < slotOf m 17) (h : slotOf m 17 < C.p) {Q : Prop}
    (next : ∀ m', Constant K.D m' K.free u → El K m' 2 2 X → El K m' 1 4 ZZ → slotOf m' 17 = slotOf m 17 + C.n → curve.Curve.compare c m' ⦃ y => (y.1 = .Ok () ↔ Q) ⦄) :
    curve.Curve.compare c m ⦃ y => (y.1 = .Ok () ↔ X - slotOf m 17 * ZZ = 0 ∨ Q) ⦄ := by
  unfold curve.Curve.compare; plain
  apply spec_bind (in_range_spec _ _); intro v hv
  rw [(slots g f hc).1, nine_num, if_pos ⟨h0, h⟩] at hv
  rw [show (v != 0#u64) = true by rw [show v = 1#u64 from UScalar.eq_of_val_eq hv]; rfl]
  plain
  apply spec_bind (step_by fun _ _ _ o => run8 g f r hc o rfl h hX hZ (hu _ (by simp)))
  intro m1 ⟨_, _, c1, e0, x1, z1, e3, e2⟩
  simp only at c1 e0 x1 z1 e3 e2
  simp only [e3, e2, ZMod.val_eq_zero]
  split <;> rename_i t
  · simp only [t, z, decide_false, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, spec_ok, true_or]
  · apply spec_bind (add_spec _ _); intro a ha
    apply spec_bind (set_slot_spec _ _ _ (by decide)); intro m2 ⟨s2, o2, _⟩
    rw [ha, (slots g f c1).2, nine_num, show ((17 : Fin 24) : ℕ) = 17 from rfl, e0, Nat.mod_eq_of_lt (by have := (g.ok.of false).small.1; have := C.p_lt_two_n; omega)] at s2
    simp only [t, false_or]
    exact next m2 (o2.constant f (by decide) c1) (o2.el (by decide) x1) (o2.el (by decide) z1) s2

theorem compare_spec {X ZZ : C.F} (z : ZZ ≠ 0) {m u} (hc : Constant K.D m K.free u) (hX : El K m 2 2 X) (hZ : El K m 1 4 ZZ) (h0 : 0 < slotOf m 17) (h : slotOf m 17 < C.n)
    (hu : Public K.D u := by exact .zero) :
    curve.Curve.compare c m ⦃ y => (y.1 = .Ok () ↔ Matches C (slotOf m 17) X ZZ) ⦄ := by
  refine compare_turn g f r z hu hc hX hZ h0 (h.trans C.n_lt_p) fun m1 c1 x1 z1 e1 => ?_
  by_cases l : slotOf m 17 + C.n < C.p
  · simpa only [l, e1, true_and, or_false] using compare_turn g f r z hu c1 x1 z1 (by omega) (e1 ▸ l) (Q := False) fun m2 c2 _ _ e2 => by
      simpa only [iff_false] using compare_out g f c2 (by have := C.p_lt_two_n; omega)
  · simpa only [l, false_and, iff_false] using compare_out g f c1 (by omega)

omit g f r in
theorem dig_of {m n} {l : List ℕ} (h : (List.range n).map (dig m) = l) {j} (hj : j < n) : dig m j = l.getD j 0 := by simp [← h, hj]
omit g f r in
theorem digits_length (u) : (digitsOf C (K.D.comb 0).shape u).length = K.D.points := by simp [digitsOf, Dump.points, Nat.mul_comm]

/-- The public comb of G, at the digits of u. -/
theorem pick_one (p : Picky K.D) {s} (hs : Shaped K.D 0 1 s) {m} {tb : Slice U64} {t u} (a : Begun 1 (K.D.comb 0).shape C.G t) (b : Tabled C K.D K.X K.split 0 tb.val t)
    (d : (List.range (K.D.points + 1)).map (dig m) = digitsOf C (K.D.comb 0).shape u ++ [0]) : comb.pick c.c.field m s (tb, tb) ⦃ m' => Below K 6 m m' ∧
      Points K m' (rowsFor C (K.D.comb 0).shape 1 t t u u) ∧ Start K m' 6 (startOf (K.D.comb 0).shape t) ⦄ := by
  rw [r.params.field]
  refine spec_mono (pick_spec g f p hs (.inl rfl) m tb tb a a.1 b b (fun j hj => ?_) (top := false) (by have := hs.join; simp [comb.FROM_START, UScalar.eq_equiv, this]) rfl
    (fun _ => by rw [dig_of d (by omega), List.getD_append_right _ _ _ _ (by rw [digits_length]; omega)]; simp [digits_length])) fun _ h => ⟨h.1, h.2.1, h.2.2 rfl⟩
  have lt : j < (K.D.comb 0).shape.count * (K.D.comb 0).shape.columns := by rwa [one_mul, Dump.points, Nat.mul_comm] at hj
  rw [dig_of d (by omega), List.getD_append _ _ _ _ (by rw [digits_length]; omega), ite_self, hs.columns, hs.count, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ lt))]
  simp [digitsOf, lt]

/-- The public combs of G and of the key, at the digits of u and u'. -/
theorem pick_two (p : Picky K.D) {s} (hs : Shaped K.D 0 2 s) {m} {tb tb' : Slice U64} {t t' u u'} {Q : C.Point} (a : Begun 1 (K.D.comb 0).shape C.G t) (b : Tabled C K.D K.X K.split 0 tb.val t)
    (a' : Scaled 1 (K.D.comb 0).shape Q t') (b' : Tabled C K.D K.X K.split 0 tb'.val t')
    (d : (List.range (2 * K.D.points + if K.D.top then 0 else 1)).map (dig m) = digitsOf C (K.D.comb 0).shape u ++ digitsOf C (K.D.comb 0).shape u' ++ K.D.consts.last) :
    comb.pick c.c.field m s (tb, tb') ⦃ m' => Below K 2 m m' ∧ Points K m' (rowsFor C (K.D.comb 0).shape 2 t t' u u') ∧ (K.D.top = false → Start K m' 2 (startOf (K.D.comb 0).shape t)) ⦄ := by
  have col : 0 < (K.D.comb 0).shape.columns := ((g.ok.of false).fits 0 (by decide)).1.1.columns
  have e : K.D.points = (K.D.comb 0).shape.count * (K.D.comb 0).shape.columns := Nat.mul_comm ..
  rw [r.params.field]
  refine pick_spec g f p hs (.inr rfl) m tb tb' a a' b b' (fun j hj => ?_) (top := K.D.top) (by have := hs.join; cases q : K.D.top <;> simp_all [comb.FROM_START, UScalar.eq_equiv]) (by simp) fun q => by
    rw [dig_of d (by simp [q]), List.getD_append_right _ _ _ _ (by simp [digits_length]; omega)]; simp [digits_length, two_mul, Consts.last, show K.D.consts.top = false from q]
  rw [dig_of d (by omega), List.getD_append _ _ _ _ (by simp [digits_length]; omega), hs.columns, hs.count]
  by_cases lt : j < K.D.points
  · have := (Nat.div_lt_iff_lt_mul col).2 (e ▸ lt)
    rw [List.getD_append _ _ _ _ (by rwa [digits_length]), if_pos this, Nat.mod_eq_of_lt this]
    simp [digitsOf, e ▸ lt]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt lt)
    have lt : j < (K.D.comb 0).shape.count * (K.D.comb 0).shape.columns := by omega
    rw [List.getD_append_right _ _ _ _ (by rw [digits_length]; omega), digits_length, Nat.add_sub_cancel, e, Nat.add_mul_div_right _ _ col, Nat.add_mul_mod_self_right, Nat.add_mod_right,
      if_neg (Nat.not_lt.2 (Nat.le_add_left ..)), Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul col).2 lt)]
    simp [digitsOf, lt]

set_option exponentiation.threshold 600 in
omit f r in
theorem bytes_le : C.bytes ≤ 72 := by
  have k := g.ok.of false
  have := (Nat.pow_lt_pow_iff_right one_lt_two).1 (C.n_lower.trans (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ three_pos) k.small.1))
  have : (C.bits + 7) / 8 = C.bytes := by rw [← k.size, ← k.bits]; rfl
  omega

omit r
variable (fc : fineComb K.D) (fp : finePick K.D)
include fc fp

/-- What apart leaves for compare -/
theorem apart_spec {c : curve.Curve L} (r : Made K c) {m} {tb : Slice U64} {P : C.Point} {Z t2 e a b} (hP : P ≠ 0) (Z0 : Z ≠ 0) (sc : Begun Z (K.D.comb 2).shape P t2) (tt : Tabled C K.D K.X K.split 2 tb.val t2)
    (cc : Constant K.D m K.free) (b1 : Both K m) (S0 : Scale K m Z (startOf (K.D.comb 2).shape t2)) (a0' : 0 < a) (a1' : a < C.n) (b0' : 0 < b) (b1' : b < C.n) (hv : Halves C e a b (slotOf m 19) (slotOf m 18)) :
    curve.Curve.apart c m tb ⦃ y => match y.1 with
      | .Ok _ => Constant K.D y.2 K.free ∧ slotOf y.2 17 = slotOf m 17 ∧ ∃ X ZZ : C.F, ZZ ≠ 0 ∧ El K y.2 2 2 X ∧ El K y.2 1 4 ZZ ∧ (C.EcdsaValid P (e : ℕ) a b ↔ Matches C a X ZZ)
      | .Err _ => ¬ C.EcdsaValid P (e : ℕ) a b ⦄ := by
  have p := Picky.of fp
  have k := g.ok.of false
  have R := r.ready
  obtain ⟨d1, d2, d3, d4⟩ := once_decides (Q := P) a0' a1' b0' b1' hv
  obtain ⟨_, _, _, sh, es, -, -, -, hs⟩ := r.params.shapes
  obtain ⟨t0, a0, b0⟩ := r.public'
  unfold curve.Curve.apart; plain
  apply spec_bind (step_by fun _ _ _ o => run6 g f R cc o Z0 sc tt b1 S0 hv.2.1 rfl hP hv.2.2.1)
  intro m1 ⟨_, _, c2, ⟨e1, e2, e3, b2, S2⟩, E, u, E0, ov, s4⟩
  simp only at c2 e1 e2 e3 b2 S2 s4
  replace b2 := b2 b1
  replace S2 := S2 _ _ S0
  split <;> rename_i z
  · exact (spec_ok _).2 ⟨c2, e1, _, _, pow_ne_zero 2 E0, s4.1, s4.2.2.1, d1 (e3 ▸ z) E u E0 ov⟩
  apply spec_bind (step_by fun _ _ _ o => run11 g f R c2 o rfl (e3.trans_lt hv.1))
  intro m2 ⟨_, _, c3, f1, f2, b3, S3, s5, dg⟩
  simp only at c3 f1 f2 b3 S3 s5 dg
  rw [show c.c.shapes.index_usize 3#usize = ok sh by simp [Std.Array.index_usize, es]]
  plain
  apply spec_bind (pick_one g f R p hs a0 b0 dg); intro m3 ⟨bl, pt, st⟩
  have s6 := s5 u E s4
  apply spec_bind (run_of (run7 g f R (bl.constant f c3) (by simp) rfl a0 (bl.both p (by decide) (b3 b2))
    ⟨bl.el p (by decide) s6.1, bl.el p (by decide) s6.2.1, bl.el p (by decide) s6.2.2.1, bl.el p (by decide) s6.2.2.2⟩ (k₁ := slotOf m1 19) (e3.trans_lt hv.1) z E0 ov st pt))
  rintro ⟨_, m4, _⟩ ⟨_, -, rfl, rfl, c4, g1, g2, b4, S4, y2, X, ZZ, g3, g4, hX, hZ, s1, s2⟩
  simp only at c4 g1 g2 b4 S4 g3 g4 hX hZ
  have i0 : slotOf m4 17 = slotOf m 17 := by rw [g1, bl.slot (by decide), f1, e1]
  have i1 : slotOf m4 18 = slotOf m 18 := by rw [g2, bl.slot (by decide), f2, e2]
  rw [e3] at s1 s2
  plain
  simp only [g3, g4, ZMod.val_eq_zero]
  split <;> rename_i zz; swap
  · exact (spec_ok _).2 ⟨c4, i0, _, _, zz, hX, hZ, d2 _ _ s1 zz⟩
  by_cases q : y2 = 0 <;> simp only [q] <;> plain; swap
  · exact (spec_ok _).2 (d3 ((s2 zz).2 q))
  obtain ⟨q0, q1⟩ := d4 ((s2 zz).1 q)
  have lt := hv.2.1
  apply spec_bind (plus_spec _ _ _ (by rw [nine_num, (slots g f c4).2]; exact i1 ▸ lt) (by rw [nine_num, (slots g f c4).2]; exact i1 ▸ lt) (by rw [(slots g f c4).2]; have := k.small.1; omega)); intro a2 h2
  apply spec_bind (set_slot_spec _ _ _ (by decide)); intro m5 ⟨j1, o, _⟩
  have j1 : slotOf m5 18 = (slotOf m 18 + slotOf m 18) % C.n := by rw [show slotOf m5 18 = _ from j1, h2, (slots g f c4).2, nine_num]; exact congrArg (fun x => (x + x) % C.n) i1
  apply spec_bind (step_by fun _ _ _ o' => run6 g f R (o.constant f (by decide) c4) o' Z0 sc tt ⟨o.el (by decide) b4.1, o.el (by decide) b4.2⟩
    (o.scale (by decide) (S4 _ _ (bl.scale p (S3 _ _ S2)))) (j1 ▸ Nat.mod_lt _ C.n_prime.pos) rfl hP (j1 ▸ q0))
  intro m6 ⟨_, _, c6, ⟨k1, _⟩, E', u', E0', ov', s7⟩
  exact (spec_ok _).2 ⟨c6, k1.trans ((o.slot (.inl (by decide))).trans i0), _, _, pow_ne_zero 2 E0', s7.1, s7.2.2.1, q1 E' u' E0' (j1 ▸ ov')⟩

theorem once_spec {c : curve.Curve L} (r : Made K c) w point h rs : curve.Curve.verify_once c w point h rs ⦃ y =>
    (y.1 = .Ok () ↔ ∃ P, Names C (half point 0) (half point 1) P ∧ Valid C P (bl h.val) (half rs 0) (half rs 1)) ⦄ := by
  have p := Picky.of fp
  have k := g.ok.of false
  have R := r.ready
  unfold curve.Curve.verify_once; plain
  apply spec_bind (point_words point (by rw [r.size]; exact bytes_le g)); intro a ⟨x, y, ha, hx, hy⟩
  apply spec_bind (comb_of_spec g f fc R (i := 2) (by decide) w.p rfl _ (by simpa using p.once) a ha _ nofun)
  rintro ⟨z, q, tb⟩ ⟨c0, ln, -, z0⟩
  rw [hx, hy] at z0
  cases z with
  | Err _ => plain; exact (spec_ok _).2 ⟨nofun, fun ⟨P, n, _⟩ => (z0 ⟨n.1, n.2.1, P, n.2.2⟩).elim⟩
  | Ok _ =>
  obtain ⟨lx, ly, P, Z, t2, hP, Z0, sc, tt, S0⟩ := z0
  rw [if_pos rfl] at S0
  plain
  have back : (w.once.from_slice tb).to_slice = tb := by
    have ln : tb.val.length = 704 := by simpa using ln
    apply Slice.ext; simp [ln]
  apply spec_bind (scalars_spec g f R c0 h rs); rintro ⟨z, m⟩ ⟨c1, ⟨S1, -⟩, z1⟩
  simp only at c1 S1 z1 tt
  split at z1 <;> rename_i v; swap
  · subst z1; plain; exact (spec_ok _).2 ⟨nofun, fun ⟨_, _, n⟩ => (v ⟨n.1, n.2.1⟩).elim⟩
  obtain ⟨rfl, b1, e0, hv⟩ := z1
  have iff {Q : Prop} (e : C.EcdsaValid P (Exec.bits2int C.toParams (bl h.val) : ℕ) (beNat (half rs 0)) (beNat (half rs 1)) ↔ Q) :
      (∃ P, Names C (half point 0) (half point 1) P ∧ Valid C P (bl h.val) (half rs 0) (half rs 1)) ↔ Q :=
    ⟨fun ⟨_, p, q⟩ => e.1 (p.2.2.point_eq hP ▸ q.2.2), fun z => ⟨P, ⟨lx, ly, hP⟩, v.1, v.2, e.2 z⟩⟩
  have cmp {m' X ZZ} (z : ZZ ≠ 0) (c' : Constant K.D m' K.free) (hX : El K m' 2 2 X) (hZ : El K m' 1 4 ZZ) (e : slotOf m' 17 = beNat (half rs 0))
      (d : C.EcdsaValid P (Exec.bits2int C.toParams (bl h.val) : ℕ) (beNat (half rs 0)) (beNat (half rs 1)) ↔ Matches C (beNat (half rs 0)) X ZZ) (fin : machine.Memory → curve.Work) :
      (do let (u, m2) ← curve.Curve.compare c m'; ok (u, fin m2)) ⦃ y => y.1 = .Ok () ↔ ∃ P, Names C (half point 0) (half point 1) P ∧ Valid C P (bl h.val) (half rs 0) (half rs 1) ⦄ := by
    apply spec_bind (compare_spec g f R z c' hX hZ (e ▸ v.1.1) (e ▸ v.1.2)); rintro ⟨u, m2⟩ hu
    exact (spec_ok _).2 (hu.trans (by rw [e, iff d]))
  plain
  simp only [back]
  obtain ⟨_, _, _, sh, es, -, -, -, hs⟩ := r.params.shapes
  rw [show c.c.shapes.index_usize 3#usize = ok sh by simp [Std.Array.index_usize, es]]
  obtain ⟨t0, a0, b0⟩ := r.public'
  plain
  apply spec_bind (step_by fun _ _ _ o => run13 g f R c1 o rfl hv.1 hv.2.1)
  intro ma ⟨_, _, ca, ⟨x1, x2, x3, ba, Sa⟩, qa, da⟩
  apply spec_bind (pick_one g f R p hs a0 b0 da); intro mb ⟨bb, pb, _⟩
  have y2 : slotOf mb 18 = slotOf m 18 := (bb.slot (by decide)).trans x2
  apply spec_bind (step_by fun _ _ _ o => run14 g f R (bb.constant f ca) o Z0 sc tt (bb.both p (by decide) (ba b1)) (bb.scale p (Sa _ _ (S1 _ _ S0))) (y2.trans_lt hv.2.1) rfl a0.1 hv.1 (fun w => by rw [bb.slot (by decide), y2]; exact qa w) pb)
  intro mc ⟨_, _, cc, ⟨w1, w2, w3, bc, Sc⟩, X0, ZZ0, w4, hX0, hZ0, dc⟩
  simp only at cc w1 w2 w3 bc Sc w4 hX0 hZ0 x1 x3
  have v1 : slotOf mc 17 = slotOf m 17 := by rw [w1, bb.slot (by decide), x1]
  have v2 : slotOf mc 18 = slotOf m 18 := w2.trans y2
  have v3 : slotOf mc 19 = slotOf m 19 := by rw [w3, bb.slot (by decide), x3]
  simp only [w4, ZMod.val_eq_zero]
  split <;> rename_i zc; swap
  · exact cmp zc cc hX0 hZ0 (v1.trans e0) (matches_iff v.1.1 v.1.2 v.2.1 v.2.2 hv (by rwa [y2] at dc) zc) _
  apply spec_bind (apart_spec g f fc fp r hP.ne_zero Z0 sc tt cc (bc (bb.both p (by decide) (ba b1))) (Sc _ _ (bb.scale p (Sa _ _ (S1 _ _ S0)))) v.1.1 v.1.2 v.2.1 v.2.2 (by rw [v2, v3]; exact hv))
  rintro ⟨z, md⟩ h'
  cases z with
  | Err _ => plain; exact (spec_ok _).2 ⟨nofun, fun n => (h' ((iff Iff.rfl).1 n)).elim⟩
  | Ok _ => obtain ⟨cd, ed, X, ZZ, z, hX, hZ, d⟩ := h'; plain; exact cmp z cd hX hZ (ed.trans (v1.trans e0)) d _

theorem sum_by_spec {c : curve.Curve L} (r : Made K c) (t : K.D.has 3 ∨ K.D.has 6) {m u} (hu : Summing K.D u) (hc : Constant K.D m K.free u) {Q : C.Point}
    (hx : slotOf m 25 < C.p) (hy : slotOf m 26 < C.p) (hQ : IsAff Q (slotOf m 25 : C.F) (slotOf m 26)) (hz : slotOf m 27 = 1) (hb : Both K m) (h1 : slotOf m 19 < C.n) (h2 : slotOf m 18 < C.n)
    (z1 : slotOf m 19 ≠ 0) (z2 : slotOf m 18 ≠ 0) : curve.Curve.sum_by c m ⦃ y => y.1 = true ∧ Constant K.D y.2 K.free u ∧ slotOf y.2 17 = slotOf m 17 ∧ ∃ X ZZ : C.F, slotOf y.2 20 = ZZ.val ∧
      El K y.2 2 2 X ∧ El K y.2 1 4 ZZ ∧ Decides ((2 * (slotOf m 19 : ℕ) : C.S) • C.G + (2 * (slotOf m 18 : ℕ) : C.S) • Q) X ZZ ⦄ := by
  have p := Picky.of fp
  have R := r.ready
  unfold curve.Curve.sum_by
  rw [show field.Field.opens c.c.field = ok (K.D.has 6) by rw [R.params.field, f.opens.1], bind_tc_ok]
  split <;> rename_i n6
  · have up {i} := hu.public (i := i) (.inr ⟨n6, f.opens.2 n6⟩)
    have ne : K.D.programs.getD 21 [] ≠ [] := by
      have := f.base; simp only [fineBase, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne] at this
      simpa [Dump.run, Dump.plain, Dump.make, Dump.place, n6] using this.1.2 18 (by decide)
    obtain ⟨lo, pre⟩ := R.programs.2 ne
    have lt : (c.start.val[15]!).val - 13 < c.programs.length := by
      by_contra q; rw [List.drop_eq_nil_of_le (by simpa [nl] using q), List.prefix_nil] at pre; exact ne pre
    have := c.start.property
    rw [getElem!_pos c.start.val 15 (by scalar_tac)] at lo pre lt
    unfold curve.OPEN_WORDS
    step as ⟨j, hj⟩; step as ⟨s, hs⟩
    simp only [hj] at hs
    step as ⟨o, ho⟩; step as ⟨prog, hp, _⟩
    plain
    rw [R.params.field]
    apply spec_bind (run18' g hc (by simp) n6 (by rw [nl, hp, ho, hs, List.map_drop]; exact pre) hx hy hQ hz h1 h2 z1 z2 (up (by simp))); rintro ⟨_, m1, _⟩ ⟨c1, e1, b1, pr⟩
    plain
    apply spec_bind (text_spec f); intro tb ha
    apply spec_bind (run15' g f R c1 (by simp) n6 hj (b1 hb) pr ha (up (by simp))); rintro ⟨_, _, _⟩ ⟨o, c2, e2, z⟩
    exact (spec_ok _).2 ⟨o, c2, e2.trans e1, z⟩
  replace n6 : K.D.has 6 = false := by simpa using n6
  replace t : K.D.has 3 := by simpa [n6] using t
  rw [show field.Field.sums c.c.field = field.Field.sums K.f by rw [R.params.field]]
  apply spec_bind (sums_spec g f); intro b e
  split <;> rename_i q
  · rw [R.params.field]
    apply spec_bind (text_spec f); intro tb ha
    plain
    apply spec_bind ROUTINE_SUM_val; intro j hj
    apply spec_bind (run15 g f R hc (by simp) n6 (by simp_all) t hj hx hy hQ hz hb h1 h2 z1 z2 ha (hu.public (.inl t) (by simp))); rintro ⟨_, _, _⟩ h
    exact (spec_ok _).2 h
  have ns : K.D.sums = false := by simp_all
  have hi {i} := hu.public (i := i) (.inl t)
  obtain ⟨_, _, _, sh, es, -, -, -, hs⟩ := r.params.shapes
  obtain ⟨t0, a0, b0⟩ := r.public'
  plain
  apply spec_bind TIMES_KEY_val; intro j hj
  apply spec_bind (step_by fun _ _ _ o => run18 g f R hc o n6 t hj hx hy hQ hz h2 z2 (hi (by simp)))
  intro m1 ⟨_, _, c2, e1, e2, e3, b2, E, v, E0, ov, s4⟩
  simp only at c2 e1 e2 e3 b2 s4
  apply spec_bind (step_by fun _ _ _ o => run11 g f R c2 o rfl (e3.trans_lt h1) (hi (by simp [ns])))
  intro m2 ⟨_, _, c3, f1, _, b3, _, s5, dg⟩
  simp only at c3 f1 b3 s5 dg
  rw [show c.c.shapes.index_usize 3#usize = ok sh by simp [Std.Array.index_usize, es]]
  plain
  apply spec_bind (pick_one g f R p hs a0 b0 dg); intro m3 ⟨bl, pt, st⟩
  have s6 := s5 v E s4
  apply spec_bind (run7 g f R (bl.constant f c3) (by simp) rfl a0 (bl.both p (by decide) (b3 (b2 hb)))
    ⟨bl.el p (by decide) s6.1, bl.el p (by decide) s6.2.1, bl.el p (by decide) s6.2.2.1, bl.el p (by decide) s6.2.2.2⟩ (k₁ := slotOf m1 19) (e3.trans_lt h1) (e3.trans_ne z1) E0 ov st pt (hi (by simp [ns])))
  rintro ⟨_, m4, _⟩ ⟨o, c4, g1, -, -, -, _, X, ZZ, -, g4, hX, hZ, s1, -⟩
  exact (spec_ok _).2 ⟨o, c4, by rw [show slotOf m4 17 = _ from g1, bl.slot (by decide), f1, e1], X, ZZ, g4, hX, hZ, by rwa [add_comm, e3] at s1⟩

theorem verify_spec {c : curve.Curve L} (r : Made K c) w point h rs : curve.Curve.verify c w point h rs ⦃ y =>
    Answer C [] [] (bl h.val) (half point 0) (half point 1) (half rs 0) (half rs 1) 0 3 [status y.1] ⦄ := by
  have R := r.ready
  have V := fun w => once_spec g f fc fp r w point h rs
  refine spec_mono (P₀ := fun y => y.1 = .Ok () ↔ ∃ P, Names C (half point 0) (half point 1) P ∧ Valid C P (bl h.val) (half rs 0) (half rs 1)) ?_ fun _ => status_of
  unfold curve.Curve.verify
  apply spec_bind TIMES_val; intro i hi
  rw [show field.Field.has c.c.field = field.Field.has K.f by rw [R.params.field], show field.Field.opens c.c.field = ok (K.D.has 6) by rw [R.params.field, f.opens.1]]
  apply spec_bind (has_spec g i (by omega)); intro b e
  rw [hi] at e
  have either {P Q : Result (core.result.Result Unit curve.Error × curve.Work)} {S} (p : K.D.has 3 ∨ K.D.has 6 → P ⦃ S ⦄) (q : Q ⦃ S ⦄) :
      (if b = true then P else do let z ← ok (K.D.has 6); if z = true then P else Q) ⦃ S ⦄ := by
    split <;> rename_i hb; · exact p (.inl (e ▸ hb))
    rw [bind_tc_ok]
    split <;> rename_i h6; exacts [p (.inr h6), q]
  refine either (fun t => ?_) (V _)
  have t' : K.D.has 3 ∨ K.D.has 6 ∧ K.D.divides = false := t.imp_right fun z => ⟨z, f.opens.2 z⟩
  plain
  apply spec_bind (point_words point (by rw [r.size]; exact bytes_le g)); intro a ⟨x, y, ha, hx, hy⟩
  apply spec_bind (bare_spec g f R w.p _ a ha _ false); rintro ⟨z, q, _⟩ ⟨c0, z0⟩
  rw [hx, hy] at z0
  cases z with
  | Err _ => plain; exact (spec_ok _).2 ⟨nofun, fun ⟨P, n, _⟩ => (z0 ⟨n.1, n.2.1⟩).elim⟩
  | Ok _ =>
  obtain ⟨l1, l2, sx, sy, sz, sb, -⟩ := z0
  have lt := And.intro l1 l2
  plain
  apply spec_bind (sum_lean g f R.params c0); intro m0 ⟨u, hu, c1, o⟩
  have pu : Public K.D u := fun i h => hu.public t' (.inl (by revert h; simp; omega))
  have same {i} (h : 12 ≤ i) : slotOf m0 i = slotOf q.m i := o.slot (.inr (by omega))
  rw [← same (by decide)] at sx sy sz sb
  apply spec_bind POINT_CHECK_val; intro j hj
  apply spec_bind (run_of (run16 g f R c1 (by simp) t hj (sx ▸ lt.1) (sy ▸ lt.2) sb (hu.public t' (by simp)))); rintro ⟨_, m1, _⟩ ⟨b', -, rfl, c2, pt, -, on⟩
  rw [sx, sy] at on
  cases b'
  · plain; exact (spec_ok _).2 ⟨nofun, fun ⟨_, n, _⟩ => nomatch on.2 (offBy_zero.2 n.2.2.eqn)⟩
  obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn (offBy_zero.1 (on.1 rfl))
  plain
  apply spec_bind (scalars_spec g f R c2 h rs pu); rintro ⟨z, m⟩ ⟨c3, ⟨-, pt'⟩, z1⟩
  simp only at c3 pt pt' z1
  split at z1 <;> rename_i v; swap
  · subst z1; plain; exact (spec_ok _).2 ⟨nofun, fun ⟨_, _, n⟩ => (v ⟨n.1, n.2.1⟩).elim⟩
  obtain ⟨rfl, b1, e0, hv⟩ := z1
  have p := pt.trans pt'
  rw [← show slotOf m 25 = _ from p 0 (by decide)] at sx; rw [← show slotOf m 26 = _ from p 1 (by decide)] at sy; rw [← show slotOf m 27 = _ from p 2 (by decide)] at sz
  plain
  split <;> rename_i z; · exact V _
  apply spec_bind (sum_by_spec g f fc fp r t hu c3 (Q := P) (sx ▸ lt.1) (sy ▸ lt.2) (by rwa [sx, sy]) sz b1 hv.1 hv.2.1 z hv.2.2.1); rintro ⟨_, m2⟩ ⟨rfl, c4, e1, X, ZZ, e2, hX, hZ, d⟩
  simp only at c4 e1 e2 hX hZ
  plain
  simp only [e2, ZMod.val_eq_zero]
  split <;> rename_i zz; · exact V _
  have i0 := e1.trans e0
  apply spec_bind (compare_spec g f R zz c4 hX hZ (i0 ▸ v.1.1) (i0 ▸ v.1.2) pu); rintro ⟨y, m4⟩ hy'
  exact (spec_ok _).2 (hy'.trans (by
    rw [i0, ← matches_iff v.1.1 v.1.2 v.2.1 v.2.2 hv d zz]
    exact ⟨fun z => ⟨P, ⟨lt.1, lt.2, hP⟩, v.1, v.2, z⟩, fun ⟨_, p, q⟩ => p.2.2.point_eq hP ▸ q.2.2⟩))

theorem verify_prepared_spec {c : curve.Curve L} (r : Made K c) {T} re w (key : curve.Key T L) x y ok h rs (k : ok = 1 ∧ Keyed K re key x y ∨ ok = 0 ∧ Foreign K re key.1 28199) :
    curve.Curve.verify_prepared re c w key h rs ⦃ z => Answer C [] [] (bl h.val) x y (half rs 0) (half rs 1) ok 4 [status z.1] ⦄ := by
  have p := Picky.of fp
  have R := r.ready
  obtain ⟨cb, pt⟩ := key
  refine spec_mono (P₀ := fun z => z.1 = .Ok () ↔ ok ≠ 0 ∧ ∃ P, Names C x y P ∧ Valid C P (bl h.val) (half rs 0) (half rs 1)) ?_ fun _ => status_of
  unfold curve.Curve.verify_prepared; plain
  obtain ⟨rfl, rfl, rfl, P, t', hP, a', b'⟩ | ⟨rfl, k⟩ := k; swap
  · apply spec_bind ((tables_spec R re cb 28199#usize (by simp)).2 k); rintro _ rfl
    plain; exact (spec_ok _).2 ⟨nofun, fun n => (n.1 rfl).elim⟩
  apply spec_bind ((tables_spec R re cb 28199#usize (by simp)).1 _ _ _ b'); rintro _ ⟨tb, rfl, -, b', -⟩
  plain
  apply spec_bind (tables_memory f r.params w.p); rintro ⟨m0, _⟩ ⟨c0, rfl⟩
  apply spec_bind (two_combs_spec f _ c0); intro m0 c0
  apply spec_bind (scalars_spec g f R c0 h rs); rintro ⟨z, m⟩ ⟨c1, -, z1⟩
  simp only at c1 z1
  split at z1 <;> rename_i v; swap
  · subst z1; plain; exact (spec_ok _).2 ⟨nofun, fun ⟨_, _, _, n⟩ => (v ⟨n.1, n.2.1⟩).elim⟩
  obtain ⟨rfl, b1, e0, hv⟩ := z1
  plain
  apply spec_bind (step_by fun _ _ _ o => run4 g f R c1 o rfl hv.1 hv.2.1)
  intro m1 ⟨_, _, c2, e1, b2, dg⟩
  simp only at c2 e1 b2 dg
  obtain ⟨sh, _, _, _, es, hs, -⟩ := r.params.shapes
  rw [show c.c.shapes.index_usize 0#usize = .ok sh by simp [Std.Array.index_usize, es]]
  obtain ⟨t0, a0, b0⟩ := r.public'
  plain
  apply spec_bind (pick_two g f R p hs a0 b0 a'.1 b' dg); intro m2 ⟨bl, pt', st⟩
  apply spec_bind (step_by fun _ _ _ o => run5 g f R (bl.constant f c2) o rfl a0 a'.1 hv.1 hv.2.1 (bl.both p le_rfl (b2 b1)) st pt')
  intro m3 ⟨_, _, c3, e2, X, ZZ, e3, hX, hZ, dc⟩
  simp only at c3 e2 e3 hX hZ
  simp only [e3, ZMod.val_eq_zero, one_ne_zero, ne_eq, not_false_eq_true, true_and]
  split <;> rename_i z
  · refine spec_mono (verify_spec g f fc fp r _ pt h rs) fun y e => ?_
    have := (status_of (x := y.1) Iff.rfl).symm.trans e
    by_cases a : y.1 = .Ok () <;> by_cases b : ∃ P, Names C (half pt 0) (half pt 1) P ∧ Valid C P (Aeneas.bl h.val) (half rs 0) (half rs 1) <;> simp only [a, b] at this ⊢ <;> cases this
  · have i0 : slotOf m3 17 = beNat (half rs 0) := by rw [e2, bl.slot (by decide), e1, e0]
    have e := matches_iff v.1.1 v.1.2 v.2.1 v.2.2 hv dc z
    apply spec_bind (compare_spec g f R z c3 hX hZ (i0 ▸ v.1.1) (i0 ▸ v.1.2)); rintro ⟨u, m4⟩ hu
    exact (spec_ok _).2 (hu.trans (by rw [i0, ← e]; exact ⟨fun z => ⟨P, hP, v.1, v.2, z⟩, fun ⟨_, p, q⟩ => p.2.2.point_eq hP.2.2 ▸ q.2.2⟩))

end NistP.Small.Aeneas
