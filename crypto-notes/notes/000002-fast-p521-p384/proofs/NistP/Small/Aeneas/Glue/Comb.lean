import NistP.Small.Aeneas.Glue.Once
/-! # comb_of -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
open Expect (places)
set_option exponentiation.threshold 600
variable {C : Curve} {K : Kit C} {L : Usize}

def fineComb (D : Dump) : Bool := decide (fineOnce D) && [0, 1, 3].all fun i => let s := (D.comb i).shape
  (List.range s.count).all (fun m => s.first (m + 1) - s.first m < 10) && match D.writers.getD i [] with
  | .run p :: l => p == D.programs.getD 13 [] && walks D i l (places s false) none
  | _ => false

theorem shows_tail {X : Format C.p} {y x a d r} (h : Shows X y (x :: a) (d :: r)) : Shows X y a r := by
  obtain ⟨_, _ | ⟨-, t⟩, e⟩ := h
  exact ⟨_, t, (List.cons.inj e).2⟩

theorem groups_elem (D : Dump) : ∀ l, ∀ a ∈ (groups D l).2, ∃ c e, a = .elem c (D.form.element e)
  | [] => nofun
  | x :: l => by
    have ih := groups_elem D l
    unfold groups at ih ⊢
    rw [List.foldr_cons]
    split
    · nofun
    · simp only [List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons]
      exact ⟨fun _ _ => ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, nofun⟩, ih⟩
    · exact ih
theorem shows_cool {m l r} (h : Shows K.X (wl m.val) (groups K.D l).2 r) : Shows K.X (wl (cool m).val) (groups K.D l).2 r := by
  obtain ⟨vs, h, e⟩ := h
  refine ⟨vs, List.forall₂_of_length_eq_of_get h.length_eq fun j a b => ?_, e⟩
  have := h.get a b
  obtain ⟨c, x, q⟩ := groups_elem _ _ _ (List.get_mem _ ⟨j, a⟩)
  rw [q] at this ⊢
  exact ⟨words_same (cool_same (K := K) m [.fixed x 0] · <| by simpa [Dump.cells] using ·) ▸ this.1, this.2⟩

/-- The test on the curve as the first run of a writer. -/
theorem kept_first (g : K.Good) (f : Fine K) (fc : fineComb K.D) {c : curve.Curve L} (r : Ready K c) {i} (hi : i ∈ [0, 1, 3]) {j : Usize} (hj : j.val = 13) {m} (tb) (hc : Constant K.D m K.free)
    (hx : slotOf m 17 < C.p) (hy : slotOf m 18 < C.p) (hb : slotOf m 20 = (4 * C.b : C.F).val) (hf : 0 < slotOf m 19 ∧ slotOf m 19 < C.p) {P : C.Point} (hP : IsAff P (slotOf m 17 : C.F) (slotOf m 18)) :
    ∃ l, List.Forall₂ (fun a q => Over (if i = 3 then slotOf m 19 else 1 : C.F) (entryOf (K.D.comb i).shape P a) q) (places (K.D.comb i).shape false) l ∧ (places (K.D.comb i).shape false).Nodup ∧
      curve.Curve.step c j m tb ⦃ m' => Constant K.D m' K.free ∧ Ahead K i (K.D.writers.getD i []).tail m' ((places (K.D.comb i).shape false).zip l) none ⦄ := by
  have i2 : i ≠ 2 := by simp at hi; omega
  obtain ⟨_, ⟨Z, _, -, z, ⟨l, hl, rfl⟩, rfl⟩, ch⟩ := g.obeys.builds i hi m P hc hx hy hb hP fun _ => hf
  rw [z i2] at hl
  simp only [beq_false_of_ne i2, Bool.false_eq_true, if_false, List.append_nil] at hl ch
  obtain ⟨few, w⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 fc).2 i hi)
  refine ⟨l, hl, places_nodup _ (by simpa using few), step_of fun a b out _ _ ho => ?_⟩
  split at w
  case h_2 => cases w
  rename_i p evs e
  obtain ⟨rfl, wk⟩ : p = K.D.programs.getD 13 [] ∧ walks K.D i evs (places (K.D.comb i).shape false) none := by simpa using w
  obtain ⟨prog, hp, eq⟩ := call_eq f r (j := j) (by omega)
  rw [pieces_eq i2 e] at ch
  rw [e]
  refine eq _ _ _ _ _ (spec_mono (ch prog tb a b out (hj ▸ hp) (by simp [ho])) fun y ⟨k, s, ch⟩ => ⟨k.cool f.free.2, ?_, nofun, ?_⟩)
  · exact (List.map_fst_zip hl.length_eq.le).symm ▸ wk
  · exact (List.map_snd_zip hl.length_eq.ge).symm ▸ ⟨shows_cool (shows_tail s), ch _ (warmed_cool _)⟩

/-- The point (x, y) passes the test on the curve, run from a memory m₀ with the point, 4b and the factor, or is refused. -/
theorem enter_spec (g : K.Good) (f : Fine K) {c : curve.Curve L} (r : Ready K c) {m} (hm : Constant K.D m K.free) (point : Std.Array Nine 2#usize) {x y : Nine} (hp : point.val = [x, y]) seed :
    curve.Curve.enter c m point seed ⦃ z => Constant K.D z.2 K.free ∧
      match z.1 with
      | .Ok _ => num x.val < C.p ∧ num y.val < C.p ∧ (∃ P : C.Point, IsAff P (num x.val : C.F) (num y.val)) ∧ ∃ m₀ tb, ∃ j : Usize, j.val = 13 ∧ Constant K.D m₀ K.free ∧
          slotOf m₀ 17 = num x.val ∧ slotOf m₀ 18 = num y.val ∧ slotOf m₀ 20 = (4 * C.b : C.F).val ∧ slotOf m₀ 19 = factorFor true (bl seed.val) ∧ (0 < slotOf m₀ 19 ∧ slotOf m₀ 19 < C.p) ∧
          curve.Curve.step c j m₀ tb = ok z.2
      | .Err _ => ¬ (num x.val < C.p ∧ num y.val < C.p ∧ ∃ P : C.Point, IsAff P (num x.val : C.F) (num y.val)) ⦄ := by
  have k := g.ok.of false
  obtain ⟨sl, s4, sn, hsl⟩ := seed_words seed
  unfold curve.Curve.enter
  have ep : slotOf m 0 = C.p := (hm.slot f (by decide)).trans k.p
  simp only [machine.P]
  step as ⟨a, ha⟩
  step as ⟨pp, hpp⟩
  step as ⟨_, b0, hb0, _⟩
  step as ⟨r0, hr0⟩
  obtain rfl : a = x := by simp [ha, hp]
  rw [hpp, ep] at hb0
  have nz {b : U64} {u v : ℕ} (h : b.val = if u < v then 1 else 0) : (b != 0#u64) = decide (u < v) := by
    have : b = 0#u64 ↔ b.val = 0 := by clear * -; scalar_tac
    rw [Bool.eq_iff_iff, bne_iff_ne, Ne, this, h, decide_eq_true_iff]
    split <;> simp [*]
  rw [nz hb0] at hr0
  by_cases lt1 : num a.val < C.p
  case neg =>
    rw [hr0, decide_eq_false lt1]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Bool.false_eq_true, if_false, bind_tc_ok, core.convert.FromSame.from]
    exact (spec_ok _).2 ⟨hm, fun h => lt1 h.1⟩
  rw [hr0, decide_eq_true lt1]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, if_true, bind_tc_ok]
  step as ⟨a2, ha2⟩
  step as ⟨_, b1, hb1, _⟩
  step as ⟨r0', hr0⟩
  obtain rfl : a2 = y := by simp [ha2, hp]
  rw [hpp, ep] at hb1
  rw [nz hb1] at hr0
  by_cases lt2 : num a2.val < C.p
  case neg =>
    rw [hr0, decide_eq_false lt2]
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Bool.false_eq_true, if_false, bind_tc_ok, core.convert.FromSame.from]
    exact (spec_ok _).2 ⟨hm, fun h => lt2 h.2.1⟩
  have lt := And.intro lt1 lt2
  rw [hr0, decide_eq_true lt2]
  simp only [if_true, bind_tc_ok]
  step as ⟨i3, h3⟩
  step as ⟨m1, s1, o1, _⟩
  step as ⟨i4, h4⟩
  step as ⟨m2, s2, o2, _⟩
  step as ⟨i5, h5⟩
  step as ⟨m3, s3, o3, _⟩
  rw [h3] at s1 o1; rw [h4] at s2 o2; rw [h5] at s3 o3
  apply spec_bind (factor_spec _ m3 seed sl s4 hsl)
  rintro m4 ⟨s18, o4⟩
  have c4 : Constant K.D m4 K.free := o4.constant f (by decide) (o3.constant f (by decide) (o2.constant f (by decide) (o1.constant f (by decide) hm)))
  have s16 : slotOf m4 17 = num a.val := by rw [o4.slot (by decide), o3.slot (by decide), o2.slot (by decide), s1]
  have s17 : slotOf m4 18 = num a2.val := by rw [o4.slot (by decide), o3.slot (by decide), s2]
  have s19 : slotOf m4 20 = (4 * C.b : C.F).val := by rw [o4.slot (by decide), s3, r.params.b]; exact k.b
  have sd : (bl seed.val).length = 32 := by simp [bl]
  have fe : slotOf m4 19 = factorFor true (bl seed.val) := by rw [s18, sn, factorFor, if_pos rfl, List.take_of_length_le sd.le]
  have fl : 0 < slotOf m4 19 ∧ slotOf m4 19 < C.p := by
    have := beNat_lt (bl seed.val); have := k.small.2.1
    rw [sd, show 256 ^ 32 = 2 ^ 256 by norm_num] at *; rw [s18, sn]; omega
  step as ⟨e0, _⟩
  step as ⟨j, hj⟩
  obtain ⟨m5, e5, c5, -, -, z5, -⟩ := spec_imp_exists (on_curve g f r hj e0 c4 (s16 ▸ lt.1) (s17 ▸ lt.2) s19)
  rw [e5, bind_tc_ok]
  step as ⟨a3, ha3⟩
  step as ⟨b, hz⟩
  step as ⟨r1, hr1⟩
  rw [ha3, h5] at hz
  rw [s16, s17] at z5
  by_cases on : ∃ P : C.Point, IsAff P (num a.val : C.F) (num a2.val)
  · rw [hr1, hz, decide_eq_true (z5.2 on)]
    exact ⟨c5, lt.1, lt.2, on, m4, e0, j, hj, c4, s16, s17, s19, fe, fl.1, fl.2, e5⟩
  · rw [hr1, hz, decide_eq_false (mt z5.1 on)]
    exact ⟨c5, fun h => on h.2.2⟩

/-- Comb i of the dump (3: shape 1, blind) of the point (x, y), or a refusal. -/
theorem comb_of_spec (g : K.Good) (f : Fine K) (fc : fineComb K.D) {c : curve.Curve L} (r : Ready K c) {i} (hi : i < 4) (p : comb.Program) {shape : Usize} (hs : shape.val = if i = 3 then 1 else i)
    (tb : Slice U64) (ht : Seam.words K.D i ≤ tb.length) (point : Std.Array Nine 2#usize) {x y : Nine} (hp : point.val = [x, y]) seed {blind : Bool} (hb : i ≠ 2 → blind = (i == 3))
    (hw : i = 2 → blind = true → c.windows.val.map (·.val) = [0, 0] := by simp) :
    curve.Curve.comb_of c p shape tb point seed blind ⦃ z => Constant K.D z.2.1.m K.free ∧ z.2.2.length = tb.length ∧ z.2.2.val.drop (Seam.words K.D i) = tb.val.drop (Seam.words K.D i) ∧
      match z.1 with
      | .Ok _ => num x.val < C.p ∧ num y.val < C.p ∧ ∃ P Z t, IsAff P (num x.val : C.F) (num y.val) ∧ Z ≠ 0 ∧ Begun Z (K.D.comb i).shape P t ∧ Tabled C K.D K.X K.split i z.2.2.val t ∧
          if i = 2 then Scale K z.2.1.m Z (startOf (K.D.comb i).shape t) else Z = if i = 3 then (factorFor true (bl seed.val) : C.F) else 1
      | .Err _ => ¬ (num x.val < C.p ∧ num y.val < C.p ∧ ∃ P : C.Point, IsAff P (num x.val : C.F) (num y.val)) ⦄ := by
  have k := g.ok.of false
  unfold curve.Curve.comb_of
  apply spec_bind (memory_spec f r.params p)
  rintro ⟨m, back⟩ ⟨hm, rfl : back = _⟩
  simp only [Std.uncurry]
  rw [if_neg (by unfold curve.BARE_POINT; intro z; rw [z] at hs; split at hs <;> simp at hs; omega)]
  apply spec_bind (enter_spec g f r hm point hp seed)
  rintro ⟨_ | _, m5⟩ ⟨c5, q⟩ <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, core.convert.FromSame.from, Std.uncurry] at c5 q ⊢
  swap; · exact (spec_ok _).2 ⟨c5, rfl, rfl, q⟩
  obtain ⟨lt1, lt2, ⟨P, hP⟩, m4, e0, j, hj, c4, s16, s17, s19, fe, fl, e5⟩ := q
  have lt := And.intro lt1 lt2
  have oc := on_curve g f r hj e0 c4 (s16 ▸ lt.1) (s17 ▸ lt.2) s19
  rw [e5, spec_ok, s16, s17] at oc
  obtain ⟨-, b5, k5, -, σ, η, τ, H, pl, en⟩ := oc
  obtain ⟨sa, sb, sc, sd', es, ha, ⟨hb1, hb3⟩, hc, -⟩ := r.params.shapes
  have wr : Writable (K.D.comb i).shape (i == 2) := g.ok.writable i hi
  have ft : 0 < (K.D.comb i).shape.count := (k.room i hi).count.1
  have s4' : shape.val < 4 := by rw [hs]; split <;> omega
  step as ⟨s, e⟩
  have sh : Shaped K.D i (if i = 0 then 2 else 1) s := by
    simp only [e, es]
    interval_cases i <;> simp only [show shape.val = _ from hs] <;> assumption
  rw [sh.once, r.params.field]
  by_cases i2 : i = 2
  · subst i2
    have fo : fineOnce K.D := of_decide_eq_true (Bool.and_eq_true_iff.1 fc).1
    simp only [beq_self_eq_true, if_true]
    have w0 (q : blind = true) : c.windows.index_usize 0#usize = ok 0#usize := by
      obtain ⟨z, e, q⟩ := spec_imp_exists (Array.index_usize_spec c.windows 0#usize (by simp))
      have := congrArg (·[0]?) (hw rfl ‹_›)
      rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [c.windows.property]; decide)] at this
      rw [e, q]; exact congrArg ok (UScalar.eq_of_val_eq (Option.some.inj this))
    simp +contextual only [w0, bind_tc_ok, gt_iff_lt, lt_self_iff_false, if_false, ite_self]
    step as ⟨e1, _⟩
    step as ⟨j', hj'⟩
    apply spec_bind (once_comb g f r hj' e1 c5 b5 (by rwa [k5]) hP.ne_zero pl (en P hP))
    rintro m6 ⟨c6, Z, l, z0, hl, sc6, len, el⟩
    apply spec_bind (once_tables g f fo sh m6 tb ht r.made ⟨fo.2.2.1, fo.2.2.2.2.2.2.2⟩ len el)
    intro t d
    obtain ⟨T, h1, h2, h3⟩ := d.tabled (once := true) (tail := true) rfl wr ft ht (f.tables hi) hl
    exact (spec_ok _).2 ⟨c6, d.1, d.2.1, lt.1, lt.2, P, Z, T, hP, z0, h1, h2, sc6 _ (h3 rfl)⟩
  · have i3 : i ∈ [0, 1, 3] := by simp; omega
    obtain ⟨l, hl, nd, ah⟩ := kept_first g f fc r i3 hj e0 c4 (s16 ▸ lt.1) (s17 ▸ lt.2) s19 fl (P := P) (by rwa [s16, s17])
    rw [e5, spec_ok] at ah
    rw [beq_false_of_ne i2] at wr ⊢
    simp only [Bool.false_eq_true, if_false, comb.Program.open, bind_tc_ok, hb i2]
    apply spec_bind (kept_spec g i3 nd hl.length_eq (fun _ => started) _ s tb ht rfl rfl rfl rfl sh ah)
    rintro ⟨_, p3, t⟩ ⟨c6, d⟩
    obtain ⟨x2, y2, two⟩ := NistP.exists_isAff (P := 2 • P) (by
      rw [← Nat.cast_smul_eq_nsmul C.S]; exact smul_ne_zero ((Curve.natCast_S_ne_zero_iff (C.n_prime.two_le.lt_of_ne fun e => by have := n_odd (C := C); omega)).2 two_pos) hP.ne_zero)
    obtain ⟨q, ov⟩ : ∃ q, Over (if i = 3 then slotOf m4 19 else 1 : C.F) (entryOf (K.D.comb i).shape P ((K.D.comb i).shape.count, 0)) q := ⟨_, x2, y2, by simpa only [entryOf, if_true] using two, rfl⟩
    obtain ⟨T, h1, h2, -⟩ := Done.tabled (once := false) (l := l ++ if (K.D.comb i).shape.join != 0 then [q] else []) rfl wr ft ht (by rw [f.tables hi]; simp [i2])
      (List.rel_append hl (by rw [Bool.false_or]; cases (K.D.comb i).shape.join != 0; exacts [.nil, .cons ov .nil]))
      (by rwa [← List.append_nil (places _ _), List.zip_append hl.length_eq, List.zip_nil_left, List.append_nil])
    refine (spec_ok _).2 ⟨c6, d.1, d.2.1, lt.1, lt.2, P, _, T, hP, ?_, h1, h2, by rw [if_neg i2, fe]⟩
    split
    · exact mt (ZMod.natCast_eq_zero_iff _ _).1 (Nat.not_dvd_of_pos_of_lt fl.1 fl.2)
    · exact one_ne_zero

theorem power_zero : curve.power 0#usize ⦃ r => num r.val = 1 ⦄ := by
  unfold curve.power
  step as ⟨i8, e8⟩; step as ⟨i7, e7⟩; step as ⟨i9, e9⟩; step as ⟨pw, ep⟩
  obtain rfl : i7 = 0#usize := UScalar.eq_of_val_eq e7
  obtain rfl : i9 = 1#u64 := UScalar.eq_of_val_eq (by simp [e9, e8, U64.size, U64.numBits])
  subst ep; decide +kernel

theorem point_slots : curve.POINT = ok 25#usize ∧ 25#usize + 1#usize = ok 26#usize ∧ 25#usize + 2#usize = ok 27#usize := by
  have one {x : Result Usize} {a : Usize} (h : x ⦃ y => y.val = a.val ⦄) : x = ok a := by obtain ⟨_, e, q⟩ := spec_imp_exists h; rw [e, UScalar.eq_of_val_eq q]
  exact ⟨one POINT_val, one (by step*), one (by step*)⟩

set_option maxHeartbeats 400000 in
/-- The point (x, y) in the slots from POINT on, or a refusal. -/
theorem bare_spec (g : K.Good) (f : Fine K) {c : curve.Curve L} (r : Ready K c) (p : comb.Program) (tb : Slice U64) (point : Std.Array Nine 2#usize) {x y : Nine} (hp : point.val = [x, y]) seed blind :
    curve.Curve.comb_of c p curve.BARE_POINT tb point seed blind ⦃ z => Constant K.D z.2.1.m K.free ∧
      match z.1 with
      | .Ok _ => num x.val < C.p ∧ num y.val < C.p ∧ slotOf z.2.1.m 25 = num x.val ∧ slotOf z.2.1.m 26 = num y.val ∧ slotOf z.2.1.m 27 = 1 ∧ slotOf z.2.1.m 20 = K.D.b ∧
          0 < slotOf z.2.1.m 19 ∧ slotOf z.2.1.m 19 < C.p
      | .Err _ => ¬ (num x.val < C.p ∧ num y.val < C.p) ⦄ := by
  have k := g.ok.of false
  obtain ⟨sl, s4, sn, hsl⟩ := seed_words seed
  unfold curve.Curve.comb_of
  apply spec_bind (memory_spec f r.params p)
  rintro ⟨m, back⟩ ⟨hm, rfl : back = _⟩
  have ep : slotOf m 0 = C.p := (hm.slot f (by decide)).trans k.p
  simp only [machine.P, if_true]
  step as ⟨a, ha⟩
  step as ⟨pp, hpp⟩
  step as ⟨_, b0, hb0, _⟩
  step as ⟨r0, hr0⟩
  obtain rfl : a = x := by simp [ha, hp]
  rw [hpp, ep] at hb0
  have nz {b : U64} {u v : ℕ} (h : b.val = if u < v then 1 else 0) : (b != 0#u64) = decide (u < v) := by
    have : b = 0#u64 ↔ b.val = 0 := by clear * -; scalar_tac
    rw [Bool.eq_iff_iff, bne_iff_ne, Ne, this, h, decide_eq_true_iff]
    split <;> simp [*]
  rw [nz hb0] at hr0
  by_cases lt1 : num a.val < C.p
  case neg =>
    rw [hr0, decide_eq_false lt1]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Bool.false_eq_true, if_false, bind_tc_ok, core.convert.FromSame.from]
    exact (spec_ok _).2 ⟨hm, fun h => lt1 h.1⟩
  rw [hr0, decide_eq_true lt1]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, if_true, bind_tc_ok]
  step as ⟨a2, ha2⟩
  step as ⟨_, b1, hb1, _⟩
  step as ⟨r0', hr0⟩
  obtain rfl : a2 = y := by simp [ha2, hp]
  rw [hpp, ep] at hb1
  rw [nz hb1] at hr0
  by_cases lt2 : num a2.val < C.p
  case neg =>
    rw [hr0, decide_eq_false lt2]
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Bool.false_eq_true, if_false, bind_tc_ok, core.convert.FromSame.from]
    exact (spec_ok _).2 ⟨hm, fun h => lt2 h.2⟩
  have lt := And.intro lt1 lt2
  rw [hr0, decide_eq_true lt2]
  simp only [if_true, bind_tc_ok]
  step as ⟨i5, h5⟩
  step as ⟨m3, s3, o3, _⟩
  apply spec_bind (factor_spec _ m3 seed sl s4 hsl)
  rintro m1 ⟨s18, o1⟩
  step as ⟨i3, h3⟩
  step as ⟨m2, _, o2, _⟩
  step as ⟨i4, h4⟩
  step as ⟨m4, _, o4, _⟩
  rw [h5] at s3 o3; rw [h3] at o2; rw [h4] at o4
  have c4 : Constant K.D m4 K.free := o4.constant f (by decide) (o2.constant f (by decide) (o1.constant f (by decide) (o3.constant f (by decide) hm)))
  have s19 : slotOf m4 20 = (4 * C.b : C.F).val := by rw [o4.slot (by decide), o2.slot (by decide), o1.slot (by decide), s3, r.params.b]; exact k.b
  rw [← o2.slot (i := 19) (by decide), ← o4.slot (i := 19) (by decide)] at s18
  have sd : (bl seed.val).length = 32 := by simp [bl]
  have fl : 0 < slotOf m4 19 ∧ slotOf m4 19 < C.p := by
    have := beNat_lt (bl seed.val); have := k.small.2.1
    rw [sd, show 256 ^ 32 = 2 ^ 256 by norm_num] at *; rw [s18, sn]; omega
  simp only [point_slots, bind_tc_ok]
  apply spec_bind (set_slot_spec _ _ _ (by decide)); rintro m5 ⟨s5 : slotOf m5 25 = _, o5 : Only 250 259 _ _, -⟩
  apply spec_bind (set_slot_spec _ _ _ (by decide)); rintro m6 ⟨s6 : slotOf m6 26 = _, o6 : Only 260 269 _ _, -⟩
  apply spec_bind power_zero; rintro a3 e3
  apply spec_bind (set_slot_spec _ _ _ (by decide)); rintro m7 ⟨s7 : slotOf m7 27 = _, o7 : Only 270 279 _ _, -⟩
  refine (spec_ok _).2 ?_
  have back {i} (h : i < 25) : slotOf m7 i = slotOf m4 i := by rw [o7.slot (by omega), o6.slot (by omega), o5.slot (by omega)]
  have b19 := back (i := 19) (by omega)
  have e25 : slotOf m7 25 = num a.val := by rw [o7.slot (by omega), o6.slot (by omega), s5]
  have e26 : slotOf m7 26 = num a2.val := by rw [o7.slot (by omega), s6]
  have e27 : slotOf m7 27 = 1 := s7.trans e3
  have e20 : slotOf m7 20 = K.D.b := by rw [back (by omega), s19]; exact k.b.symm
  exact ⟨o7.constant f (by omega) (o6.constant f (by omega) (o5.constant f (by omega) c4)), lt1, lt2, e25, e26, e27, e20, fl.1.trans_eq b19.symm, b19.trans_lt fl.2⟩

end NistP.Small.Aeneas
