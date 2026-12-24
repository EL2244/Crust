import NistP.Small.Aeneas.Extra.Bases
import NistP.Small.Aeneas.Extra.Modular
import NistP.Small.Aeneas.Extra.Decompress
/-! # equal_to, half_size, check_claim and verify_even -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}
open Dump Expect Classical
open curve.public (Outcome)

theorem spec_both {α} {x : Result α} {P Q} (a : x ⦃ P ⦄) (b : x ⦃ Q ⦄) : x ⦃ y => P y ∧ Q y ⦄ := by
  obtain ⟨y, e, p⟩ := spec_imp_exists a
  rw [e, spec_ok] at b ⊢; exact ⟨p, b⟩
theorem slot_lt (m i) : slotOf m i < 2 ^ 576 := by
  have : ∀ l : List W, number l < 2 ^ (64 * l.length) := fun l => by
    induction l with
    | nil => simp [number]
    | cons a l ih => have := a.isLt; simp only [number, List.foldr_cons, List.length_cons, Nat.mul_succ, pow_add] at ih ⊢; nlinarith
  simpa [slotOf, words, number9] using this (words (wl m.val) (number9 (slot i)))
theorem same_ok (o : Outcome) : curve.public.Outcome.Insts.CoreCmpPartialEqOutcome.eq o .Same = ok (decide (o = .Same)) := by
  cases o <;> simp [Outcome.Insts.CoreCmpPartialEqOutcome.eq, Outcome.read_discriminant]
theorem unknown_ok (o : Outcome) : core.cmp.PartialEq.ne.trait_default curve.public.Outcome.Insts.CoreCmpPartialEqOutcome o .Unknown = ok (decide (o ≠ .Unknown)) := by
  cases o <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, Outcome.Insts.CoreCmpPartialEqOutcome.eq, Outcome.read_discriminant]
theorem extra_named : curve.public.HALVES = ok 2#usize ∧ curve.public.HALVES_SUM = ok 3#usize ∧ curve.public.EQUAL = ok 4#usize := by
  have one {x : Result Usize} {a : Usize} (h : x ⦃ y => y.val = a.val ⦄) : x = ok a := by obtain ⟨_, e, q⟩ := spec_imp_exists h; rw [e, UScalar.eq_of_val_eq q]
  refine ⟨one ?_, one ?_, one ?_⟩ <;> [unfold curve.public.HALVES; unfold curve.public.HALVES_SUM; unfold curve.public.EQUAL] <;> step*

/-- What a comparison of the sum A with the point Q says; E is the scale of the sum. -/
def Told (A Q : C.Point) (E : C.F) : Outcome → Prop
  | .Same => A = Q
  | .Different => A ≠ Q
  | .Unknown => E = 0

/-- The comb of a point seen once leaves 0 and 1 in their elements. -/
theorem once_both (g : K.Good) (f : Fine K) (fc : fineComb K.D) {c : curve.Curve L} (r : Ready K c) (p : comb.Program) (tb : Slice U64) (ht : Seam.words K.D 2 ≤ tb.length)
    (point : Std.Array Nine 2#usize) {x y : Nine} (hp : point.val = [x, y]) seed : curve.Curve.comb_of c p 2#usize tb point seed false ⦃ z => z.1 = .Ok () → Both K z.2.1.m ⦄ := by
  unfold curve.Curve.comb_of
  apply spec_bind (memory_spec f r.params p)
  rintro ⟨m, back⟩ ⟨hm, rfl : back = _⟩
  simp only [Std.uncurry]
  rw [if_neg (by unfold curve.BARE_POINT; decide)]
  apply spec_bind (enter_spec g f r hm point hp seed)
  rintro ⟨_ | _, m5⟩ ⟨c5, q⟩ <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, core.convert.FromSame.from, Std.uncurry] at c5 q ⊢
  swap; · exact (spec_ok _).2 nofun
  obtain ⟨lt1, lt2, ⟨P, hP⟩, m4, e0, j, hj, c4, s16, s17, s19, fe, fl, e5⟩ := q
  have oc := on_curve g f r hj e0 c4 (s16 ▸ lt1) (s17 ▸ lt2) s19
  rw [e5, spec_ok, s16, s17] at oc
  obtain ⟨-, b5, k5, -, σ, η, τ, H, pl, en⟩ := oc
  obtain ⟨sa, sb, sc, sd', es, ha, -, sh, -⟩ := r.params.shapes
  rw [show c.c.shapes.index_usize 2#usize = ok sc by simp [Std.Array.index_usize, es], bind_tc_ok, sh.once, r.params.field]
  have fo : fineOnce K.D := of_decide_eq_true (Bool.and_eq_true_iff.1 fc).1
  simp only [beq_self_eq_true, if_true, Bool.false_eq_true, if_false]
  step as ⟨e1, _⟩
  step as ⟨j', hj'⟩
  have kept : curve.Curve.step c j' m5 e1 ⦃ m' => Both K m' ⦄ := by
    refine step_of fun a b out _ _ ho => ?_
    let ι := laid [(40, [σ.val]), (41, [η.val]), (42, [τ.val]), (43, [H.val])] fun _ => [slotOf m5 19]
    have me : Meets C K.D.consts ι 10 := fun h => by
      obtain ⟨_, _, _, _, _, e⟩ := h [] P _ _ _ _ hP.ne_zero (en P hP) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fun _ => ⟨_, rfl, by rwa [k5]⟩
      cases e
    exact spec_mono (call_items g f r (i := 10) (few _ (by decide)) (kp := Dump.both) rfl hj' ι c5
      (by by_cases c : K.D.windows = 0 <;> simpa [c, Dump.both, Dump.plane, In, ι, laid, List.lookup, Both, InPlane, and_assoc, -CharP.cast_eq_zero] using And.intro b5 pl) nofun (.inl rfl) (.inl rfl) (by simp [ho]) (.inl me))
      fun y ⟨_, s, _⟩ => s.both (fun _ h => h) b5
  apply spec_bind (spec_both (once_comb g f r hj' e1 c5 b5 (by rwa [k5]) hP.ne_zero pl (en P hP)) kept)
  rintro m6 ⟨⟨c6, Z, l, z0, hl, sc6, len, el⟩, b6⟩
  apply spec_bind (once_tables g f fo sh m6 tb ht r.made ⟨fo.2.2.1, fo.2.2.2.2.2.2.2⟩ len el)
  exact fun t _ => (spec_ok _).2 fun _ => b6

/-- Further facts on the kit -/
structure Counting (K : Kit C) (L : Usize) : Prop where
  size : L.val = 48 ∧ C = P384 ∨ L.val = 66 ∧ C = P521
  modular : modular K.D
  R : K.R = 2 ^ (64 * ((L.val + 7) / 8))
  lifting : lifting K.D

variable {e : curve.public.Extra L} (H : Halving K e)
include H

theorem equal_spec {m} (hc : Constant K.D m K.free) {v E} (s : Sum4 K m v E) {A Q : C.Point} (o : Arrived A E v) (point : Std.Array Nine 2#usize) {x y : Nine} (hp : point.val = [x, y])
    (q : At C (num x.val) (num y.val) Q) : curve.public.Extra.equal_to e m point ⦃ z => Constant K.D z.2 K.free ∧ Told A Q E z.1 ⦄ := by
  unfold curve.public.Extra.equal_to
  rw [show point.index_usize 0#usize = ok x by simp [Std.Array.index_usize, hp], show point.index_usize 1#usize = ok y by simp [Std.Array.index_usize, hp]]
  plain; simp only [extra_named, bind_tc_ok]
  apply spec_bind (set_slot_spec _ _ _ (by decide)); intro m1 ⟨s1, o1, _⟩
  apply spec_bind (set_slot_spec _ _ _ (by decide)); intro m2 ⟨s2, o2, _⟩
  have s1 : slotOf m2 17 = num x.val := (o2.slot (.inl (by decide))).trans s1
  have s2 : slotOf m2 18 = num y.val := s2
  have el {c a u} (h : El K m c a u) : El K m2 c a u := o2.el (by decide) (o1.el (by decide) h)
  let ι := laid [(10, [num x.val]), (11, [num y.val]), (20, [v.1.val]), (21, [v.2.val]), (22, [(E ^ 2).val])] fun _ => [(E ^ 3).val]
  have S {r} (h : Says C K.D.consts ι 26 r) := h _ _ v (E ^ 2, E ^ 3) rfl rfl q.1 q.2.1 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  apply spec_bind (extra_step H.f (H.o.runs 26 (by decide)) (i' := 26) (kp := []) (j := 4#usize) rfl (by decide) (H.progs.1 (26, 4) (by simp)).1 ι (o2.constant H.f (by decide) (o1.constant H.f (by decide) hc))
    (by simpa [ι, In, laid, List.lookup, Dump.result, s1, s2, -CharP.cast_eq_zero] using ⟨el s.1, el s.2.1, el s.2.2.1, el s.2.2.2⟩) nofun (fun h => nomatch S (h [])) H.x.plan (by decide) (H.progs.1 (26, 4) (by simp)).2)
  rintro m3 ⟨b, -, c3, _, ⟨_, rfl, _, rfl, rfl⟩, s3⟩
  have z := S s3
  simp only [List.cons.injEq, and_true, Nat.reduceAdd] at z
  simp only [z.2.1, z.2.2, ZMod.val_eq_zero, pow_eq_zero_iff two_ne_zero, two_mul (num y.val : C.F)]
  split <;> rename_i z0
  · exact (spec_ok _).2 ⟨c3, z0⟩
  split <;> rename_i t
  · exact (spec_ok _).2 ⟨c3, (Half.equal_iff z0 (o z0) q.2.2).1 t⟩
  · exact (spec_ok _).2 ⟨c3, fun s => t ((Half.equal_iff z0 (o z0) q.2.2).2 s)⟩

theorem run46 {j : Usize} (hj : j.val = 11) {m tb} {a b out : Slice U8} (hc : Constant K.D m K.free) (ho : out.length = 0) {t k₁ A E v} (ht : Begun 1 (K.D.comb 0).shape C.G t) (hb : Both K m) (hs : Sum4 K m v E)
    (h1 : k₁ < C.n) (h0 : k₁ ≠ 0) (E0 : E ≠ 0) (o : Over E A v) (st : Start K m 6 (startOf (K.D.comb 0).shape t)) (p : Points K m (rowsFor C (K.D.comb 0).shape 1 t t k₁ k₁)) :
    curve.Curve.call e.of j m tb (a, b) out ⦃ y => let B := (2 * k₁ : C.S) • C.G
      y.1 = true ∧ Constant K.D y.2.1 K.free ∧ slotOf y.2.1 18 = slotOf m 18 ∧ Both K y.2.1 ∧ (∀ Z q, Scale K m Z q → Scale K y.2.1 Z q) ∧
      ∃ (u Z : C.F) (w : C.F × C.F), slotOf y.2.1 19 = u.val ∧ slotOf y.2.1 20 = (Z ^ 2).val ∧ Sum4 K y.2.1 w Z ∧ Arrived (A + B) Z w ∧ (Z = 0 → (u = 0 → A = B) ∧ (u ≠ 0 → A + B = 0)) ⦄ := by
  have P := pts_picked (t := t) (q := rowsFor C (K.D.comb 0).shape 1 t t k₁ k₁) (l := [(20, [v.1.val]), (21, [v.2.val]), (22, [(E ^ 2).val]), (23, [(E ^ 3).val]),
    (30, [(startOf (K.D.comb 0).shape t).1.val]), (31, [(startOf (K.D.comb 0).shape t).2.val])]) (by simp)
  refine spec_mono (curve_call H.f (H.o.runs 46 (by decide)) (i' := 7) (kp := [Item.number 0, .number 1] ++ Dump.both ++ Dump.scale) rfl (by decide) (H.progs.2 (46, 11) (by simp)).1 _ hc
    (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨in_both hb,
    by simpa [In, laid, List.lookup, Dump.result, Sum4, -CharP.cast_eq_zero] using hs⟩, by simpa [In, laid, List.lookup, Dump.begun, Start, -CharP.cast_eq_zero] using st⟩,
    in_points p ((rows_length ..).trans (one_mul _)) P⟩) nofun (fun s => by obtain ⟨_, _, _, z, -⟩ := s [] _ _ _ _ _ ht P ⟨rfl, rfl⟩ h1 h0 E0 o ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; cases z)
    H.x.curve.ready (by omega) (hj ▸ (H.progs.2 (46, 11) (by simp)).2) ho) ?_
  rintro y ⟨k, c, _, ⟨_, rfl, _, rfl, u0, _, rfl, e0, u1, _, rfl, e1, u2, _, rfl, e2, u3, _, rfl, e3, rfl⟩, s⟩
  obtain ⟨u, Z, w, z, q⟩ := s _ _ _ _ _ ht P ⟨rfl, rfl⟩ h1 h0 E0 o ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  simp only [List.cons.injEq, and_true, Nat.reduceAdd] at z
  exact ⟨st_zero z.1, c, k.num 1 (by simp), k.both (fun _ h => by simp [h]) hb, fun _ _ => k.scale (fun _ h => by simp [h]), u, Z, w, z.2.1, z.2.2.1,
    ⟨val_inj z.2.2.2.1 ▸ e0, val_inj z.2.2.2.2.1 ▸ e1, val_inj z.2.2.2.2.2.1 ▸ e2, val_inj z.2.2.2.2.2.2 ▸ e3⟩, q⟩

/-- apart leaves the whole sum, or fails if that is the point at infinity. -/
theorem apart_whole {m} {tb : Slice U64} {P : C.Point} {Z t2} (hP : P ≠ 0) (Z0 : Z ≠ 0) (sc : Begun Z (K.D.comb 2).shape P t2) (tt : Tabled C K.D K.X K.split 2 tb.val t2)
    (cc : Constant K.D m K.free) (b1 : Both K m) (S0 : Scale K m Z (startOf (K.D.comb 2).shape t2)) (l1 : slotOf m 19 < C.n) (l2 : slotOf m 18 < C.n) (n2 : slotOf m 18 ≠ 0) :
    curve.Curve.apart e.of m tb ⦃ y => let A := (2 * (slotOf m 18 : ℕ) : C.S) • P + (2 * (slotOf m 19 : ℕ) : C.S) • C.G
      match y.1 with
      | .Ok _ => Constant K.D y.2 K.free ∧ ∃ E v, E ≠ 0 ∧ Over E A v ∧ Sum4 K y.2 v E
      | .Err _ => A = 0 ⦄ := by
  obtain ⟨g, f, r⟩ := And.intro H.g (And.intro H.f H.x.curve)
  have p := Picky.of H.fp
  have k := g.ok.of false
  have R := r.ready
  obtain ⟨_, _, _, sh, es, -, -, -, hs⟩ := r.params.shapes
  obtain ⟨t0, a0, b0⟩ := r.public'
  unfold curve.Curve.apart; plain
  apply spec_bind (step_by fun _ _ _ o => run6 g f R cc o Z0 sc tt b1 S0 l2 rfl hP n2)
  intro m1 ⟨_, _, c2, ⟨e1, e2, e3, b2, S2⟩, E, u, E0, ov, s4⟩
  simp only at c2 e1 e2 e3 b2 S2 s4
  replace b2 := b2 b1
  replace S2 := S2 _ _ S0
  split <;> rename_i z
  · exact (spec_ok _).2 ⟨c2, E, u, E0, by simpa [← e3, z] using ov, s4⟩
  apply spec_bind (step_by fun _ _ _ o => run11 g f R c2 o rfl (e3.trans_lt l1))
  intro m2 ⟨_, _, c3, f1, f2, b3, S3, s5, dg⟩
  simp only at c3 f1 f2 b3 S3 s5 dg
  rw [show e.of.c.shapes.index_usize 3#usize = ok sh by simp [Std.Array.index_usize, es]]
  plain
  apply spec_bind (pick_one g f R p hs a0 b0 dg); intro m3 ⟨bl, pt, st⟩
  have s6 := s5 u E s4
  apply spec_bind (run_of (run46 H rfl (bl.constant f c3) (by simp) a0 (bl.both p (by decide) (b3 b2))
    ⟨bl.el p (by decide) s6.1, bl.el p (by decide) s6.2.1, bl.el p (by decide) s6.2.2.1, bl.el p (by decide) s6.2.2.2⟩ (k₁ := slotOf m1 19) (e3.trans_lt l1) z E0 ov st pt))
  rintro ⟨_, m4, _⟩ ⟨_, -, rfl, rfl, c4, g2, b4, S4, y2, Y, w, g3, g4, s7, s1, s2⟩
  simp only at c4 g2 b4 S4 g3 g4 s7
  have i1 : slotOf m4 18 = slotOf m 18 := by rw [g2, bl.slot (by decide), f2, e2]
  rw [e3] at s1 s2
  plain
  simp only [g3, g4, ZMod.val_eq_zero, pow_eq_zero_iff two_ne_zero]
  split <;> rename_i zz; swap
  · exact (spec_ok _).2 ⟨c4, Y, w, zz, s1 zz, s7⟩
  by_cases q : y2 = 0 <;> simp only [q] <;> plain; swap
  · exact (spec_ok _).2 ((s2 zz).2 q)
  have q0 : (slotOf m 18 + slotOf m 18) % C.n ≠ 0 := fun c => by
    have : (2 : C.S) * (slotOf m 18 : ℕ) = 0 := by rw [two_mul, ← Nat.cast_add, ← ZMod.natCast_mod, c, Nat.cast_zero]
    exact mul_ne_zero two_S ((Curve.natCast_S_ne_zero_iff l2).2 (Nat.pos_of_ne_zero n2)) this
  apply spec_bind (plus_spec _ _ _ (by rw [nine_num, (slots g f c4).2]; exact i1.trans_lt l2) (by rw [nine_num, (slots g f c4).2]; exact i1.trans_lt l2) (by rw [(slots g f c4).2]; have := k.small.1; omega)); intro a2 h2
  apply spec_bind (set_slot_spec _ _ _ (by decide)); intro m5 ⟨j1, o, _⟩
  have j1 : slotOf m5 18 = (slotOf m 18 + slotOf m 18) % C.n := by rw [show slotOf m5 18 = _ from j1, h2, (slots g f c4).2, nine_num]; exact congrArg (fun x => (x + x) % C.n) i1
  apply spec_bind (step_by fun _ _ _ o' => run6 g f R (o.constant f (by decide) c4) o' Z0 sc tt ⟨o.el (by decide) b4.1, o.el (by decide) b4.2⟩
    (o.scale (by decide) (S4 _ _ (bl.scale p (S3 _ _ S2)))) (j1 ▸ Nat.mod_lt _ C.n_prime.pos) rfl hP (j1 ▸ q0))
  intro m6 ⟨_, _, c6, _, E', u', E0', ov', s8⟩
  refine (spec_ok _).2 ⟨c6, E', u', E0', ?_, s8⟩
  rw [← (s2 zz).1 q]
  convert ov' using 1
  rw [j1, ZMod.natCast_mod, Nat.cast_add, mul_add, add_smul]

theorem Halving.across : K.D.consts.across = (C.bits + 5) / 6 := by unfold Consts.across; rw [(H.g.ok.of false).bits]

variable (N : Counting K L)
include N

theorem short_scalars' (k1 k2 : Nine) (h1 : num k1.val < C.n) (h2 : num k2.val < C.n) : curve.public.Extra.short_scalars e k1 k2 ⦃ r => ∀ x ∈ r, ∃ u v, v < 2 ^ 576 ∧
    Half.Short C.n (3 * K.D.consts.across) u v ((num k2.val + num k2.val) % C.n) ∧ num x.1.val = Half.ofG C.n (num k1.val) u v ∧ num x.2.1.val = Half.both K.D.consts.across u v ∧ x.2.2.val = Half.grown u v ⦄ := by
  have room : Half.Room C K.D.consts.across := H.across ▸ Half.room H.bits
  exact short_scalars_spec (H.x.curve.params.modular H.g H.x.curve.size N.modular) (by rw [H.x.curve.params.field, H.f.bits]; rfl) (by rw [H.across]; rcases H.bits with b | b <;> rw [b] <;> decide) room.2.2.1 room.2.1 k1 k2 h1 h2
theorem halved' (b : Std.Array U8 L) (h : Nine) (eh : num h.val = K.D.consts.half) : curve.public.Curve.halved e.of b h ⦃ r => match r with
    | .Ok k => beNat (bl b.val) < C.n ∧ num k.val < C.n ∧ 2 * (num k.val : C.S) = beNat (bl b.val)
    | .Err _ => ¬ beNat (bl b.val) < C.n ⦄ := by
  have k := H.g.ok.of false
  refine spec_mono (halved_spec (H.x.curve.params.modular H.g H.x.curve.size N.modular) b h (eh ▸ k.half.1)) ?_
  rintro (x | _) q; swap; · exact not_lt.2 q
  refine ⟨q.1, q.2.1, mul_right_cancel₀ k.ne ?_⟩
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 q.2.2
  rw [← N.R, eh, Nat.cast_mul, Nat.cast_mul] at this
  linear_combination 2 * this + (beNat (bl b.val) : C.S) * k.half.2

/-- Same and Different decide the equation; with Unknown both points are on the curve. -/
theorem half_spec (w : curve.Work) (hc : Constant K.D w.p.m K.free) (pts : Std.Array (curve.Point L) 2#usize) {a r} (hp : pts.val = [a, r]) (k1 k2 : Nine) (h1 : num k1.val < C.n) (h2 : num k2.val < C.n) :
    curve.public.Extra.half_size e w pts k1 k2 ⦃ y => let Q (A B : C.Point) := Names C (half a 0) (half a 1) A ∧ Names C (half r 0) (half r 1) B
      match y.1 with
      | .Same => ∃ A B, Q A B ∧ (2 * num k1.val : C.S) • C.G + (2 * num k2.val : C.S) • A = B
      | .Different => ¬ ∃ A B, Q A B ∧ (2 * num k1.val : C.S) • C.G + (2 * num k2.val : C.S) • A = B
      | .Unknown => ∃ A B, Q A B ⦄ := by
  obtain ⟨g, f, c⟩ := And.intro H.g (And.intro H.f H.x.curve)
  have p := Picky.of H.fp
  have room : Half.Room C K.D.consts.across := H.across ▸ Half.room H.bits
  unfold curve.public.Extra.half_size; plain
  apply spec_bind (bases_spec H w pts.to_slice (by simp [hp]) hc)
  rintro ⟨_ | _, w1⟩ ⟨c1, q⟩ <;> simp only [core.result.Result.is_err, Array.val_to_slice, hp] at c1 q ⊢ <;> plain; swap
  · exact (spec_ok _).2 fun ⟨A, B, ⟨x, y⟩, _⟩ => q (by simp only [List.forall_mem_cons]; exact ⟨⟨A, x⟩, ⟨B, y⟩, nofun⟩)
  obtain ⟨b1, B, on, th⟩ := q
  have a0 : Names C (half a 0) (half a 1) (B 0) := on 0 (by simp [hp])
  have a1 : Names C (half r 0) (half r 1) (B 1) := on 1 (by simp [hp])
  rw [show pts.to_slice.length = 2 by simp [hp]] at th
  apply spec_bind (short_scalars' H N k1 k2 h1 h2)
  rintro (_ | ⟨x, y, i⟩) s
  · exact (spec_ok _).2 ⟨_, _, a0, a1⟩
  obtain ⟨u, v, hv, sh, ex, ey, ei⟩ := s _ rfl
  simp only at ex ey ei
  simp only [extra_named]; plain
  apply spec_bind (set_slot_spec _ _ _ (by decide)); intro m1 ⟨s1, o1, _⟩
  apply spec_bind (set_slot_spec _ _ _ (by decide)); intro m2 ⟨s2, o2, _⟩
  have s1 : slotOf m2 19 = Half.ofG C.n (num k1.val) u v := (o2.slot (.inr (by decide))).trans (s1.trans ex)
  have s2 : slotOf m2 18 = Half.both K.D.consts.across u v := s2.trans ey
  apply spec_bind (halves_step H rfl _ (o2.constant f (by decide) (o1.constant f (by decide) c1)) (s1 ▸ Half.ofG_lt ..)); intro m3 ⟨c3, st3, dg⟩
  obtain ⟨_, _, _, sh', es, -, -, -, hs⟩ := c.params.shapes
  obtain ⟨t0, g0, b0⟩ := c.public'
  rw [show e.of.c.shapes.index_usize 3#usize = ok sh' by simp [Std.Array.index_usize, es], bind_tc_ok]
  apply spec_bind (pick_one g f c.ready p hs g0 b0 dg); intro m4 ⟨bl, pt, _⟩
  rw [s1] at pt
  apply spec_bind (sum_step H rfl (tb := w1.once.to_slice) (T := toothOf B 2 K.D.consts.across) (A := 2 • B 0) (bl.constant f c3) (bl.both p (by decide) (st3.2.2.2.1 ⟨o2.el (by decide) (o1.el (by decide) b1.1), o2.el (by decide) (o1.el (by decide) b1.2)⟩))
    (by rw [Array.val_to_slice]; exact th.mono fun _ _ z => bl.scale p (st3.2.2.2.2 _ _ (o2.scale (by decide) (o1.scale (by decide) z)))) g0.1 (Half.ofG_lt ..) pt)
  intro m5 ⟨c5, _, E, z, _, s5, ar⟩
  rw [bl.slot (by decide), st3.2.1, s2] at ar
  rw [show pts.index_usize 0#usize = ok a by simp [Std.Array.index_usize, hp], show pts.index_usize 1#usize = ok r by simp [Std.Array.index_usize, hp]]
  plain
  have lb : L.val ≤ 72 := by rw [c.size]; exact bytes_le g
  apply spec_bind (point_words a lb); intro wa ⟨ax, ay, ea, xa, ya⟩
  apply spec_bind (point_words r lb); intro wr ⟨rx, ry, er, xr, yr⟩
  apply spec_bind (generator_spec N.size); intro wg ⟨gx, gy, eg, xg, yg⟩
  have pick : Std.Array.index_usize (Array.make 3#usize [wa, wr, wg]) i ⦃ t => ∃ x y : Nine, t.val = [x, y] ∧ At C (num x.val) (num y.val) (Half.target C B (Half.grown u v)) ⦄ := by
    have : i.val < 3 := by rw [ei]; unfold Half.grown; split_ifs <;> decide
    refine spec_mono (Array.index_usize_spec _ i (by simpa)) fun t et => ?_
    rw [← ei, et, Half.target]
    obtain ⟨j, ej⟩ : ∃ j, j = i.val := ⟨_, rfl⟩
    simp only [← ej] at this ⊢
    interval_cases j
    exacts [⟨_, _, ea, xa ▸ ya ▸ a0⟩, ⟨_, _, er, xr ▸ yr ▸ a1⟩, ⟨_, _, eg, xg ▸ yg ▸ ⟨C.gx_lt, C.gy_lt, C.G_isAff⟩⟩]
  apply spec_bind pick; intro t ⟨x', y', et, q⟩
  apply spec_bind (equal_spec H c5 s5 ar t et q)
  have eq := Half.half_size room B (k₁ := num k1.val) hv sh
  rintro ⟨_ | _ | _, _⟩ ⟨-, z⟩ <;> refine (spec_ok _).2 ?_
  exacts [⟨_, _, ⟨a0, a1⟩, eq.1 z⟩, fun ⟨A, B', ⟨x, y⟩, t⟩ => z (eq.2 (x.2.2.point_eq a0.2.2 ▸ y.2.2.point_eq a1.2.2 ▸ t)), ⟨_, _, a0, a1⟩]

theorem check_claim_spec (w : curve.Work) (cl : curve.public.Claim L) : curve.public.Extra.check_claim e w cl ⦃ y =>
    y.1 = .Ok () ↔ Claim C (half cl.key 0) (half cl.key 1) (half cl.r 0) (half cl.r 1) (bl cl.s.val) (bl cl.h.val) ⦄ := by
  obtain ⟨g, f, c⟩ := And.intro H.g (And.intro H.f H.x.curve)
  have p := Picky.of H.fp
  have k := g.ok.of false
  have lb : L.val ≤ 72 := by rw [c.size]; exact bytes_le g
  unfold curve.public.Extra.check_claim
  apply spec_bind (memory_spec f c.params w.p)
  rintro ⟨m, back⟩ ⟨hm, rfl : back = _⟩
  plain
  apply spec_bind (slot_spec m _ (by unfold machine.HALF; decide)); intro hf eh
  replace eh : num hf.val = K.D.consts.half := eh.trans (by unfold machine.HALF; exact hm.slot f (i := 8) (by decide))
  apply spec_bind (halved' H N cl.s hf eh)
  rintro (k1 | _) q1 <;> plain; swap
  · exact (spec_ok _).2 ⟨nofun, fun ⟨_, _, _, _, z, _⟩ => (q1 z).elim⟩
  apply spec_bind (halved' H N cl.h hf eh)
  rintro (k0 | _) q0 <;> plain; swap
  · exact (spec_ok _).2 ⟨nofun, fun ⟨_, _, _, _, _, z, _⟩ => (q0 z).elim⟩
  obtain ⟨hs, h₁, e₁⟩ := q1
  obtain ⟨hh, h₀, e₀⟩ := q0
  apply spec_bind (minus_spec _ _ _); intro k2 e2
  rw [zero_nine, (slots g f hm).2] at e2
  obtain ⟨h₂, e₂⟩ := Half.minus_zero (C := C) (by have := k.small.1; omega) h₀
  rw [← e2] at h₂ e₂
  replace e₂ : 2 * (num k2.val : C.S) = -beNat (bl cl.h.val) := by rw [e₂, mul_neg, e₀]
  have iff {A B} (a : Names C (half cl.key 0) (half cl.key 1) A) (b : Names C (half cl.r 0) (half cl.r 1) B) := Half.claim_iff a b hs hh e₁ e₂
  apply spec_bind (half_spec H N { w with p := { w.p with m } } hm _ (a := cl.key) (r := cl.r) rfl k1 k2 h₁ h₂)
  rintro ⟨_ | _ | _, w1⟩ q <;> simp only [unknown_ok, same_ok, ne_eq] at q ⊢ <;> plain <;> simp only [reduceCtorEq, not_false_eq_true, not_true_eq_false, if_true, if_false]
  · exact (spec_ok _).2 (iff_of_true rfl (let ⟨_, _, ⟨a, b⟩, z⟩ := q; (iff a b).2 z))
  · exact (spec_ok _).2 (iff_of_false nofun fun z => let ⟨A, B, a, b, _⟩ := z; q ⟨A, B, ⟨a, b⟩, (iff a b).1 z⟩)
  obtain ⟨A, B, a, b⟩ := q
  have last {pt : Std.Array Nine 2#usize} {x y : Nine} (ep : pt.val = [x, y]) {P} (hP : At C (num x.val) (num y.val) P) (u₂ u₁ : Nine) (l₂ : num u₂.val < C.n) (l₁ : num u₁.val < C.n) (zero : num u₂.val = 0 → num u₁.val = 0)
      (eq : (2 * num u₂.val : C.S) • P + (2 * num u₁.val : C.S) • C.G = (2 * num k1.val : C.S) • C.G + (2 * num k2.val : C.S) • A) :
      (do let (r2, p1, s1) ← curve.Curve.comb_of e.of w1.p 2#usize w1.once.to_slice pt (Array.repeat 32#usize 0#u8) false
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue _ =>
            let m1 ← machine.Memory.set_slot p1.m 18#usize u₂
            let m2 ← machine.Memory.set_slot m1 19#usize u₁
            let r3 := if ¬ slotOf m2 18 = 0 then core.result.Result.Ok () else .Err ()
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | .Continue _ =>
              let (r4, m3) ← curve.Curve.apart e.of m2 (w1.once.from_slice s1).to_slice
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | .Continue _ =>
                let a7 ← curve.Point.words cl.r
                let (o, m4) ← curve.public.Extra.equal_to e m3 a7
                ok (if o = .Same then core.result.Result.Ok () else .Err (), ({ p := { p1 with m := m4 }, once := w1.once.from_slice s1 } : curve.Work))
              | .Break residual =>
                let r5 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame curve.Error) residual
                ok (r5, { p := { p1 with m := m3 }, once := w1.once.from_slice s1 })
            | .Break residual =>
              let r4 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame curve.Error) residual
              ok (r4, { p := { p1 with m := m2 }, once := w1.once.from_slice s1 })
          | .Break residual =>
            let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame curve.Error) residual
            ok (r3, { p := p1, once := w1.once.from_slice s1 })) ⦃ y =>
        y.1 = .Ok () ↔ Claim C (half cl.key 0) (half cl.key 1) (half cl.r 0) (half cl.r 1) (bl cl.s.val) (bl cl.h.val) ⦄ := by
    have none (z : (2 * num u₂.val : C.S) • P + (2 * num u₁.val : C.S) • C.G = 0) : ¬ Claim C (half cl.key 0) (half cl.key 1) (half cl.r 0) (half cl.r 1) (bl cl.s.val) (bl cl.h.val) :=
      fun c => b.2.2.ne_zero (by rw [← (iff a b).1 c, ← eq, z])
    apply spec_bind (spec_both (comb_of_spec g f H.fc c.ready (i := 2) (by decide) w1.p rfl _ (by simpa using p.once) pt ep _ nofun) (once_both g f H.fc c.ready _ _ (by simpa using p.once) pt ep _))
    rintro ⟨_ | _, q, tb⟩ ⟨⟨c0, ln, -, z0⟩, b0⟩; swap
    · exact (z0 ⟨hP.1, hP.2.1, P, hP.2.2⟩).elim
    obtain ⟨-, -, P', Z, t2, hP', Z0, sc, tt, S0⟩ := z0
    obtain rfl := hP'.point_eq hP.2.2
    rw [if_pos rfl] at S0
    replace b0 := b0 rfl
    have back : (w1.once.from_slice tb).to_slice = tb := by
      have ln : tb.val.length = w1.once.val.length := by simpa using ln
      apply Slice.ext; simp [ln]
    simp only at c0 S0 b0 tt
    plain
    apply spec_bind (set_slot_spec _ _ _ (by decide)); intro m1 ⟨s1, o1, _⟩
    apply spec_bind (set_slot_spec _ _ _ (by decide)); intro m2 ⟨s2, o2, _⟩
    have s1 : slotOf m2 18 = num u₂.val := (o2.slot (.inl (by decide))).trans s1
    have s2 : slotOf m2 19 = num u₁.val := s2
    by_cases z : slotOf m2 18 = 0 <;> simp only [z, not_true_eq_false, not_false_eq_true] <;> plain
    · exact (spec_ok _).2 ⟨nofun, fun c => (none (by simp [← s1, z, zero (s1 ▸ z)]) c).elim⟩
    rw [back]
    apply spec_bind (apart_whole H hP'.ne_zero Z0 sc tt (o2.constant f (by decide) (o1.constant f (by decide) c0)) ⟨o2.el (by decide) (o1.el (by decide) b0.1), o2.el (by decide) (o1.el (by decide) b0.2)⟩
      (o2.scale (by decide) (o1.scale (by decide) S0)) (s2 ▸ l₁) (s1 ▸ l₂) z)
    rintro ⟨_ | _, m3⟩ q3 <;> simp only [s1, s2] at q3 <;> plain; swap
    · exact (spec_ok _).2 ⟨nofun, fun c => (none q3 c).elim⟩
    obtain ⟨c3, E, v, E0, ov, s4⟩ := q3
    apply spec_bind (point_words cl.r lb); intro wr ⟨rx, ry, er, xr, yr⟩
    apply spec_bind (equal_spec H c3 s4 (fun _ => ov) wr er (Q := B) (xr ▸ yr ▸ b))
    rintro ⟨_ | _ | _, _⟩ ⟨-, t⟩ <;> refine (spec_ok _).2 ?_
    exacts [iff_of_true (if_pos rfl) ((iff a b).2 (eq ▸ t)), iff_of_false (by simp) fun c => t (eq ▸ (iff a b).1 c), (E0 t).elim]
  apply spec_bind (is_zero_spec k2); rintro _ rfl
  by_cases z : num k2.val = 0 <;> simp only [z] <;> plain
  · apply spec_bind (generator_spec N.size); intro wg ⟨gx, gy, eg, xg, yg⟩
    exact last eg (P := C.G) (by rw [xg, yg]; exact ⟨C.gx_lt, C.gy_lt, C.G_isAff⟩) k1 k2 h₁ h₂ (fun _ => z) (by simp [z])
  · apply spec_bind (point_words cl.key lb); intro wa ⟨ax, ay, ea, xa, ya⟩
    exact last ea (xa ▸ ya ▸ a) k2 k1 h₂ h₁ (fun c => absurd c z) (add_comm ..)

theorem verify_even_spec (w : curve.Work) point h rs : curve.public.Extra.verify_even e w point h rs ⦃ y =>
    y.1 = .Ok () ↔ ∃ P, Names C (half point 0) (half point 1) P ∧ Valid C P (bl h.val) (half rs 0) (half rs 1) ⦄ := by
  obtain ⟨g, f, c⟩ := And.intro H.g (And.intro H.f H.x.curve)
  have V (w) : curve.Curve.verify e.of w point h rs ⦃ y => y.1 = .Ok () ↔ ∃ P, Names C (half point 0) (half point 1) P ∧ Valid C P (bl h.val) (half rs 0) (half rs 1) ⦄ :=
    spec_mono (verify_spec g f H.fc H.fp c w point h rs) fun y a => by
      have a : [status y.1] = [[if _ then 0 else 1]] := a
      split at a <;> rename_i z <;> simp only [z, iff_true, iff_false] <;> revert a <;> cases y.1 <;> simp [status]
  have lL : L.val ≤ 66 := by rcases N.size with s | s <;> omega
  have rt : Rooted C := by rcases N.size with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [rooted384, rooted521]
  unfold curve.public.Extra.verify_even
  apply spec_bind (memory_spec f c.params w.p)
  rintro ⟨m, back⟩ ⟨hm, rfl : back = _⟩
  plain
  apply spec_bind (scalars_spec g f c.ready hm h rs); rintro ⟨z, m1⟩ ⟨c1, -, z1⟩
  simp only at c1 z1
  split at z1 <;> rename_i v; swap
  · subst z1; plain; exact (spec_ok _).2 ⟨nofun, fun ⟨_, _, n⟩ => (v ⟨n.1, n.2.1⟩).elim⟩
  obtain ⟨rfl, -, -, hv⟩ := z1
  plain
  have lr := rs.property
  apply spec_bind (Usize.add_spec (x := L) (y := 1#usize) (by scalar_tac)); intro i2 e2
  replace e2 : i2.val = L.val + 1 := e2
  step as ⟨s, bk, hs, ls, hb⟩
  apply spec_bind (Array.index_usize_spec rs 0#usize (by simp)); intro a ea
  have la : a.val.length = L.val := a.property
  have ha : half rs 0 = bl a.val := by simp [half, ea, List.getElem?_eq_getElem (show 0 < rs.val.length by simp)]
  apply spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s a.to_slice (by simp [ls, e2])); rintro _ rfl
  apply spec_bind (Array.index_mut_SliceIndexRangeFromUsizeSlice _ { start := 1#usize } (by decide)); rintro ⟨s3, bk3⟩ ⟨-, l3, hb3⟩
  replace l3 : s3.length = 1 := l3
  simp only [uncurry_apply_pair, Array.index_SliceIndexRangeToUsizeSlice]
  apply spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := i2 } _ (by simp; omega)); rintro s4 ⟨es4, l4⟩
  have b4 : s4.val = 2#u8 :: a.val := by
    rw [es4, Array.val_to_slice, hb, Array.val_to_slice, Array.repeat_val, List.setSlice!, List.slice, e2, List.length_replicate, min_eq_left (by simp; omega), List.take_length]
    rw [List.drop_zero, Nat.sub_zero, List.take_left' (by simp [la, add_comm])]; rfl
  have cut : cutUp C (bl s4.val) s3.length = [2 :: half rs 0] := by
    simp [cutUp, l3, part, b4, ha, bl, List.take_of_length_le, la, ← c.size]
  apply spec_bind (lift_spec g f H.o N.lifting rt c.size H.x.plan c1 (which := 0#usize) (by decide) s3 s4 (by omega) (by simp [l3]) (by simp [l3, b4, Slice.length]))
  rintro ⟨r1, m2, s5⟩ ⟨c2, l5, q⟩
  simp only [cut, List.forall_mem_singleton] at c2 l5 q
  split at q <;> rename_i d; swap
  · subst q; simp only [uncurry_apply_pair, core.result.Result.is_ok]; plain; exact V _
  obtain ⟨rfl, q⟩ := q
  simp only [uncurry_apply_pair, core.result.Result.is_ok]; plain
  obtain ⟨r, er⟩ := List.length_eq_one_iff.1 (show s5.val.length = 1 from l5.trans l3)
  have x : half r 0 = half rs 0 := by
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 d
    obtain ⟨z, en⟩ := Curve.decodeC_eq_some_iff.1 hP
    obtain ⟨u, t, i⟩ := exists_isAff z
    rw [Curve.encodeC_of_isAff i, List.cons.injEq] at en
    obtain ⟨r0, r1, e⟩ := List.length_eq_two.1 (show r.val.length = 2 from r.property)
    simp only [Extra.expanded, List.flatMap_singleton, hP, Option.map_some, Option.getD_some, Curve.encodeXY_of_isAff i, ← en.2, er, flat, e, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, bl, List.map_append] at q
    rw [half, e]
    exact (List.append_inj q (by rw [ha]; simp [bl])).1
  apply spec_bind (half_spec H N { w with p := { w.p with m := m2 } } c2 _ (a := point) (r := r) (by rw [hb3, er]; rfl) _ _ (nine_num m1 19 ▸ hv.1) (nine_num m1 18 ▸ hv.2.1))
  rintro ⟨_ | _ | _, w1⟩ t <;> simp only [same_ok] <;> plain <;> try simp only [reduceCtorEq, if_false]
  · obtain ⟨A, B, ⟨pa, pb⟩, z⟩ := t
    rw [nine_num, nine_num] at z
    exact (spec_ok _).2 (iff_of_true rfl ⟨A, pa, v.1, v.2, Half.valid_of_lift v.1.1 v.1.2 v.2.1 v.2.2 hv (x ▸ pb.2.2) z⟩)
  all_goals exact V _

/-- STATUS: check_claim and verify_even answer as the specification says. -/
theorem claims : (∀ w point h rs, curve.public.Extra.verify_even e w point h rs ⦃ y => y.1 = .Ok () ↔ ∃ P, Names C (half point 0) (half point 1) P ∧ Valid C P (bl h.val) (half rs 0) (half rs 1) ⦄) ∧
    ∀ w c, curve.public.Extra.check_claim e w c ⦃ y => y.1 = .Ok () ↔ Claim C (half c.key 0) (half c.key 1) (half c.r 0) (half c.r 1) (bl c.s.val) (bl c.h.val) ⦄ :=
  ⟨verify_even_spec H N, check_claim_spec H N⟩

end NistP.Small.Aeneas
