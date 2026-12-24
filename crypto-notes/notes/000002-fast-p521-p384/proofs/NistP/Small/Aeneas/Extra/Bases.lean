import NistP.Small.Aeneas.Extra.Steps
import NistP.Small.Aeneas.Extra.HalfApi
/-! # bases, and the sum over its table -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}
open Dump Expect Classical

/-- Facts on the dump that are checked by evaluation. -/
def fineHalf (D : Dump) : Bool := ([(23, 1), (24, 2), (25, 3), (26, 4)] ++ (List.range' 27 11).map fun i => (i, i - 4)).all (fun x => (D.run x.1).prog != [] && (D.run x.1).prog == D.extras.getD x.2 []) &&
  [(97, 13), (46, 11)].all (fun x => (D.run x.1).prog != [] && (D.run x.1).prog == D.programs.getD x.2 [])

/-- What the proofs of these calls are given -/
structure Halving (K : Kit C) (e : curve.public.Extra L) : Prop where
  g : K.Good
  f : Fine K
  fc : fineComb K.D
  fp : finePick K.D
  fh : fineHalf K.D
  far : K.D.consts.Far C
  flat : begun K.D.consts = 0
  bits : C.bits = 384 ∨ C.bits = 521
  o : Further C K.D K.X (system.Field.run K.f) K.free
  x : Extended K e

/-- The table tb, the start and the scale are those of the teeth T and the start A, unless the scale is zero. -/
def Teethed (K : Kit C) (m : machine.Memory) (tb : List U64) (T : ℕ → C.Point) (A : C.Point) : Prop :=
  ∃ (F : C.F) (t : List (C.F × C.F)) (q : C.F × C.F), t.length = 32 ∧ Tabled C K.D K.X K.split 2 tb [t] ∧ Scale K m F q ∧ (F ≠ 0 → Holds F (tableF T (T 5) 5) 32 t ∧ Over F A q)
theorem Teethed.mono {m m' tb T A} (h : Teethed K m tb T A) (k : ∀ Z q, Scale K m Z q → Scale K m' Z q) : Teethed K m' tb T A :=
  let ⟨F, t, q, a, b, c, d⟩ := h; ⟨F, t, q, a, b, k _ _ c, d⟩

/-- The state of P lies at place i of the stash. -/
def Kept (K : Kit C) (m : machine.Memory) (i : ℕ) (P : C.Point) : Prop :=
  ∃ σ η t H, Entered P σ η t H ∧ El K m K.D.narrow (80 + i) σ ∧ El K m K.D.narrow (88 + i) η ∧ El K m K.D.narrow (72 + i) t ∧ El K m K.D.narrow (96 + i) H
theorem Kept.same {m m' i P} {kp : List Item} (h : Same (kp.flatMap K.D.cells) m m') (s : K.D.stash i ⊆ kp) (x : Kept K m i P) : Kept K m' i P := by
  obtain ⟨σ, η, t, H, e, a, b, c, d⟩ := x
  have el (k) {n v} (z : Item.element n K.D.narrow k ∈ K.D.stash i) (y : El K m K.D.narrow n v) := (h.item (s z)).el (fun _ h => h) y
  exact ⟨σ, η, t, H, e, el (40 + 4 * i) (by simp [stash]) a, el (41 + 4 * i) (by simp [stash]) b, el (42 + 4 * i) (by simp [stash]) c, el (43 + 4 * i) (by simp [stash]) d⟩
theorem Kept.only {a b m m' i P} (h : Only a b m m') (s : b ≤ 504) (x : Kept K m i P) : Kept K m' i P :=
  let ⟨σ, η, t, H, e, a, b, c, d⟩ := x; ⟨σ, η, t, H, e, h.el s a, h.el s b, h.el s c, h.el s d⟩
theorem stash_sub {l : List ℕ} {i} (h : i ∈ l) (pre : List Item) : K.D.stash i ⊆ pre ++ l.flatMap K.D.stash := fun _ hx => List.mem_append_right _ (List.mem_flatMap.2 ⟨i, h, hx⟩)

theorem kept_out {m} : ∀ (l : List ℕ) (ps : List C.Point) {v}, l.length = ps.length → Out K m (l.flatMap K.D.stash) v → States ps v → List.Forall₂ (Kept K m) l ps
  | [], [], _, _, _, _ => .nil
  | i :: l, P :: ps, _, e, ⟨a, _, rfl, ha, b, _, rfl, hb, c, _, rfl, hc, d, _, rfl, hd, o⟩, ⟨σ, η, t, H, r, en, z, s⟩ => by
    simp only [List.cons.injEq, and_true] at z
    obtain ⟨z0, z1, z2, z3, rfl⟩ := z
    exact .cons ⟨σ, η, t, H, en, val_inj z0 ▸ ha, val_inj z1 ▸ hb, val_inj z2 ▸ hc, val_inj z3 ▸ hd⟩ (kept_out l ps (by simpa using e) o s)

theorem plane_out {m v} (o : Out K m K.D.plane v) : ∃ σ η t H : C.F, v = [[σ.val], [η.val], [t.val], [H.val]] ∧ InPlane K m σ η t H := by
  unfold InPlane; unfold Dump.plane at o
  split at o <;> rename_i c <;> obtain ⟨a, _, rfl, ha, b, _, rfl, hb, c', _, rfl, hc, d, _, rfl, hd, rfl⟩ := o
  · exact ⟨a, b, c', d, rfl, by rw [if_pos c]; exact ⟨ha, hb, hc, hd⟩⟩
  · exact ⟨a, b, c', d, rfl, by rw [if_neg c]; exact ⟨ha, hb, hc, hd⟩⟩
theorem Out.split {m} : ∀ {a b : List Item} {v}, Out K m (a ++ b) v → ∃ s t, v = s ++ t ∧ Out K m a s ∧ Out K m b t
  | [], _, _, h => ⟨[], _, rfl, rfl, h⟩
  | x :: a, _, _, h => by
    cases x with
    | number i | point i | work i => obtain ⟨_, rfl, o⟩ := h; obtain ⟨s, t, rfl, p, q⟩ := o.split; exact ⟨_, t, rfl, ⟨s, rfl, p⟩, q⟩
    | digits i => obtain ⟨_, rfl, o⟩ := h; obtain ⟨s, t, rfl, p, q⟩ := o.split; exact ⟨_, t, (List.append_assoc ..).symm, ⟨s, rfl, p⟩, q⟩
    | element e c _ => obtain ⟨u, _, rfl, x, o⟩ := h; obtain ⟨s, t, rfl, p, q⟩ := o.split; exact ⟨_, t, rfl, ⟨u, s, rfl, x, p⟩, q⟩
    | fixed e n => obtain ⟨u, _, rfl, x, o⟩ := h; obtain ⟨s, t, rfl, p, q⟩ := o.split; exact ⟨_, t, rfl, ⟨u, s, rfl, x, p⟩, q⟩

variable {e : curve.public.Extra L} (H : Halving K e)
include H

theorem Halving.progs : (∀ x ∈ [(23, 1), (24, 2), (25, 3), (26, 4)] ++ (List.range' 27 11).map fun i => (i, i - 4), (K.D.run x.1).prog ≠ [] ∧ (K.D.run x.1).prog = K.D.extras.getD x.2 []) ∧
    ∀ x ∈ [(97, 13), (46, 11)], (K.D.run x.1).prog ≠ [] ∧ (K.D.run x.1).prog = K.D.programs.getD x.2 [] := by
  simpa only [fineHalf, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq] using H.fh

theorem curve97 {j : Usize} (hj : j.val = 13) {m} (tb) (hc : Constant K.D m K.free) (hx : slotOf m 17 < C.p) (hy : slotOf m 18 < C.p) (hb : slotOf m 20 = (4 * C.b : C.F).val) :
    curve.Curve.step e.of j m tb ⦃ m' => (∀ i < 8, ∀ P, Kept K m i P → Kept K m' i P) ∧ Both K m' ∧ slotOf m' 19 = slotOf m 19 ∧
      ∃ σ η t H, InPlane K m' σ η t H ∧ ∀ P : C.Point, IsAff P (slotOf m 17 : C.F) (slotOf m 18) → Opened K.D.consts P σ η t H ⦄ := by
  have q := H.progs.2 (97, 13) (by simp)
  have me : Meets C K.D.consts (fun h => [slotOf m (h + 7)]) 97 := fun h => by obtain ⟨_, _, _, _, z, -⟩ := h [] _ _ hx hy rfl rfl (congrArg ([·]) hb); cases z
  refine step_of fun a b out _ _ ho => spec_mono (curve_call H.f (H.o.runs 97 (by decide)) (i' := 9) (kp := [Item.number 0, .number 1, .number 2] ++ (List.range 8).flatMap K.D.stash) rfl (by decide) q.1 _ hc
    (by simp only [List.forall_mem_cons, In]; exact ⟨trivial, trivial, trivial, nofun⟩) nofun me H.x.curve.ready (by omega) (hj ▸ q.2) (by simp [ho])) fun y ⟨k, _, v, o, s⟩ => ?_
  obtain ⟨_, rfl, u, _, rfl, e0, u', _, rfl, e1, o⟩ := o
  obtain ⟨σ, η, t, H', rfl, pl⟩ := plane_out o
  obtain ⟨σ', η', t', H'', z, en⟩ := s _ _ hx hy rfl rfl (congrArg ([·]) hb)
  simp only [List.cons.injEq, and_true] at z
  obtain ⟨-, -, v0, v1, w0, w1, w2, w3⟩ := z
  haveI := Fact.mk C.p_prime.one_lt
  obtain rfl : u = 0 := (ZMod.val_eq_zero _).1 v0
  obtain rfl : u' = 1 := val_inj (v1.trans (ZMod.val_one _).symm)
  exact ⟨fun i hi _ => Kept.same k (stash_sub (List.mem_range.2 hi) _), ⟨e0, e1⟩, k.num 2 (by simp), _, _, _, _, pl, val_inj w0 ▸ val_inj w1 ▸ val_inj w2 ▸ val_inj w3 ▸ en⟩

theorem enter_kept {m} (hm : Constant K.D m K.free) (point : Std.Array Nine 2#usize) {x y : Nine} (hp : point.val = [x, y]) seed :
    curve.Curve.enter e.of m point seed ⦃ z => Constant K.D z.2 K.free ∧
      match z.1 with
      | .Ok _ => (∀ i < 8, ∀ P, Kept K m i P → Kept K z.2 i P) ∧ Both K z.2 ∧ (0 < slotOf z.2 19 ∧ slotOf z.2 19 < C.p) ∧
          ∃ P σ η t H, At C (num x.val) (num y.val) P ∧ InPlane K z.2 σ η t H ∧ Opened K.D.consts P σ η t H
      | .Err _ => ¬ ∃ P, At C (num x.val) (num y.val) P ⦄ := by
  obtain ⟨g, f, r⟩ := And.intro H.g (And.intro H.f H.x.curve.ready)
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
    exact (spec_ok _).2 ⟨hm, fun ⟨_, h⟩ => lt1 h.1⟩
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
    exact (spec_ok _).2 ⟨hm, fun ⟨_, h⟩ => lt2 h.2.1⟩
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
  have more := curve97 H hj e0 c4 (s16 ▸ lt.1) (s17 ▸ lt.2) s19
  rw [e5, spec_ok, s16, s17] at more
  rw [e5, bind_tc_ok]
  step as ⟨a3, ha3⟩
  step as ⟨b, hz⟩
  step as ⟨r1, hr1⟩
  rw [ha3, h5] at hz
  rw [s16, s17] at z5
  by_cases on : ∃ P : C.Point, IsAff P (num a.val : C.F) (num a2.val)
  · rw [hr1, hz, decide_eq_true (z5.2 on)]
    obtain ⟨P, hP⟩ := on
    obtain ⟨kp, b5, s5, σ, η, τ, H', pl, en⟩ := more
    exact ⟨c5, fun i hi Q q => kp i hi Q (((((q.only o1 (by decide)).only o2 (by decide)).only o3 (by decide)).only o4 (by decide))), b5, by rw [show slotOf m5 19 = _ from s5]; exact fl.1, by rw [show slotOf m5 19 = _ from s5]; exact fl.2, P, σ, η, τ, H', ⟨lt.1, lt.2, hP⟩, pl, en P hP⟩
  · rw [hr1, hz, decide_eq_false (mt z5.1 on)]
    exact ⟨c5, fun ⟨P, h⟩ => on ⟨P, h.2.2⟩⟩

theorem share_spec {i} (hi : i ∈ List.range' 27 11) {j : Usize} (hj : j.val = i - 4) {m} (tb) (hc : Constant K.D m K.free) (hb : Both K m) {P : C.Point} (hP : P ≠ 0) {σ η t H'}
    (pn : InPlane K m σ η t H') (en : Opened K.D.consts P σ η t H') : curve.public.Extra.step e j m tb ⦃ m' => Constant K.D m' K.free ∧ Both K m' ∧ slotOf m' 19 = slotOf m 19 ∧
      (∀ a < 8, a ∉ filled (pieceOf i) → ∀ Q, Kept K m a Q → Kept K m' a Q) ∧ List.Forall₂ (Kept K m') (filled (pieceOf i)) (shareOf K.D.consts.across (6 / (pieceOf i).1) ((pieceOf i).2 == 0) P) ⦄ := by
  have q := H.progs.1 (i, i - 4) (List.mem_append_right _ (List.mem_map_of_mem hi))
  let ι := laid [(40, [σ.val]), (41, [η.val]), (42, [t.val]), (43, [H'.val])] fun _ => []
  have r : 27 ≤ i ∧ i < 38 := by simpa [List.mem_range'_1] using hi
  have told {v} : Says C K.D.consts ι i v → ∃ l, States (shareOf K.D.consts.across (6 / (pieceOf i).1) ((pieceOf i).2 == 0) P) l ∧ v = [0] :: l := fun s => by
    obtain ⟨a, b⟩ := r
    interval_cases i <;> exact s P _ _ _ _ hP en ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have run : K.D.run i = { K.D.make i (Dump.both ++ K.D.plane) ((filled (pieceOf i)).flatMap K.D.stash) none 0 0 0 false with
      keeps := (Item.number 2 :: Dump.both ++ ((List.range 8).filter (!(filled (pieceOf i)).contains ·)).flatMap K.D.stash).flatMap K.D.cells } := by
    obtain ⟨a, b⟩ := r
    interval_cases i <;> rfl
  have len : (filled (pieceOf i)).length = (shareOf K.D.consts.across (6 / (pieceOf i).1) ((pieceOf i).2 == 0) P).length := by
    obtain ⟨a, b⟩ := r
    interval_cases i <;> rfl
  refine spec_mono (extra_step H.f (H.o.runs i (by simp [further, List.mem_range'_1]; omega)) run (by simp; omega) q.1 ι hc
    (List.forall_mem_append.2 ⟨in_both hb, by by_cases c : K.D.windows = 0 <;> simpa [c, Dump.plane, In, ι, laid, List.lookup, InPlane, and_assoc, -CharP.cast_eq_zero] using pn⟩) nofun
    (fun h => by obtain ⟨_, -, z⟩ := told (h []); cases z) H.x.plan (by omega) (hj ▸ q.2)) fun y ⟨_, k, c, v, o, s⟩ => ?_
  obtain ⟨l, st, z⟩ := told s
  obtain rfl : v = l := (List.cons.inj z).2
  exact ⟨c, k.both (fun _ h => by simp [h]) hb, k.num 2 (by simp), fun a ha n _ => Kept.same k (stash_sub (pre := .number 2 :: Dump.both) (by simp [ha, n])), kept_out _ _ len o st⟩

/-- The run of point j of n -/
def pieceAt (n j : ℕ) : ℕ := (if n = 2 then 27 else if n = 3 then 29 else 32) + j
omit H in
theorem pieces_at : ∀ n ∈ [2, 3, 6], ∀ j < n, pieceAt n j ∈ List.range' 27 11 ∧ pieceOf (pieceAt n j) = (n, j) ∧ ∀ i < j, ∀ a ∈ filled (n, i), a < 8 ∧ a ∉ filled (n, j) := by decide

/-- The points before j have been entered and kept. -/
def Teething (K : Kit C) (pts : List (curve.Point L)) (j : ℕ) (m : machine.Memory) : Prop := (0 < j → Both K m ∧ 0 < slotOf m 19 ∧ slotOf m 19 < C.p) ∧
  ∃ B : ℕ → C.Point, ∀ i < j, Names C (half pts[i]! 0) (half pts[i]! 1) (B i) ∧ List.Forall₂ (Kept K m) (filled (pts.length, i)) (shareOf K.D.consts.across (6 / pts.length) (i == 0) (B i))

omit H in
theorem first_share_spec (n : Usize) (hn : n.val ∈ [2, 3, 6]) : curve.public.first_share n ⦃ r => r.val = pieceAt n.val 0 - 4 ⦄ := by
  have s : curve.public.SHARES ⦃ r => r.val = 23 ⦄ := by unfold curve.public.SHARES curve.public.LIFT curve.public.TABLES; simp only [bind_assoc]; step*
  unfold curve.public.first_share
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  apply spec_bind s; intro a ha
  have : n.val ≤ 6 ∧ 2 ≤ n.val := by omega
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  simp only [Std.lift, bind_tc_ok]
  generalize hd : UScalar.cast_fromBool .Usize (decide (n = 2#usize)) = d
  replace hd := hd.symm
  have hd : d.val = if n.val = 2 then 1 else 0 := by
    rw [hd]; by_cases z : n = 2#usize
    · simp [z]
    · rw [decide_eq_false z, if_neg (show ¬ n.val = 2 from fun y => z (UScalar.eq_of_val_eq y))]; rfl
  step as ⟨r, hr⟩ <;> rcases hn with h | h | h <;> simp [h, pieceAt] at * <;> omega

theorem teeth_spec (pts : Slice (curve.Point L)) (hn : pts.length ∈ [2, 3, 6]) : ∀ (d : ℕ) (j : Usize) (m : machine.Memory), j.val + d = pts.length →
    Constant K.D m K.free → Teething K pts.val j.val m → curve.public.Extra.teeth e m pts j ⦃ y => Constant K.D y.2 K.free ∧ match y.1 with
      | .Ok _ => Teething K pts.val pts.length y.2
      | .Err _ => ¬ ∀ x ∈ pts.val, ∃ P, Names C (half x 0) (half x 1) P ⦄ := by
  intro d
  induction d with
  | zero =>
    intro j m hj hc t
    rw [curve.public.Extra.teeth]
    simp only [if_pos (show j = pts.len from UScalar.eq_of_val_eq (by simpa using hj))]
    exact (spec_ok _).2 ⟨hc, by rwa [← hj]⟩
  | succ d ih =>
    intro j m0 hj hc ⟨_, B, t⟩
    have lt : j.val < pts.length := by omega
    obtain ⟨a1, a2, a3⟩ := pieces_at _ hn _ lt
    rw [curve.public.Extra.teeth]
    simp only [if_neg (show ¬ j = pts.len from fun z => by rw [z] at lt; simp at lt)]
    step as ⟨pt, hpt⟩
    apply spec_bind (point_words pt (by rw [H.x.curve.size]; exact bytes_le H.g)); intro a ⟨x, y, ha, hx, hy⟩
    apply spec_bind (enter_kept H hc a ha _); rintro ⟨z, m⟩ ⟨c1, z0⟩
    rw [hx, hy] at z0
    cases z with
    | Err _ => plain; exact (spec_ok _).2 ⟨c1, fun all => z0 (all _ (hpt ▸ List.getElem_mem _))⟩
    | Ok _ =>
    obtain ⟨kp, b1, f1, P, σ, η, τ, H', hP, pn, en⟩ := z0
    plain
    apply spec_bind (first_share_spec pts.len hn); intro s hs
    have few : pts.length ≤ 6 ∧ 27 ≤ pieceAt pts.length 0 ∧ pieceAt pts.length 0 ≤ 32 := by revert hn; generalize pts.length = n; decide +revert
    have hs : s.val = pieceAt pts.length 0 - 4 := hs
    step as ⟨at', hat⟩
    apply spec_bind (share_spec H a1 (by simp only [pieceAt] at *; omega) _ c1 b1 hP.2.2.ne_zero pn en)
    rintro m' ⟨c2, b2, s2, k2, n2⟩
    rw [a2] at k2 n2
    step as ⟨j', hj'⟩
    refine ih j' m' (by omega) c2 ⟨fun _ => ⟨b2, by rw [s2]; exact f1⟩, Function.update B j.val P, fun i hi => ?_⟩
    by_cases c : i = j.val
    · subst c
      rw [Function.update_self, getElem!_pos pts.val j.val lt, ← hpt]
      exact ⟨hP, n2⟩
    · rw [Function.update_of_ne c]
      obtain ⟨u, v⟩ := t i (by omega)
      refine ⟨u, ((List.forall₂_and_left (p := (· ∈ filled (pts.length, i))) _ _).2 ⟨fun _ h => h, v⟩).imp fun a Q ⟨ma, q⟩ => ?_⟩
      obtain ⟨w1, w2⟩ := a3 i (by omega) a ma
      exact k2 a w1 w2 _ (kp a w1 _ q)

theorem handed_teeth {tb : Slice U64} {t : List (C.F × C.F)} (l : t.length = 32) (h : Tabled C K.D K.X K.split 2 tb.val [t]) {ι} (d : Describes 1 ι [t]) : Handed K (some 2) tb ι := by
  have fo : fineOnce K.D := of_decide_eq_true (Bool.and_eq_true_iff.1 H.fc).1
  rintro _ ⟨⟩
  refine ⟨h.1, fun pre rest pos e => tables_sized H.g H.f (by simp) (fun m hm j hj => ?_) h (by rwa [H.f.tables (by decide), fo.1]) pre rest e⟩
  obtain rfl : m = 0 := by rw [H.f.tables (by decide), fo.1] at hm; simpa using hm
  have s := fo.2.2.2.2.2.1
  exact ⟨by simp [l, s], fun e he => Seam.mem_places (by rw [fo.1]; decide) (by simpa [l, s] using he) hj⟩

theorem deal_step {j : Usize} (hj : j.val = 1) {m} (tb) (hc : Constant K.D m K.free) (hb : Both K m) (hf : 0 < slotOf m 19 ∧ slotOf m 19 < C.p) {T : ℕ → C.Point} {A}
    (ht : ∀ i < 6, Kept K m i (T (sixOrder.getD i 0))) (ha : Kept K m 6 A) : curve.public.Extra.step e j m tb ⦃ m' => Constant K.D m' K.free ∧ Both K m' ∧ ∃ (Z : C.F) (l : List (C.F × C.F)) (q : C.F × C.F) (len : l.length = 32),
      Scale K m' Z q ∧ (∀ j (hj : j < 32), El K m' K.D.form.entryClass (K.D.made + j) l[j].1 ∧ El K m' K.D.form.entryClass (K.D.made + 32 + j) l[j].2) ∧
      (Z ≠ 0 → List.Forall₂ (fun e x => Over Z (tableF T (T 5) 5 e) x) sixPlaces l ∧ Over Z A q) ⦄ := by
  have q := H.progs.1 (23, 1) (by simp)
  have all : ∀ i, i < 7 → Kept K m i (if i < 6 then T (sixOrder.getD i 0) else A) := fun i hi => by
    split
    · exact ht i ‹_›
    · exact (show i = 6 by omega) ▸ ha
  choose! σ η t G en e0 e1 e2 e3 using all
  let ι (h : ℕ) : List ℕ := if h < 40 then [slotOf m 19] else [([σ, η, t, G].getD ((h - 40) % 4) σ ((h - 40) / 4)).val]
  have at' (i c) (hc : c < 4) : ι (40 + 4 * i + c) = [([σ, η, t, G].getD c σ i).val] := by
    simp only [ι, show ¬ 40 + 4 * i + c < 40 by omega, if_false, show (40 + 4 * i + c - 40) % 4 = c by omega, show (40 + 4 * i + c - 40) / 4 = i by omega]
  have st (i) (hi : i < 7) : Stashed ι (40 + 4 * i) (if i < 6 then T (sixOrder.getD i 0) else A) := ⟨_, _, _, _, en i hi, ⟨at' i 0 (by decide), at' i 1 (by decide)⟩, at' i 2 (by decide), at' i 3 (by decide)⟩
  have told {v} (s : Says C K.D.consts ι 23 v) := s T A (fun i hi => by simpa only [if_pos hi] using st i (by omega)) (st 6 (by decide)) fun _ => ⟨_, rfl, hf⟩
  refine spec_mono (extra_step H.f (H.o.runs 23 (by decide)) (i' := 23) (kp := Dump.both) rfl (by decide) q.1 ι hc (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨in_both hb, List.forall_mem_flatMap.2 fun i hi => ?_⟩, by simp [In, ι]⟩)
    nofun (fun h => by obtain ⟨_, -, z⟩ := told (h []); cases z) H.x.plan (by omega) (hj ▸ q.2)) fun m' ⟨_, k, c, v, o, s⟩ => ⟨c, k.both (fun _ h => h) hb, ?_⟩
  · have hi := List.mem_range.1 hi
    have a (c hc) := at' i c hc
    simp only [stash, List.forall_mem_cons, In, show 41 + 4 * i = 40 + 4 * i + 1 by omega, show 42 + 4 * i = 40 + 4 * i + 2 by omega, show 43 + 4 * i = 40 + 4 * i + 3 by omega,
      show ι (40 + 4 * i) = _ from a 0 (by decide), a 1 (by decide), a 2 (by decide), a 3 (by decide), List.headD_cons, ZMod.natCast_zmod_val]
    exact ⟨e0 i hi, e1 i hi, e2 i hi, e3 i hi, nofun⟩
  obtain ⟨_, ⟨Z, l, q, len, rfl, ov⟩, z⟩ := told s
  obtain rfl : v = listed l ++ [[q.1.val], [q.2.val], [(Z ^ 2).val], [(Z ^ 3).val]] := (List.cons.inj z).2.trans (by simp [listed])
  obtain ⟨x, _, _, e1, h1, _, _, rfl, h2, _, _, rfl, h3, _, _, rfl, h4, -⟩ := out_pairs (List.range _) l (len.trans List.length_range.symm) o
  simp only [List.cons.injEq, and_true] at e1
  obtain ⟨e1, e2, e3, e4, -⟩ := e1
  exact ⟨Z, l, q, len, ⟨val_inj e1 ▸ h1, val_inj e2 ▸ h2, val_inj e3 ▸ h3, val_inj e4 ▸ h4⟩, fun j hj => by simpa using x.get (i := j) (by simpa using hj) (len ▸ hj), ov⟩

theorem bases_spec (w : curve.Work) (pts : Slice (curve.Point L)) (hn : pts.length ∈ [2, 3, 6]) (hc : Constant K.D w.p.m K.free) :
    curve.public.Extra.bases e w pts ⦃ y => Constant K.D y.2.p.m K.free ∧ match y.1 with
      | .Ok _ => Both K y.2.p.m ∧ ∃ B : ℕ → C.Point, (∀ j (h : j < pts.length), Names C (half pts.val[j] 0) (half pts.val[j] 1) (B j)) ∧
          Teethed K y.2.p.m y.2.once.val (toothOf B pts.length K.D.consts.across) (2 • B 0)
      | .Err _ => ¬ ∀ x ∈ pts.val, ∃ P, Names C (half x 0) (half x 1) P ⦄ := by
  have fo : fineOnce K.D := of_decide_eq_true (Bool.and_eq_true_iff.1 H.fc).1
  have p := Picky.of H.fp
  obtain ⟨_, _, sc, _, es, -, -, hs, -⟩ := H.x.curve.params.shapes
  unfold curve.public.Extra.bases
  apply spec_bind (teeth_spec H pts hn pts.length 0#usize _ (by simp) hc ⟨nofun, fun _ => 0, nofun⟩)
  rintro ⟨z, p1⟩ ⟨c1, z0⟩
  cases z with
  | Err _ => plain; exact (spec_ok _).2 ⟨c1, z0⟩
  | Ok _ =>
  obtain ⟨b1, B, t⟩ := z0
  obtain ⟨b1, f1⟩ := b1 (by revert hn; generalize pts.length = n; decide +revert)
  plain
  have kept : (∀ i < 6, Kept K p1 i (toothOf B pts.length K.D.consts.across (sixOrder.getD i 0))) ∧ Kept K p1 6 (2 • B 0) := by
    have t := fun i hi => (t i hi).2
    rw [show pts.val.length = pts.length from rfl] at t
    generalize pts.length = n at *
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and] at t ⊢ <;>
      simp [filled, shareOf, List.range_succ] at t <;> simp [toothOf, sixOrder, t]
  apply spec_bind (show curve.public.BASES ⦃ r => r.val = 1 ⦄ by unfold curve.public.BASES; step*); intro j hj
  apply spec_bind (deal_step H hj _ c1 b1 f1 kept.1 kept.2); rintro m ⟨c2, b2, Z, l, q, len, s2, el, ov⟩
  rw [show e.of.c.shapes.index_usize 2#usize = ok sc by simp [Std.Array.index_usize, es], H.x.curve.params.field]
  plain
  apply spec_bind (once_tables H.g H.f fo hs m _ (by simpa using p.once) H.x.curve.made ⟨fo.2.2.1, fo.2.2.2.2.2.2.2⟩ len.ge el)
  intro tb d
  have ln : tb.val.length = w.once.val.length := by simpa using d.1
  have six : sixPlaces.length = 32 ∧ ∀ e < 32, e ∈ sixPlaces := by decide +kernel
  have ix (e) (he : e < 32) : sixPlaces.idxOf e < l.length := (List.idxOf_lt_length_of_mem (six.2 e he)).trans_eq (six.1.trans len.symm)
  refine (spec_ok _).2 ⟨c2, b2, B, fun j h => by simpa only [getElem!_pos pts.val j h] using (t j h).1, Z, (List.range 32).map fun e => l.getD (sixPlaces.idxOf e) (0, 0), q, by simp, ?_, s2, fun z => ⟨⟨by simp, fun e he => ?_⟩, (ov z).2⟩⟩
  · rw [show (w.once.from_slice tb).val = tb.val by simp [ln]]
    refine ⟨ln ▸ (by simpa using p.once), fun k hk e he => ?_⟩
    obtain rfl : k = 0 := by rw [H.f.tables (by decide), fo.1] at hk; simpa using hk
    have he : e < 32 := by simpa using he
    refine (d.2.2 ((0, e), _) (List.mem_iff_getElem.2 ⟨sixPlaces.idxOf e, by simp [Expect.places, ix e he, List.idxOf_lt_length_of_mem (six.2 e he)], ?_⟩)).2
    simp [Expect.places, ix e he]
  · have he : e < 32 := by simpa using he
    have := (ov z).1.get (List.idxOf_lt_length_of_mem (six.2 e he)) (ix e he)
    simpa [ix e he] using this

theorem halves_step {j : Usize} (hj : j.val = 2) {m} (tb) (hc : Constant K.D m K.free) (h1 : slotOf m 19 < C.n) :
    curve.public.Extra.step e j m tb ⦃ m' => Constant K.D m' K.free ∧ Stay K m m' ∧
      (List.range (K.D.points + 1)).map (dig m') = digitsOf C (K.D.comb 0).shape (slotOf m 19 + 2 ^ (K.D.comb 0).shape.columns) ++ [0] ⦄ := by
  have q := H.progs.1 (24, 2) (by simp)
  refine spec_mono (extra_step H.f (H.o.runs 24 (by decide)) (i' := 24) rfl (by decide) q.1 (fun _ => [slotOf m 19]) hc (by simp [In]) nofun (fun s => by cases s [] _ rfl h1) H.x.plan (by omega) (hj ▸ q.2))
    fun m' ⟨_, k, c, v, o, s⟩ => ⟨c, k.stay, digits_of o (s _ rfl h1)⟩

theorem sum_step {j : Usize} (hj : j.val = 3) {m} {tb : Slice U64} (hc : Constant K.D m K.free) (hb : Both K m) {T A} (ht : Teethed K m tb.val T A) {t0 k₁} (h0 : Scaled 1 (K.D.comb 0).shape C.G t0) (hk : k₁ < C.n)
    (p : Points K m (rowsFor C (K.D.comb 0).shape 1 t0 t0 (k₁ + 2 ^ (K.D.comb 0).shape.columns) (k₁ + 2 ^ (K.D.comb 0).shape.columns))) :
    curve.public.Extra.step e j m tb ⦃ m' => Constant K.D m' K.free ∧ Stay K m m' ∧ ∃ E v, slotOf m' 20 = (E ^ 2).val ∧ Sum4 K m' v E ∧
      Arrived ((2 * k₁ : C.S) • C.G + (2 ^ K.D.consts.across • A + spanned T K.D.consts.across (slotOf m 18))) E v ⦄ := by
  have q := H.progs.1 (25, 3) (by simp)
  obtain ⟨F, t, s, l, tt, sc, ov⟩ := ht
  let rows := rowsFor C (K.D.comb 0).shape 1 t0 t0 (k₁ + 2 ^ (K.D.comb 0).shape.columns) (k₁ + 2 ^ (K.D.comb 0).shape.columns)
  let ι := laid (onceIn (slotOf m 18) 0 F s) (pts [t] rows)
  have P : Picked ι rows := pts_picked (by simp [onceIn])
  have d : Describes 1 ι [t] := pts_describes (by decide) (by simp [onceIn])
  have lt : slotOf m 18 < 2 ^ 576 := nine_num m 18 ▸ num_nine _
  have told {v} (z : Says C K.D.consts ι 25 v) := z C.G t0 T A k₁ _ H.far.1 h0 ⟨F, t, s, l, d, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ov⟩ hk rfl lt P
  refine spec_mono (extra_step H.f (H.o.runs 25 (by decide)) (i' := 25) rfl (by decide) q.1 ι hc (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨in_both hb, by
      simpa [ι, In, onceIn, laid, List.lookup, Dump.scale, Scale, -CharP.cast_eq_zero] using sc⟩, in_points p ((rows_length ..).trans (one_mul _)) P⟩)
    (handed_teeth H l tt d) (fun h => by obtain ⟨_, _, z, -⟩ := told (h []); cases z) H.x.plan (by omega) (hj ▸ q.2)) fun m' ⟨_, k, c, v, o, z⟩ => ⟨c, k.stay, ?_⟩
  obtain ⟨_, rfl, u0, _, rfl, e0, u1, _, rfl, e1, u2, _, rfl, e2, u3, _, rfl, e3, rfl⟩ := o
  obtain ⟨E, v, z, a⟩ := told z
  simp only [List.cons.injEq, and_true, Nat.reduceAdd] at z
  exact ⟨E, v, z.2.1, ⟨val_inj z.2.2.1 ▸ e0, val_inj z.2.2.2.1 ▸ e1, val_inj z.2.2.2.2.1 ▸ e2, val_inj z.2.2.2.2.2 ▸ e3⟩, a⟩

end NistP.Small.Aeneas
