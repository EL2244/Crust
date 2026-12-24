import Refine.GraupelKeygen.Proof.Program.GadgetsBase
/-! # Comparisons: digits, factors and joins -/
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
namespace Gad
theorem join_get (V l) : ∀ (x : List (Val × Val)) (i j : ℕ), 2 * j + 1 < x.length →
    (join V l i x).getD j 0 = ((x.getD (2 * j) 0).1 + both V l (i + 2 * j) (x.getD (2 * j) 0).2 (x.getD (2 * j + 1) 0).1,
      if 2 * j + 2 = x.length then 0 else both V l (i + (2 * j + 1)) (x.getD (2 * j) 0).2 (x.getD (2 * j + 1) 0).2)
  | a :: b :: x, i, 0, _ => by
    rw [join]
    cases x <;> simp
  | a :: b :: x, i, j + 1, h => by
    rw [join, List.getD_cons_succ, join_get V l x (i + 2) j (by simp at h; omega), show i + 2 + 2 * j = i + 2 * (j + 1) by omega,
      show i + 2 + (2 * j + 1) = i + (2 * (j + 1) + 1) by omega]
    simp only [Nat.mul_succ, List.getD_cons_succ, List.length_cons, Nat.add_right_cancel_iff]
theorem join_last (V l) : ∀ (x : List (Val × Val)) (i j : ℕ), 2 * j + 1 = x.length → (join V l i x).getD j 0 = x.getD (2 * j) 0
  | [a], _, 0, _ => by simp [join]
  | a :: b :: x, i, j + 1, h => by
    rw [join, List.getD_cons_succ, join_last V l x (i + 2) j (by simp at h; omega)]
    simp only [Nat.mul_succ, List.getD_cons_succ]
/-- The two factors of product u of a round. -/
def lf (x : List (Val × Val)) (u : ℕ) : Val := (x.getD (2 * (u / 2)) 0).2
def rt (x : List (Val × Val)) (u : ℕ) : Val := if u % 2 = 0 then (x.getD (2 * (u / 2) + 1) 0).1 else (x.getD (2 * (u / 2) + 1) 0).2
theorem sides (x : List (Val × Val)) (j : ℕ) : lf x (2 * j) = (x.getD (2 * j) 0).2 ∧ rt x (2 * j) = (x.getD (2 * j + 1) 0).1 ∧
    lf x (2 * j + 1) = (x.getD (2 * j) 0).2 ∧ rt x (2 * j + 1) = (x.getD (2 * j + 1) 0).2 := by
  simp only [lf, rt, show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, show 2 * j % 2 = 0 by omega,
    show (2 * j + 1) % 2 = 1 by omega, if_true, one_ne_zero, if_false, and_self]
variable [graupel_keygen.Ext]
theorem form_spec (g : Good R p) {a : Array I64 4#usize} {ws : Array U32 4#usize} (hw : Denote R p ws.val 4 X True) (room : Room p 6) :
    gadgets.form p a ws ⦃ y => Quiet R p y.2 6 ∧ Is R y.2 y.1 (∑ j ∈ range 4, (a.val[j]!.val : Fp) • X j) ∧ Rdy y.2 y.1.val ⦄ := by
  unfold gadgets.form gadgets.form_loop
  refine spec_bind (push_loop (fun (t : program.Term) (j : ℕ) => Word t.factor (a.val[j]!.val : Fp) ∧ t.wire = ws.val[j]!)
    (fun v : alloc.vec.Vec program.Term => v.val) (fun j : Fin 4 => j.val) _ rfl rfl (fun i it it' v lt e hv => ?_)
    fun it it' v e => ?_) fun v hv => ?_
  · simp only [gadgets.form_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, program.Wire.times]
    refine spec_bind (Array.index_usize_spec ws i (by simpa using lt)) fun w hw => ?_
    refine spec_bind (Array.index_usize_spec a i (by simpa using lt)) fun z hz => ?_
    refine spec_bind (fp_from_i64 z) fun f hf => ?_
    refine spec_bind (alloc.vec.Vec.push_spec v _ (below_max (by omega))) fun v' e' => spec.ret ⟨_, _, rfl, e', ?_, ?_⟩
    · rwa [hz, ← getElem!_pos a.val _ (by simpa using lt)] at hf
    · rw [hw, getElem!_pos ws.val _ (by simpa using lt)]
  · simp only [gadgets.form_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  rw [← deref_val v] at hv
  exact spec_mono (sum_spec g (terms := v.deref) hv.1 (fun i hi => ⟨(hv.2 ⟨i, hi⟩ hi).1, (hv.2 ⟨i, hi⟩ hi).2 ▸ (hw.2 i hi).1⟩) room)
    fun y ⟨go, m, _, r⟩ => ⟨go, m, r fun i hi => (hv.2 ⟨i, hi⟩ hi).2 ▸ (hw.2 i hi).2 trivial⟩
/-- The bits "below" and "equal" of the digit d. -/
def seg (u v w : Val) (d : ℕ) : Val × Val :=
  let is (d : ℕ) := [unit - u - v + w, v - w, u - w, w].getD d 0
  (∑ e ∈ range d, is e, is d)
theorem digit_spec (u v w : Val) {d : U64} (hd : d.val < 4) :
    let Y (j : ℕ) : Val := [unit, u, v, w].getD j 0
    gadgets.digit_below d ⦃ a => ∑ j ∈ range 4, (a.val[j]!.val : Fp) • Y j = (seg u v w d.val).1 ⦄ ∧
      gadgets.digit_is d ⦃ a => ∑ j ∈ range 4, (a.val[j]!.val : Fp) • Y j = (seg u v w d.val).2 ⦄ := by
  obtain h | h | h | h : d = 0#u64 ∨ d = 1#u64 ∨ d = 2#u64 ∨ d = 3#u64 := by scalar_tac
  all_goals
    subst h
    refine ⟨spec.ret ?_, spec.ret ?_⟩ <;> simp [seg, sum_range_succ] <;> abel
theorem digits_get (V) (e k : ℕ) {j i : ℕ} (h : j + i = 21) : (digits V e k).getD j 0 =
    seg (bitOf V e (2 * i + 1)) (bitOf V e (2 * i)) (pair V e i) (k / 4 ^ i % 4) := by
  rw [digits, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_reverse, List.getElem_range,
    show (List.range 22).length - 1 - j = i by simp; omega]
  rfl
theorem factors_spec {l : Slice gadgets.Segment} {x : List (Val × Val)} {J B : ℕ} (hJ : x.length = J + 1) (a : SegsAre R p l.val x True)
    {xs ys : alloc.vec.Vec U32} (hx : Denote R p xs.val B X True) (hy : Denote R p ys.val B Y True)
    (hX : ∀ t < J, X (B + t) = lf x t ∧ Y (B + t) = rt x t) (few : B + J < 2 ^ 30) :
    gadgets.factors l xs ys ⦃ z => Denote R p z.1.val (B + J) X True ∧ Denote R p z.2.val (B + J) Y True ⦄ := by
  have len : l.val.length = J + 1 := a.1.trans hJ
  unfold gadgets.factors gadgets.factors_loop
  step as ⟨m, hm⟩
  have hm : m.val = (J + 1) / 2 := by simpa [len] using hm
  refine index_loop _ (fun k (z : alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    Denote R p z.1.val (B + min (2 * k) J) X True ∧ Denote R p z.2.val (B + min (2 * k) J) Y True) _ _ _ _ (by simp) (by simpa using ⟨hx, hy⟩) ?_ ?_
  · rintro j it it' ⟨u, v⟩ hj e ⟨hu, hv⟩
    dsimp only at hu hv
    rw [show min (2 * j.val) J = 2 * j.val by omega] at hu hv
    have lu := hu.1
    have lv := hv.1
    obtain ⟨l0, r0, l1, r1⟩ := sides x j.val
    obtain ⟨x0, y0⟩ := hX (2 * j.val) (by omega)
    have s0 := (a.2 (2 * j.val) (by omega)).2 (by omega)
    have s1 := a.2 (2 * j.val + 1) (by omega)
    simp only [gadgets.factors_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, ei⟩
    refine spec_bind (slice_read l (by omega)) fun g eg => ?_
    refine spec_bind (alloc.vec.Vec.push_spec u _ (below_max (by omega))) fun u1 eu => ?_
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (slice_read l (by omega)) fun g1 eg1 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec v _ (below_max (by omega))) fun v1 ev => ?_
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [ei] at eg; rw [e2, e1] at eg1
    have hu1 : Denote R p u1.val (B + 2 * j.val + 1) X True :=
      eu ▸ hu.push ⟨by rw [x0, l0, eg]; exact s0.1, fun _ => by rw [eg]; exact s0.2 trivial⟩
    have hv1 : Denote R p v1.val (B + 2 * j.val + 1) Y True :=
      ev ▸ hv.push ⟨by rw [y0, r0, eg1]; exact s1.1.1, fun _ => by rw [eg1]; exact s1.1.2 trivial⟩
    split_ifs with c
    · have c : i4.val ≠ l.val.length := fun h => by simp [UScalar.eq_equiv, h] at c
      have s2 := s1.2 (by omega)
      step as ⟨i6, e6⟩
      refine spec_bind (slice_read l (by omega)) fun g2 eg2 => ?_
      refine spec_bind (alloc.vec.Vec.push_spec u1 _ (below_max (by simp [eu]; omega))) fun u2 eu2 => ?_
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      refine spec_bind (slice_read l (by omega)) fun g3 eg3 => ?_
      refine spec_bind (alloc.vec.Vec.push_spec v1 _ (below_max (by simp [ev]; omega))) fun v2 ev2 => spec.ret ⟨_, rfl, ?_⟩
      rw [e6] at eg2; rw [e8, e7] at eg3
      dsimp only
      obtain ⟨x1, y1⟩ := hX (2 * j.val + 1) (by omega)
      rw [show B + min (2 * (j.val + 1)) J = B + (2 * j.val + 1) + 1 by omega, eu2, ev2]
      exact ⟨Denote.push (n := B + (2 * j.val + 1)) hu1 ⟨by rw [x1, l1, eg2]; exact s0.1, fun _ => by rw [eg2]; exact s0.2 trivial⟩,
        Denote.push (n := B + (2 * j.val + 1)) hv1 ⟨by rw [y1, r1, eg3]; exact s2.1, fun _ => by rw [eg3]; exact s2.2 trivial⟩⟩
    · have c : i4.val = l.val.length := by simpa [UScalar.eq_equiv] using c
      refine spec.ret ⟨_, rfl, ?_⟩
      dsimp only
      rw [show min (2 * (j.val + 1)) J = 2 * j.val + 1 by omega]
      exact ⟨hu1, hv1⟩
  · rintro it it' ⟨u, v⟩ e h
    simp only [gadgets.factors_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [show min (2 * m.val) J = J by omega] at h
    exact spec.ret ⟨_, rfl, h⟩
theorem joined_spec (g0 : Good R p) {s : Slice gadgets.Segment} {x : List (Val × Val)} {J B : ℕ} (sl : x.length = J + 1) (le : J ≤ 21)
    (a : SegsAre R p s.val x False) (hu : Has R p u J fun t => both R.vals l (B + t) (lf x t) (rt x t)) (room : Room p (4 * J)) :
    gadgets.joined p s u ⦃ z => Quiet R p z.2 (4 * J) ∧ SegsAre R z.2 z.1.val (join R.vals l B x) False ⦄ := by
  have len : s.val.length = J + 1 := a.1.trans sl
  have nl : (join R.vals l B x).length = (J + 1 + 1) / 2 := by rw [join_length, sl]
  unfold gadgets.joined gadgets.joined_loop
  step as ⟨d, hd⟩
  step as ⟨m, hm⟩
  have hm : m.val = (J + 1) / 2 := by simpa [len] using hm
  refine spec_bind (index_loop _ (fun k (z : program.Program × alloc.vec.Vec gadgets.Segment) =>
      Quiet R p z.1 (4 * k) ∧ z.2.val.length = k ∧ ∀ t < k, Is R z.1 z.2.val[t]!.below ((join R.vals l B x).getD t 0).1 ∧
        (2 * t + 2 ≠ J + 1 → Is R z.1 z.2.val[t]!.equal ((join R.vals l B x).getD t 0).2))
    (fun z => Quiet R p z.1 (4 * m.val) ∧ z.2.val.length = m.val ∧ ∀ t < m.val,
      Is R z.1 z.2.val[t]!.below ((join R.vals l B x).getD t 0).1 ∧
        (2 * t + 2 ≠ J + 1 → Is R z.1 z.2.val[t]!.equal ((join R.vals l B x).getD t 0).2)) _ _ _ (by simp)
    ⟨Prog.Step.refl g0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_) ?_
  · rintro j it it' ⟨q, v⟩ hj e ⟨go, lv, hv⟩
    dsimp only at go lv hv
    obtain ⟨l0, r0, l1, r1⟩ := sides x j.val
    have get := join_get R.vals l x B j.val (by omega)
    rw [sl] at get
    simp only [gadgets.joined_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, program.Wire.times, Std.lift]
    step as ⟨i, ei⟩
    refine spec_bind (slice_read s (by omega)) fun g eg => ?_
    step as ⟨i1, e1⟩
    refine spec_bind (h_at go.good.toFormed (hu.mono go.toLater) (by omega)) fun w ⟨hw, _⟩ => ?_
    rw [ei] at eg; rw [e1] at hw
    refine spec_bind (sum_spec go.good (n := 2) (x := fun _ => 1) (A := fun k => if k = 0 then (x.getD (2 * j.val) 0).1 else
      both R.vals l (B + 2 * j.val) (lf x (2 * j.val)) (rt x (2 * j.val))) rfl
      (fun k hk => ?_) (quiet_room go room (by omega))) fun ⟨lo, q1⟩ ⟨g1, m1, _⟩ => ?_
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact ⟨fp_one, (eg ▸ (a.2 _ (by omega)).1.1 :).mono go.toLater⟩
      · exact ⟨fp_one, hw⟩
    simp only [Std.uncurry_apply_pair]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (Pₘ := fun y => 2 * j.val + 2 ≠ J + 1 → Is R q1 y ((join R.vals l B x).getD j 0).2) ?_ fun eq heq => ?_
    · split_ifs with c
      · have c : i3.val ≠ s.val.length := fun h => by simp [UScalar.eq_equiv, h] at c
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        refine spec_mono (h_at g1.good.toFormed (hu.mono (go.toLater.trans g1.toLater)) (by omega)) fun y ⟨hy, _⟩ ne => ?_
        rw [e5, e4] at hy
        rw [get, if_neg ne]
        dsimp only at hy ⊢
        rwa [l1, r1] at hy
      · have c : i3.val = s.val.length := by simpa [UScalar.eq_equiv] using c
        exact spec.ret fun ne => absurd (by omega) ne
    refine spec_bind (alloc.vec.Vec.push_spec v _ (below_max (by omega))) fun v' e' => spec.ret ⟨_, rfl, ?_, ?_, fun t ht => ?_⟩
    · exact quiet_then go g1 (by omega)
    · simp [e', lv]
    dsimp only
    by_cases et : t = j.val
    · subst et
      rw [show v'.val[j.val]! = ⟨lo, eq⟩ by rw [e', ← lv]; simp]
      refine ⟨?_, heq⟩
      simp only [sum_range_succ, sum_range_zero, zero_add, one_smul, if_true, one_ne_zero, if_false] at m1
      rw [get]
      rwa [l0, r0] at m1
    · rw [e', prefix_get (List.prefix_append _ _) (by omega)]
      exact ⟨(hv t (by omega)).1.mono g1.toLater, fun ne => ((hv t (by omega)).2 ne).mono g1.toLater⟩
  · rintro it it' ⟨q, v⟩ e hv
    simp only [gadgets.joined_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hv⟩
  rintro ⟨q, v⟩ ⟨go, lv, hv⟩
  dsimp only at go lv hv
  simp only [Std.uncurry_apply_pair]
  step as ⟨o, ho⟩
  have ho : o.val = (J + 1) % 2 := by simpa [len] using ho
  split_ifs with c
  · have c : o.val = 1 := congrArg UScalar.val c
    step as ⟨i3, e3⟩
    have e3 : i3.val = 2 * m.val := by simp only [Slice.len_val, Slice.length, len] at e3; omega
    refine spec_bind (slice_read s (by omega)) fun g eg => ?_
    refine spec_bind (alloc.vec.Vec.push_spec v _ (below_max (by omega))) fun v' e' => ?_
    have lv' : v'.val.length = m.val + 1 := by simp [e', lv]
    refine spec.ret ⟨quiet_le go (by omega), by rw [lv', nl]; omega, fun t ht => ?_⟩
    dsimp only at ht ⊢
    by_cases et : t = m.val
    · subst et
      rw [show v'.val[m.val]! = g by rw [e', ← lv]; simp, eg, e3, join_last _ _ x B _ (by omega)]
      exact ⟨⟨(a.2 _ (by omega)).1.1.mono go.toLater, nofun⟩, fun h => by omega⟩
    · rw [e', prefix_get (List.prefix_append _ _) (by omega)]
      exact ⟨⟨(hv t (by omega)).1, nofun⟩, fun _ => ⟨(hv t (by omega)).2 (by omega), nofun⟩⟩
  · have c : o.val ≠ 1 := fun h => c (UScalar.eq_of_val_eq h)
    refine spec.ret ⟨quiet_le go (by omega), by rw [lv, nl]; omega, fun t ht => ?_⟩
    dsimp only at ht ⊢
    exact ⟨⟨(hv t (by omega)).1, nofun⟩, fun _ => ⟨(hv t (by omega)).2 (by omega), nofun⟩⟩
end Gad
variable [graupel_keygen.Ext]
theorem push_spec (g : Good R p) (one : oneAt p = Layout.one) (a : CmpsAre R p C xs True) (few : xs.length < 100) {e : ℕ} {k : U64}
    (hu : Has R p u 44 (bitOf R.vals e)) (ru : Rdys p u) (hv : Has R p v 22 (pair R.vals e)) (rv : Rdys p v)
    (hk : k.val < 4 ^ 22) (room : Room p (2 ^ 9)) :
    C.push p u v k ⦃ z => Quiet R p z.2 (2 ^ 9) ∧ CmpsAre R z.2 z.1 (xs ++ [digits R.vals e k.val]) True ⦄ := by
  let sg (j : ℕ) := (digits R.vals e k.val).getD j 0
  unfold gadgets.Comparisons.push gadgets.Comparisons.push_loop
  refine spec_bind (len_spec _) fun gl hg => spec_bind (len_spec _) fun bl hb => ?_
  rw [hv.len] at hg; rw [hu.len] at hb
  step as ⟨i1, h1⟩
  have k1 : bl = i1 := UScalar.eq_of_val_eq (by omega)
  have k2 : gl < 32#usize := show gl.val < 32 by omega
  simp only [massert, k1, k2, ↓reduceIte, bind_tc_ok]
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have top : i3.val = 4 ^ 22 := by
    rw [h3, h2, hg, Nat.one_shiftLeft, pow_mul, Nat.mod_eq_of_lt]
    all_goals simp [U64.size, U64.numBits]
  have kl : k < i3 := show k.val < i3.val by omega
  simp only [massert, kl, ↓reduceIte, bind_tc_ok]
  refine spec_bind (index_loop _ (fun j (z : program.Program × alloc.vec.Vec gadgets.Segment) =>
      Quiet R p z.1 (12 * j) ∧ z.2.val.length = j ∧ ∀ t < j, Is R z.1 z.2.val[t]!.below (sg t).1 ∧
        Rdy z.1 z.2.val[t]!.below.val ∧ Is R z.1 z.2.val[t]!.equal (sg t).2 ∧ Rdy z.1 z.2.val[t]!.equal.val)
    (fun z => Quiet R p z.1 (12 * 22) ∧ SegsAre R z.1 z.2.val (digits R.vals e k.val) True) _ _ _ (by simp)
    ⟨Prog.Step.refl g, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_) ?_
  · rintro j it it' ⟨q, l⟩ hj e0 ⟨go, ll, hl⟩
    dsimp only at go ll hl
    have f := go.good.toFormed
    have uq : Prog.unit q = unit := unit_eq ((oneAt_eq go.toLater).trans one)
    simp only [gadgets.Comparisons.push_loop.body, e0, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨a1, e1⟩
    step as ⟨i, ei⟩
    have lt : i.val < 22 := by omega
    refine spec_bind (one_spec f) fun w0 hw0 => ?_
    step as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    refine spec_bind (h_at f (hu.mono go.toLater) (by omega)) fun w1 hw1 => ?_
    step as ⟨a4, e4⟩
    refine spec_bind (h_at f (hu.mono go.toLater) (by omega)) fun w2 hw2 => ?_
    refine spec_bind (h_at f (hv.mono go.toLater) lt) fun w3 hw3 => ?_
    step as ⟨a5, e5⟩
    step as ⟨a6, e6⟩
    have hd : (a6 &&& 3#u64).val = k.val / 4 ^ i.val % 4 := by
      rw [UScalar.val_and, e6, e5, Nat.shiftRight_eq_div_pow, pow_mul]
      exact Nat.and_two_pow_sub_one_eq_mod _ 2
    obtain ⟨d1, d2⟩ := digit_spec (bitOf R.vals e (2 * i.val + 1)) (bitOf R.vals e (2 * i.val)) (pair R.vals e i.val)
      (d := a6 &&& 3#u64) (by omega)
    rw [hd] at d1 d2
    have es := digits_get R.vals e k.val (j := j.val) (i := i.val) (by omega)
    have base := f.den_base (w := w0.val) hw0.le
    have wired : Denote R q (Array.make 4#usize [w0, w1, w2, w3]).val 4
        (fun j => [unit, bitOf R.vals e (2 * i.val + 1), bitOf R.vals e (2 * i.val), pair R.vals e i.val].getD j 0) True := by
      refine ⟨rfl, fun t ht => ?_⟩
      obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      · exact ⟨⟨base.2.2, base.1.trans (by rw [hw0]; exact uq)⟩, fun _ => base.2.1⟩
      · refine ⟨?_, fun _ => hw1.2 (ru.mono hu.valid go.toLater)⟩
        have := hw1.1
        rwa [e3, e2] at this
      · refine ⟨?_, fun _ => hw2.2 (ru.mono hu.valid go.toLater)⟩
        have := hw2.1
        rwa [e4] at this
      · exact ⟨hw3.1, fun _ => hw3.2 (rv.mono hv.valid go.toLater)⟩
    refine spec_bind d1 fun b1 hb1 => spec_bind (Gad.form_spec go.good wired (quiet_room go room (by omega))) fun ⟨lo, q1⟩ ⟨g1, m1, r1⟩ => ?_
    refine spec_bind d2 fun b2 hb2 => spec_bind (Gad.form_spec g1.good (wired.mono g1.toLater)
      (quiet_room g1 (quiet_room go room (d := 12) (by omega)) (by omega))) fun ⟨eq, q2⟩ ⟨g2, m2, r2⟩ => ?_
    refine spec_bind (alloc.vec.Vec.push_spec l _ (below_max (by omega))) fun l' e' => spec.ret ⟨_, rfl, ?_, ?_, fun t ht => ?_⟩
    · exact quiet_then go (quiet_then g1 g2 le_rfl) (by omega)
    · simp [e', ll]
    dsimp only
    by_cases et : t = j.val
    · subst et
      rw [show l'.val[j.val]! = ⟨lo, eq⟩ by rw [e', ← ll]; simp, show sg j.val = _ from es, ← hb1, ← hb2]
      exact ⟨m1.mono g2.toLater, g2.toLater.rdy _ m1.1 r1, m2, r2⟩
    · rw [e', prefix_get (List.prefix_append _ _) (by omega)]
      obtain ⟨m, r, m', r'⟩ := hl t (by omega)
      have l2 := g1.toLater.trans g2.toLater
      exact ⟨m.mono l2, l2.rdy _ m.1 r, m'.mono l2, l2.rdy _ m'.1 r'⟩
  · rintro it it' ⟨q, l⟩ e0 ⟨go, ll, hl⟩
    simp only [gadgets.Comparisons.push_loop.body, e0, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hg] at go ll hl
    refine spec.ret ⟨_, rfl, go, ll.trans (by simp [digits]), fun j hj => ?_⟩
    obtain ⟨m, r, m', r'⟩ := hl j (ll ▸ hj)
    exact ⟨⟨m, fun _ => r⟩, fun _ => ⟨m', fun _ => r'⟩⟩
  rintro ⟨q, l⟩ ⟨go, hl⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (alloc.vec.Vec.push_spec C.lists l (below_max (by have := a.len; omega))) fun v ev => ?_
  refine spec.ret ⟨quiet_le go (by omega), ?_⟩
  unfold CmpsAre
  rw [ev]
  exact List.rel_append (a.mono go.toLater) (.cons hl .nil)
end Refine.GraupelKeygen.Program
