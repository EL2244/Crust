import Refine.MoulinHelped.Proof.Fold.Reader
import Refine.MoulinHelped.Proof.Fold.Sums
import Refine.MoulinHelped.Proof.Fold.Weights
open Refine.Moulin Moulin MoulinMajority.Check MoulinHelped
/-! # The first fold at a coin -/
noncomputable section
namespace Refine.Helped.Fold
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Refine.Helped.Check Refine.Helped.Eng
variable {P : Plan} {c : relations.Claim} {w r : Kp} {M : MClaim}

theorem SumsAt.mono {l : List U128} {o k k' : ℕ} {g g' : ℕ → Fp} (h : SumsAt l o k g) (hk : k ≤ k') (e : ∀ c < 8, g c = g' c) :
    SumsAt l o k' g' := ⟨h.1, fun c hc => ⟨(h.2 c hc).1.trans (Nat.mul_le_mul_right _ hk), e c hc ▸ (h.2 c hc).2⟩⟩
theorem SumsAt.drop {l : List U128} {o k : ℕ} {g : ℕ → Fp} (h : SumsAt l o k g) : SumsAt (l.drop o) 0 k g :=
  ⟨by have := h.1; simp; omega, fun c hc => by
    rw [Nat.zero_add, List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]; exact h.2 c hc⟩
/-- add_scaled on the sums from place o on. -/
theorem add_back {v : alloc.vec.Vec U128} {o : Usize} {a : Slice U128} {back : Slice U128 → alloc.vec.Vec U128} (e1 : a.val = v.val.drop o.val)
    (e3 : ∀ s, (back s).val = v.val.setSlice! o.val s.val) {x : K} {y : U64} {s : Kp} {u : Fp} {k : ℕ} {g : ℕ → Fp} (hx : KIs x s)
    (hy : IsP y u) (h : SumsAt v.val o.val k g) (hk : k < 2 ^ 20) : fold.add_scaled a x y ⦃ a1 => (back a1).val.length = v.val.length ∧
      SumsAt (back a1).val o.val (k + 1) (fun c => g c + part s c * u) ∧ ∀ j, j < o.val ∨ o.val + 8 ≤ j → (back a1).val[j]! = v.val[j]! ⦄ := by
  have l8 := h.1
  refine spec_mono (add_scaled_spec (sums := a) hx hy (e1 ▸ h.drop) hk) fun a1 ⟨b1, b2, b3⟩ => ?_
  have len : a1.val.length = v.val.length - o.val := by rw [b1, e1]; simp
  have at_ (j : ℕ) : (back a1).val[j]! = if o.val ≤ j ∧ j < v.val.length then a1.val[j - o.val]! else v.val[j]! := by
    rw [e3]
    split
    · exact List.getElem!_setSlice!_middle _ _ _ _ (by omega)
    · exact List.getElem!_setSlice!_same _ _ _ _ (by omega)
  have l : (back a1).val.length = v.val.length := by rw [e3]; simp
  refine ⟨l, ⟨l ▸ l8, fun c hc => ?_⟩, fun j hj => ?_⟩
  · rw [at_, if_pos (by omega), Nat.add_sub_cancel_left]; simpa using b2.2 c hc
  · rw [at_]
    split
    · rw [b3 _ (by omega), e1, List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]
      congr 1; omega
    · rfl
theorem SumsAt.keep {l l' : List U128} {o k : ℕ} {g : ℕ → Fp} (h : SumsAt l o k g) (hl : l'.length = l.length)
    (e : ∀ c < 8, l'[o + c]! = l[o + c]!) : SumsAt l' o k g := ⟨hl ▸ h.1, fun c hc => e c hc ▸ h.2 c hc⟩

/-- The sums of entry i after the first j pieces, for x and for y. -/
def Folded (P : Plan) (M : MClaim) (W : ℕ → Kp) (l : List U128) (i j : ℕ) : Prop :=
  SumsAt l (16 * i) j (part (∑ a ∈ range j, W a * M.x (a * P.k2 + i))) ∧
    SumsAt l (16 * i + 8) j (part (∑ a ∈ range j, W a * M.y (a * P.k2 + i)))
theorem piece_spec (hP : Sized P) (hc : ClaimIs c w r M) {mat : Matrix8} (hm : StepIs mat r) {weights : alloc.vec.Vec K} {W : ℕ → Kp}
    (hw : Tab KIs weights.val P.k1 W) (k2 j : Usize) (ek : k2.val = P.k2) (hj : j.val < P.k1) {sums : alloc.vec.Vec U128}
    (hl : sums.val.length = 16 * P.k2) (hs : ∀ i < P.k2, Folded P M W sums.val i j.val) {readers : alloc.vec.Vec relations.Reader}
    (hr : Tab (fun a (b : ℕ) => j.val ≤ b → ReaderIs c w r (W b) a (b * P.k2)) readers.val P.k1 id) :
    fold.first_fold_loop0_loop0 ⟨0#usize, k2⟩ c weights mat sums readers j ⦃ o => o.1.val.length = 16 * P.k2 ∧
      (∀ i < P.k2, Folded P M W o.1.val i (j.val + 1)) ∧
      Tab (fun a (b : ℕ) => j.val + 1 ≤ b → ReaderIs c w r (W b) a (b * P.k2)) o.2.val P.k1 id ⦄ := by
  obtain ⟨h1, h0, h13, h25⟩ := bounds hP
  have d8 := d_val
  unfold fold.first_fold_loop0_loop0
  refine span_loop _ (fun n (s : alloc.vec.Vec U128 × alloc.vec.Vec relations.Reader) => s.1.val.length = 16 * P.k2 ∧
    (∀ i < P.k2, Folded P M W s.1.val i (if i < n then j.val + 1 else j.val)) ∧
    Tab (fun a (b : ℕ) => j.val ≤ b → ReaderIs c w r (W b) a (b * P.k2 + if b = j.val then n else 0)) s.2.val P.k1 id) _ _ _ _
    (by simp) ⟨hl, by simpa using hs, hr.mono fun _ _ h e => by simpa using h e⟩ ?_ ?_
  · rintro i it it' ⟨v, rs⟩ - hi e ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    have := a3.len
    have pl := piece_lt P hj (ek ▸ hi)
    simp only [fold.first_fold_loop0_loop0.body, e, secret_deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, back, ea, eb⟩
    have ha := a3.2 j.val (by omega) le_rfl
    simp only [id, if_true] at ha
    rw [← ea] at ha
    refine spec_bind (read_spec hc ha (by omega) hm) ?_
    rintro ⟨⟨wt, x, y⟩, a'⟩ ⟨b1, b2, s, u, b3, b4, b5⟩
    dsimp only [id] at b1 b2 b3 b4 b5
    obtain ⟨f1, f2⟩ := a2 i.val (by omega)
    rw [if_neg (Nat.lt_irrefl _)] at f1 f2
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e2 : i2.val = 16 * i.val := by rw [e2, e1, d8]
    step as ⟨t1, back1, c1, _, c3⟩
    refine spec_bind (add_back c1 c3 b3 b4 (e2 ▸ f1) (by omega)) fun t1' ⟨l1, s1, o1⟩ => ?_
    generalize back1 t1' = v1 at *
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have e5 : i5.val = 16 * i.val + 8 := by rw [e5, e4, e3, d8]
    step as ⟨t2, back2, c4, _, c6⟩
    step with vec_get weights j hw as ⟨z, hz⟩
    refine spec_bind (add_back c4 c6 hz b2 (e5 ▸ f2.keep l1 fun c _ => o1 _ (.inr (by omega))) (by omega)) fun t2' ⟨l2, s2, o2⟩ => ?_
    generalize back2 t2' = v2 at *
    refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, fun n hn => ?_, ?_⟩
    · dsimp only
      by_cases cn : n = i.val
      · subst cn
        rw [if_pos (by omega)]
        refine ⟨((e2 ▸ s1).keep l2 fun c _ => o2 _ (.inl (by omega))).mono le_rfl fun c _ => ?_, (e5 ▸ s2).mono le_rfl fun c _ => ?_⟩
        · rw [sum_range_succ, part_add, ← b5, part_smul, mul_comm u]
        · rw [sum_range_succ, part_add, y_eq hc (j.val * P.k2 + i.val), mul_comm (W j.val), ← Algebra.smul_def, part_smul, mul_comm (yOf ..)]
      · obtain ⟨g1, g2⟩ := a2 n hn
        rw [show (if n < i.val + 1 then j.val + 1 else j.val) = if n < i.val then j.val + 1 else j.val by split_ifs <;> omega]
        exact ⟨g1.keep (by omega) fun c _ => (o2 _ (by omega)).trans (o1 _ (by omega)),
          g2.keep (by omega) fun c _ => (o2 _ (by omega)).trans (o1 _ (by omega))⟩
    · dsimp only
      rw [eb, alloc.vec.Vec.set_val_eq]
      refine ⟨by simpa using this, fun b hb le => ?_⟩
      rw [List.getElem_set]
      split
      · next same => subst same; simpa [Nat.add_assoc] using b1
      · next other => simpa [Ne.symm other] using a3.2 b (by simpa using hb) le
  · rintro it it' ⟨v, rs⟩ e ⟨a1, a2, a3⟩
    simp only [fold.first_fold_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, a1, fun i hi => by simpa [ek, hi] using a2 i hi,
      a3.mono fun a b h le => by simpa [show b ≠ j.val by omega] using h (by omega)⟩

theorem first_fold (hP : Sized P) {ks : Array Usize 2#usize} (hk : ks.val.map (·.val) = [P.k1, P.k2]) (hc : ClaimIs c w r M)
    (hn : c.y.val.length ≤ P.k1 * P.k2) {rr : K} {ρ : Kp} (hr : KIs rr ρ) {pair : Array K 2#usize} {x₀ y₀ : Kp}
    (hp : KIs (pair.val[0]'(by simp)) x₀ ∧ KIs (pair.val[1]'(by simp)) y₀) : fold.first_fold ks rr c pair ⦃ xy =>
      Tab KIs (xy.val[0]'(by simp)).val (P.k2 + 1) (fun i => if i = 0 then x₀ else P.second.ext M.x ρ (i - 1)) ∧
      Tab KIs (xy.val[1]'(by simp)).val (P.k2 + 1) (fun i => if i = 0 then y₀ else P.second.ext M.y ρ (i - 1)) ⦄ := by
  obtain ⟨h1, h0, h13, h25⟩ := bounds hP
  have d8 := d_val
  obtain ⟨a, b, eks⟩ := List.length_eq_two.1 ks.property
  obtain ⟨ea, eb⟩ : a.val = P.k1 ∧ b.val = P.k2 := by simpa [eks] using hk
  let W (j : ℕ) : Kp := weightAt (range P.k1) P.second.at j ρ
  unfold fold.first_fold fold.first_weights relations.Claim.entries
  step as ⟨k1, e1⟩
  step as ⟨k2, e2⟩
  simp only [eks] at e1 e2
  obtain rfl : k1 = a := e1
  obtain rfl : k2 = b := e2
  simp only [bind_assoc, secret_new, secret_deref, bind_tc_ok]
  refine spec_bind (roots_as_points_spec k1 ea) ?_
  rintro ⟨points, _⟩ ⟨hpt, -⟩
  step with weights_at_spec hr (Tab.deref hpt) as ⟨weights, hw⟩
  refine spec_bind (step_spec hc) fun mat hm => ?_
  step as ⟨i, ei⟩
  step as ⟨i1, ei1⟩
  step as ⟨v, ev, lv⟩
  replace lv : v.val.length = i1.val := lv
  step with readers_spec hc k2 hw.deref (by rw [eb, mul_comm]; omega) as ⟨readers, hrd⟩
  step as ⟨J, eJ⟩
  have eJ : J.val = ceilDiv c.y.val.length P.k2 := by rw [eJ, eb]; simp
  have J1 : J.val ≤ P.k1 := by
    rw [eJ, ceilDiv]; exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h0).2 (by rw [Nat.succ_mul]; omega))
  have J2 : c.y.val.length ≤ J.val * P.k2 := by
    have := Nat.div_add_mod (c.y.val.length + P.k2 - 1) P.k2
    have := Nat.mod_lt (c.y.val.length + P.k2 - 1) h0
    rw [eJ, ceilDiv, mul_comm]; omega
  refine spec_bind (Pₘ := fun s => s.val.length = 16 * P.k2 ∧ ∀ i < P.k2, Folded P M W s.val i J.val) ?_ fun sums ⟨ls, hs⟩ => ?_
  · unfold fold.first_fold_loop0
    refine span_loop _ (fun j (s : alloc.vec.Vec U128 × alloc.vec.Vec relations.Reader) => s.1.val.length = 16 * P.k2 ∧
      (∀ i < P.k2, Folded P M W s.1.val i j) ∧ Tab (fun a (b : ℕ) => j ≤ b → ReaderIs c w r (W b) a (b * P.k2)) s.2.val P.k1 id) _ _ _ _
      (by simp) ⟨by dsimp only; rw [lv, ei1, ei, d8, eb], fun n hn => ?_, hrd.mono fun _ _ h _ => eb ▸ h⟩ ?_ ?_
    · have z (o : ℕ) (ho : o + 8 ≤ 16 * P.k2) : SumsAt v.val o 0 (part 0) := ⟨by rw [lv, ei1, ei, d8, eb]; exact ho, fun c _ => by
        rw [ev, List.getElem!_replicate _ (by rw [ei1, ei, d8, eb]; omega)]; simp [part_zero]⟩
      exact ⟨z _ (by omega), z _ (by omega)⟩
    · rintro j it it' ⟨s, rs⟩ - hj e ⟨a1, a2, a3⟩
      simp only [fold.first_fold_loop0.body, e, bind_tc_ok]
      refine spec_bind (piece_spec hP hc hm hw k2 j eb (by omega) a1 a2 a3) ?_
      rintro ⟨s', rs'⟩ h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro it it' ⟨s, rs⟩ e ⟨a1, a2, -⟩
      simp only [fold.first_fold_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, a1, a2⟩
  have whole (z : ℕ → Kp) (hz : ∀ p, c.y.val.length ≤ p → z p = 0) (n : ℕ) : ∑ a ∈ range J.val, W a * z (a * P.k2 + n) = P.second.ext z ρ n :=
    sum_subset (range_subset_range.2 J1) fun a _ ha => by
      rw [hz _ (J2.trans ((Nat.mul_le_mul_right _ (by simpa using ha)).trans (Nat.le_add_right ..))), mul_zero]
  step as ⟨p0, ep0⟩
  step as ⟨n0, en0⟩
  step with k_elem as ⟨xs, exs⟩
  step as ⟨p1, ep1⟩
  step as ⟨n1, en1⟩
  step with k_elem as ⟨ys, eys⟩
  refine spec_bind (Pₘ := fun o => Tab KIs o.1.val (P.k2 + 1) (fun i => if i = 0 then x₀ else P.second.ext M.x ρ (i - 1)) ∧
    Tab KIs o.2.val (P.k2 + 1) fun i => if i = 0 then y₀ else P.second.ext M.y ρ (i - 1)) ?_ ?_
  · unfold fold.first_fold_loop1
    refine span_loop _ (fun n (o : alloc.vec.Vec K × alloc.vec.Vec K) =>
      Tab KIs o.1.val (P.k2 + 1) (fun i => if i = 0 ∨ n < i then x₀ else P.second.ext M.x ρ (i - 1)) ∧
      Tab KIs o.2.val (P.k2 + 1) fun i => if i = 0 ∨ n < i then y₀ else P.second.ext M.y ρ (i - 1)) _ _ _ _ (by simp) ⟨?_, ?_⟩ ?_ ?_
    · rw [exs, en0, eb]; exact Tab.replicate fun j _ => by rw [if_pos (by simp; omega), ep0]; exact hp.1
    · rw [eys, en1, eb]; exact Tab.replicate fun j _ => by rw [if_pos (by simp; omega), ep1]; exact hp.2
    · rintro n it it' ⟨p, q⟩ - hn e ⟨a1, a2⟩
      dsimp only at a1 a2
      have := a1.len; have := a2.len
      obtain ⟨f1, f2⟩ := hs n.val (by omega)
      rw [whole _ fun p h => (hc.past p h).1] at f1
      rw [whole _ fun p h => (hc.past p h).2] at f2
      simp only [fold.first_fold_loop1.body, e, secret_deref, secret_deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨j1, e1⟩
      step as ⟨j2, e2⟩
      have e2 : j2.val = 16 * n.val := by rw [e2, e1, d8]
      step as ⟨s, es, _⟩
      step with reduced_spec (sums := s) (by rw [es, e2]; exact f1.drop) (by omega) as ⟨u, hu⟩
      step as ⟨j3, e3⟩
      step as ⟨j4, e4⟩
      step as ⟨j5, e5⟩
      have e5 : j5.val = 16 * n.val + 8 := by rw [e5, e4, e3, d8]
      step as ⟨s', es', _⟩
      step with reduced_spec (sums := s') (by rw [es', e5]; exact f2.drop) (by omega) as ⟨u', hu'⟩
      step as ⟨j6, e6⟩
      step with vec_mut as ⟨_, back, hb⟩
      step as ⟨j7, e7⟩
      step with vec_mut as ⟨_, back', hb'⟩
      refine ⟨_, rfl, ?_, ?_⟩ <;> dsimp only
      · rw [hb, e6]; exact a1.set (by rw [if_neg (by omega)]; exact hu) fun k _ _ => by split_ifs <;> first | rfl | omega
      · rw [hb', e7]; exact a2.set (by rw [if_neg (by omega)]; exact hu') fun k _ _ => by split_ifs <;> first | rfl | omega
    · rintro it it' ⟨p, q⟩ e ⟨a1, a2⟩
      simp only [fold.first_fold_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, a1.congr fun i hi => by split_ifs <;> first | rfl | omega, a2.congr fun i hi => by split_ifs <;> first | rfl | omega⟩
  · rintro ⟨p, q⟩ h
    exact (spec_ok _).2 h
end Refine.Helped.Fold
