import NistP.Small.Aeneas.Extra.Bases
/-! # verify_multiples -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase Finset
variable {C : Curve} {K : Kit C} {L : Usize}
open Dump Expect Classical

theorem divides_six_spec (n : Usize) : curve.public.divides_six n ⦃ b => b = decide (n.val ∈ [2, 3, 6]) ⦄ := by
  unfold curve.public.divides_six
  split <;> rename_i c
  · have c : 2 ≤ n.val := by scalar_tac
    step as ⟨i, hi⟩
    rw [decide_eq_decide, UScalar.eq_equiv, hi]
    by_cases l : n.val ≤ 6
    · generalize n.val = k at *; interval_cases k <;> simp
    · rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  · have c : n.val < 2 := by scalar_tac
    simp; omega

theorem of_status {x : Res Unit} {Q : Prop} [Decidable Q] (h : [status x] = [[if Q then 0 else 1]]) : x = .Ok () ↔ Q := by
  revert h; cases x <;> split <;> simp [status, *]

variable {e : curve.public.Extra L} (H : Halving K e)
include H

theorem verify_multiples_spec w (m : Slice (curve.Point L)) h rs : curve.public.Extra.verify_multiples e w m h rs ⦃ y =>
    (m.length ∈ [2, 3, 6] → (∀ x ∈ halvesOf m, ∃ P, Names C x.1 x.2 P) → ∃ P, Multiples C ((C.bits + 5) / 6) (halvesOf m) P) →
      (y.1 = .Ok () ↔ m.length ∈ [2, 3, 6] ∧ ∃ P, Multiples C ((C.bits + 5) / 6) (halvesOf m) P ∧ Valid C P (bl h.val) (half rs 0) (half rs 1)) ⦄ := by
  rw [show (C.bits + 5) / 6 = K.D.consts.across by rw [← (H.g.ok.of false).bits]; rfl]
  obtain ⟨g, f, r⟩ := And.intro H.g (And.intro H.f H.x.curve)
  have R := r.ready
  have p := Picky.of H.fp
  have k := g.ok.of false
  have len : (halvesOf m).length = m.length := List.length_map _
  have nth (j) (hj : j < (halvesOf m).length) : (halvesOf m)[j] = (half (m.val[j]'(hj.trans_eq len)) 0, half (m.val[j]'(hj.trans_eq len)) 1) := List.getElem_map _
  unfold curve.public.Extra.verify_multiples
  apply spec_bind (divides_six_spec _); rintro _ rfl
  by_cases hn : m.length ∈ [2, 3, 6]; swap
  · rw [decide_eq_false (show ¬ m.len.val ∈ _ from hn)]; plain; exact (spec_ok _).2 fun _ => ⟨nofun, fun z => (hn z.1).elim⟩
  rw [decide_eq_true (show m.len.val ∈ _ from hn)]; plain
  apply spec_bind (memory_spec f r.params w.p); rintro ⟨m0, _⟩ ⟨c0, rfl⟩
  apply spec_bind (bases_spec H _ m hn c0); rintro ⟨z, w1⟩ ⟨c1, z0⟩
  cases z with
  | Err _ =>
    plain
    refine (spec_ok _).2 fun _ => ⟨nofun, fun ⟨_, P, z, _⟩ => (z0 fun x hx => ?_).elim⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨_, by simpa only [nth] using z j (hj.trans_eq len.symm)⟩
  | Ok _ =>
  obtain ⟨-, B, on, tt⟩ := z0
  have pos : 0 < m.length := by revert hn; generalize m.length = n; decide +revert
  have p0 := on 0 pos
  suffices h' : _ ⦃ (y : Res Unit × curve.Work) => (∀ j < m.length, B j = 2 ^ (K.D.consts.across * (6 / m.length) * j) • B 0) → (y.1 = .Ok () ↔ Valid C (B 0) (bl h.val) (half rs 0) (half rs 1)) ⦄ by
    refine spec_mono h' fun y a right => ?_
    obtain ⟨P, hP⟩ := right hn fun x hx => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact ⟨_, by simpa only [nth] using on j (hj.trans_eq len)⟩
    have one {Q} (q : Multiples C K.D.consts.across (halvesOf m) Q) : Q = B 0 := (show Names C (half m.val[0] 0) (half m.val[0] 1) Q by simpa [nth] using q 0 (pos.trans_eq len.symm)).2.2.point_eq p0.2.2
    obtain rfl := one hP
    exact (a fun j hj => (on j hj).2.2.point_eq (by simpa only [nth, len] using (hP j (hj.trans_eq len.symm)).2.2)).trans ⟨fun v => ⟨hn, _, hP, v⟩, fun ⟨_, Q, q, v⟩ => one q ▸ v⟩
  plain
  apply spec_bind (scalars_spec g f R c1 h rs); rintro ⟨z, m1⟩ ⟨c2, ⟨S1, -⟩, z1⟩
  simp only at c2 S1 z1 tt
  split at z1 <;> rename_i v; swap
  · subst z1; plain; exact (spec_ok _).2 fun _ => ⟨nofun, fun n => (v ⟨n.1, n.2.1⟩).elim⟩
  obtain ⟨rfl, b1, e0, hv⟩ := z1
  obtain ⟨_, _, _, sh, es, -, -, -, hs⟩ := r.params.shapes
  obtain ⟨t0, a0, b0⟩ := r.public'
  obtain ⟨lt, fit, ah, off, room⟩ := H.far
  have l2 := hv.2.1
  plain
  rw [show e.of.c.shapes.index_usize 3#usize = ok sh by simp [Std.Array.index_usize, es]]
  plain
  apply spec_bind (add_spec _ _); intro a5 h4
  have u : num a5.val = slotOf m1 18 + (wide K.D.consts.across).ahead C.n := by
    have a := H.x.plan.ahead
    have b := H.flat
    have c := num_nine e.plan.ahead
    rw [h4, nine_num, show ((18 : Fin 24) : ℕ) = 18 from rfl]
    omega
  apply spec_bind (set_slot_spec _ _ _ (by decide)); intro m2 ⟨j1, o, _⟩
  apply spec_bind (show curve.public.HALVES ⦃ r => r.val = 2 ⦄ by unfold curve.public.HALVES; step*); intro j hj
  have s19 : slotOf m2 19 = slotOf m1 19 := o.slot (.inr (by decide))
  apply spec_bind (halves_step H hj _ (o.constant f (by decide) c2) (s19 ▸ hv.1)); intro m3 ⟨c3, ⟨x1, x2, _, b3, S3⟩, dg⟩
  apply spec_bind (pick_one g f R p hs a0 b0 dg); intro m4 ⟨bb, pb, _⟩
  apply spec_bind (show curve.public.HALVES_SUM ⦃ r => r.val = 3 ⦄ by unfold curve.public.HALVES_SUM; step*); intro j' hj'
  apply spec_bind (sum_step H hj' (tb := w1.once.to_slice) (bb.constant f c3) (bb.both p (by decide) (b3 ⟨o.el (by decide) b1.1, o.el (by decide) b1.2⟩))
    ((show w1.once.to_slice.val = w1.once.val by simp).symm ▸ tt.mono fun _ _ z => bb.scale p (S3 _ _ (o.scale (by decide) (S1 _ _ z)))) a0.1 (s19 ▸ hv.1) pb)
  intro m5 ⟨c5, ⟨y1, _⟩, E, x, y4, s4, ar⟩
  have e17 : slotOf m5 17 = beNat (half rs 0) := by rw [y1, bb.slot (by decide), x1, o.slot (.inl (by decide)), e0]
  have ar (b : ∀ j < m.length, B j = 2 ^ (K.D.consts.across * (6 / m.length) * j) • B 0) : Arrived ((2 * (slotOf m1 19 : ℕ) : C.S) • C.G + (2 * (slotOf m1 18 : ℕ) : C.S) • B 0) E x := by
    have t (u) : spanned (toothOf B m.length K.D.consts.across) K.D.consts.across u = spanned (fun v => 2 ^ (K.D.consts.across * v) • B 0) K.D.consts.across u :=
      sum_congr rfl fun j _ => congrArg _ (sum_congr rfl fun v hv => congrArg _ (by
        rw [toothOf, b _ (by revert hn; have := mem_range.1 hv; generalize m.length = n; revert n; interval_cases v <;> decide), smul_smul, ← pow_add, mul_assoc, ← mul_add, Nat.mod_add_div]))
    rwa [t, bb.slot (by decide), x2, show slotOf m2 18 = _ from j1, u, spanned_one fit ah (B 0) l2, s19] at ar
  simp only [y4, ZMod.val_eq_zero]
  split <;> rename_i z
  · step as ⟨pt, hpt⟩
    have p1 : Names C (half pt 0) (half pt 1) (B 0) := by rw [hpt]; exact p0
    exact spec_mono (verify_spec g f H.fc H.fp r _ pt h rs) fun y a _ => (of_status a).trans ⟨fun ⟨_, q, v⟩ => q.2.2.point_eq p1.2.2 ▸ v, fun v => ⟨_, p1, v⟩⟩
  · apply spec_bind (compare_spec g f R z c5 s4.1 s4.2.2.1 (by rw [e17]; exact v.1.1) (by rw [e17]; exact v.1.2)); rintro ⟨u, m6⟩ hu
    exact (spec_ok _).2 fun b => (hu.trans (by rw [e17, ← matches_iff v.1.1 v.1.2 v.2.1 v.2.2 hv (.of (ar b)) z]; exact ⟨fun q => ⟨v.1, v.2, q⟩, fun q => q.2.2⟩))

end NistP.Small.Aeneas
