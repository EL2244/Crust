import NistP.Small.Aeneas.Glue.Method
import NistP.Small.Aeneas.Glue.Secret
/-! # ECDH by another method -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}
set_option maxHeartbeats 400000

theorem ecdh_windows (g : K.Good) (f : Fine K) (fs : fineSecret K.D) (fc : fineComb K.D) (fw : fineWindows K.D) (z : K.D.method ≠ 0) (t3 : K.D.has 3 = false) {c : curve.Curve L} (r : Made K c) w shared d point seed :
    curve.Curve.ecdh c w shared d point seed ⦃ y => Answer C (bl d.val) [] [] (half point 0) (half point 1) [] [] 0 1 (status y.1 :: shown (bl y.2.2.val)) ⦄ := by
  have size : K.D.form.size = L.val := g.ok.1.2.2.1.trans r.size.symm
  have pp : curve.Curve.peer_point c w point seed ⦃ u => Constant K.D u.2.p.m K.free ∧ match u.1 with
      | .Ok _ => ∃ P, Names C (half point 0) (half point 1) P ∧ Windowed' K P u.2.p.m w.once.val u.2.once.val
      | .Err _ => ¬ ∃ P, Names C (half point 0) (half point 1) P ⦄ := by
    unfold curve.Curve.peer_point
    step as ⟨i, hi⟩
    rw [r.params.field]
    refine spec_bind (g.named i (by omega) (by omega)) fun q e => ?_
    rw [hi] at e
    rw [if_pos (e.2 t3)]
    step as ⟨tb, back, htb, hback⟩
    refine spec_bind (point_words point (r.ready.le g fs)) fun a ⟨x, y, ha, hx, hy⟩ => ?_
    step as ⟨i, hi⟩
    refine spec_bind (window_point g f fc fw z t3 r w.p hi tb (by simp [Slice.length, htb]) a ha seed) fun ⟨u, p, tb'⟩ ⟨hc, l, h⟩ => ?_
    rw [hx, hy] at h
    refine (spec_ok _).2 ⟨hc, ?_⟩
    cases u with
    | Ok =>
      obtain ⟨bx, by', P, aff, h⟩ := h
      exact ⟨P, ⟨bx, by', aff⟩, by simpa [hback, htb, Array.from_slice_val w.once tb' (by simpa [Slice.length, htb] using l)] using h⟩
    | Err => exact fun ⟨P, a, b, c⟩ => h ⟨a, b, P, c⟩
  unfold curve.Curve.ecdh arch.drain
  rw [bind_tc_ok]
  refine spec_bind pp fun ⟨u, w1⟩ ⟨hc, h⟩ => ?_
  cases u with
  | Ok =>
    obtain ⟨P, n, Z, l, z0, len, hl, dn, q2, q3, v0, v1, v2⟩ := h
    rw [r.params.field]
    step as ⟨i, hi⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    refine spec_bind (either_spec g i (by omega) _ _) fun j hj => ?_
    replace hj : j.val = K.D.place 1 := by rw [hj, hi, Dump.place]; split <;> simp_all [Dump.cNumber]
    step*
    obtain ⟨l32, sz, all⟩ := (g.ok.of false).places z
    let T := laidOut (Expect.windowPlaces K.D.consts) K.D.chain.tables (32 / K.D.chain.tables) l
    let ι := listing T (laid [(11, [K.D.consts.extra 0]), (16, [K.D.consts.extra 1]), (17, [K.D.consts.extra 2]), (24, [(Z ^ 2).val]), (25, [(Z ^ 3).val])] fun _ => values (bl d.val))
    have sz : 32 / K.D.chain.tables = 2 ^ (K.D.consts.chain.teeth - 1) := sz
    have A (v) (x : Says C K.D.consts ι 1 v) : Answer C (bl d.val) [] [] (half point 0) (half point 1) [] [] 0 1 v := Answer.shared (.inl rfl) n (x _ P rfl (by simp [bl_length, r.size]) n.2.2.ne_zero
      ((if_neg (c := K.D.consts.times = true) (by rw [show K.D.consts.times = false from t3]; nofun)).mpr <| (if_neg (c := K.D.consts.method = 0) z).mpr
        ⟨Z, T, z0, by simp only [T, sz]; exact Chain.tabled all hl, listing_describes _ _ _, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩))
    have M : Meets C K.D.consts ι 1 := fun s => Answer.ne (A _ (s []))
    have e22 := fw.2.2.2.2.2.2.2.1
    refine spec_bind (run_of (call_given g f r.ready (i := 1) (kp := []) (bef := [.number 1, .number 6, .number 7] ++ Dump.scale.drop 2) (aft := []) (cmb := some 4) (n1 := 0) (sec := true) (few _ (by decide))
      (by simp only [Dump.run, Dump.plain, t3, z, Bool.false_eq_true, if_false]; rfl) hj ι hc (by simpa [ι, In, Dump.scale, listing, laid, List.lookup, v0, v1, v2, -CharP.cast_eq_zero] using And.intro q2 q3)
      (fun k e => by
        cases e
        exact given_windows (g.wide z) fw (len.trans l32.symm) (sz ▸ all) (t0 := w.once.val) (by simp; omega) (by simpa [*] using dn) (listing_describes _ _ _))
      (.inr ⟨by simp [*], by simp [*, ι, listing, laid, List.lookup]⟩) (.inl rfl) (by simp [*]) (.inl M) (Lean.times (t3 ▸ .off rfl) (by simp)) nofun))
      fun ⟨y, _, o⟩ ⟨b, e, _, l, _, _, h, _⟩ => ?_
    obtain ⟨_, rfl, h⟩ := h M
    have := A _ h
    simp only at e l
    simpa [*, Array.from_slice_val shared o (by simpa [*] using l)] using this
  | Err =>
    refine spec_bind (clear_spec g r.ready hc) fun _ _ => ?_
    step*
    exact Answer.zeros (.inl rfl) (fun ⟨_, n⟩ => h n) r.size (by rw [‹to_slice_mut_back = _›, Array.from_slice_val _ _ (by simp_all)]; simp_all)

end NistP.Small.Aeneas
