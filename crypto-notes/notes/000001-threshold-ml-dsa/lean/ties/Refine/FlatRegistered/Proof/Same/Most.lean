-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.OpeningAbs
import Refine.Flat203.Proof.Model.Length
import Rust.FlatVerifyRegistered.Funs.Object
/-! # The code's bound on the words of an opening -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Rust Finset Refine.Flat aggregate_flat_verify_registered
open Aggregate.Iop.Inner.Open (Level)
open Refine.Flat203 (mostSiblings boundaryWords)

theorem most_siblings_spec (d q : Usize) (h1 : 1 ≤ d.val) (hd : d.val ≤ 31) (hq : q.val ≤ 128)
    (h : q.val ≤ 2 + ∑ h ∈ Ico 1 d.val, min (2 ^ (d.val - h)) q.val) :
    tree.most_siblings d q ⦃ r => r.val = mostSiblings d.val q.val ∧ r.val ≤ 4096 ⦄ := by
  unfold tree.most_siblings tree.most_siblings_loop
  refine WP.spec_bind (loop.spec_decr_nat (fun x : Usize × Usize => d.val - x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ d.val ∧ x.1.val = 2 + ∑ h ∈ Ico 1 x.2.val, min (2 ^ (d.val - h)) q.val ∧
      x.1.val ≤ 2 + 128 * x.2.val)
    (fun r : Usize => r.val = 2 + ∑ h ∈ Ico 1 d.val, min (2 ^ (d.val - h)) q.val ∧ r.val ≤ 2 + 128 * 31) _ _ ?_
    ⟨le_rfl, h1, by simp, by simp⟩) ?_
  · rintro ⟨c, j⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    unfold tree.most_siblings_loop.body
    dsimp only
    split
    · have hj : j.val < d.val := by scalar_tac
      step as ⟨i, hi⟩
      step with one_shl i (by omega) as ⟨w, hw⟩
      have hm : (if w < q then ok w else ok q : Result Usize) ⦃ u => u.val = min (2 ^ (d.val - j.val)) q.val ⦄ := by
        split <;> simp only [WP.spec_ok] <;> rw [← hi, ← hw] <;> scalar_tac
      step with hm as ⟨u, hu⟩
      have : u.val ≤ 128 := by rw [hu]; omega
      step as ⟨c', hc⟩
      step as ⟨j', hj'⟩
      refine ⟨by omega, by omega, ?_, by omega, by omega⟩
      rw [hj', sum_Ico_succ_top a1]; omega
    · have hj : j.val = d.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨hj ▸ a3, by omega⟩
  · rintro r ⟨e, hr⟩
    step as ⟨u, hu⟩
    exact ⟨by rw [hu, e]; rfl, by omega⟩

/-- The words of a digest in this build. -/
abbrev hwords : ℕ := transcript.whole.DIGEST.val
theorem hwords_le : hwords ≤ 8 := by simp [hwords, transcript.whole.DIGEST]
theorem nw_le : nw ≤ 4 := by decide
theorem E_WORDS_val : e.E.WORDS.val = nw := by unfold e.E.WORDS; exact WORDS_val

/-- The sizes at which the count of siblings is computed with no fault. -/
def Counted (size rate queries width : ℕ) : Prop := CodeOk size rate queries ∧ width ≤ 1024 ∧
  queries ≤ 2 + ∑ h ∈ Ico 1 (size + rate), min (2 ^ (size + rate - h)) queries
@[inherit_doc Counted]
def AllCounted : ℕ → List Level → (size rate queries width : ℕ) → Prop
  | _, [], size, rate, queries, width => Counted size rate queries width ∧ size ≤ 16
  | joined, v :: vs, size, rate, queries, width => Counted size rate queries width ∧ v.fold ≤ size + joined ∧ v.fold ≤ 8 ∧
      AllCounted 0 vs (size + joined - v.fold) v.rate v.queries (nw * 2 ^ v.fold)

theorem boundary_words_spec (d q w : Usize) {size rate : ℕ} (hd : d.val = size + rate) (h : Counted size rate q.val w.val) :
    pins.limits.boundary_words d q w ⦃ r => r.val = 1 + q.val * w.val + hwords * mostSiblings (size + rate) q.val ∧
      r.val ≤ 2 ^ 18 ⦄ := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
  have := hwords_le
  have m : q.val * w.val ≤ 128 * 1024 := Nat.mul_le_mul h4 h5
  unfold pins.limits.boundary_words
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with most_siblings_spec d q (by omega) (by omega) h4 (hd ▸ h6) as ⟨c, hc, hc'⟩
  have m' : hwords * c.val ≤ 8 * 4096 := Nat.mul_le_mul this hc'
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  rw [← hd, ← hc]
  exact ⟨by rw [hv, hb, ha, hu], by rw [hv, hb, ha, hu]; unfold hwords at m'; omega⟩

theorem shl_small (x k : Usize) (hk : k.val ≤ 31) (h : x.val * 2 ^ k.val < 2 ^ 32) :
    (x <<< k : Result Usize) ⦃ r => r.val = x.val * 2 ^ k.val ⦄ := by
  have hb : k.val < System.Platform.numBits := by have := System.Platform.numBits_eq; omega
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e] <;> omega
theorem words_shl (k : Usize) (h : k.val ≤ 16) : (e.E.WORDS <<< k : Result Usize) ⦃ r => r.val = nw * 2 ^ k.val ∧ r.val ≤ 2 ^ 18 ⦄ := by
  have b : nw * 2 ^ k.val ≤ 4 * 2 ^ 16 := Nat.mul_le_mul nw_le (Nat.pow_le_pow_right (by decide) h)
  refine WP.spec_mono (shl_small _ k (by omega) (by rw [E_WORDS_val]; omega)) fun r hr => ?_
  rw [hr, E_WORDS_val]
  omega

theorem most_loop_spec {s : pins.Schedule} {vs : List Level} {gs : List ℕ} (hs : ScheduleIs s vs gs) (joined size rate q w ws : Usize)
    (hj : joined.val ≤ 1) (h : AllCounted joined.val vs size.val rate.val q.val w.val) (hw : ws.val ≤ 2 ^ 20) :
    pins.limits.Pin.most_opening_words_with_loop joined s.levels size rate q w ws 0#usize ⦃ size' rate' q' w' ws' =>
      AllCounted 0 [] size'.val rate'.val q'.val w'.val ∧ ws'.val ≤ 2 ^ 22 ∧
      ws'.val + boundaryWords nw hwords 0 [] size'.val rate'.val q'.val w'.val =
        ws.val + boundaryWords nw hwords joined.val vs size.val rate.val q.val w.val ⦄ := by
  unfold pins.limits.Pin.most_opening_words_with_loop
  obtain ⟨c1, c2, c3⟩ := hs.count
  refine loop.spec_decr_nat (fun x : Usize × Usize × Usize × Usize × Usize × Usize => vs.length - x.2.2.2.2.2.val)
    (fun x => let l := x.2.2.2.2.2.val; let j := if l = 0 then joined.val else 0
      l ≤ vs.length ∧ AllCounted j (vs.drop l) x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val ∧
      x.2.2.2.2.1.val ≤ 2 ^ 20 + l * 2 ^ 19 ∧
      x.2.2.2.2.1.val + boundaryWords nw hwords j (vs.drop l) x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val =
        ws.val + boundaryWords nw hwords joined.val vs size.val rate.val q.val w.val) _ _ _ ?_
    ⟨by simp, by simpa using h, by simpa using hw, by simp⟩
  rintro ⟨a, b, c, d, u, l⟩ ⟨a1, a2, a3, a4⟩
  dsimp only at a1 a2 a3 a4
  unfold pins.limits.Pin.most_opening_words_with_loop.body
  dsimp only
  have := hwords_le
  have := nw_le
  have := E_WORDS_val
  split
  · have hl : l.val < vs.length := by scalar_tac
    obtain ⟨v, ev, v1, v2, v3⟩ := hs.levels _ hl
    rw [List.drop_eq_getElem_cons hl] at a2 a4
    obtain ⟨k1, k2, k3, k4⟩ := a2
    have hi : l.val < s.levels.items.val.length := (List.getElem?_eq_some_iff.1 ev).1
    step as ⟨v', hv'⟩
    have : v' = v := by rw [hv']; exact (List.getElem?_eq_some_iff.1 ev).2
    subst this
    have := k1.1.2.1
    step as ⟨i, hi⟩
    step with boundary_words_spec i c d hi k1 as ⟨i1, hi1, hi1'⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have : l.val * 2 ^ 19 ≤ 3 * 2 ^ 19 := Nat.mul_le_mul_right _ (by omega)
    step as ⟨u', hu'⟩
    have hm : (if l = 0#usize then ok joined else ok 0#usize : Result Usize) ⦃ r => r.val = if l.val = 0 then joined.val else 0 ⦄ := by
      split
      · subst l; simp
      · rw [if_neg (by scalar_tac)]; simp
    step with hm as ⟨j, hj'⟩
    have : j.val ≤ 1 := by rw [hj']; split <;> omega
    rw [← hj'] at k2 k4 a4
    step as ⟨s1, hs1⟩
    step as ⟨s2, hs2⟩
    step with words_shl v'.fold (by omega) as ⟨w1, hw1, _⟩
    step as ⟨l1, hl1⟩
    have e0 : (if l.val + 1 = 0 then joined.val else 0) = 0 := if_neg (by omega)
    have es : s2.val = a.val + j.val - vs[l.val].fold := by omega
    simp only [hl1, e0, es, v2, v3, hw1, v1]
    refine ⟨by omega, k4, by unfold hwords at *; omega, ?_, by omega⟩
    rw [boundaryWords] at a4
    unfold hwords at *
    omega
  · have hl : l.val = vs.length := by scalar_tac
    rw [hl, List.drop_length] at a2 a4
    simp only [WP.spec_ok]
    exact ⟨a2, by omega, a4⟩

theorem most_opening_spec (pin : pins.Pin) (joined : Usize) {y : Refine.Flat203.Layout} {vs : List Level} {gs : List ℕ} {al : ℕ}
    (hy : pin.layout ⦃ x => LayoutIs x y ⦄) (hs : ScheduleIs pin.opening vs gs) (hj : joined.val ≤ 1)
    (ha : pin.form = .Whole ∧ al = 0 ∨ pin.form = .Half ∧ al = y.slotBits + 16)
    (h : AllCounted joined.val vs y.rows pin.opening.log_inv_rate.val pin.opening.queries.val
      (y.blocks * 2 ^ (y.slotBits - y.rowSlotBits))) :
    pins.limits.Pin.most_opening_words_with pin joined ⦃ r => r.val ≤ 2 ^ 23 ∧ r.val =
      nw * (64 + 2 * (al + y.rows + joined.val + y.columns)) + boundaryWords nw hwords joined.val vs y.rows
        pin.opening.log_inv_rate.val pin.opening.queries.val (y.blocks * 2 ^ (y.slotBits - y.rowSlotBits)) ⦄ := by
  have lw : ∃ w, pin.form.log_words = ok w := by cases pin.form <;> exact ⟨_, rfl⟩
  obtain ⟨w, ew⟩ := lw
  simp only [pins.Pin.layout, ew, bind_tc_ok, WP.spec_ok] at hy
  obtain ⟨y1, y2, y3, y4, y5, f1, f2, f3, f4, f5, f6, f7⟩ := hy
  dsimp only at y1 y2 y3 y4 y5
  have hw : y.blocks * 2 ^ (y.slotBits - y.rowSlotBits) ≤ 1024 := by cases vs <;> exact h.1.2.1
  have hb : y.slotBits - y.rowSlotBits ≤ 12 := by unfold Refine.Flat203.Layout.columns Refine.Flat203.Layout.rows at f7; omega
  have rows : pin.log_rows ⦃ r => r.val = y.rows ⦄ := by
    simp only [pins.Pin.log_rows, pins.Pin.layout, ew, bind_tc_ok, pins.Layout.log_rows]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    unfold Refine.Flat203.Layout.rows; omega
  have cols : pin.log_columns ⦃ r => r.val = y.columns ⦄ := by
    simp only [pins.Pin.log_columns, pins.Pin.layout, ew, bind_tc_ok, pins.Layout.log_columns, pins.Layout.log_rows]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    unfold Refine.Flat203.Layout.columns Refine.Flat203.Layout.rows; omega
  have hr : y.rows ≤ 33 := by unfold Refine.Flat203.Layout.rows; omega
  have := nw_le
  have := E_WORDS_val
  unfold pins.limits.Pin.most_opening_words_with
  step with rows as ⟨size, hsize⟩
  step as ⟨i, hi⟩
  step with shl_small _ i (by omega) (by rw [y5, hi, y1, y3]; omega) as ⟨width, hwidth⟩
  rw [y5, hi, y1, y3] at hwidth
  have hal : (match pin.form with
      | pins.Form.Whole => ok (pins.Form.Whole, 0#usize)
      | pins.Form.Half => do
        let i1 ← pins.Form.log_words pins.Form.Half
        let i2 ← pin.n + i1
        let aligning1 ← i2 + 6#usize
        ok (pins.Form.Half, aligning1) : Result (pins.Form × Usize)) ⦃ x => x.1 = pin.form ∧ x.2.val = al ⦄ := by
    rcases ha with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rw [e]
    · simp
    · simp only [pins.Form.log_words, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      omega
  refine WP.spec_bind hal ?_
  rintro ⟨f, a⟩ ⟨e1, e2⟩
  dsimp only at e1 e2
  subst e1
  have : al ≤ 36 := by omega
  simp only [uncurry_apply_pair]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step with cols as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  have : nw * i6.val ≤ 4 * 256 := Nat.mul_le_mul nw_le (by omega)
  step as ⟨ws, h7⟩
  step with most_loop_spec hs joined size pin.opening.log_inv_rate pin.opening.queries width ws hj (by rw [hsize, hwidth]; exact h) (by rw [h7, E_WORDS_val]; omega)
    as ⟨s', r', q', w', ws', k1, k2, k3⟩
  have := k1.1.1.2.1
  have := k1.2
  step as ⟨i7, h8⟩
  step with boundary_words_spec i7 q' w' h8 k1.1 as ⟨i8, h9, h9'⟩
  step as ⟨i9, h10⟩
  step with words_shl s' k1.2 as ⟨i10, h11, h11'⟩
  step as ⟨r, hr'⟩
  rw [boundaryWords, hsize, hwidth, h7, E_WORDS_val, h6, h5, h4, h3, h2, h1, e2, hsize] at k3
  omega

end Refine.FlatRegistered.Code
