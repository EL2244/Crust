-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.OpeningSteps
/-! # The opening of two tables -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result ControlFlow Finset Rust Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_registered
open Aggregate.Iop.Inner.Open (Level)
variable [X : Ext] {c : Ctx} {a : ℕ} {tr : Reader} {s : St c} {m : Prop}

theorem verify_joined_spec {R : Type} (rn : run.Runner R) (r0 : R) (h : Rep c a wE tr s m) (pin : pins.registered.RegisteredPin)
    (slots : Usize) (roots : Array Digest 2#usize) (first second : Slice claims.Claim) {y y' : Flat203.Layout} {v : Level}
    {vs : List Level} {gs : List ℕ} {listed : ℕ} {c₁ : Flat203.Claim L} {cs : ℕ → Flat203.Claim L}
    (hy : pin.base.layout ⦃ x => LayoutIs x y ⦄) (hy' : pin.fold_layout ⦃ x => LayoutIs x y' ⦄)
    (hs : ScheduleIs pin.base.opening (v :: vs) gs)
    (hc : CodeOk y.rows pin.base.opening.log_inv_rate.val pin.base.opening.queries.val)
    (hc' : CodeOk y'.rows pin.folds.log_inv_rate.val pin.folds.queries.val) (hv : LevelsOk (y.rows + 1) (v :: vs))
    (hrows : y'.rows ≤ y.rows ∧ y.rows ≤ 30) (hlisted : pin.first_level_elements ⦃ r => r.val = listed ⦄) (hl : 1 ≤ listed)
    (hslots : 1 ≤ slots.val ∧ slots.val ≤ 2 ^ pin.base.n.val) (hpin : pin.base.n.val = y.slotBits)
    (h₁ : first.length = 1 ∧ ∀ t (ht : t < first.val.length), OpenClaimIs y first.val[t] c₁)
    (h₂ : second.length = 3 ∧ ∀ t (ht : t < second.val.length), OpenClaimIs y' second.val[t] (cs t)) :
    opening.verify_joined rn tr pin slots roots first second r0 ⦃ o => Agrees (Rep c a 0) m (fun _ _ => True) o.1 o.2
      (Flat203.openingJoined (F := c.F) c.g (tape c) y y' slots.val pin.base.opening.log_inv_rate.val
        pin.base.opening.queries.val pin.folds.log_inv_rate.val pin.folds.queries.val listed v vs gs
        (fn roots.val[0]!) (fn roots.val[1]!) c₁ cs s) ⦄ := by
  unfold opening.verify_joined Flat203.openingJoined
  have := usize_big
  obtain ⟨n1, n2, n3⟩ := hs.count
  simp only [List.length_cons] at n1 n2 n3
  step with tree_start_spec h as ⟨start, hst⟩
  step as ⟨r₁, hr₁⟩
  obtain rfl : r₁ = roots.val[0]! := by rw [hr₁, getElem!_pos]
  refine WP.spec_bind (slot_oracle_spec h pin.base slots _ first (cs := fun _ => c₁) hy hc hslots hpin h₁.2) ?_
  rintro ⟨r, tr1⟩ hr
  rw [h₁.1] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.stop hr
  | Ok u =>
  obtain ⟨g₁, c1⟩ := u
  obtain ⟨G, s1, m1, e1, ⟨hG, hc1⟩, hR⟩ := Agrees.ok.1 hr
  dsimp only at hG hc1 hR
  obtain ⟨ly, ely, hly⟩ := WP.spec_imp_exists hy
  obtain ⟨ly', ely', hly'⟩ := WP.spec_imp_exists hy'
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, ely']
  refine WP.spec_bind (group_spec hR hly' second h₂.2) ?_
  rintro ⟨r, tr2⟩ hr
  rw [h₂.1] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.after e1 (Agrees.stop hr)
  | Ok g₂ =>
  obtain ⟨G', s2, m2, e2, hG', hR⟩ := Agrees.ok.1 hr
  have := hly'.fits
  have := hly'.slot
  have e2' : aggregate_hash.frame.C2.val = 2 := by unfold aggregate_hash.frame.C2; rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨r₂, hr₂⟩
  obtain rfl : r₂ = roots.val[1]! := by rw [hr₂, getElem!_pos]
  step with one_shl as ⟨all, hall⟩
  rw [hly'.slot] at hall
  step with commitment_spec (c := c) hG' hly' aggregate_hash.frame.C2 (by omega) roots.val[1]! all ⟨hall ▸ Nat.two_pow_pos _, hall.le⟩
    (Array.make 2#usize [pin.folds.log_inv_rate, pin.folds.queries]) (by simpa using hc') as ⟨c2, hc2⟩
  simp only [Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ] at hc2
  rw [e2', hall] at hc2
  refine WP.spec_bind (draw_e_spec (k := 0) (by simpa using hR)) ?_
  rintro ⟨join, tr3⟩ ⟨_, s3, m3, e3, rfl, hR⟩
  simp only [uncurry_apply_pair]
  have z1 : c1.size.val = y.rows := hc1.size
  have z2 : c2.size.val = y'.rows := hc2.size
  step as ⟨p, hp⟩
  step as ⟨cl, hcl⟩
  step as ⟨total, htotal⟩
  step with new_spec (c := c) as ⟨x0, hx0⟩
  rw [htotal, z1, hcl, hp, hG.2.2.2.2, hG'.2.2.2.2] at hx0
  obtain ⟨v0, ev, hv0⟩ := hs.levels 0 (by simp)
  obtain ⟨b0, eb, hb, hb'⟩ := hs.grinding 0 (by omega)
  step as ⟨v', hv'⟩
  obtain rfl : v' = v0 := by rw [hv']; exact (List.getElem?_eq_some_iff.1 ev).2
  step as ⟨b', hb''⟩
  obtain rfl : b' = b0 := by rw [hb'']; exact (List.getElem?_eq_some_iff.1 eb).2
  step with hlisted as ⟨ls, hls⟩
  obtain ⟨f1, f2, f3, f4⟩ := hv
  refine WP.spec_bind (boundary_spec (j := 0) hR (hx0.counted rfl rfl) (by decide) 0#usize v' b' (by decide) hv0 (hb ▸ hb')
    ⟨f1, f2, f3⟩ hc1 (Nat.le_succ _) (.some ⟨hc2, hrows.1.trans (Nat.le_succ _)⟩) ls (hls ▸ hl)) ?_
  rintro ⟨r, x1, tr4⟩ hr
  have eg : gs[0] = gs.headD 0 := by
    rcases gs with _ | ⟨g, gs⟩
    · exact absurd n3 (by simp)
    · rfl
  rw [hb, hls, eg] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.stop hr)))
  | Ok n₁ =>
  obtain ⟨z₁, s4, m4, e4, hz₁, hR⟩ := Agrees.ok.1 hr
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (boundaries_spec hs 1#usize (by simp) hR hz₁ f4) ?_
  rintro ⟨r, x2, tr5⟩ hr
  rw [show (v :: vs).drop (1#usize : Usize).val = vs from rfl, show gs.drop (1#usize : Usize).val = gs.tail from List.drop_one] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.after e4 (Agrees.stop hr))))
  | Ok n₂ =>
  obtain ⟨z₂, s5, m5, e5, ⟨size, h16, hz₂⟩, hR⟩ := Agrees.ok.1 hr
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (last_spec hs h16 hR hz₂ (by simp only [List.length_cons]; omega)) ?_
  rintro ⟨r, x3, tr6⟩ hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.after e4 (Agrees.after e5 (Agrees.stop hr)))))
  | Ok tb =>
  obtain ⟨en, s6, m6, e6, ⟨⟨hx3, hs3, -⟩, htb⟩, hR⟩ := Agrees.ok.1 hr
  dsimp only at hx3 hs3 htb hR
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  step with blocks_spec (n := y.rows + 1) (p := en.1.point (F := c.F)) _ c1.size c2.size (by rw [deref_val]; exact hx3.point)
    (by omega) (by omega) as ⟨bl, hb1, hb2⟩
  rw [z1] at hb1
  rw [z1, z2] at hb2
  step as ⟨b1, eb1⟩
  step as ⟨b2, eb2⟩
  rw [getElem!_pos _ _ (by simp), ← eb1] at hb1
  rw [getElem!_pos _ _ (by simp), ← eb2] at hb2
  step as ⟨b3, eb3⟩
  have := hly.sizes
  have := hly'.sizes
  refine WP.spec_bind (close_spec rn r0 hx3 (opens_spec hst) _ (ys := fun i => if i = 0 then y else y')
    (Gs := fun i => if i = 0 then G else G') ⟨by simp, by simp, ?_⟩ _
    (f := fun i => if i = 0 then toL b1 else if i = 1 then toL b2 else toL b2 * toL join)
    (factor := fun i => if i = 0 then toL b1 else if i = 1 then toL b2 else 1)
    (switched := toL b1 * G.weight y (en.1.point (F := c.F)) + toL b2 * toL join * G'.weight y' (en.1.point (F := c.F)))
    ⟨by simp, ?_⟩ ?_ (by simp [sum_range_succ]) _ (by rw [deref_val]; exact htb)
    ⟨by omega, by simp only [List.length_cons] at hs3; show x3.sets.val.length ≤ 8; omega⟩) ?_
  · intro i hi
    have : i < 2 := by simpa using hi
    interval_cases i
    · exact ⟨hG, Nat.le_succ _, by simpa using hly.sizes.2⟩
    · exact ⟨hG', hrows.1.trans (Nat.le_succ _), by simpa using hly'.sizes.2⟩
  · intro i hi
    interval_cases i
    · rfl
    · rfl
    · exact eb3
  · intro i
    by_cases h0 : i = 0
    · simp [h0]
    by_cases h1 : i = 1
    · simp [h1]
    · simp only [if_neg h0, if_neg h1]
      rw [if_neg (by simp; omega)]
  intro r hr
  rw [hb1, hb2] at hr
  refine (WP.spec_ok _).2 (Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.after e4 (Agrees.after e5
    (Agrees.after e6 ?_))))))
  cases r with
  | Ok _ => rw [Soft.need_pos hr]; exact Agrees.pure trivial hR
  | Err _ => exact Agrees.err.2 (Soft.need_neg hr _)

end Refine.FlatRegistered.Code
