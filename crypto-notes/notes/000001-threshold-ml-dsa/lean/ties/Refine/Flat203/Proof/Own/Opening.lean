import Refine.Flat203.Proof.Same.OpeningSteps
/-! # The opening of one table -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Rust Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_203
open Aggregate.Iop.Inner.Open (Level)
variable [X : Ext] {c : Ctx} {a : ℕ} {tr : Reader} {s : St c} {m : Prop}

theorem opening_verify_spec {R : Type} (rn : run.Runner R) (r0 : R) (h : Rep c a wE tr s m) (pin : pins.Pin) (slots : Usize)
    (root : Array U64 6#usize) (cl : Slice claims.Claim) {y : Refine.Flat203.Layout} {vs : List Level} {gs : List ℕ} {n : ℕ}
    {cs : ℕ → Refine.Flat203.Claim L} (hy : pin.layout ⦃ x => LayoutIs x y ⦄) (hs : ScheduleIs pin.opening vs gs)
    (hc : CodeOk y.rows pin.opening.log_inv_rate.val pin.opening.queries.val) (hv : LevelsOk y.rows vs)
    (hslots : 1 ≤ slots.val ∧ slots.val ≤ 2 ^ pin.n.val) (hpin : pin.n.val = y.slotBits)
    (hn : pin.form = .Whole ∧ n = 1 ∨ pin.form = .Half ∧ n = 2) (hcl : cl.length = n ∧ ∀ t (ht : t < cl.val.length), OpenClaimIs y cl.val[t] (cs t)) :
    opening.verify rn tr pin slots root cl r0 ⦃ r tr' => Agrees (Rep c a 0) m (fun _ _ => True) r tr'
      (Refine.Flat203.opening (F := c.F) c.g (tape c) y slots.val pin.opening.log_inv_rate.val pin.opening.queries.val vs gs
        (fn root) n cs s) ⦄ := by
  unfold opening.verify Flat203.opening
  obtain ⟨n1, n2, n3⟩ := hs.count
  have e0 : (pins.Form.Insts.CoreCmpPartialEqForm.eq pin.form .Whole >>= fun b => if b then ok 1#usize else ok 2#usize) =
      ok cl.len := by
    have := hcl.1
    rcases hn with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · rw [f, show cl.len = 1#usize by scalar_tac]
      simp [pins.Form.Insts.CoreCmpPartialEqForm.eq, read_discriminant, pins.Form.read_discriminant]
    · rw [f, show cl.len = 2#usize by scalar_tac]
      simp [pins.Form.Insts.CoreCmpPartialEqForm.eq, read_discriminant, pins.Form.read_discriminant]
  rw [← bind_assoc_eq, e0]
  simp only [bind_tc_ok, need_eq, decide_true, if_true, branch_ok]
  step with tree_start_spec h as ⟨start, hst⟩
  refine WP.spec_bind (slot_oracle_spec h pin slots root cl hy hc hslots hpin hcl.2) ?_
  rintro ⟨r, tr1⟩ hr
  rw [hcl.1] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok, WP.uncurry']
    exact Agrees.stop hr
  | Ok u =>
  obtain ⟨g₁, c1⟩ := u
  obtain ⟨G, s1, m1, e1, ⟨hG, hc1⟩, hR⟩ := Agrees.ok.1 hr
  dsimp only at hG hc1 hR
  obtain ⟨ly, -, hly⟩ := WP.spec_imp_exists hy
  have z1 : c1.size.val = y.rows := hc1.size
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with new_spec (c := c) as ⟨x0, hx0⟩
  rw [z1, hG.2.2.2.2] at hx0
  refine WP.spec_bind (boundaries_spec hs 0#usize (Nat.zero_le _) hR (total := y.rows) (size := y.rows)
    (z := (_, _)) ⟨hx0.counted rfl rfl, hc1, le_rfl, rfl⟩ hv) ?_
  rintro ⟨r, x2, tr2⟩ hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok, WP.uncurry']
    exact Agrees.after e1 (Agrees.stop hr)
  | Ok n₂ =>
  obtain ⟨z₂, s2, m2, e2, ⟨size, h16, hz₂⟩, hR⟩ := Agrees.ok.1 hr
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (last_spec hs h16 hR hz₂ (by omega)) ?_
  rintro ⟨r, x3, tr3⟩ hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok, WP.uncurry']
    exact Agrees.after e1 (Agrees.after e2 (Agrees.stop hr))
  | Ok tb =>
  obtain ⟨en, s3, m3, e3, ⟨⟨hx3, hs3, -⟩, htb⟩, hR⟩ := Agrees.ok.1 hr
  dsimp only at hx3 hs3 htb hR
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  step as ⟨one, hone⟩
  refine WP.spec_bind (close_spec rn r0 hx3 (opens_spec hst) _ (ys := fun _ => y) (Gs := fun _ => G) ⟨by simp, by simp, ?_⟩ _
    (f := fun _ => 1) (factor := fun _ => 1) (switched := G.weight y (en.1.point (F := c.F))) ⟨by simp, ?_⟩ (by simp) (by simp) _
    (by rw [deref_val]; exact htb) ⟨by have := hc.2.1; omega, by show x3.sets.val.length ≤ 8; omega⟩) ?_
  · intro i hi
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨hG, le_rfl, hly.sizes.2⟩
  · intro i hi
    interval_cases i <;> exact hone
  intro r hr
  simp only [WP.spec_ok, WP.uncurry']
  refine (Agrees.after e1 (Agrees.after e2 (Agrees.after e3 ?_)))
  cases r with
  | Ok _ => rw [Soft.need_pos hr]; exact Agrees.pure trivial hR
  | Err _ => exact Agrees.err.2 (Soft.need_neg hr _)

end Refine.Flat203.Code
