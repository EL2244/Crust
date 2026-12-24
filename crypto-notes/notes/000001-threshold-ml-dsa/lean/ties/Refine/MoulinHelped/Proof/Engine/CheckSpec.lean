import Refine.MoulinHelped.Proof.Engine.CheckSteps
open Refine.Helped.Check MoulinMajority MoulinHelped
/-! # The check, from its first message to the test, as steps of a session -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Check
variable {G : Setup} (X : Tables)

/-- The engine's check takes the steps of the model's check, and names the same abort. -/
theorem checks (role : Role) : ∃ At, Checks (G := G) X role At := by
  refine ⟨At X role, fun hc hN hK hs hi he hb => start_spec hc ⟨hi, hs, hN, hK, ⟨he.sizes, he.some, he.plain, he.kept, rfl⟩⟩ he hb, ?_⟩
  rintro ch e H k d x common o j ⟨h, hsp, n, hn, hp⟩ hd hc
  have tk := took_afterAt X H o x common
  have own := own_after h o x common
  have el : (H.landingAt X x common).lst = (H.landingAt X x common).r.list := if_neg (by simp [hsp])
  have F := fits_of hc.group.sound (tk.t ▸ h.small.plain.2); have := F.k; have := d_val; have := Rust.usize_big
  have j1 : 1 ≤ j.val ∧ j.val ≤ 6 := by generalize j.val = a at hp; cases hp <;> omega
  have h' : Stands X role e (H.afterAt X o x common) j.val := by have := h.after (by omega) o x common; rwa [Nat.sub_add_cancel j1.1] at this
  have hf := in_fields h.within (by omega)
  have hn' : n + j.val = (H.afterAt X o x common).l.n + 1 := by rw [tk.n]; omega
  have wl {M} (e : (checkRounds H.l.task).getD (j.val - 1) [] = [.list M]) := why_list h (by omega) e o x common
  rw [← tk.t, ← tk.party, ← own] at hp
  rw [← tk.t] at wl
  rw [el]
  have gives {f : PreCommit G Unit} {c : Result (core.result.Result Check.Message Abort × engine.Engine)}
      {go : _ → Result (core.result.Result (Option Check.Message) Abort × engine.Engine)} (hj : j.val < 6)
      (hc : c ⦃ Check.Gives X role (H.afterAt X o x common) j.val f ⦄) (h1 : ∀ a e', go (.Err a, e') = ok (.Err a, e'))
      (h2 : ∀ m e', go (.Ok m, e') = ok (.Ok (some m), e')) : (c >>= go) ⦃ r => match f with
      | .fail => r.1 = .Err (faultOf (H.afterAt X o x common).why)
      | .done _ => j.val = 6 ∧ r.1 = .Ok none
      | .send s k' => j.val < 6 ∧ ∃ m, r.1 = .Ok (some m) ∧ CheckSends X role (At X role) (H.afterAt X o x common) (j.val + 1) s k' r.2 m ⦄ := by
    refine spec_bind hc ?_
    rintro ⟨_, e'⟩ (⟨rfl, rfl⟩ | ⟨s, k, m, rfl, rfl, hs⟩)
    · rw [h1]; exact (spec_ok _).2 rfl
    · rw [h2]; exact (spec_ok _).2 ⟨hj, m, rfl, hs⟩
  have back (a : Abort) (e' : engine.Engine) : (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (Option Check.Message)
      (core.convert.FromSame Abort) (.Err a) >>= fun r1 => ok (r1, e')) = ok (.Err a, e') := by rw [try_back, bind_tc_ok]
  unfold engine.Engine.check
  refine pieces_at h'.holds F fun k1 k2 ks eks e1 e2 => ?_
  rw [first_of eks, bind_tc_ok]
  generalize ej : j.val = a at hp h' hf hn' wl gives ⊢
  cases hp with
  | one seen a he hb =>
    exact gives (by omega) (join_step hc hd tk.t.symm (l' := H.linkAt X x common) rfl { pk := fun _ => [] } (H.auditAt X x) common h' hn' he hb hf (wl rfl) _)
      (fun _ _ => (bind_tc_ok _ _).trans (back _ _)) fun _ _ => bind_tc_ok _ _
  | three seen r₀ τ₂ a b c =>
    exact gives (by omega) (fold_step hc hd tk.t.symm (l' := H.linkAt X x common) rfl { pk := fun _ => [] } (H.auditAt X x) common h' hn' a b c hf (wl rfl) _)
      (fun _ _ => (bind_tc_ok _ _).trans (back _ _)) fun _ _ => bind_tc_ok _ _
  | five seen r₀ τ₂ r₁ τ₄ a b c =>
    exact gives (by omega) (last_step hc hd tk.t.symm (l' := H.linkAt X x common) rfl { pk := fun _ => [] } (H.auditAt X x) common h' hn' a b c hf (wl rfl) _)
      (fun _ _ => (bind_tc_ok _ _).trans (back _ _)) fun _ _ => bind_tc_ok _ _
  | two seen r₀ a b =>
    step as ⟨i, ei⟩
    refine spec_bind (next_coin_spec hc hd { pk := fun _ => [] } (H.auditAt X x) common h' (l' := H.linkAt X x common) (cnt := 2 * (H.afterAt X o x common).l.task.plan.k1 - 2)
      (hf.trans (by rw [tk.t, show 8 * (2 * H.l.task.plan.k1 - 2) = 16 * H.l.task.plan.k1 - 16 by omega]; rfl)) (by omega) i suite.D (by omega) (by omega)) ?_
    rintro ⟨m, _⟩ ⟨⟨v, rfl⟩, hs, f, p, m1, m2, h1, h2⟩
    rw [show i.val = 24 by omega] at hs; rw [d_val] at h2
    have z := sends_coin (e := { e with h := v }) (m := m) hc (h'.engine (h'.holds.of rfl rfl rfl rfl)) (by omega) hn'
      (Phase.three (e := { e with h := v }) seen r₀ _ a b hs) (M := [(false, 8)]) rfl
      (x := fun o' => narrow (quadAt (Check.own (H.afterAt X o x common).l.task.plan (H.afterAt X o x common).l.task (H.afterAt X o x common).l.party o') 8, 0))
      (cut_narrow_zero _).symm ⟨m1, m2⟩ h1 h2
    simp only [Check.k2, c3]
    exact (spec_ok _).2 ⟨by omega, m, rfl, z⟩
  | four seen r₀ τ₂ r₁ a b =>
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    step as ⟨i2, ei2⟩
    step as ⟨i3, ei3⟩
    have e2' : i2.val = 16 * (H.afterAt X o x common).l.task.plan.k1 + 24 := by rw [ei2, ei1, ei, e1, d_val]; ring
    refine spec_bind (next_coin_spec hc hd { pk := fun _ => [] } (H.auditAt X x) common h' (l' := H.linkAt X x common) (cnt := 2 * (H.afterAt X o x common).l.task.plan.k2)
      (hf.trans (by rw [tk.t, show 8 * (2 * H.l.task.plan.k2) = 16 * H.l.task.plan.k2 by omega]; rfl)) (by omega) i2 i3 (by omega) (by omega)) ?_
    rintro ⟨m, _⟩ ⟨⟨v, rfl⟩, hs, f, p, m1, m2, h1, h2⟩
    rw [e2'] at hs; rw [show i3.val = 16 by omega] at h2
    have z := sends_coin (e := { e with h := v }) (m := m) hc (h'.engine (h'.holds.of rfl rfl rfl rfl)) (by omega) hn'
      (Phase.five (e := { e with h := v }) seen r₀ τ₂ r₁ _ a b hs) (M := [(false, 8)]) rfl
      (x := fun o' => narrow (quadAt (Check.own (H.afterAt X o x common).l.task.plan (H.afterAt X o x common).l.task (H.afterAt X o x common).l.party o') 16, 0))
      (cut_narrow_zero _).symm ⟨m1, m2⟩ h1 h2
    simp only [k4, c5]
    exact (spec_ok _).2 ⟨by omega, m, rfl, z⟩
  | six =>
    rw [ej] at h
    refine spec_bind (test_spec X hd hc.group tk.t.symm (l' := H.linkAt X x common) rfl h'.small.plain.1 (tk.t ▸ hf) { pk := fun _ => [] } (H.auditAt X x) common) ?_
    intro r hr
    change r = if Check.Passes _ (H.landingAt X x common).r.list then _ else _ at hr
    have w := why_gate h o x common
    rw [← tk.t] at w
    unfold k6
    by_cases p : Check.Passes (H.afterAt X o x common).l.task (H.landingAt X x common).r.list
    · rw [if_pos p] at hr ⊢
      rw [hr, try_ok, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    · rw [if_neg p] at hr ⊢
      rw [hr, try_err, bind_tc_ok]
      simp only [try_back, bind_tc_ok]
      refine (spec_ok _).2 ?_
      show core.result.Result.Err _ = _
      rw [w]; exact congrArg _ (apply_ite faultOf _ .falseRelation .inconsistent).symm
end Refine.Helped
