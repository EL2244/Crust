import Refine.MoulinHelped.Proof.Packed.Early
import Refine.MoulinHelped.Proof.Packed.FinishJoin
import Refine.MoulinHelped.Proof.Packed.FinishKeep
import Refine.MoulinHelped.Proof.Packed.FinishLast
import Refine.MoulinHelped.Proof.Packed.FinishTest
import Refine.MoulinHelped.Proof.Packed.Middle
import Rust.MoulinMajority.Funs.PackedStep
open Common Refine.Moulin MoulinHelped MoulinHelped.Packed
/-! # A packed batch meets the steps of its task from round 2 to the check -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {n : ℕ} {H H' : Here G} {e : prepare.Early} {d : wire.Landed} {x : Cut G} {common : Bytes}
  {γ : ℕ → Broadcast G} {o : PartyState G} {p : packed.Packed}
  {t : MoulinHelped.Task G} {k : EarlyRest G}
open Refine.Helped.Eng (RelationsIs)

theorem none_eq {T : Type} (z : zeroize.DefaultIsZeroes T) : packed.none z = ok (alloc.vec.Vec.new T) := by
  simp only [packed.none, secret_new]
/-- The state before round 2. -/
theorem new_spec {c : committee.Task} {parts} (hc : BatchTaskIs c t parts) (hk : t.slots ≠ 0) :
    packed.Packed.new c ⦃ p => ∀ i γ o, State t i γ o role 0 p ⦄ := by
  unfold packed.Packed.new
  refine spec_bind (of_spec hc hk) fun l hl => ?_
  obtain ⟨r, er, hr⟩ := spec_imp_exists Eng.default_spec
  obtain ⟨z, ez, -⟩ := spec_imp_exists k_zero
  simp only [coins.Work.Insts.CoreDefaultDefault.default, coins.Coins.Insts.CoreDefaultDefault.default, coins.Comparisons.Insts.CoreDefaultDefault.default,
    prepare.Outputs.Insts.CoreDefaultDefault.default, secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default, Pair.Insts.CoreDefaultDefault.default, none_eq, er, ez, empty_eq, secret_new,
    bind_tc_ok, spec_ok]
  intro i γ o
  refine ⟨⟨hl, by omega, fun _ => rfl, by omega, by omega, fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨⟨rfl, rfl, rfl, rfl, rfl, hr⟩, hr, rfl⟩, fun _ => ?_, fun _ _ => ?_, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, hr⟩⟩
  · refine ⟨by omega, by omega, by omega, fun _ => ?_, by omega, by omega, by omega, by omega, fun _ => rfl, by omega, by omega, by omega, by omega,
      by omega, by omega⟩
    rw [show place t false (0 + 1) - (count t false).1 = 0 from Nat.zero_sub _]; exact Fps.nil _
  · exact ⟨by omega, by omega, by omega, by omega, fun _ => ⟨rfl, hr _⟩, by omega, by omega, by omega, by omega, fun _ => rfl, by omega, by omega,
      by omega, by omega, by omega, by omega⟩

/-- The outcome of a round as the step gives it. -/
def stepped (z : core.result.Result Message Abort × packed.Packed) : core.result.Result (Option Message) Abort × packed.Packed :=
  (match z.1 with | .Ok m => .Ok (some m) | .Err a => .Err a, z.2)
section
variable (A : At role t p H k) (hk : t.slots ≠ 0) (L : LandedIs role H.l d x common) (T : Took X H x common H') (E : EarlyIs X role e H')
include A hk L T E
theorem ok_of : Packed.Ok H'.l.task := ⟨E.ch.group.sound.setup, E.ch.group.sound.task, by rw [T.t, A.task]; exact hk⟩
theorem flow_at (h : Later H' γ o) : ∃ s, (H'.l.task.plan.party H'.l.task H'.l.party).after (Frame.heardTo γ H.l.n) = .send s k := by
  obtain ⟨s, f⟩ := A.flow
  have b := h.before T E.early.2.2.2 (by rw [A.task]; exact hk)
  exact ⟨s, by rw [heardTo_congr b.replies, T.t, T.party, A.task]; exact f⟩
theorem round_of (h : Later H' γ o) : Round X role H.l.n H H' e d x common γ o ∧ State H'.l.task H'.l.party γ o role H.l.n p := by
  obtain ⟨s, f⟩ := flow_at A hk L T E h
  refine ⟨⟨rfl, L, T, E, h, goes_of_send (ok_of A hk L T E) f⟩, ?_⟩
  rw [T.t, T.party, A.task]; exact A.state γ o (h.before T E.early.2.2.2 (by rw [A.task]; exact hk))
/-- The reply as the steps read it. -/
theorem landing_eq : k (H.landingAt X x common).r (H.landingAt X x common).lst = k (H'.reply (H.l.n + 1)) (H'.reply (H.l.n + 1)).list := by
  rw [(reply_took T E.early.2.2.2).2]
  by_cases h0 : H.l.n = 0
  · obtain ⟨s, f⟩ := A.flow
    rw [h0, member_eq] at f
    obtain rfl : (fun _ _ => afterFirst t H.l.party) = k := by injection f
    rfl
  · simp only [Here.landingAt, A.quiet h0, Bool.false_eq_true, if_false]
/-- A round that passes or fails as the model does keeps the relation. -/
theorem goes_of (hn : H.l.n ≤ 15) {z} (h : ∀ y : (ℕ → Broadcast G) × PartyState G, Later H' y.1 y.2 → Passes X role (H.l.n + 2) H' y.1 y.2 z) :
    Goes X role (At role t) packed.Packed.impl.outputs H' (k (H.landingAt X x common).r (H.landingAt X x common).lst) (stepped z) := by
  have ok := ok_of A hk L T E; have n := T.n
  obtain ⟨s, f⟩ := flow_at A hk L T E (Later.self H')
  have F := flow_step ok A.bound f
  have P := h (H'.reply, H'.own) (Later.self H')
  rw [landing_eq A hk L T E]
  simp only [Passes, show H.l.n + 2 - 1 = H.l.n + 1 from rfl] at P h
  split_ifs at F P with c
  · obtain ⟨e1, k', e2, e3⟩ := F
    obtain ⟨m, em, S⟩ := P
    obtain ⟨p1, p2⟩ := sent_plain (t := H'.l.task) (γ := H'.reply) (i := H'.l.party) (n := H.l.n + 2) (by omega) (by omega)
    have h0 := E.early.2.1
    rw [e1, e2, Goes, if_neg (by rw [p1]; simp)]
    refine ⟨m, by simp [stepped, em], p1, S.1 rfl rfl, p2, not_last ok.packed h0 (by omega) (by omega) E.long _ p1, fun _ => ?_, ?_, ?_⟩
    · have := reads_back (X := X) (γ := H'.reply) E.ch.group.sound ok.packed h0 (by omega) (by omega); rwa [n] at this
    · have := echoes (γ := H'.reply) ok.packed h0 (by omega) (by omega); rwa [n] at this
    · refine ⟨T.t.trans A.task, show H'.l.n < 17 by omega, fun _ => p2, ⟨Packed.sentAt H'.l.task H'.reply H'.l.party (H.l.n + 2), ?_⟩, fun γ o y => ?_⟩
      · rw [← A.task, ← T.t]; show PartySteps.after _ (Frame.heardTo H'.reply H'.l.n) = _; rw [n]; exact e3
      · have c' : Test H'.l.task γ (H.l.n + 1) := goes_of_send ok
          (by rw [heardTo_congr (γ' := H'.reply) fun e a b => y.sent.replies e a (by omega)]; exact e3) _ le_rfl
        obtain ⟨m', em', S'⟩ := (if_pos c').mp (h (γ, o) y.sent)
        rw [← A.task, ← T.t]; show State _ H'.l.party γ o role H'.l.n z.2; rw [n]; exact S'.2
  · rw [F]; simp [Goes, stepped, P]
/-- The test on the last round ends the program. -/
theorem goes_last (hn : H.l.n = 16) {r : core.result.Result Unit Abort}
    (h : r = if Test H'.l.task H'.reply 17 then .Ok () else .Err (faultOf H'.why)) :
    Goes X role (At role t) packed.Packed.impl.outputs H' (k (H.landingAt X x common).r (H.landingAt X x common).lst)
      (match r with | .Ok _ => .Ok none | .Err a => .Err a, p) := by
  have ok := ok_of A hk L T E; have n := T.n
  obtain ⟨s, f⟩ := flow_at A hk L T E (Later.self H')
  have F := flow_step ok A.bound f
  obtain ⟨-, S⟩ := round_of A hk L T E (Later.self H')
  rw [landing_eq A hk L T E]
  rw [hn] at F S n ⊢
  split_ifs at F h with c
  · subst h
    rw [F.1, show Frame.tail H'.l.task H'.l.party H'.reply (16 + 1) = Frame.locking H'.l.task H'.l.party (ended H'.l.task H'.reply) from rfl,
      Frame.locking, Goes, if_pos rfl]
    refine ⟨rfl, by rw [fields_at E.early.2.1 n, rounds_eq ok.packed]; rfl, rfl, rfl, fun _ => n, fun z => absurd z ok.packed, ?_⟩
    refine (spec_ok _).2 fun m => ⟨if_pos m, _, fun _ _ => (Frame.require_bind Iff.rfl _).trans (if_pos m), ?_⟩
    rw [Here.images, if_neg ok.packed]; exact S.all.outputs (by omega) m
  · subst h; rw [F]; rfl
end

theorem Sends.passes {n z} (h : Sends X role n H' γ o z) (c : Test H'.l.task γ (n - 1)) : Passes X role n H' γ o (.Ok z.1, z.2) :=
  (if_pos c).mpr ⟨_, rfl, h⟩
variable (X role t)
/-- The packed program meets the steps of a packed task. -/
theorem programs (hk : t.slots ≠ 0) :
    Programs X role t packed.Packed.new (packed.Packed.step (X := X.ext)) packed.Packed.impl.outputs (At role t) := by
  refine ⟨fun c parts hc => spec_mono (new_spec hc hk) fun p S H ht h0 _ => ⟨ht, by omega, fun h => absurd h0 h, ⟨{}, by rw [h0, member_eq]; rfl⟩,
    fun γ o _ => h0 ▸ S _ γ o⟩, fun p H k A => ⟨A.task, A.bound⟩, fun p H k e d x common H' A L T E => ?_⟩
  have hr : e.ch.round.val = H.l.n + 2 := by have := E.ch.round; have := E.early.1; have := T.n; omega
  have hb := A.bound
  have sends {m : Result (Message × packed.Packed)} (hn : H.l.n ≤ 15)
      (h : ∀ γ o, Round X role H.l.n H H' e d x common γ o → State H'.l.task H'.l.party γ o role H.l.n p →
        Test H'.l.task γ (H.l.n + 1) ∧ m ⦃ Sends X role (H.l.n + 2) H' γ o ⦄) :
      (do let (q, s) ← m; ok ((.Ok (some q) : core.result.Result (Option Message) Abort), s)) ⦃ Goes X role (At role t) packed.Packed.impl.outputs H'
        (k (H.landingAt X x common).r (H.landingAt X x common).lst) ⦄ := by
    refine spec_bind (spec_all (A := fun y : (ℕ → Broadcast G) × PartyState G => Later H' y.1 y.2) (a₀ := (H'.reply, H'.own)) (Later.self H')
      (P := fun y z => Passes X role (H.l.n + 2) H' y.1 y.2 (.Ok z.1, z.2)) fun y hy => ?_) fun ⟨q, s⟩ hz => (spec_ok _).2 (goes_of A hk L T E hn (z := (.Ok q, s)) hz)
    obtain ⟨R, S⟩ := round_of A hk L T E hy
    exact spec_mono (h _ _ R S).2 fun z hz => hz.passes (h _ _ R S).1
  have passes {m : Result (core.result.Result Message Abort × packed.Packed)} (hn : H.l.n ≤ 15)
      (h : ∀ γ o, Round X role H.l.n H H' e d x common γ o → State H'.l.task H'.l.party γ o role H.l.n p → m ⦃ Passes X role (H.l.n + 2) H' γ o ⦄) :
      m ⦃ z => Goes X role (At role t) packed.Packed.impl.outputs H' (k (H.landingAt X x common).r (H.landingAt X x common).lst) (stepped z) ⦄ :=
    spec_mono (spec_all (A := fun y : (ℕ → Broadcast G) × PartyState G => Later H' y.1 y.2) (a₀ := (H'.reply, H'.own)) (Later.self H')
      (P := fun y z => Passes X role (H.l.n + 2) H' y.1 y.2 z) fun y hy => h _ _ (round_of A hk L T E hy).1 (round_of A hk L T E hy).2)
      fun z hz => goes_of A hk L T E hn hz
  have D : suite.D.val = 8 := by unfold suite.D; rfl
  unfold packed.Packed.step
  split
  · next c =>
    refine sends (by omega) fun γ o R S => ?_
    obtain h : H.l.n = 0 := by omega
    rw [h] at R S ⊢; exact ⟨test_other (by omega), deal_round R S⟩
  · next c =>
    refine sends (by omega) fun γ o R S => ?_
    obtain h : H.l.n = 1 := by omega
    rw [h] at R S ⊢; exact ⟨test_other (by omega), third_round R S⟩
  · next c =>
    refine sends (by omega) fun γ o R S => ?_
    obtain h : H.l.n = 2 := by omega
    have n := T.n
    rw [h] at R S ⊢
    exact ⟨by rw [test_three, R.later.replies 3 (by omega) (by omega)]; exact (E.audit (by omega)).1.card, fourth_round R S⟩
  · next c =>
    refine spec_bind (passes (by omega) fun γ o R S => ?_) fun ⟨r, s⟩ hz => by cases r <;> simpa [stepped, ok_branch, err_branch, err_back] using hz
    obtain h : H.l.n = 10 := by omega
    rw [h] at R S ⊢; exact keep_round R S
  · next c =>
    refine spec_bind (passes (by omega) fun γ o R S => ?_) fun ⟨r, s⟩ hz => by cases r <;> simpa [stepped, ok_branch, err_branch, err_back] using hz
    obtain h : H.l.n = 11 := by omega
    rw [h] at R S ⊢; exact join_round R S
  · next c =>
    step as ⟨a, ha⟩; step as ⟨b, hb⟩
    refine sends (by omega) fun γ o R S => ?_
    obtain h : H.l.n = 12 := by omega
    rw [h] at R S ⊢; exact ⟨test_other (by omega), coin_round R S a b (by omega) (by omega)⟩
  · next c =>
    refine spec_bind (passes (by omega) fun γ o R S => ?_) fun ⟨r, s⟩ hz => by cases r <;> simpa [stepped, ok_branch, err_branch, err_back] using hz
    obtain h : H.l.n = 13 := by omega
    rw [h] at R S ⊢; exact fold_round R S
  · next c =>
    have lay := (round_of A hk L T E (Later.self H')).2.all.layout
    have k1 := (Plan.k_le _ lay.facts.products.1 lay.facts.products.2).2.1
    have pc := congrArg (·[0]?) lay.pieces
    step as ⟨a, ha⟩
    have ea : a.val = (plan H'.l.task).k1 := by rw [nats_at (by simp)] at pc; rw [ha]; simpa using pc
    step as ⟨a1, h1⟩; step as ⟨a2, h2⟩; step as ⟨a3, h3⟩; step as ⟨a4, h4⟩
    refine sends (by omega) fun γ o R S => ?_
    obtain h : H.l.n = 14 := by omega
    rw [h] at R S ⊢; exact ⟨test_other (by omega), coin_round' R S a3 a4 (by rw [h3, h2, h1, ea, D]; ring) (by omega)⟩
  · next c =>
    refine spec_bind (passes (by omega) fun γ o R S => ?_) fun ⟨r, s⟩ hz => by cases r <;> simpa [stepped, ok_branch, err_branch, err_back] using hz
    obtain h : H.l.n = 15 := by omega
    rw [h] at R S ⊢; exact last_round R S
  · next c2 c3 c4 c12 c13 c14 c15 c16 c17 =>
    rw [hr] at c2 c3 c4 c12 c13 c14 c15 c16 c17
    have h5 : 5 ≤ e.ch.round.val := by scalar_tac
    rw [if_pos (by scalar_tac)]
    split
    · exact sends (by scalar_tac) fun γ o R S => ⟨test_other (by scalar_tac), program_round (by omega) (by scalar_tac) R S⟩
    · obtain h : H.l.n = 16 := by scalar_tac
      obtain ⟨R, S⟩ := round_of A hk L T E (Later.self H')
      rw [h] at R S
      refine spec_bind (test_round R S) fun r hz => ?_
      have := goes_last A hk L T E h hz
      cases r <;> simpa [ok_branch, err_branch, err_back] using this
end Refine.Helped.Packed
