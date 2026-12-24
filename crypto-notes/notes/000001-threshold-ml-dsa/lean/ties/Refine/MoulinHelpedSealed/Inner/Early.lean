import Refine.MoulinHelpedSealed.Inner.First
import Refine.MoulinHelpedSealed.Inner.Land
open Common MoulinMajority MoulinHelped
/-! # A round before the commit point -/
noncomputable section
namespace Refine.Helped.Shut
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Prep
variable {G : Setup} {X : Tables} {H H' : Here G} {x : Cut G} {key : KeyInfo} {share : Vals} {s s1 : prepare.Prepare prepare.Either}
  {CA : engine.Engine → Here G → ℕ → CheckRest G → Prop}

theorem Core.bare (h : Core X .live key share s) : Core X .live key share (bare s) := ⟨h.key, h.share, h.draw⟩
theorem message_late (h0 : H.l.n ≠ 0) (h1 : H.l.n ≠ 1) (b) : shutMessage X H b = sentAt X .live H b := by rw [shutMessage, if_neg h0, if_neg h1]; rfl
/-- What follows the step of the program. -/
theorem early_rest (hC : Checks X .live CA) (c1 : Core X .live key share s1) (st : s1.stage = .Ended) (he : EarlyIs X .live (bareEarly s1.early) H')
    (hb : IsBatch H'.l.task key) (n0 : H'.l.n ≠ 0) (hp : H'.l.parts = []) (sd : H'.l.n = 1 → Seeded X key share s1 H') {v f r1 p1}
    (g : Goes X .live (fun p H k => Runs CA H'.l.task p (rehash H v) k) (either X).outputs H' f (r1, p1)) :
    (do let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          match val1 with
          | none => do
            let o ← (either X).outputs p1
            let (s2, self2) ← prepare.Prepare.commit (X := X.ext) (either X) s1 o
            ok (core.result.Result.Ok s2, self2)
          | some message => do
            let (v, self2) ← prepare.Prepare.send (X := X.ext) (either X) { s1 with stage := .Early p1 } message
            ok (core.result.Result.Ok (moulin_majority.Step.Send v), self2)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (moulin_majority.Step (Option sign.Batch)) (core.convert.FromSame Abort) residual
          ok (r2, s1) : Result Turned) ⦃ EarlyGoes X key share H' f ⦄ := by
  have rd : s1.early.ch.round.val = H'.l.n + 1 := Plain.round_at (e := bareEarly s1.early) he
  cases f with
  | done => exact g.elim
  | ask y => exact y.elim
  | fail =>
    obtain rfl : r1 = _ := g
    simp only [try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, st⟩
  | send m k' =>
    unfold Goes at g
    dsimp only at g
    by_cases lk : (m.step matches .commit) = true
    · obtain ⟨e, f1, f2, f3, f4, f5, f6⟩ := (if_pos lk).mp g
      obtain rfl : r1 = _ := e
      have nl : H'.l.n = lockAt H'.l.task := by
        unfold lockAt; split
        · next z => exact f5 z
        · next z => exact f4 z
      have n1 : H'.l.n ≠ 1 := by unfold lockAt at nl; split at nl <;> omega
      have sn : (H'.sent' m).l.n = H'.l.n := rfl
      simp only [try_ok, bind_tc_ok]
      refine spec_bind f6 fun out ho => spec_bind (transfer (commit_bare (E := X.ext) _ s1 out)
        (commit_spec (s := bare s1) he hb n0 lk f1 f2 (fun c => (ho c).1) out)) fun ⟨z, s2⟩ ⟨u1, u2, u3, u4, v, u5, u6⟩ =>
        (spec_ok _).2 ⟨v, by rw [message_late (sn ▸ n0) (sn ▸ n1)]; exact u5, (if_pos lk).mpr ⟨f1, ⟨f2, f3, nl, fun c => (ho c).1⟩, ?_⟩⟩
      by_cases c : H'.l.party ∈ H'.l.task.holders
      · obtain ⟨v1, v2, v3, v4, v5⟩ := (if_neg fun a => a.2 c).mp u6
        rw [if_neg (not_not.2 c)]
        refine ⟨congrArg _ v1, (ho c).2.imp fun κ ⟨a, b⟩ => ⟨a, (Core.bare c1).same u1, hb, ⟨nl, he.early.1, he.early.2.1, he.early.2.2.2⟩, ?_, c, v3, v4, v5,
          f2, he.keyed, u4 ▸ he.params, he.named n0, hp ▸ rfl, out, v2, b⟩⟩
        obtain ⟨_, _, _, _, step, _, _⟩ := m
        cases step <;> simp at lk
        exact f1
      · obtain ⟨v1, v2⟩ := (if_pos ⟨nofun, c⟩).mp u6
        rw [if_pos c]
        exact ⟨congrArg _ v1, v2.trans st⟩
    · obtain ⟨m', e, f1, f2, f3, f4, f5, f6, f7⟩ := (if_neg lk).mp g
      obtain rfl : r1 = _ := e
      obtain ⟨a1, a2, a3, -⟩ := Plain.sent_l H' f1
      have nb : H'.l.n < lockAt H'.l.task := a3 ▸ f7.bound.2
      have pp : (H'.sent' m).l.parts = [] := hp
      simp only [try_ok, bind_tc_ok]
      by_cases n1 : H'.l.n = 1
      · refine spec_bind (send_second ((sd n1).stage (.Early p1)) hb n1 f1 f2 f3 (f5 rfl) f6) fun ⟨w, s2⟩ ⟨u1, u2, s', u3, u4, u5⟩ =>
          (spec_ok _).2 ⟨w, u1, (if_neg lk).mpr ⟨rfl, ⟨f1, f3⟩, sized_sent he hb n0 nb f1, f4, a3 ▸ n0, pp, s', CA, p1, v, ?_, u4, u5, hC, u2, a1 ▸ f7⟩⟩
        rw [a1, a3, n1]; exact u3
      · refine spec_bind (transfer (early_send_bare (E := X.ext) _ { s1 with stage := .Early p1 } m' (by
            intro e; apply n1; have := congrArg (·.val) e; simp only at this; rw [rd] at this; simpa using this))
          (send_spec (s := bare { s1 with stage := .Early p1 }) he hb n0 nb f1 f2 f3 f5 f6)) fun ⟨w, s2⟩ ⟨u1, u2, u3, _, u5⟩ =>
          (spec_ok _).2 ⟨w, by rw [message_late (a3 ▸ n0) (a3 ▸ n1)]; exact u1, (if_neg lk).mpr ⟨rfl, ⟨f1, f3⟩, sized_sent he hb n0 nb f1, f4, a3 ▸ n0, pp,
            s2, CA, p1, v, (if_neg (a3 ▸ n1)).mpr rfl,
            Core.same (s := bare { s1 with stage := .Early p1 }) ⟨c1.key, c1.share, c1.draw⟩ u2, u5, hC, u3, a1 ▸ f7⟩⟩
/-- What a step on the reply y gives at the place. -/
def Turns (X : Tables) (key : KeyInfo) (share : Vals) (s : prepare.Prepare prepare.Either) (H : Here G) (pl : Place G) (y : Slice U8) (r : Turned) : Prop :=
  match H.testAt X (unframe (bytes y.val)).1 (unframe (bytes y.val)).2 with
  | .error (a, w) => r.2.stage = .Ended ∧ ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
  | .ok x => Goes' X key share H x (unframe (bytes y.val)).1 (bytes s.early.ch.tail.val) r pl
theorem first_step {secret} (h : Opening X key share s H secret) (ht : s.early.ch.tail.val ≠ []) (y : Slice U8) :
    prepare.Prepare.step (X := X.ext) (either X) s y ⦃ Turns X key share s H (.first secret) y ⦄ := by
  obtain ⟨CA, p, hC, hs, ha⟩ := h.program
  unfold prepare.Prepare.step Turns
  simp only [hs, core.mem.replace, Std.uncurry_apply_pair]
  refine spec_bind (land_first h ht y) fun ⟨r, s1⟩ ⟨st, q⟩ => ?_
  dsimp only at st q
  generalize unframe (bytes y.val) = w at q ⊢
  cases u : H.testAt X w.1 w.2 with
  | error a =>
    obtain ⟨a, v⟩ := a
    simp only [u] at q ⊢
    obtain ⟨b, rfl, q⟩ := q
    simp only [Std.uncurry_apply_pair, try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨st, b, rfl, q⟩
  | ok x =>
    simp only [u] at q ⊢
    obtain ⟨⟨d, rfl⟩, sd⟩ := q
    obtain ⟨j, S, K, parts, nonce, keys, eH, -⟩ := h.model
    have T := took_afterAt X H idle x w.1
    have et : (shutAfter X H secret x w.1 (bytes s.early.ch.tail.val)).l.task = H.l.task := T.t
    have ep : (shutAfter X H secret x w.1 (bytes s.early.ch.tail.val)).l.party = H.l.party := T.party
    have en : (shutAfter X H secret x w.1 (bytes s.early.ch.tail.val)).l.n = 1 := T.n.trans (by rw [eH]; rfl)
    have hb : IsBatch H.l.task key := ⟨S, K, by rw [eH]; rfl⟩
    have hp : (shutAfter X H secret x w.1 (bytes s.early.ch.tail.val)).l.parts = [] := rfl
    simp only [Goes']
    rw [← et, ← ep]
    rw [← et] at ha hb
    generalize shutAfter X H secret x w.1 (bytes s.early.ch.tail.val) = H' at *
    simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
    have fr := step_frame (E := X.ext) p s1.early d s1.early.ch.view
    refine spec_bind (Pₘ := Goes X .live (Runs CA H'.l.task) (either X).outputs H' (afterFirst H'.l.task H'.l.party))
      (by show prepare.Either.Insts.Moulin_majorityPrepareProgram.step (X := X.ext) p s1.early d ⦃ _ ⦄; rw [fr]; exact runs_first hb ha sd.early en) fun ⟨r1, p1⟩ g => ?_
    exact early_rest (v := H'.l.digest) hC sd.core st sd.early hb (by omega) hp (fun _ => sd) (Goes.rehash H'.l.digest g)
theorem early_step {k} (h : InnerAt X key share s H (.early k)) (ht : s.early.ch.tail.val ≠ []) (y : Slice U8) :
    prepare.Prepare.step (X := X.ext) (either X) s y ⦃ Turns X key share s H (.early k) y ⦄ := by
  obtain ⟨n0, hp, s', CA, p, v, hl, hc, hw, hC, hs, ha⟩ := h
  obtain ⟨fs, es, e'⟩ := hl.shape
  have hc0 : Core X .live key share s := by subst e'; exact ⟨hc.key, hc.share, hc.draw⟩
  have hl' : Less H.l.task H.l.n { s with stage := .Ended } { s' with stage := .Ended } := by
    unfold Less at hl ⊢
    split_ifs at hl ⊢
    · obtain ⟨f, e, fs, es, a1, a2, a3, a4, a5, rfl⟩ := hl; exact ⟨f, e, fs, es, a1, a2, a3, a4, a5, rfl⟩
    · rw [hl]
  unfold prepare.Prepare.step Turns
  simp only [hs, core.mem.replace, Std.uncurry_apply_pair]
  refine spec_bind (land_shut hl' hw n0 hp hc0.draw ht y) fun ⟨r, s1⟩ ⟨q1, q⟩ => ?_
  dsimp only at q1 q
  have st : s1.stage = .Ended := by rw [q1]
  have c1 : Core X .live key share s1 := hc0.same (by rw [q1]; exact ⟨rfl, rfl, rfl, rfl⟩)
  generalize unframe (bytes y.val) = w at q ⊢
  cases u : H.testAt X w.1 w.2 with
  | error a =>
    obtain ⟨a, v⟩ := a
    simp only [u] at q ⊢
    obtain ⟨b, rfl, q⟩ := q
    simp only [Std.uncurry_apply_pair, try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨st, b, rfl, q⟩
  | ok x =>
    simp only [u] at q ⊢
    simp only [Goes']
    by_cases sp : H.SpentAt X x
    · rw [if_pos sp] at q; subst q
      simp only [Std.uncurry_apply_pair, try_err, residual_eq, bind_tc_ok]
      exact (spec_ok _).2 ((if_pos sp).mpr ⟨rfl, st⟩)
    rw [if_neg sp] at q
    obtain ⟨d, d0, rfl, hd, nr, he⟩ := q
    simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok, if_neg sp]
    obtain ⟨f1, -, f3, -, -, -, -, -, f9⟩ := shut_facts (X := X) (secret := []) (x := x) (common := w.1) (tail := bytes s.early.ch.tail.val) n0
    have es := shut_eq (X := X) (secret := []) (x := x) (common := w.1) (tail := bytes s.early.ch.tail.val) n0 hp v
    have T := took_afterAt X (rehash H v) idle x w.1
    generalize shutAfter X H [] x w.1 (bytes s.early.ch.tail.val) = H' at *
    generalize (rehash H v).afterAt X idle x w.1 = H₀ at *
    obtain ⟨a, ea⟩ : ∃ a : Array U8 64#usize, bytes a.val = H₀.l.digest := by rw [T.link]; exact hashed_array _ _
    have e0 : EarlyIs X .live { bareEarly s1.early with ch := { bareCh s1.early.ch with view := a } } H₀ := by
      have b : rehash H' H₀.l.digest = H₀ := by rw [es]; rfl
      have : EarlyIs X .live { bareEarly s1.early with ch := { bareCh s1.early.ch with view := a } } (rehash H' H₀.l.digest) :=
        ⟨EarlyBut.rehash he.toEarlyBut _, ChannelIs.rehash he.ch ea⟩
      rwa [b] at this
    have fr : prepare.Either.Insts.Moulin_majorityPrepareProgram.step (X := X.ext) p s1.early d = (either X).step p { bareEarly s1.early with ch := { bareCh s1.early.ch with view := a } } d0 := by
      refine (step_frame (E := X.ext) p s1.early d a).trans ?_
      unfold Near at nr; split at nr
      · next n1 =>
        have r3 : s1.early.ch.round = 3#usize := UScalar.eq_of_val_eq ((Plain.round_at (e := bareEarly s1.early) he).trans (by rw [f3, n1]; rfl))
        obtain ⟨q, rfl, z, -⟩ | ⟨q, rfl, -⟩ := ha
        · exact third_frame nr r3 (third_count (p := .Plain q) hd hw.batch n1 hw.early.2.1 fun _ => z)
        · exact third_frame nr r3 (third_count (p := .Packed q) hd hw.batch n1 hw.early.2.1 nofun)
      · rw [nr]
    rw [fr]
    refine spec_bind (runs_step hC hw.ch.group.sound hw.batch ha (LandedIs.rehash hd v) T e0) fun ⟨r1, p1⟩ g => ?_
    have g' := Goes.rehash H'.l.digest g
    rw [show rehash H₀ H'.l.digest = H' by rw [es]; rfl, ← f1] at g'
    exact early_rest hC c1 st he (f1 ▸ hw.batch) (by omega) f9 (fun c => by omega) g'
end Refine.Helped.Shut
