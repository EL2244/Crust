import Refine.GlazeLevers.Proof.Late.Base
/-! # The act that takes block and group -/
noncomputable section
namespace Refine.GlazeLevers.Late
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store check_eq
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Late
open Common (Bytes)
open Glaze (F Four Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs two)
open GlazeJoined (Words Fours Digest Key cut packF unpackF keyOf setting Setting)
open GlazeJoined.Sign (rb slice_range slice_from slice_to vec_range vec_full array_to vec_at vec_mut vec_at' at_map HEAD_val LINK_val le_two two_at four_list four_val
  mapM_snoc mapM_none branch_ok branch_err gd kd zd zn)
open glaze_proof.field (Fp)
open _root_.Refine.GlazeLevers.Sign
open GlazeLasting.Sign (View Asked Taken Run Premises orElse after keep readCall)
open glaze_lasting.error (Abort)
open _root_.Refine.GlazeLasting.Relation (Short)
open GlazeSamples.Score (input InputOk)
open Strings (front)
open MoulinUnaided.Wire (Holding)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

theorem block_lt {P : Pool} {msg b} (h : P.block msg = .ok b) : b < P.state.length := by
  unfold Pool.block at h
  by_cases c : 12 ≤ msg.length
  · rw [need_pos c, ok_bind] at h
    dsimp only at h
    by_cases d : msg.take 8 = P.run.sid.take 8 ∧ number ((msg.drop 8).take 4) < P.state.length
    · rw [need_pos d, ok_bind] at h; cases h; exact d.2
    · rw [need_neg d] at h; cases h
  · rw [need_neg c] at h; cases h

structure TakenIs (Γ : Setting) (L : Layout) (t : sign.steps.Taken) (T : Taken) : Prop where
  (committed : CommittedIs Γ False t.committed T.drawn T.seed) (bound : boundOf t.bound = T.bd) (scored : ScoredIs Γ t.scored T.sc)
  (asked : askedOf t.asked = T.asked) (inside : T.asked.k < Γ.per ∧ T.asked.group < L.groups)
  (sized : t.asked.sum.val.length < 2 ^ 32 ∧ t.asked.seeds.val.length = 32 * Γ.signers ∧ t.asked.scores.val.length = Γ.signers ∧ Words t.asked.scores.val)
  (coins : text t.seed.val = T.coins ∧ t.seed.val.length = 32)

variable [Ext] [Early.Laws]
theorem on_block {Γ κ p P} (h : PoolIs Γ κ p P) {β δ : Type} {msg : Slice U8} {k : core.result.Result Usize Abort → Result β} {t : Option δ} {Q : β → δ → Prop}
    (bad : ∀ e, P.block (bytes msg.val) = .error e → Runs (k (.Err e)) t Q)
    (good : ∀ b : Usize, P.block (bytes msg.val) = .ok b.val → b.val < P.state.length → Runs (k (.Ok b)) t Q) :
    Runs (sign.steps.Pool.block p msg >>= k) t Q := by
  refine rb (Early.Laws.block msg h) fun r hr => ?_
  cases r with
  | Ok b => exact good b hr.symm (block_lt hr.symm)
  | Err e => exact bad e hr.symm

theorem take_spec [Strings.Laws] [Pool.Starts] (w64 : Words64) {g A Φ K p P} (E : Premises g A Φ K) (h : PoolIs (setting g A Φ) (keyOf g A K) p P)
    (msg u : Slice U8) (hm : msg.length < 2 ^ 32) (hu : u.length < 2 ^ 32) :
    Runs (sign.steps.Pool.take p g K msg u) (some (P.take cshake (setting g A Φ) (keyOf g A K) (bytes msg.val) (bytes u.val))) fun r y => match y with
      | .error e => r = (.Err e, p)
      | .ok (b, T, Q) => ∃ c t, r.1 = .Ok (c, t) ∧ c.val = b ∧ TakenIs (setting g A Φ) P.run.ask.L t T ∧ PoolIs (setting g A Φ) (keyOf g A K) r.2 Q ∧
          Q.run = P.run ∧ b < Q.state.length ∧ P.run.ready[b]! ≠ none := by
  have no (e) : Runs (ok ((.Err e : core.result.Result (Usize × sign.steps.Taken) Abort), p)) (some (.error e : Except Abort (ℕ × Taken × Pool))) fun r y => match y with
      | .error e => r = (.Err e, p)
      | .ok (b, T, Q) => ∃ c t, r.1 = .Ok (c, t) ∧ c.val = b ∧ TakenIs (setting g A Φ) P.run.ask.L t T ∧ PoolIs (setting g A Φ) (keyOf g A K) r.2 Q ∧
          Q.run = P.run ∧ b < Q.state.length ∧ P.run.ready[b]! ≠ none := Glaze.Runs.ok rfl
  unfold sign.steps.Pool.take Pool.take
  refine rb (GlazeJoined.blank_spec u) fun c hc => ?_
  rw [check_eq]
  cases c with
  | true =>
    rw [need_neg fun x => by simpa using hc.2 x]
    simp only [not_true, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual, error_bind]; exact no _
  | false =>
  rw [need_pos (hc.1 rfl)]
  simp only [Bool.false_eq_true, not_false_eq_true, decide_true, if_true, bind_tc_ok, branch_ok, ok_bind]
  refine on_block h (fun e he => ?_) fun b he hb => ?_
  · simp only [he, branch_err, residual, bind_tc_ok, error_bind]; exact no _
  simp only [he, branch_ok, bind_tc_ok, ok_bind]
  refine rb (read_call_spec w64 E.1 (Strings.Laws.depth _ (by have := E.1.sizes.per; omega)) msg hm) fun o ⟨eo, ho⟩ => ?_
  rw [← eo]
  cases o with
  | none => simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual, Option.map_none, else_none, error_bind]; exact no _
  | some x =>
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.map_some, else_some, ok_bind, gd]
  have hb' := (state_lt h).1.1 hb
  have lr : b.val < p.run.ready.val.length := by rw [h.run.1.ready.length_eq, h.run.2.blocks.2.2.2]; exact (state_lt h).2.1 hb
  have hr : p.run.ready.val[b.val].isSome = P.run.ready[b.val]!.isSome := by
    have := List.Forall₂.get h.run.1.ready lr (h.run.1.ready.length_eq ▸ lr)
    rw [getElem!_pos P.run.ready _ (h.run.1.ready.length_eq ▸ lr)]
    simp only [List.get_eq_getElem] at this
    generalize p.run.ready.val[b.val] = u, P.run.ready[b.val]'_ = v at this
    cases this <;> rfl
  refine rb (P := fun f => f = true ↔ P.called[x.group.val]? = some false) ?_ fun free e1 => ?_
  · rw [← h.called.1]
    split
    · refine spec_bind (vec_at _ _ (by scalar_tac)) fun y ey => (spec_ok _).2 ?_
      rw [List.getElem?_eq_getElem (by scalar_tac), ← ey]; cases y <;> simp
    · rw [spec_ok, List.getElem?_eq_none (by scalar_tac)]; simp
  refine rb (vec_at _ b lr) fun o eo => ?_
  refine rb (P := fun f => f = true ↔ P.run.ready[b.val]!.isSome ∧ x.k.val < (setting g A Φ).per) ?_ fun ready e2 => ?_
  · rw [← hr, ← eo, show core.option.Option.is_some o = o.isSome from rfl]
    split
    · rename_i c; simp only [spec_ok, c, true_and, decide_eq_true_eq, GlazeJoined.Sign.per_eq]; scalar_tac
    · rename_i c; simp [c]
  have gx := h.state b.val hb'
  cases ready with
  | false =>
    rw [need_neg fun c => by simpa using e2.2 ⟨c.1, c.2.1⟩]
    simp only [Bool.false_eq_true, if_false, bind_tc_ok, check_eq, branch_err, residual, error_bind]; exact no _
  | true =>
  cases free with
  | false =>
    rw [need_neg fun c => by simpa using e1.2 c.2.2]
    simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok, check_eq, branch_err, residual, error_bind]; exact no _
  | true =>
  obtain ⟨k1, k2⟩ := e2.1 rfl
  have k3 := e1.1 rfl
  rw [need_pos ⟨k1, k2, k3⟩, ok_bind]
  simp only [if_true, bind_assoc]
  refine rb (vec_at _ b hb') fun y ey => ?_
  rw [← ey] at gx
  have rcd : P.run.ready[b.val]! ≠ none := Option.isSome_iff_ne_none.1 k1
  have lg : x.group.val < P.called.length := (List.getElem?_eq_some_iff.1 k3).1
  generalize P.state[b.val]! = Y at gx
  cases y <;> cases Y <;> try exact gx.elim
  all_goals simp only [bind_tc_ok, check_eq, Bool.false_eq_true, if_false, if_true, branch_err, branch_ok, residual]
  all_goals try exact no _
  rename_i c bd sc D S B Z
  refine rb (vec_mut _ x.group (by rw [h.called.1]; exact lg)) ?_
  rintro ⟨_, back⟩ ⟨-, hv⟩
  refine rb (vec_mut _ b hb') ?_
  rintro ⟨y, back'⟩ ⟨e3, hv'⟩
  rw [← ey] at e3; subst e3
  simp only [uncurry_apply_pair, core.mem.replace, lift, bind_tc_ok, kd, pool.Run.sid]
  refine rb (ctx_spec _ K.id b) fun ctx ec => rb (Early.Laws.hedged sign.PROVE b.val _ msg u E h (by rw [to_slice_val, ec, (names h).1]; rfl) (by simp) hm hu) fun z ⟨ez, lz⟩ => ?_
  rw [show sign.PROVE.val = 4 by simp [sign.PROVE]] at ez
  have G := put h _ _ .Spent .spent (hv' _) trivial (tossed_of h.run.2 rcd) nofun
  refine Glaze.Runs.ok ⟨b, _, rfl, rfl, ⟨gx.1, gx.2.1, gx.2.2, rfl, ⟨k2, h.called.2 ▸ lg⟩, ho _ rfl, ez, lz⟩,
    { G with called := ⟨by rw [hv, h.called.1]; rfl, by simpa [Pool.put] using h.called.2⟩ }, rfl, by simpa [Pool.put] using hb, rcd⟩

end Refine.GlazeLevers.Late
