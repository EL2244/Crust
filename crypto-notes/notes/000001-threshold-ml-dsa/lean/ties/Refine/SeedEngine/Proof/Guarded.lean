import Refine.SeedEngine.Proof.Draw.Serves
import Refine.SeedEngine.Proof.Program.Slots
import Refine.SeedEngine.Proof.Relay.Base
import Refine.SeedEngine.Statement.Guarded
/-! # Two tests on all keys and programs -/
noncomputable section
namespace Refine.SeedEngine.Batch.Guarded
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Build.Code

theorem split_ok {α β} {a : Result α} {f : α → Result β} {y} (h : (a >>= f) = ok y) : ∃ x, a = ok x ∧ f x = ok y := by
  induction a using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | div => simp at h
  | vis => simp at h
theorem passed {T} (res) (x : T) (h : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) res = ok (.Ok x)) : False := by
  rcases res with z | e
  · exact nomatch z
  · rw [Take.passed_on] at h; simp at h
/-- A loop that returns keeps I, and its value meets post. -/
theorem loop_keeps {α β : Type} (body : α → Result (ControlFlow α β)) (I : α → Prop) (post : β → Prop)
    (hs : ∀ s, I s → ∀ r, body s = ok r → match r with | .cont s' => I s' | .done y => post y) (s : α) (h0 : I s) (y : β)
    (e : loop body s = ok y) : post y := by
  have : ∀ s, I s ∧ Std.loop body s = ok y → dspec (Std.loop body s) post := by
    refine loop.fixpoint_induct body (fun L => ∀ s, I s ∧ Std.loop body s = ok y → dspec (L s) post)
      (Lean.Order.admissible_pi_apply (fun s x => I s ∧ Std.loop body s = ok y → dspec x post) fun s =>
        Lean.Order.admissible_pi _ fun _ => dspec_admissible _) fun L ih s ⟨hs', e⟩ => ?_
    rw [loop.eq_def] at e
    beta_reduce
    induction c : body s using Result.cases with
    | ret r =>
      rw [c, bind_ok] at e
      have := hs s hs' r c
      rw [bind_ok]
      cases r with
      | cont x => exact ih x ⟨this, e⟩
      | done x => exact .ret this
    | div => simp [c] at e
    | vis => simp [c] at e
  have := this s ⟨h0, e⟩
  rwa [e, dspec_ok] at this

theorem is_firm {P : Plan} (c : P.firm ≠ none) : firm.Plan.is_firm P = ok true := by
  simp [firm.Plan.is_firm, core.option.Option.is_some, Option.isSome_iff_ne_none, c]
theorem open_plain [seed_engine.Ext] {k id names P x} (h : run.after.Run.open k id names P = ok (.Ok x)) : P.firm = none := by
  by_contra c
  simp [run.after.Run.open, is_firm c] at h
theorem start_plain [seed_engine.Ext] {k s q held P x} (h : run.Run.start k s q held P = ok (.Ok x)) : P.firm = none := by
  by_contra c
  unfold run.Run.start run.Run.begin at h
  rw [is_firm c] at h
  obtain ⟨i, -, h⟩ := split_ok h
  obtain ⟨b, -, h⟩ := split_ok h
  split at h <;>
  · obtain ⟨r, -, h⟩ := split_ok h
    obtain ⟨cf, -, h⟩ := split_ok h
    split at h
    · obtain ⟨_, -, h⟩ := split_ok h
      obtain ⟨b1, e1, h⟩ := split_ok h
      obtain rfl : b1 = false := by split at e1 <;> simpa using e1.symm
      simp only [Bool.false_eq_true, if_false, bind_tc_ok] at h
      split at h
      · simp at h
      obtain ⟨_, -, h⟩ := split_ok h
      split at h <;> simp at h
    · exact passed _ _ h

theorem onlyServed_holds : OnlyServed := by
  intro X k P
  have no (c : ¬ Served P k) :
      decide (GuardedAs P k ∧ P.terms = k.terms ∧ (P.covered = true ↔ k.tag.digest.val ≠ []) ∧ k.tag.signers.val = 0) = false :=
    decide_eq_false fun a => c ⟨a.2.1, a.2.2.1, a.2.2.2, a.1⟩
  refine ⟨fun s q held x h => ⟨?_, start_plain h⟩, fun id names x h => ⟨?_, open_plain h⟩, fun id x h => ?_⟩ <;> by_contra c
  · unfold run.Run.start run.Run.begin at h
    rw [serves_eq, no c] at h
    obtain ⟨i, -, h⟩ := split_ok h
    obtain ⟨b, -, h⟩ := split_ok h
    split at h <;>
    · obtain ⟨r, -, h⟩ := split_ok h
      obtain ⟨cf, -, h⟩ := split_ok h
      split at h
      · obtain ⟨_, -, h⟩ := split_ok h
        obtain ⟨_, -, h⟩ := split_ok h
        obtain ⟨_, -, h⟩ := split_ok h
        split at h <;> simp at h
      · exact passed _ _ h
  · unfold run.after.Run.open run.after.Run.opened at h
    rw [serves_eq, no c] at h
    obtain ⟨b, -, h⟩ := split_ok h
    split at h
    · simp at h
    obtain ⟨i, -, h⟩ := split_ok h
    obtain ⟨b, -, h⟩ := split_ok h
    obtain ⟨b, -, h⟩ := split_ok h
    obtain ⟨b, -, h⟩ := split_ok h
    split at h
    · simp at h
    · split at h <;> simp at h
  · unfold draw.outside at h
    rw [serves_eq, no c] at h
    obtain ⟨⟨a, b⟩, -, h⟩ := split_ok h
    simp [massert] at h

/-- The fields that the test reads. -/
def Same (c d : Program) : Prop := d.plan.terms = c.plan.terms ∧ d.plan.parties = c.plan.parties ∧ d.plan.ties = c.plan.ties ∧
  d.follows = c.follows ∧ d.hides = c.hides ∧ (d.plan.firm = none ↔ c.plan.firm = none)
theorem first_same {c d it} (h : Program.finish_loop0 it c = ok d) : Same c d := by
  unfold Program.finish_loop0 at h
  refine loop_keeps _ (fun s => Same c s.2) (Same c) ?_ _ ⟨rfl, rfl, rfl, rfl, rfl, .rfl⟩ d h
  rintro ⟨i, x⟩ hx r e
  simp only [Program.finish_loop0.body] at e
  obtain ⟨⟨o, i'⟩, -, e⟩ := split_ok e
  cases o with
  | none => cases (by simpa using e : ControlFlow.done x = r); exact hx
  | some m =>
    obtain ⟨_, -, e⟩ := split_ok e
    obtain ⟨⟨_, _⟩, -, e⟩ := split_ok e
    obtain ⟨_, -, e⟩ := split_ok e
    obtain ⟨y, hy, e⟩ := split_ok e
    rw [need_eq] at hy
    cases (by simpa using hy : Build.need _ _ = y)
    cases (by simpa using e : ControlFlow.cont (i', _) = r)
    exact hx
theorem unmixed_same {c d} (h : Program.unmixed c = ok d) : Same c d := by
  unfold Program.unmixed at h
  obtain ⟨_, -, h⟩ := split_ok h
  obtain ⟨_, -, h⟩ := split_ok h
  obtain ⟨⟨x, _⟩, hx, h⟩ := split_ok h
  have s : Same c x := by
    split at hx
    · rw [(widens_eq _).choose_spec, bind_tc_ok, uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hx
      exact hx.1 ▸ ⟨rfl, rfl, rfl, rfl, rfl, Option.map_eq_none_iff⟩
    · rw [ok.injEq, Prod.mk.injEq] at hx
      exact hx.1 ▸ ⟨rfl, rfl, rfl, rfl, rfl, .rfl⟩
  simp only [uncurry_apply_pair] at h
  split at h <;>
  · rw [need_eq] at h
    cases (by simpa using h : Build.need _ _ = d)
    exact s
theorem fitLoose_same {c d} (h : Program.fit_loose c = ok d) : Same c d := by
  unfold Program.fit_loose at h
  obtain ⟨_, -, h⟩ := split_ok h
  obtain ⟨_, -, h⟩ := split_ok h
  obtain ⟨_, -, h⟩ := split_ok h
  rw [need_eq] at h
  cases (by simpa using h : Build.need _ _ = d)
  exact ⟨rfl, rfl, rfl, rfl, rfl, .rfl⟩
theorem fitsSlots_holds : FitsSlots := by
  refine fun c => ⟨fitSlots_eq c, fun P h => ?_⟩
  unfold Program.finish at h
  obtain ⟨c1, h1, h⟩ := split_ok h
  obtain ⟨b, -, h⟩ := split_ok h
  obtain ⟨c2, h2, h⟩ := split_ok h
  obtain ⟨c0, h0, h⟩ := split_ok h
  obtain ⟨c3, h3, h⟩ := split_ok h
  obtain ⟨c4, h4, h⟩ := split_ok h
  rw [need_eq] at h2
  rw [fitSlots_eq] at h4
  cases (by simpa using h2 : Build.need _ _ = c2)
  cases (by simpa using h4 : Spread.fitSlots c3 = c4)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := first_same h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := unmixed_same h0
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := fitLoose_same h3
  split at h
  · simp at h
  · rename_i r
    simp only [Spread.fitSlots, Build.need, Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq] at r
    have := r.2
    rw [d1, d2, d3, d4, d5, d6, b1, b2, b3, b4, b5, b6] at this
    simp only [Build.need] at this
    rwa [a1, a2, a3, a4, a5, a6] at this

end Refine.SeedEngine.Batch.Guarded
