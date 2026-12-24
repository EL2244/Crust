import Sylvanite.Proof.Impl.ProtoKeys
import Sylvanite.Proof.Impl.Refuse
/-! Which error each function reports. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl

theorem of_bind_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, f a = .ok y := by
  cases x with
  | ret a => exact ⟨a, (bind_tc_ok a f).symm.trans h⟩
  | vis e k => exact (vis_not_ok ((bind_tc_vis e k f).symm.trans h)).elim
  | div => exact (div_not_ok ((bind_tc_div f).symm.trans h)).elim

/-- Follows every path of a function body to its result. -/
local macro "paths" h:ident : tactic => `(tactic| (
  repeat' first
    | (replace $h := of_bind_ok $h; obtain ⟨_, $h:ident⟩ := $h)
    | (dsimp only at $h:ident)
    | (split at $h:ident)
  all_goals (cases Result.ok_injective $h <;> simp)))

theorem generate_err (E : Env) (s) :
    keygen.generate E.cx s ⦃ r => ∀ e, r = .Err e → e = .KeyGen ⦄ := by
  have mx : params.MAX_KEYGEN_ATTEMPTS.val = 256 := by unfold params.MAX_KEYGEN_ATTEMPTS; rfl
  unfold keygen.generate keygen.generate_loop
  apply loop.spec_decr_nat (fun (p : _ × U32) => 256 - p.2.val)
    (fun p => p.2.val ≤ 256 ∧ ∀ e, p.1 = .Err e → e = .KeyGen)
  · rintro ⟨r, a⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold keygen.generate_loop.body
    split
    · have ha : a.val < 256 := by scalar_tac
      step with key_attempt_spec E as ⟨o, ho⟩
      cases o with
      | none =>
        step as ⟨a1, ha1⟩
        exact ⟨by omega, h2, by omega⟩
      | some x =>
        simp only [WP.spec_ok]
        exact ⟨by omega, nofun, by omega⟩
    · simp only [WP.spec_ok]; exact h2
  · exact ⟨by simp, fun _ h => by cases h; rfl⟩

theorem errorKinds (E : Env) : ErrorKinds E.cx where
  generate s e h := by
    have := generate_err E s
    rw [h, WP.spec_ok] at this; exact this e rfl
  validate b e h := by unfold keygen.validate at h; paths h
  shorten b e h := by unfold keygen.shorten at h; paths h
  loadShort b e h := by unfold keygen.load_short at h; paths h
  loadSk b e h := by unfold server.load_sk at h; paths h
  loadEk b e h := by unfold server.load_ek at h; paths h
  blind key info xs rnd e h := by unfold client.blind at h; simp only [refuse_eq] at h; paths h
  blindEvaluate k info req e h := by unfold server.blind_evaluate at h; paths h
  finalize st resp e h := by unfold client.finalize at h; paths h
  evaluate ek info x e h := by unfold server.evaluate at h; paths h

end Sylvanite.Impl
