import Ml87.Glaze.Game.Proof.Argument.HidesTools
import Ml87.Glaze.Joined.Proof.Runs.Controls
import Ml87.Glaze.Joined.Proof.Runs.Work
-- A copy of `Glaze.Joined.Proof.Runs.Accepts` at the constants of ML-DSA-87.
/-! # The argument accepts honest proofs -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Function Classical
open scoped ENNReal
variable {Γ : Setting} {α : Type}

instance (z : Ora₃ Γ) : Countable z.Ans := by cases z <;> first | infer_instance | exact inferInstanceAs (Countable (Fin 70 → Fin 257 → ℤ))
/-- A check that fails on a table only after a rare event fails rarely. -/
theorem refused_le {κ b} {p : Code₃ Γ α} {f : α → Code₃ Γ Prop} {E : α → Prop} (rare : Rarely κ b p E)
    (h : ∀ g, (∀ z, g z ∈ z.law.support) → ∀ a ∈ (fixed g p).support, ¬ E a → fixed g (f a) = pure False) : (Env.random Ora₃.law).Pr (p >>= f) ≤ 2⁻¹ ^ 1400 := by
  have one := Game.Argument.lazy_le_of_support Ora₃.law (p >>= f) p ind (fun a => ind (E a)) fun g hg => by
    rw [Game.Argument.fixed_seq, mean_bind]
    refine mean_mono _ fun a ha => ?_
    by_cases c : E a
    · rw [ind_pos c]; exact mean_ind_le_one _ _
    · rw [h g hg a ha c]; exact le_of_eq_of_le ((mean_pure ..).trans (ind_neg not_false)) zero_le
  rw [lazy_eq_lawWith _ p, mean_map] at one
  have two := ENNReal.toReal_mono (by simp) (one.trans (rare _ fun _ _ => rfl))
  rwa [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, mean_ind_true, ← Env.law_random] at two

theorem accepts : Accepts := fun Γ id i K B κ ν e _ => by
  refine ⟨fun s x r _ _ hter lt _ => ?_, fun s holds => ?_⟩
  · have := refused_le (κ := .block) (b := (id, i, s.n / K))
      (p := do let m ← commitPool id i K B (κ, ν) e; let o ← m.prove id i s r; pure (m, o)) (E := fun a => a.1.K = K ∧ ∃ o ∈ a.2, o.2.proof.Capped)
      (f := fun a => a.2.elim (pure False) fun o => (¬ ·) <$> o.2.check (id, i, s.n / K, a.1.listed.1.getD (s.n / K) 0) K s.shown)
      (.after (quiet_commit ..) fun m => .then ?_) fun g hg a ha free => ?_
    · simpa only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind] using this
    · by_cases c : m.K = K
      · exact (c ▸ opening_rarely m id i s r).mono fun _ h => h.2
      · exact fun _ _ => le_of_eq_of_le ((mean_ind_eq_zero ..).2 fun _ _ h => c h.1) zero_le
    · obtain ⟨m, hm, h⟩ := Game.Argument.Honest.mem_bind ha
      obtain ⟨_ | o, ho, h⟩ := Game.Argument.Honest.mem_bind h <;> cases Game.Argument.Honest.mem_pure h
      · rfl
      rw [Option.elim_some, Game.Argument.fixed_map, opening_checks hg (made_on hm) (Nat.pos_of_mul_pos_left (lt.trans_le' (Nat.zero_le _))) hter ho
        fun c => free ⟨(made_on hm).size, o, rfl, c⟩]
      exact (PMF.pure_map ..).trans (congrArg _ not_true_eq_false)
  · have := refused_le (κ := .key) (b := (id, i, 0))
      (p := do let m ← commitPool id i K B (κ, ν) e; let o ← m.proveKey id i s; pure (m, o)) (E := fun a => ∃ π ∈ a.2, π.Capped)
      (f := fun a => a.2.elim (pure True) fun π => (¬ ·) <$> π.checkKey (id, i, a.1.listed.2) s)
      (.after (quiet_commit ..) fun m => .then (key_rarely m id i s)) fun g hg a ha free => ?_
    · simpa only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind] using this
    · obtain ⟨m, hm, h⟩ := Game.Argument.Honest.mem_bind ha
      obtain ⟨o, ho, h⟩ := Game.Argument.Honest.mem_bind h
      cases Game.Argument.Honest.mem_pure h
      obtain ⟨π, rfl⟩ := key_given (made_on hm) holds ho
      rw [Option.elim_some, Game.Argument.fixed_map, key_checks hg (made_on hm) ho fun c => free ⟨π, rfl, c⟩]
      exact (PMF.pure_map ..).trans (congrArg _ not_true_eq_false)

end Glaze.Game.Joined
