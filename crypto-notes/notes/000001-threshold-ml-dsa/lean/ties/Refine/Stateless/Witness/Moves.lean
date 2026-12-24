import Refine.Stateless.Witness.Requests
import Refine.Stateless.Witness.Honest
import Refine.Stateless.Proof.GameTop
/-! # The relay's moves on attempt 0 of nonce 0 -/
noncomputable section
namespace Refine.Stateless.Witness
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions Code Classical Function
open Refine.Nunatak (H sigBytes)

variable {a : Rho × Mat} {s : Pair} {J : Party} {n : Named} {Z : Seals} {key : Party → KeyPiece} {F : Pieces}
  {κ : Party → Party → TagKey} {msg : Bytes} {N : Notes} {b : Book}
theorem once_roles (x : Bool) : (once x msg).model.D = 0 ∧ (once x msg).model.E₁ = 1 ∧ (once x msg).model.E₂ = 2 := ⟨rfl, rfl, rfl⟩
variable (h : msg.length ≤ 2 ^ 16) (h₁ : J ≠ 1) (h₂ : J ≠ 2)
include h h₁ h₂
/-- The session for nonce 0 shows g, and both evaluators report it. -/
theorem relay_nonces : let mu := muOf H (.of a (image a.2 s)) msg; let f := Told.rounding 0 ((truthAt a s key F κ mu).g 0)
    ∃ N' b', semB a s J key F κ (answer a (image a.2 s) J n Z (.nonces (slice (startBytes false msg [])))) N b =
      pure ((.ok ([(truthAt a s key F κ mu).g 0], [Z.report mu 1 f, Z.report mu 2 f]), N'), b') ∧ N'.forged = N.forged ∧
      N'.passed = N.passed ∧ (1, mu, f) ∈ N'.made ∧ (2, mu, f) ∈ N'.made ∧ N'.made = (2, mu, f) :: (1, mu, f) :: N.made := by
  intro mu f
  have v := once_valid false msg
  have e : [(once false msg).model.E₁, (once false msg).model.E₂].filter (· ≠ J) = [1, 2] := by
    simp [once_roles, h₁.symm, h₂.symm]
  have i : (once false msg).model.items 0 = some (0, 1) := rfl
  simp only [answer, started_none h, v, semB, sem_bind, sem_need, sem_pure, pure_bind, not_true, if_false,
    sem_modify, e, once_listed, List.map_cons, List.map_nil, sem_mapM_cons, sem_mapM_nil, reports]
  rw [sem_bookHost_ask, respond, if_pos v.distinct]
  simp only [pure_bind, i, Option.map_some, Option.getD_some]
  refine ⟨_, _, by rfl, ?_⟩
  exact ⟨rfl, rfl, List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self, rfl⟩
omit h₁ h₂ in
/-- The session for attempt 0 on the offered roundings: the notes change as the two evaluators take them. -/
theorem relay_attempts {g : Vec 5 (ZMod 8)} {c₁ c₂ : Bytes} (l₁ : c₁.length = 32) (l₂ : c₂.length = 32) (err : Errors) :
    semB a s J key F κ (answer a (image a.2 s) J n Z (.attempts (slice (startBytes true msg [(Told.rounding 0 g).bytes ++ 0 :: c₁]))
      (slice (startBytes true msg [(Told.rounding 0 g).bytes ++ 0 :: c₂])) err)) N b =
    semB a s J key F κ ((if (1 : Party) ≠ J then takes a (image a.2 s) J Z (once true msg) 1 [⟨.rounding 0 g, .inl c₁⟩] else pure ()) >>=
      fun _ => (if (2 : Party) ≠ J then takes a (image a.2 s) J Z (once true msg) 2 [⟨.rounding 0 g, .inl c₂⟩] else pure ()) >>=
      fun _ => need none (ask (.attempts (once true msg).model)) >>= fun shown =>
      (modify fun N => { N with passed := N.passed ++ [⟨once true msg, err, fun i => ((shown i).getD 0).1⟩] } : Run PUnit) >>=
      fun _ => pure [(shown (0, 0)).getD 0]) N b := by
  have v := once_valid true msg
  simp only [answer, started_one h g l₁, started_one h g l₂, v, semB, sem_bind, sem_need, sem_pure, pure_bind, not_true, if_false,
    ne_eq, once_roles, once_listed, List.map_cons, List.map_nil]
  by_cases x₁ : (1 : Party) = J <;> by_cases x₂ : (2 : Party) = J <;>
    simp only [x₁, x₂, not_true, not_false_eq_true, if_true, if_false, sem_bind, sem_pure, pure_bind, sem_need]
omit h h₁ h₂ in
/-- An evaluator takes its own cookie on a reported rounding, and nothing is noted. -/
theorem takes_own {e : Party} {g} (m : (e.val, muOf H (.of a (image a.2 s)) msg, Told.rounding 0 g) ∈ N.made) :
    semB a s J key F κ (takes a (image a.2 s) J Z (once true msg) e
      [⟨.rounding 0 g, .inl (Z.cookieOf (muOf H (.of a (image a.2 s)) msg) e (.rounding 0 g))⟩]) N b = pure ((.ok (), N), b) := by
  have f : ¬ Forges J Z N (muAt a (image a.2 s) (once true msg)) (once true msg) e
      [⟨.rounding 0 g, .inl (Z.cookieOf (muOf H (.of a (image a.2 s)) msg) e (.rounding 0 g))⟩] := by
    rintro ⟨-, y, hy, o, ho, -, no⟩
    obtain rfl := List.mem_singleton.1 hy
    obtain rfl := List.mem_singleton.1 ho
    exact no m
  unfold Forges at f
  simp only [takes, semB, sem_bind, sem_get, pure_bind, if_neg f, sem_pure]
  erw [once_needed Z (muOf H (.of a (image a.2 s)) msg) msg e g]; rfl
omit h h₁ h₂ in
/-- An evaluator takes a cookie that holds on a rounding that nobody reported, and a forgery is noted. -/
theorem takes_forged {e : Party} (he : e ≠ J) {g} (m : N.made = []) :
    semB a s J key F κ (takes a (image a.2 s) J Z (once true msg) e
      [⟨.rounding 0 g, .inl (Z.cookieOf (muOf H (.of a (image a.2 s)) msg) e (.rounding 0 g))⟩]) N b =
      pure ((.ok (), { N with forged := true }), b) := by
  have f : Forges J Z N (muAt a (image a.2 s) (once true msg)) (once true msg) e
      [⟨.rounding 0 g, .inl (Z.cookieOf (muOf H (.of a (image a.2 s)) msg) e (.rounding 0 g))⟩] :=
    ⟨fun _ h => List.mem_singleton.1 h ▸ rfl, _, List.mem_singleton.2 rfl, e, List.mem_singleton.2 rfl, fun x => he (Fin.ext x), by simp [m]⟩
  unfold Forges at f
  simp only [takes, semB, sem_bind, sem_get, pure_bind, if_pos f, sem_set]
  erw [once_needed Z (muOf H (.of a (image a.2 s)) msg) msg e g]; rfl

end Refine.Stateless.Witness
