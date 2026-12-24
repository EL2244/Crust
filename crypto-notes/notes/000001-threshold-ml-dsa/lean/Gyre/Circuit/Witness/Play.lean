import Gyre.Circuit.Witness.Tapes
import Gyre.Circuit.Proof.Reduce
import Gyre.Circuit.Proof.Generates
/-! # The box game can be played and won -/
noncomputable section
namespace Gyre.Circuit.Witness
open Common hiding law
open Classical Reduce
open Gyre.Online (Closed Log law_bind law_pure law_sample muOf)
open LowerBounds.Exact (law fixedHash)
attribute [local irreducible] List.range List.ofFn prepare keyPrepare keyFinish finish Circ.run

abbrev Run := Prog Call fun _ => List Fq
/-- Asks for n openings of attempt i. -/
def steps (i : ℕ) : ℕ → Run Unit
  | 0 => pure ()
  | n + 1 => call (Call.step i) >>= fun _ => steps i n
/-- Has attempt 0 disclosed, and runs attempt 1 to its end on the message m. It returns the disclosed tape. -/
def demo (m : Bytes) : Run (List Fq) := do
  let v ← call (Call.disclose 0)
  steps 1 10
  let _ ← call (Call.message 1 m)
  steps 1 3
  pure v
theorem serve_call {σ : Type} {h : Call → σ → Closed (List Fq × σ)} {x : Call} {s : σ} {r : List Fq × σ} (e : h x s = pure r) :
    (call x : Run _).serve h s = pure r := by
  show (h x s).bind _ = _
  rw [e]; rfl
theorem serve_then {σ α β : Type} {h : Call → σ → Closed (List Fq × σ)} {p : Run α} {f : α → Run β} {s s' : σ} {a : α}
    (e : p.serve h s = pure (a, s')) : (p >>= f).serve h s = (f a).serve h s' := by
  rw [bind_eq, Law.serve_bind, e]; rfl
section Generic
variable {σ ρ : Type} {len : ℕ} (prep : Tp len → Circ Fq (Option ρ)) (sign : ρ → Bytes → σ → Closed (List (List Fq) × σ))
theorem steps_before (a : Attempt len) (τ : Tp len) (k n : ℕ) (t : σ) :
    (steps 1 n).serve (respond prep sign) ([a, .before τ k], t) = pure ((), [a, .before τ (k + n)], t) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => exact (ih (k + 1)).trans (by rw [Nat.add_right_comm, Nat.add_assoc])
theorem steps_after (a : Attempt len) (os : List (List Fq)) (t : σ) :
    (steps 1 os.length).serve (respond prep sign) ([a, .after os], t) = pure ((), [a, .after []], t) := by
  induction os with
  | nil => rfl
  | cons o os ih => exact ih
theorem played_of {τ₀ τ : Tp len} {r : ρ} {m : Bytes} {t t' : σ} {os : List (List Fq)} (h1 : (prep τ).run.2 = some r)
    (h2 : (prep τ).run.1.length = 10) (h3 : sign r m t = pure (os, t')) (h4 : os.length = 3) :
    (demo m).serve (respond prep sign) ([.before τ₀ 0, .before τ 0], t) = pure (List.ofFn τ₀, [.over, .after []], t') := by
  have e : readyAt (runs prep) [.over, .before τ (0 + 10)] 1 = some r := by
    show ready (runs prep) τ 10 = _
    rw [ready, if_pos (show (runs prep τ).1.length ≤ 10 from h2.le)]; exact h1
  have e0 : respond prep sign (.disclose 0) ([.before τ₀ 0, .before τ 0], t) =
      pure (List.ofFn τ₀, [.over, .before τ 0], t) := rfl
  have e1 : respond prep sign (.message 1 m) ([.over, .before τ (0 + 10)], t) = pure ([], [.over, .after os], t') := by
    rw [respond_message, e, Option.elim, h3]; rfl
  rw [demo, serve_then (serve_call e0), serve_then (steps_before ..), serve_then (serve_call e1), ← h4,
    serve_then (steps_after ..)]
  rfl
end Generic
/-- In one run a tape is disclosed and another attempt signs. -/
theorem played (H : Bytes → Out) (a : Rho × Mat) (k : KeyDraw) (m : Bytes) (τ₀ : Tape Fq) : ∃ (τ₁ : Tape Fq) (s : Sig),
    (demo m).serve (respond (prepare a.2) (signer H a (Common.image a.2 k.key) (modq k.key.1)))
      ([.before τ₀ 0, .before τ₁ 0], []) = pure (List.ofFn τ₀, [.over, .after []], [(m, some s)]) := by
  obtain ⟨τ, r, s, h1, h2, h3, h4⟩ := signs_somewhere H a.2 k (muOf H (.of a (Common.image a.2 k.key)) m)
  exact ⟨τ, s, played_of _ _ h1 h2 (by rw [signer, h3]) h4⟩

/-- The adversary that searches for a signature on the empty message, and makes no call. -/
def search (H : Bytes → Out) : Adversary := fun pk _ =>
  pure ([], epsilon fun σ => accepts (fixedHash H) 55 (.of pk.1 pk.2) [] σ = pure True)
/-- It wins whenever key generation ends, which it does with a positive chance. -/
theorem winnable (H : Bytes → Out) (E : Rho → Mat) (strong : Bool) :
    0 < (World.plain H E).Pr (game H E strong (search H)) := by
  have hG := generates
  obtain ⟨κ, k, hk⟩ := key_somewhere
  obtain ⟨k₀, rfl⟩ := material_of hG hk
  refine ENNReal.toReal_pos (fun h => ?_) (PMF.apply_ne_top _ _)
  change law (game H E strong (search H)) True = 0 at h
  rw [game_eq, law_bind, law_sample, PMF.bind_apply, ENNReal.tsum_eq_zero] at h
  have h1 := (mul_eq_zero.1 (h κ)).resolve_left (PMF.mem_support_uniformOfFintype κ)
  rw [hk, Option.elim, hG.2] at h1
  obtain ⟨x, σ, hx⟩ := Online.zero_accepted H (E k₀.2.2) (size_key k₀) 0
    (muOf H (.of (k₀.2.2, E k₀.2.2) (Common.image (E k₀.2.2) k₀.key)) [])
  have e := epsilon_spec (p := fun σ => accepts (fixedHash H) 55 (.of (k₀.2.2, E k₀.2.2) (Common.image (E k₀.2.2) k₀.key)) [] σ
    = pure True) ⟨σ, Online.passOut_valid (size_key k₀) (Online.forward (size_key k₀) Online.inRange_zero hx).1⟩
  have e' : rest H E strong (search H) (keyPrepare κ).run.1 (k₀.2.2, Common.image (E k₀.2.2) k₀.key) k₀.material.s1 =
      pure True := by
    change (accepts (fixedHash H) 55 _ [] _ >>= fun v => pure (v ∧ _)) = _
    rw [e, pure_bind]
    cases strong <;> simp
  rw [e', law_pure, PMF.pure_apply_self] at h1
  exact one_ne_zero h1
end Gyre.Circuit.Witness
