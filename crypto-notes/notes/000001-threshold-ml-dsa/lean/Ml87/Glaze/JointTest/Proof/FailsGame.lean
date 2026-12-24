import Ml87.Glaze.JointTest.Proof.Hosts
import Ml87.Glaze.JointTest.Proof.FailsHidden
import Ml87.Glaze.Common.KeyOnly.Proof.Count
import Ml87.Glaze.JointTest.Proof.FailsState
-- A copy of `JointTest.Proof.FailsGame`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # From one attempt to the game, under a fixed function in place of the hash -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Function Classical Test
open Finset hiding image
open scoped ENNReal
variable {T : Test} {N : Counts} {α : Type}

section Route
variable {σ Q : Type} {R : Q → Type} {F : Type → Type} {seen : σ → T.Seen} {new : T.Team → σ} {no : (x : T.Act) → F x.Reply}
  {run : (x : T.Act) → σ → Prog Q R (F x.Reply × σ)} {a a' : ℕ} {x : T.Act} {s : (ℕ → Option σ) × ℕ}
theorem route_start (h : s.1 a = none) (A) : T.route N seen new no run a (.start A) s =
    pure (no _, if a < N.a then update s.1 a (some (new A)) else s.1, s.2) := by unfold Test.route; rw [h]
theorem slot_route_none (h : s.1 a = none) (hx : ∀ A, x ≠ .start A) : T.route N seen new no run a x s = pure (no _, s) := by
  unfold Test.route; rw [h]; cases x <;> first | rfl | exact absurd rfl (hx _)
theorem slot_route_some {z} (h : s.1 a = some z) : T.route N seen new no run a x s =
    if (seen z).Allows x ∧ (x.isRelease → s.2 < N.s) then (fun r => (r.1, update s.1 a (some r.2), s.2 + x.isRelease.toNat)) <$> run x z
    else pure (no _, s) := by unfold Test.route; rw [h]
theorem route_stays (h : s.1 a = none) (far : N.a ≤ a ∨ ∀ A, (a', x) ≠ (a, .start A)) :
    Leaves (fun r => r.2.1 a = none) (T.route N seen new no run a' x s) := by
  cases e : s.1 a' with
  | none =>
    by_cases hx : ∀ A, x ≠ .start A
    · rw [slot_route_none e hx]; exact h
    · obtain ⟨A, hx⟩ := not_forall.1 hx
      obtain rfl := not_not.1 hx
      rw [route_start e]; split_ifs with lt
      · exact (update_of_ne (by rintro rfl; exact far.elim (by omega) fun n => n A rfl) ..).trans h
      · exact h
  | some z =>
    rw [slot_route_some e]; split_ifs
    · exact leaves_bind _ fun r => (update_of_ne (by rintro rfl; exact nomatch h.symm.trans e) ..).trans h
    · exact h
end Route

variable {κ : T.Known} {o : T.Open} {key : PMF Key} {k : Key}
theorem step_stays {a : ℕ} {x : T.Call} {s} (h : s.1 a = none) (far : N.a ≤ a ∨ ∀ A, x ≠ .inr (a, .start A)) :
    Leaves (fun r => r.2.1 a = none) ((T.signer κ o N key).step k x s) := by
  rcases x with _ | ⟨a', x⟩
  · exact h
  · exact route_stays (F := id) h (far.imp_right fun n A e => n A (congrArg _ e))
variable (κ o N key k) (g : Bytes → Out) (C : Caps)
/-- The game under the function `g`. -/
def gameAt (x : Bytes ⊕ T.Call) (s : ((ℕ → Option T.Slot) × ℕ) × List Bytes) :
    PMF (Two (fun _ => Out) T.Reply x × ((ℕ → Option T.Slot) × ℕ) × List Bytes) :=
  fixed (V := fun _ => Out) g (hostAll (T.signer κ o N key) C k x s)
theorem under_hash (x s) : gameAt N κ o key k g C (.inl x) s = .pure (g x, s) := by
  rw [gameAt, hostAll, fixed_map, fixed_call, PMF.pure_map]
theorem under_call (x s) : gameAt N κ o key k g C (.inr x) s =
    (lawWith (fun y l => fixed (V := fun _ => Out) g (answerAll C k.pub.pk y l)) ((T.signer κ o N key).step k x s.1) s.2).map
      fun r => (r.1.1, r.1.2, r.2) := by rw [gameAt, hostAll, fixed_map, fixed_lawWith]
variable {κ o N key k g C}
/-- The mean over the matrix and the deal. -/
theorem reaches_le {good : T.Known → Key → Prop} {deal : PMF (T.Known × Pair)} {E : T.Slot → Prop} {A : T.Player α} {b : ℝ} (hb : 0 ≤ b)
    (one : ∀ κ k, good κ k → law ((A (T.seen κ)).serve (hostAll (T.signer κ (T.seen κ) N (pure k)) ⟨N.a, 64, 0⟩ k) ((fun _ => none, 0), []) >>=
      fun r => pure (∃ a z, r.2.1.1 a = some z ∧ E z)) (fun _ => none) True ≤ .ofReal b) :
    T.reaches N deal E A ≤ spoilt deal good + b := by
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_ind_le_one ..) hb ?_
  rw [← mean_add_const]
  refine mean_mono _ fun a _ => ?_
  rw [← mean_add_const]
  refine mean_mono deal fun d _ => ?_
  by_cases hk : good d.1 (a, d.2)
  · exact (congrArg (law · (fun _ => none) True) (Law.bind_assoc (Prog.serve _ (A _) _) ..)).trans_le
      ((one _ _ hk).trans le_add_self)
  · rw [ind_pos hk]; exact (PMF.coe_le_one ..).trans le_self_add
end JointTest.Proof
