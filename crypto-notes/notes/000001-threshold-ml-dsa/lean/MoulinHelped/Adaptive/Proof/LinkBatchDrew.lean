import MoulinHelped.Adaptive.Proof.LinkDefs
import MoulinHelped.Adaptive.Proof.LinkOldDrew
/-! # The record of a batch at its first commit -/
open Moulin Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link.Batch
open Classical Function Finset Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.FirstBatch MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {l l' : List KeyState} {a : PrepRun G} {κ : PrepResult G} {S : Finset (Party G)}
  {key : KeyInfo} {K : Size} {h : Party G} {E : Fin 32 → Pair} {v : Party G → OutputShares}

/-- The uniform secrets, in the longer rows of the static simulator. -/
def longer (u : Fin 3 → Fin 2968 → Twin) : Fin 3 → Fin 5912 → Twin := fun i k => nth (u i) k
variable (w a κ h E) in
/-- The secrets at which the simulator aims. -/
def aimN (u : Fin 3 → Fin 2968 → Twin) : OutputShares := fun
  | .keyMask => cut (2816, 0) (nth (u 0))
  | .nonce τ => if (κ.revealed τ).isSome then aimR w a κ h E 0 (.nonce τ) else 0
  | _ => 0
/-- They are those of the static simulator but for the nonces of void attempts. -/
theorem aimN_eq (u : Fin 3 → Fin 2968 → Twin) (x : Output) (hx : ∀ τ, x = .nonce τ → (κ.revealed τ).isSome) :
    aimN w a κ h E u x = aimR w a κ h E (longer u) x := by
  cases x
  case nonce τ => exact if_pos (hx τ rfl)
  case keyMask =>
    funext i
    refine Prod.ext (if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl) rfl
    have c : i < 2816 := c
    exact congrArg Prod.fst ((nth_fin (longer u 0) ⟨i, by omega⟩).trans rfl).symm
  all_goals rfl
variable (w a κ h E) in
/-- The record. -/
def record (k : ℕ) (u : Fin 3 → Fin 2968 → Twin) : Moved G :=
  ⟨k, a.transcript.task.holders, aimN w a κ h E u - w.secrets a κ, aimN w a κ h E u - w.secrets a κ, aimN w a κ h E u, 0⟩
theorem added_eq (ok : a.transcript.task.Ok) (ht : a.transcript.task = .batch S key K) (k : ℕ) (ω : Coins G) (j : Party G) :
    (record w a κ h E k ω.u).added ω a.transcript.task.afterCommit j = adding w a κ key (aimN w a κ h E ω.u) ω.π j := by
  have h4 : a.transcript.task.attempts ≠ 0 := by
    rw [ht] at ok ⊢; obtain ⟨K, k, w, T⟩ := K; have := ok.2.2.2.1; show K ≠ 0; omega
  rw [Moved.added, if_neg (by rw [Task.after_new, ht]; exact fun c => c rfl), if_pos (by rwa [Task.after_tries]), Pi.single_zero, add_zero,
    Task.after_home, show a.transcript.task.committee = key.committee by rw [ht]; rfl]
  rfl
theorem drawn_of [Side] (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .batch S key K) (k : ℕ) (ω : Coins G)
    (H : Drew g w s a κ l l' v (adding w a κ key (aimN w a κ h E ω.u) ω.π)) : Drawn g w s l a κ l' v 0 (record w a κ h E k ω.u) ω := by
  have e : (fun j => (0 : Party G → OutputShares) j + (record w a κ h E k ω.u).added ω a.transcript.task.afterCommit j) =
      adding w a κ key (aimN w a κ h E ω.u) ω.π := funext fun j => by rw [Pi.zero_apply, zero_add, added_eq ok ht]
  refine ⟨e ▸ H, fun _ => ⟨fun x hx => ?_, rfl⟩⟩
  have h1 : x ≠ .pad := by rintro rfl; simp [Read] at hx
  rw [Task.after_old, Task.after_f]
  refine (total_aimed (w := w) (κ := κ) (s := s) (aim := aimN w a κ h E ω.u) (x := x) hG ok (by rw [ht]; rfl) h1 fun j _ => ?_).symm
  dsimp only
  rw [congrFun e j, adding, Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne h1, add_zero, show a.transcript.task.committee = key.committee by rw [ht]; rfl]
  rfl
end MoulinHelped.Adaptive.Link.Batch
