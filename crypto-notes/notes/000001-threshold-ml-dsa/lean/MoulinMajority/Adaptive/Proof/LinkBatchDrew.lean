import MoulinMajority.Adaptive.Proof.LinkDefs
/-! # The record of a batch at its first commit -/
open Moulin Moulin.Proof.Box
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Link.Batch
open Classical Function Finset Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.FirstBatch
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {l l' : List KeyState} {a : PrepRun G} {κ : PrepResult G} {S : Finset (Party G)}
  {key : KeyInfo} {K : Size} {h : Party G} {E : Fin 32 → Pair} {v v' v'' : Party G → OutputShares} {δ : OutputShares}

/-- A move on the nonces of void attempts keeps the relation. -/
theorem drew_void (H : Drew g w s a κ l l' v v') (ht : a.transcript.task = .batch S key K)
    (hδ : ∀ x, (∀ τ, x = .nonce τ → (κ.revealed τ).isSome) → δ x = 0) (e : ∀ j, v'' j = v' j + vanishing key.committee j • δ) :
    Drew g w s a κ l l' v v'' := by
  obtain ⟨first, wide, γ, hid, due⟩ := H
  refine ⟨first, wide, ?_⟩
  obtain ⟨K', ta, -⟩ := Task.after_batch ht
  generalize hC : (w.due a κ s).crowd w.committed.length (w.of w.committed.length) v = C at hid due ⊢
  have ct : C.t = .batch a.transcript.task.signers key K' := hC ▸ (Transcript.after_t _).trans ta
  have told : C.told = κ.revealed := hC ▸ rfl
  unfold Hides at hid ⊢
  rw [ct] at hid due ⊢
  obtain ⟨σ, rfl, B⟩ := hid
  have z (x) (hx : ∀ τ, x = .nonce τ → (κ.revealed τ).isSome) : (σ - δ) x = σ x := by rw [Pi.sub_apply, hδ x hx, sub_zero]
  refine ⟨_, ⟨σ - δ, rfl, by rw [z .key nofun, z .keyMask nofun]; exact B.load, by rw [z .key nofun]; exact B.whole, fun τ hτ => ?_⟩, fun j hj => ?_⟩
  · obtain ⟨k, hk, T, hT, H⟩ := B.tries τ hτ
    exact ⟨k, hk, T, hT, H.congr (z _ fun τ' e => Output.nonce.inj e ▸ told ▸ Option.isSome_iff_ne_none.2 hτ) (z _ nofun) (z _ nofun) (z _ nofun)⟩
  · rw [smul_sub, ← sub_add, ← due j hj, e]
    funext x
    by_cases hx : x = .key
    · subst hx; simp only [fill, update_self, Pi.add_apply, Pi.smul_apply, hδ .key nofun, smul_zero, add_zero]
    · simp only [fill, update_of_ne hx, Pi.add_apply, add_assoc]

variable (w a κ h E) in
/-- The secrets at which the simulator aims. -/
def aimN (u : Fin 2960 → Twin) : OutputShares := fun
  | .keyMask => cut (2816, 0) (nth u)
  | .nonce τ => if (κ.revealed τ).isSome then aimR w a κ h E (fun _ => u) (.nonce τ) else 0
  | _ => 0
variable (w a κ h E) in
/-- The record. -/
def record (k : ℕ) (u : Fin 2960 → Twin) : Moved G := ⟨k, a.transcript.task.parties, aimN w a κ h E u - w.secrets a κ, aimN w a κ h E u, 0⟩
theorem added_eq (ok : a.transcript.task.Ok) (ht : a.transcript.task = .batch S key K) (k : ℕ) (ω : Coins G) (j : Party G) :
    (record w a κ h E k ω.u).added ω a.transcript.task.afterCommit j = vanishing key.committee j • (aimN w a κ h E ω.u - w.secrets a κ) +
      Pi.single .pad (latePad a.transcript.task ω.π j) := by
  have h4 : a.transcript.task.attempts ≠ 0 := by
    rw [ht] at ok ⊢; obtain ⟨K, k, w⟩ := K; have := ok.2.2.2.1; show K ≠ 0; omega
  rw [Moved.added, if_neg (by rw [Task.after_new, ht]; exact fun c => c rfl), if_pos (by rwa [Task.after_tries]), Pi.single_zero, add_zero,
    Task.after_home, show a.transcript.task.committee = key.committee by rw [ht]; rfl]
  rfl
theorem drawn_of (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .batch S key K) (k : ℕ) (ω : Coins G)
    (H : Drew g w s a κ l l' v (simAdds w a κ h E (fun _ => ω.u) ω.π)) : Drawn g w s l a κ l' v 0 (record w a κ h E k ω.u) ω := by
  refine ⟨drew_void (δ := aimN w a κ h E ω.u - aimR w a κ h E fun _ => ω.u) H ht (fun x hx => ?_) fun j => ?_, fun _ τ => ?_⟩
  · cases x
    case nonce τ => exact sub_eq_zero.2 (if_pos (hx τ rfl))
    all_goals exact sub_self _
  · rw [Pi.zero_apply, zero_add, added_eq ok ht]
    funext x
    simp only [simAdds, adds ht, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ite_self, Pi.single_zero, add_zero, smul_sub]
    abel
  · rw [Task.after_old, Task.after_f, total_keepers hG ok]
    refine (total_aimed (w := w) (κ := κ) (s := s) (aim := aimN w a κ h E ω.u) (x := .nonce τ) hG ok nofun nofun fun j _ => ?_).symm
    dsimp only
    rw [Pi.zero_apply, zero_add, added_eq ok ht, Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne (show Output.nonce τ ≠ .pad from nofun), add_zero,
      show a.transcript.task.committee = key.committee by rw [ht]; rfl]
    rfl
end MoulinMajority.Adaptive.Link.Batch
