import Refine.MoulinMajorityFull.Proof.CoordinatorModel
import Refine.MoulinMajorityFull.Proof.LevelPaceMo
import MoulinMajority.Proof.Combined.MetPace
open Refine.MoulinMajorityFull.Coordinator MoulinMajority MoulinMajority.ByteBlame MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
open MoulinMajority.OnBytes (Paced Tri Costs paced_bind)
variable {G : Setup} {α β γ : Type} {w o m o' m' o'' m'' c d : ℕ}

theorem paced_orc (q : Orc α) {P : α → ℕ → Prop} {Q : α → ℕ → ℕ → Prop} (h : Law.Spends (fun _ => true) q c P)
    (u : ∀ a k o' m', P a k → o + k ≤ o' → m ≤ m' → Q a o' m') : Paced w (Orc.play (G := G) q) (o + c) m Q := by
  induction q generalizing c with
  | ret a => exact u a c _ _ h le_rfl le_rfl
  | draw p k ih => exact ih _ (h _ p.support_nonempty.some_mem)
  | ask x k ih =>
    rcases x with z | f
    · have hc : 1 ≤ c := by simpa using h.1
      refine ⟨by simp [ByteMove.isOra]; omega, by simp [ByteMove.isOra], fun y => ?_⟩
      have e : o + c - (ByteMove.ora z : ByteMove G).isOra.toNat = o + (c - 1) := by simp [ByteMove.isOra]; omega
      rw [e, show m - (!(ByteMove.ora z : ByteMove G).isOra).toNat = m by simp [ByteMove.isOra]]
      exact ih y (by simpa using h.2 y)
    · have hc : 1 ≤ c := by simpa using h.1
      refine ⟨by simp [ByteMove.isOra]; omega, by simp [ByteMove.isOra], fun y => ?_⟩
      have e : o + c - (ByteMove.fn f : ByteMove G).isOra.toNat = o + (c - 1) := by simp [ByteMove.isOra]; omega
      rw [e, show m - (!(ByteMove.fn f : ByteMove G).isOra).toNat = m by simp [ByteMove.isOra]]
      exact ih y (by simpa using h.2 y)
def HT (w : ℕ) (p : Coordinator.Host G α) (o m o' m' : ℕ) (Q : α → Prop := fun _ => True) : Prop :=
  Tri w p.run o m o' m' fun e => ∀ a, e = .ok a → Q a
theorem ht_pure {a : α} {Q : α → Prop} (h : Q a) (lo : o' ≤ o) (lm : m' ≤ m) : HT w (pure a : Coordinator.Host G α) o m o' m' Q :=
  tri_pure lo lm fun b e => by cases e; exact h
theorem ht_throw (e : Quit) {Q : α → Prop} (lo : o' ≤ o) (lm : m' ≤ m) : HT w (throw e : Coordinator.Host G α) o m o' m' Q :=
  tri_pure lo lm fun b e' => nomatch e'
theorem HT.bind {p : Coordinator.Host G α} {f : α → Coordinator.Host G β} {Q : α → Prop} {Q' : β → Prop} (h : HT w p o m o' m' Q)
    (u : ∀ x, Q x → HT w (f x) o' m' o'' m'' Q') (lo : o'' ≤ o') (lm : m'' ≤ m') : HT w (p >>= f) o m o'' m'' Q' := by
  unfold HT at h u ⊢; rw [ExceptT.run_bind]
  refine Tri.bind h fun e he => ?_
  cases e with
  | ok a => exact u a (he a rfl)
  | error e' => exact tri_pure lo lm fun b e'' => nomatch e''
theorem ht_ite {q : Prop} [Decidable q] {p p' : Coordinator.Host G α} {Q : α → Prop} (h : HT w p o m o' m' Q) (u : HT w p' o m o' m' Q) :
    HT w (if q then p else p') o m o' m' Q := by split_ifs <;> assumption
theorem HT.mono {p : Coordinator.Host G α} {Q Q' : α → Prop} {o₁ m₁ o₁' m₁' : ℕ} (h : HT w p o₁ m₁ o₁' m₁' Q) (a : o₁ ≤ o) (b : m₁ ≤ m)
    (a' : o' ≤ o₁') (b' : m' ≤ m₁') (u : ∀ x, Q x → Q' x) : HT w p o m o' m' Q' := by
  unfold HT at h ⊢; exact Tri.mono h a b a' b' fun e he x ex => u x (he x ex)
theorem ht_game {q : ByteBlame.Coordinator G α} {Q : α → Prop} (h : Tri w q o m o' m' Q) : HT w (Coordinator.game q) o m o' m' Q := by
  unfold HT Coordinator.game
  rw [ExceptT.run_lift]
  refine Tri.map _ ?_
  exact Tri.mono h le_rfl le_rfl le_rfl le_rfl fun a ha b e => by cases e; exact ha
def HC (w : ℕ) (p : Coordinator.Host G α) (c d : ℕ) (Q : α → Prop := fun _ => True) : Prop := ∀ o m, HT w p (o + c) (m + d) o m Q
theorem HC.mono {p : Coordinator.Host G α} {Q Q' : α → Prop} {c' d' : ℕ} (h : HC w p c d Q) (a : c ≤ c') (b : d ≤ d')
    (u : ∀ x, Q x → Q' x := by intros; trivial) : HC w p c' d' Q' := fun o m =>
  (h o m).mono (by omega) (by omega) le_rfl le_rfl u
theorem hc_pure {a : α} {Q : α → Prop} (h : Q a) : HC w (pure a : Coordinator.Host G α) c d Q := fun _ _ => ht_pure h (by omega) (by omega)
theorem HC.bind {p : Coordinator.Host G α} {f : α → Coordinator.Host G β} {Q : α → Prop} {Q' : β → Prop} {c' d' : ℕ} (h : HC w p c d Q)
    (u : ∀ x, Q x → HC w (f x) c' d' Q') : HC w (p >>= f) (c + c') (d + d') Q' := fun o m =>
  ((h (o + c') (m + d')).mono (by omega) (by omega) le_rfl le_rfl fun _ e => e).bind (fun x e => u x e o m) (by omega) (by omega)
theorem hc_game {q : ByteBlame.Coordinator G α} {Q : α → Prop} (h : Costs w q c d Q) : HC w (Coordinator.game q) c d Q := fun o m => ht_game (h o m)
theorem hc_ofModel {p : Mo α} {Q : α → Prop} (h : MC p c Q) : HC w (ofModel (G := G) p) c 0 Q := by
  intro o m
  unfold ofModel
  refine HT.bind (Q := fun y => ∀ a, y = some a → Q a) (ht_game ?_) (fun y hy => ?_) le_rfl le_rfl
  · intro s
    have h0 := h 0
    rw [Nat.zero_add] at h0
    refine paced_bind (paced_orc p.run (P := fun r k => 0 ≤ k ∧ ∀ a, r = some a → Q a) (h0.imp fun r k e => ⟨by omega, e.2⟩)
      fun a k o'' m'' e lo lm => ⟨by omega, by omega, e.2⟩)
  · cases y with
    | none => exact ht_throw _ le_rfl le_rfl
    | some a => exact ht_pure (hy a rfl) le_rfl le_rfl
theorem HC.at {p : Coordinator.Host G α} {Q : α → Prop} (h : HC w p c 0 Q) (ho : c ≤ o) (m : ℕ) : HT w p o m (o - c) m Q :=
  (h (o - c) m).mono (by omega) le_rfl le_rfl le_rfl fun _ e => e
theorem HT.map' {p : Coordinator.Host G α} (g : α → β) {Q : α → Prop} (h : HT w p o m o' m' Q) :
    HT w (g <$> p) o m o' m' (fun b => ∃ a, Q a ∧ g a = b) := by
  rw [← bind_pure_comp]
  exact h.bind (fun a ha => ht_pure ⟨a, ha, rfl⟩ le_rfl le_rfl) le_rfl le_rfl
end Refine.MoulinMajorityFull.Level
