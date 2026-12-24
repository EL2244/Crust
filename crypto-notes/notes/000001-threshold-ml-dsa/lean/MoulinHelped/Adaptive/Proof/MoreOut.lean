import MoulinHelped.Adaptive.Proof.MoreDefs
import MoulinHelped.Adaptive.Proof.MoreYields
/-! # The outputs of the programs have their sizes -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}

theorem within_of {t : Task G} {Rv : ℕ → Prop} {v : OutputShares} (h1 : ∀ x k, (room t Rv x).1 ≤ k → (v x k).1 = 0)
    (h2 : ∀ x k, (room t Rv x).2 ≤ k → (v x k).2 = 0) : Within t Rv v := fun x => funext fun k => by
  refine Prod.ext ?_ ?_ <;> simp only [cut] <;> split_ifs with e
  exacts [rfl, h1 x k (not_lt.1 e), rfl, h2 x k (not_lt.1 e)]
theorem room_make {t : Task G} (h : t.attempts = 0) (Rv : ℕ → Prop) (x : Output) : (room t Rv x).1 = madeSize x := by
  unfold room; rw [if_pos h]; cases x <;> rfl
theorem room_batch {t : Task G} (h : t.attempts ≠ 0) (Rv : ℕ → Prop) (x : Output) : (room t Rv x).1 = batchSize t.macCount.1 Rv x := by
  unfold room; rw [if_neg h]; cases x <;> simp only [batchSize] <;> first | rfl | split_ifs <;> rfl
attribute [local irreducible] Yields in
theorem yields_plan {t : Task G} (hok : t.Ok) (old : t.receivers = ∅) (e : ℕ → Affine) (live : ℕ → ℕ) :
    Yields (fun out => ∀ x, Short (room t (fun τ => (out.revealed τ).isSome) x).1 (out.shared x)) (t.plan.program e live) := by
  cases t with
  | keygen ρ =>
    simp only [Task.plan]
    refine Yields.mono (yields_make _ _ _) fun out h x => ?_
    rw [room_make rfl]; exact h.2 x
  | reshare S key ρ => exact absurd old hok.2.2.2.2.2.ne_empty
  | batch S key K =>
    obtain ⟨K, k, w, T3⟩ := K
    have pos : (Task.batch S key ⟨K, k, w, T3⟩ : Task G).attempts ≠ 0 := by have := hok.2.2.2.1; simp only [Task.attempts]; omega
    simp only [Task.plan]
    refine Yields.mono (yields_batch _ _ _ _ _) fun out h x => ?_
    rw [room_batch pos]; exact h x
theorem out_within [Bad] (ok : G.Ok) {X : Scene G} (h : X.Ended ∨ X.Packed) (plan : X.P = X.d.task.plan) (old : X.d.task.receivers = ∅) (i : Party G) (o : PartyState G) :
    Within X.d.task (fun τ => (X.κ.revealed τ).isSome) (X.κ.out i o) := by
  rcases h with h | h
  · obtain ⟨y, ran⟩ := shapes G X ok h old
    obtain ⟨γ, tr⟩ := ran.trace
    rw [Plan.trace] at tr
    split_ifs at tr
    have short : ∀ x, Short (room X.d.task (fun τ => (X.κ.revealed τ).isSome) x).1 (y.out.shared x) := by
      rw [plan] at tr
      rw [ran.told]
      exact yields_walk _ _ _ _ _ tr (yields_plan h.ok old _ _)
    refine within_of (fun x k hk => ?_) fun x k hk => ?_
    · rw [ran.out, short x k hk]; rfl
    · rw [ran.out]
      cases x
      case tieMask => exact if_neg fun e => by simp only [room.eq_def, if_pos e.1] at hk; omega
      case tagTest => exact if_neg fun e => by simp only [room.eq_def, if_pos e.1] at hk; omega
      case macKeys =>
        refine if_neg fun e => ?_
        simp only [room.eq_def] at hk
        split_ifs at hk e <;> dsimp only at hk e <;> omega
      case nonce τ =>
        refine if_neg fun e => ?_
        have := (ran.nx τ e.1).1
        simp only [room.eq_def, if_neg (show X.d.task.attempts ≠ 0 by omega), ran.told, e.1, if_true] at hk
        omega
      all_goals rfl
  · have pos : X.d.task.attempts ≠ 0 := by
      have hok := h.ok.task; have hk := h.ok.packed
      generalize X.d.task = t at hok hk
      cases t with
      | batch S key K => obtain ⟨K, k, w, T3⟩ := K; have := hok.2.2.2.1; simp only [Task.attempts]; omega
      | _ => exact absurd rfl hk
    rw [h.out]
    refine within_of (fun x k hk => ?_) fun x k hk => ?_
    · rw [room_batch pos] at hk
      have : (Packed.outs X.d.task X.d.reply).shared x k = 0 := by
        cases x
        case keyMask => exact short_below _ _ k hk
        case macKeys => exact short_below (S := Affine) X.d.task.macCount.1 (fun n => cell true (Packed.mid X.d.task + n)) k hk
        case nonce τ =>
          rcases e : Packed.coinOf X.d.task X.d.reply τ with _ | f <;> simp only [batchSize, Packed.ended, Packed.outs, e] at hk ⊢
          · rfl
          · exact (if_pos rfl).trans (short_below (S := Affine) 2816 _ k hk)
        case cross τ =>
          rcases e : Packed.coinOf X.d.task X.d.reply τ with _ | f <;> simp only [batchSize, Packed.ended, Packed.outs, e] at hk ⊢
          · simp
          · exact if_neg fun l => by simp at hk; omega
        case noise τ =>
          rcases e : Packed.coinOf X.d.task X.d.reply τ with _ | f <;> simp only [batchSize, Packed.ended, Packed.outs, e] at hk ⊢
          · rfl
          · exact short_coin e k hk
        all_goals rfl
      show Packed.eval _ i o _ = 0
      rw [this]; rfl
    · cases x
      case macKeys => exact if_neg fun e => by simp only [room.eq_def, if_neg pos] at hk; omega
      case nonce τ =>
        refine if_neg fun e => ?_
        obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 e.1
        simp only [room.eq_def, if_neg pos, Packed.ended, Packed.outs, hf, Option.map_some, Option.isSome_some, if_true] at hk
        omega
      all_goals rfl
end MoulinHelped.Adaptive.More
