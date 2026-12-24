-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpBriefVeil`.
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Adaptive.Static.Model.Claims
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxPlan
import MoulinHelped.Adaptive.Static.Proof.Packed.Base
open Moulin MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpBrief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief (rows Flat back)
variable {G : Setup} {s s' : State G} {a a' : OnlineRun G} {u : Vals} {d : Transcript G}

def err (s : State G) (d : Transcript G) (k : ℕ) : Vals := (d.past.getD k {}).sum - (s.fast.notes.lookup (back d (k + 1))).getD 0
theorem err_congr {k : ℕ} (h : s'.fast.notes.lookup (back d (k + 1)) = s.fast.notes.lookup (back d (k + 1))) : err s' d k = err s d k := by
  rw [err, h, err]
def shutting (d : Transcript G) (gv : ℕ → Option Fp) : List ℕ := (d.past.getD 3 {}).request.1.filter (gv · ≠ none)
def Clear (s : State G) (d : Transcript G) (gv : ℕ → Option Fp) (b : ℕ) : Prop :=
  (∀ g < 1536, (err s d 2 (1536 * (d.past.getD 3 {}).request.1.idxOf ((shutting d gv).getD b 0) + g)).2 = 0) ∧
    (err s d 1 b).1 = 0 ∧ ∀ g < 4, (err s d 0 (4 * b + g)).1 = 0
def accOn (r : Row) (gv : ℕ → Option Fp) (τ : ℕ) (o : OutputShares) : Fp :=
  ∑ j ∈ range 120 with Admitted r ((gv τ).getD 0) j, (o (.noise τ) (1 + j)).1
def Open (s : State G) (a : OnlineRun G) (gv : ℕ → Option Fp) (b : ℕ) : Prop :=
  Clear s a.transcript gv b ∧ accOn a.transcript.task.row gv ((shutting a.transcript gv).getD b 0) (s.secrets a) = 1
theorem veil_shut (gv) : s.macMask a u (.release gv) =
    cut (1280 * (shutting a.transcript gv).length, 0) fun k => if Open s a gv (k / 1280) then 0 else u k := by
  simp only [State.macMask]
  refine congrArg (cut _) (funext fun k => ?_)
  exact if_congr ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩⟩ rfl rfl
variable (e : a'.transcript = a.transcript)
include e
theorem veil_acc (gv) (h1 : s'.fast.notes.lookup (back a.transcript 1) = s.fast.notes.lookup (back a.transcript 1))
    (h2 : s'.fast.notes.lookup (back a.transcript 2) = s.fast.notes.lookup (back a.transcript 2)) : s'.macMask a' u (.accept gv) = s.macMask a u (.accept gv) := by
  unfold back at h1 h2
  simp only [State.macMask, e, zero_add, Nat.reduceAdd, h1, h2]
omit e
theorem veil_gv_fst (c k) : (s.macMask a u (.testValue c) k).1 = 0 := by simp [State.macMask, cut]
theorem clear_congr {gv b} (h : ∀ k ∈ [1, 2, 3], s'.fast.notes.lookup (back d k) = s.fast.notes.lookup (back d k)) :
    Clear s' d gv b ↔ Clear s d gv b := by
  rw [Clear, Clear, err_congr (h 1 (by simp)), err_congr (h 2 (by simp)), err_congr (h 3 (by simp))]
theorem shut_shift {gv} {X X' : Vals} (e : a'.transcript = a.transcript) (len : (shutting a.transcript gv).length ≤ 32)
    (same : ∀ b < (shutting a.transcript gv).length, Open s' a' gv b ↔ Open s a gv b)
    (fits : X - X' = cut (1280 * (shutting a.transcript gv).length, 0) (X - X'))
    (zero : ∀ k < 1280 * (shutting a.transcript gv).length, Open s a gv (k / 1280) → ((X - X') k).1 = 0) (u : Flat) :
    X' + s'.macMask a' (nth (u + fun k : Fin (2 ^ 21) => (X - X') k)) (.release gv) = X + s.macMask a (nth u) (.release gv) := by
  rw [veil_shut, veil_shut, e, ← sub_add_cancel X X', add_comm (X - X'), add_assoc, add_sub_cancel_left]
  refine congrArg _ (funext fun k => Prod.ext ?_ ?_)
  · simp only [cut, Pi.add_apply, Prod.fst_add]
    by_cases hk : k < 1280 * (shutting a.transcript gv).length
    · have big : k < 2 ^ 21 := by omega
      rw [if_pos hk, if_pos hk, if_congr (same _ (by omega)) rfl rfl]
      by_cases o : Open s a gv (k / 1280)
      · rw [if_pos o, if_pos o, zero k hk o]; simp
      · rw [if_neg o, if_neg o]
        simp only [nth, dif_pos big, Pi.add_apply, Prod.fst_add, add_comm]
    · rw [if_neg hk, if_neg hk, fits]; simp only [cut, if_neg hk, add_zero]
  · rw [Pi.add_apply, fits]; simp [cut]
end MoulinHelped.Adaptive.UpBrief
