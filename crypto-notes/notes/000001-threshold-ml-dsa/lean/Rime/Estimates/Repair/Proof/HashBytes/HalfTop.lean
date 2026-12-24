import Common.OracleGames.Proof.Chains
import Rime.Estimates.Repair.Proof.HashBytes.HalfBound
import Rime.Estimates.Repair.Proof.MoveCount
open Common.Hop Rime.Estimates.Repair.Still.Keygen
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Moves (moves)
variable {G : Setting} {T : Signer G}
theorem Halving.rec_profile : (toRec T).Profile Call.isOra Call.isOra id := fun x s o => by
  cases x with
  | ora z => exact ⟨call (Sum.inl (Call.ora z)), rfl, fun _ => weigh_below rfl le_rfl⟩
  | _ => cases o
variable [M : Caps]
theorem Halving.passed (tl : Tools) {A : Repair.Attacker T} {v : Gains} {N m : ℕ} (hv : v.Bounds Call.isOra A)
    (hN : Sends Call.isOra A N) (le : (8 * G.n + 16) * (N + 2) ≤ m) : (v.under id m).Bounds Still.Call.isOra ((moves 0 T).run A) ∧
      Sends Still.Call.isOra ((moves 0 T).run A) (2 * (N + 2)) := by
  obtain ⟨rd, st, msg, -, -, -⟩ := Moves.counts G T 0
  have pro := (tl.solves _ _ _ _ _ _ _ _ _ (moves 0 T) _ _ _ _ _ rd).1
  have any (c) : (moves 0 T).Steps Call.isOra c (fun _ => True) (8 * G.n + 16) :=
    ⟨fun i => spends_of (Cost.any (Law.calls_iff.2 (st.first i)) c) (leaves_true _),
      fun x s o _ => spends_of (Cost.any (Law.calls_iff.2 (st.host x s o trivial)) c) (leaves_true _),
      fun a s _ => Cost.any (st.last a s trivial) c⟩
  have ne : Nonempty (moves 0 T).σ := ⟨⟨fun _ => none, none, [], 0, [], [], [], [], 0, [], [], [], [], [], false⟩⟩
  have ps := tl.passes _ _ _ _ _ _ _ _ (moves 0 T) _ _ _ pro
  have o (c) := tl.owns _ _ _ _ _ _ _ _ (moves 0 T) _ c A N hN
  exact ⟨ps.1 ne A v _ ((o _).2.2 _ m le ((o _).1 _ _ (any _))) hv, ps.2.1 A _ ((o _).1 _ _ msg)⟩
open Rime.Estimates.Repair.Whole.Halving in
theorem halves (tl : Tools) : Halves := by
  intro G T C' ld w B v N fit pos hv hN n μ
  have : Nonempty (toRec T).σ := ⟨none⟩
  have p := tl.passes _ _ _ _ _ _ _ _ (toRec T) _ _ _ rec_profile
  have o (m) := tl.owns _ _ _ _ _ _ _ _ (toRec T) _ m B N hN
  have hv' : v.Bounds Call.isOra ((toRec T).run B) := by
    have := p.1 ‹_› B v 0 ((o _).2.1 (fun _ _ => 0) 0 ⟨fun _ => le_rfl, fun x s m n => ?_, fun _ _ _ => trivial⟩) hv
    · simpa only [Gains.under, id, mul_zero, add_zero] using this
    · cases x <;> first | exact (n rfl).elim | exact ⟨le_rfl, fun _ => le_rfl⟩
  have hN' : Sends Call.isOra ((toRec T).run B) N :=
    p.2.1 B N ((o _).2.1 (fun _ m => m) N ⟨fun _ => le_rfl, fun x s m n => by
      cases x <;> first | exact (n rfl).elim | exact ⟨Nat.le_add_left 1 m, fun _ => le_rfl⟩, fun _ _ _ => trivial⟩)
  have s := Moves.Seed.AnyEnd.seeds tl fit seen (n := n) (fun f q => (Still.Keygen.cost_map _ (Still.Keygen.cost_elim
    (Still.Keygen.cost_pure _) fun p => Still.Keygen.cost_check p f.recoveryData)).le (by omega)) hv' hN' (Nat.le_mul_of_pos_left _ two_pos)
  have big : 8 * G.n + 16 ≤ Keygen.work G w := by
    have := Still.Keygen.Shell.le_work (G := G) w
    have : G.n ≤ G.width := Nat.le_add_right ..
    unfold Keygen.work; omega
  obtain ⟨hB, hM⟩ := Halving.passed tl (m := Keygen.calls G w N) hv' hN' (Nat.mul_le_mul_right _ big)
  have b := Still.Keygen.Shell.Told.opened_bound tl fit hB hM (n := Keygen.calls G w N) (by
    unfold Keygen.calls Keygen.work Still.Keygen.calls; nlinarith [Nat.zero_le (Still.Keygen.work G w * N)])
  have e : Keygen.calls G w N + 1 * Keygen.calls G w N = n := by simp only [n]; omega
  simp only [Gains.under, id, e] at b
  refine (handed tl fit.count B).trans ((chains.2.2.2 _ _ _ _ (chance_nonneg ..) s).trans ?_)
  have x := (pos 1 n).1 μ (by positivity)
  simp only [Nat.cast_add]
  refine pow_le_pow_left₀ (by have := x.1; simp only [μ] at this; positivity) (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl) 2
  simp only [μ]; linarith
end Rime.Estimates.Repair.Whole
