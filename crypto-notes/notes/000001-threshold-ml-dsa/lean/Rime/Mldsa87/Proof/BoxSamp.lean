import Common.Hops.Proof.Eval
import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.BoxPlan
import Rime.Proof.Box.OneLawSamp
open Common.Hop Common.Hop.Moment Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Core (xp Lands Mom order_one xp_mono xp_zero)
open Rime.Mldsa87.Tokens (Head realHead)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W)) {κ : Type}
def Steady (s t : Front ρ W κ) : Prop := t.book.next = s.book.next ∨ t.book.next = s.book.next + 1 ∧ s.book.next < W.qC
theorem common_next (x : Call ρ W) (s : Front ρ W κ) : Lands Deep.law (fun r => r.2.book.next = s.book.next) (common C' x s) := by
  cases x with
  | deal img => refine .pure ?_; unfold Front.deal; split_ifs <;> rfl
  | load i E => refine .pure ?_; unfold Front.load; split; dsimp only; split_ifs; all_goals rfl
  | activate tk total lists => refine .pure ?_; simp only [Front.activate, Book.activate]; split; split_ifs; all_goals rfl
  | f | gm | ct | digits | offset => exact .map (.all _ fun _ => rfl)
  | tries | commit | ask | askOff => exact .pure rfl
theorem fresh_lt {s : Front ρ W κ} {i S n} (h : s.fresh i S = some n) : s.book.next < W.qC := by
  have := (Option.filter_eq_some_iff.1 h).1
  unfold Book.fresh at this; split_ifs at this with e; exact e
theorem any {β γ : Type} {P : γ → Prop} {p : D ρ W β} {f : β → D ρ W γ} (h : ∀ b, Lands Deep.law P (f b)) : Lands Deep.law P (p >>= f) :=
  .bind (.all (P := fun _ => True) _ fun _ => trivial) fun b _ => h b
theorem holding_next (exact H serves) (x : Call ρ W) (s : Front ρ W (Kept ρ W)) :
    Lands Deep.law (fun r => Steady s r.2) (holding C' exact H serves x s) := by
  cases x with
  | commit i S =>
    simp only [holding]; split
    · rename_i n e
      refine any fun v => ?_
      split_ifs
      exacts [.pure (.inr ⟨rfl, fresh_lt e⟩), .map (.all _ fun _ => .inr ⟨rfl, fresh_lt e⟩), .map (.all _ fun _ => .inr ⟨rfl, fresh_lt e⟩)]
    · exact .pure (.inl rfl)
  | ask n tk mu =>
    simp only [holding]; split
    · refine any fun u => ?_
      cases u with
      | none => exact .pure (.inl rfl)
      | some u =>
        refine any fun v => ?_
        cases v with
        | none => exact .pure (.inl rfl)
        | some v =>
          refine any fun p => .map (.sample fun r hr => ?_)
          obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
          exact .inl rfl
    · exact .pure (.inl rfl)
  | askOff n ct c =>
    simp only [holding]; split
    · refine any fun v => ?_
      split_ifs
      exacts [.pure (.inl rfl), .map (.all _ fun _ => .inl rfl)]
    · exact .pure (.inl rfl)
  | _ => exact (common_next C' _ s).mono fun _ h => .inl h
theorem bodies_moment {a : ℝ} (H : Holds ρ a) :
    Hop.moment 16384 (bodies ρ false) (bodies ρ true) 1 ≤ xp (ρ.slots * (16383 * vector)) :=
  (moment_map order_one ..).trans (Core.moment_each_xp order_one fun j => by
    have := (H.slot j).2; rwa [Core.fig_moment] at this)
theorem first_mom (G : Mat → Prop) (x : Kept ρ W)
    (h0 : Hop.moment 16384 ρ.dist.given ρ.dist.exact 1 ≤ xp (16383 * vector)) :
    Mom Deep.law 16384 (opening (W := W) false G x) (opening true G x) 1 (xp (16383 * vector)) := by
  unfold opening
  refine .bind order_one (u := fun _ => xp (16383 * vector)) (.same order_one (.all _ fun _ => le_rfl)) fun i => ?_
  refine .bind order_one (u := fun _ => xp (16383 * vector)) (.same order_one (.all _ fun _ => le_rfl)) fun r => ?_
  exact .bind order_one (u := 1) (.sample order_one h0) fun _ => .same order_one (.all _ fun _ => le_rfl)
theorem samples (G : Given) : Samples := fun ρ W C' _ _ _ _ B fine _ _ _ guard => by
  have H := G.fig.1 ρ fine 2 le_rfl
  have v0 : 0 ≤ vector := by unfold vector; positivity
  have h0 := H.piece.2; have h1 := bodies_moment H
  rw [Core.fig_moment] at h0
  set c := ρ.slots * (16383 * vector) with hc
  have c0 : 0 ≤ c := by positivity
  have still (x s) : Mom Deep.law 16384 (holding C' true (real ρ true) (fun _ => True) x s) (holding C' true (real ρ true) (fun _ => True) x s)
      (fun r => xp (s.book.next * c - r.2.book.next * c)) 1 :=
    .same order_one ((holding_next C' _ _ _ x s).mono fun r h => Core.xp_le_one (by
      rcases h with h | ⟨h, -⟩ <;> rw [h] <;> push_cast <;> linarith))
  refine (Core.renyi_on G.tools order_one _ (fun s => s.book.next * c) (·.book.next ≤ W.qC) (16383 * vector) (W.qC * c) ?_
    (any fun i => any fun r => any fun s => .pure ⟨Nat.zero_le _, by positivity⟩)
    (fun x s i => (holding_next C' _ _ _ x s).mono fun _ h => by rcases h with h | ⟨h, l⟩ <;> rw [h] <;> omega) (fun x s i => ?_)
    (fun t i => mul_le_mul_of_nonneg_right (by exact_mod_cast i) c0) B).trans
    (mul_le_mul_of_nonneg_right (Core.exp_order (le_of_eq (by unfold Row.lossS; rw [hc]; push_cast; ring))
      (by unfold Row.lossS; positivity)) (Real.rpow_nonneg (chance_nonneg _ _) _))
  · exact first_mom _ _ h0
  cases x with
  | commit j S =>
    simp only [holding]
    split
    · refine .bind order_one (u := 1) (.same order_one (.all _ fun _ => le_rfl)) fun v => ?_
      have e : xp (s.book.next * c - ((s.book.next + 1 : ℕ) : ℝ) * c) = xp (-c) := by push_cast; congr 1; ring
      split_ifs
      · exact .same order_one (.pure (e.trans_le (Core.xp_le_one (by linarith))))
      · exact .map order_one (.mono (.sample order_one (Core.moment_xp ((moment_map order_one ..).trans h1) (by linarith : c + -c ≤ 0)))
          (fun _ => e.le) le_rfl)
      · exact .map order_one (.mono (.sample order_one (Core.moment_xp h1 (by linarith : c + -c ≤ 0))) (fun _ => e.le) le_rfl)
    · exact .same order_one (.pure (by simp [xp_zero]))
  | _ => exact still _ s
end Rime.Mldsa87.Box
