import Common.Hops.Proof.LawVal
import Rime.Mldsa87.Statement.Claims
import Rime.Proof.Core.Cut
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen
open Shared.Games.Roster.Core (val_cut)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}

section
variable {Q α : Type} {R : Q → Type}
theorem cut_keeps (p : Q → Bool) (d : α) {c : Q → Bool} {A : Prog Q R α} :
    ∀ {m} (n : ℕ), Law.Calls c A m → Law.Calls c (Roster.Core.cut p d A n) m := by
  induction A with
  | ret a => intros; trivial
  | draw l k ih => exact fun n h b s => ih b n (h b s)
  | ask x k ih =>
    intro m n h
    unfold Roster.Core.cut
    split_ifs
    · trivial
    · exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem cut_calls (p : Q → Bool) (d : α) (A : Prog Q R α) : ∀ n, Law.Calls p (Roster.Core.cut p d A n) n := by
  induction A with
  | ret a => intros; trivial
  | draw l k ih => exact fun n b _ => ih b n
  | ask x k ih =>
    intro n
    unfold Roster.Core.cut
    split_ifs with e
    · trivial
    · refine ⟨?_, fun r => ih r _⟩
      cases h : p x
      · simp
      · have : n ≠ 0 := fun z => e ⟨h, z⟩
        simp; omega
end
theorem final_eq (k : Counts) (least weak) (a : Output ρ W) (n : ℕ) (s : State ρ W) :
    final k least weak (a, n) s = (· && decide (n ≤ k.qH)) <$> final k least weak (a, 0) s := by
  unfold final
  cases s.description with
  | none => rfl
  | some p =>
    refine Eq.trans ?_ (Law.bind_assoc _ _ _).symm
    refine congrArg (Prog.bind _) (funext fun o => ?_)
    cases o with
    | none => rfl
    | some g =>
      refine Eq.trans ?_ (Law.bind_assoc _ _ _).symm
      refine congrArg (Prog.bind _) (funext fun b => congrArg Prog.ret ?_)
      simp only [Nat.zero_le, and_true, ← Bool.decide_and, and_assoc]
theorem fin_eq (x) (Φ : Face (signer ρ W)) (k : Counts) (least weak) (a : Output ρ W) (n : ℕ) (s : State ρ W × Tab Φ.V) :
    (game x Φ k least weak).fin (a, n) s =
      avg (lazy Φ.ν ((final k least weak (a, 0) s.1).via Φ.text) s.2) fun b => indB (b && decide (n ≤ k.qH)) := by
  simp only [Game.fin, game, Game.on, raise_lower]
  rw [final_eq, Hop.via_map, lazy_map, map_true]
theorem printed_le (x) (Φ : Face (signer ρ W)) (k : Counts) (least weak) (d) (A : Player Φ (Output ρ W)) :
    printed x Φ k least weak A ≤ chance x Φ k least weak (capped k d A) := by
  have pos : 0 ≤ chance x Φ k least weak (capped k d A) := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff pos, printed, chance, valued, valued]
  refine avg_le_avg fun y _ => val_cut (p := Sum.isLeft) (N := k.qH) d ?_ ?_ (A y.1.1) 0 _ (Nat.zero_le _)
  · intro a n (s : State ρ W × Tab Φ.V) e
    refine (fin_eq x Φ k least weak a n s).trans (le_antisymm ((avg_le_avg fun b _ => ?_).trans (avg_const _ 0).le) bot_le)
    simp [indB, e.not_ge]
  · intro a n (s : State ρ W × Tab Φ.V)
    refine (fin_eq x Φ k least weak a n s).le.trans ((avg_le_avg fun b _ => ?_).trans (fin_eq x Φ k least weak a 0 s).ge)
    cases b <;> cases decide (n ≤ k.qH) <;> simp [indB]
theorem printed_of (H : Counted) : Printed := fun ρ hρ W C' ld y f oy x k weak N ok u w hw whole A d n =>
  (printed_le x _ k True weak d A).trans (((H ρ hρ W C' ld y f oy x k weak _ N ok u).2 w hw whole) (capped k d A)
    ⟨k.qH, rfl, fun _ => cut_calls _ _ _ _⟩ fun i => cut_keeps _ _ _ (n i)).2
end Rime.Mldsa87.MaskedForm.Model
