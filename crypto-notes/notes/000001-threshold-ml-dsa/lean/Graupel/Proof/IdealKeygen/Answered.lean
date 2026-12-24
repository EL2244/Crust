import Graupel.Proof.Tamper.Late
import Graupel.Proof.Top.OutBase
import Graupel.Statement.IdealKeygen.Claim
open Common.Hop
/-! # Graupel after the ideal key generation: a longer record excuses more messages -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (Short mm bm)
open Graupel.Tamper.Release (Test entries)
open Graupel.Release (Entry)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
attribute [local irreducible] Short

theorem entries_sub (test : Test E) (κ g x r) : entries F T N test κ g x r ⊆ entries F T N (fun _ _ _ _ _ => True) κ g x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, x⟩
  any_goals exact List.Subset.refl _
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals exact List.Subset.refl _
  unfold entries
  dsimp only
  cases State.run (g.state i) run with
  | told t rid view live =>
    intro e h
    obtain ⟨a, m, u⟩ := List.mem_filterMap.1 h
    obtain ⟨k, hk, u⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨l, hl, u⟩ := Option.bind_eq_some_iff.1 u
    refine List.mem_filterMap.2 ⟨a, m, Option.bind_eq_some_iff.2 ⟨k, hk, Option.bind_eq_some_iff.2 ⟨l, hl, ?_⟩⟩⟩
    split_ifs at u
    exact (if_pos trivial).trans u
  | _ => exact fun _ h => h
theorem step_le {γ : Type} (q : Prog Oracle Oracle.Ans γ) {f f' : γ → Prog Oracle Oracle.Ans Prop}
    (h : ∀ r W, lazy Oracle.dist (f r) W True ≤ lazy Oracle.dist (f' r) W True) (W) :
    lazy Oracle.dist (q >>= f) W True ≤ lazy Oracle.dist (q >>= f') W True := by
  rw [lazy_bind, lazy_bind, PMF.bind_apply, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun r => mul_le_mul_right (h ..) _
theorem map_le {γ δ δ' : Type} (q : Prog Oracle Oracle.Ans γ) {φ : γ → δ} {φ' : γ → δ'} {f f'}
    (h : ∀ r W, lazy Oracle.dist (f (φ r)) W True ≤ lazy Oracle.dist (f' (φ' r)) W True) (W) :
    lazy Oracle.dist ((φ <$> q).bind f) W True ≤ lazy Oracle.dist ((φ' <$> q).bind f') W True :=
  (congrArg (lazy _ · W True) (bm φ q f)).trans_le ((step_le q h W).trans_eq (congrArg (lazy _ · W True) (bm φ' q f')).symm)
/-- The rest of the game, from the state s. -/
def rest (test : Test E) (p : Prog (Call F T N) (Reply F T N) (Forgery types))
    (s : Bool × (Bool × Keys × Config (scheme F T N)) × List Entry) : Prog Oracle Oracle.Ans Prop :=
  p.serve (answer F T N C test) s >>= fun r =>
    (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> Graupel.Release.goal F T N r.2.2.2 r.1 r.2.2.1.2.2
theorem rest_le (test : Test E) (p) : ∀ b u l l' W, l ⊆ l' → lazy Oracle.dist (rest F T N C (fun _ _ _ _ _ => True) p (b, u, l')) W True ≤
    lazy Oracle.dist (rest F T N C test p (b, u, l)) W True := by
  induction p with
  | ret a =>
    intro b u l l' W sub
    refine (congrArg (lazy _ · W True) (mm ..)).trans_le (le_of_le_of_eq (step_le _ (fun v W => ?_) W)
      (congrArg (lazy _ · W True) (mm ..).symm))
    have up {w y z c r} (h : Graupel.Release.Released F T N l w y z c r) : Graupel.Release.Released F T N l' w y z c r :=
      h.imp_right (.imp fun _ => .imp_right fun m => sub m)
    have one {x y : Prop} (h : x → y) : PMF.pure x True ≤ PMF.pure y True := by
      by_cases u : x <;> simp [u, h]
    refine one (.imp_right (.imp_right (.imp_right ?_)))
    exact fun h y z k m ⟨r, own, enough, all, exact⟩ => h y z k m ⟨r, own, enough.trans (card_le_card fun c n =>
      mem_filter.2 ((mem_filter.1 n).imp_right (.imp_left up))), fun c n v => up (all c n v), exact⟩
  | draw q k ih => exact fun b u l l' W sub => step_le (sample q) (fun c W => ih c b u l l' W sub) W
  | ask x k ih =>
    intro b u l l' W sub
    refine (congrArg (lazy _ · W True) (Law.bind_assoc ..)).trans_le (le_of_le_of_eq ?_ (congrArg (lazy _ · W True) (Law.bind_assoc ..).symm))
    rcases x with x | c <;> simp only [answer] <;> split_ifs
    · rcases x with x | d <;> simp only [Tamper.Release.answer, mm] <;> refine map_le _ (fun r W => ?_) W <;>
        refine ih _ _ _ _ _ W ?_
      exacts [List.append_subset.2 ⟨fun _ m => List.mem_append_left _ (entries_sub F T N test _ _ _ _ m),
        fun _ m => List.mem_append_right _ (sub m)⟩, sub]
    · exact ih _ _ _ _ _ W sub
    · exact ih _ _ _ _ _ W sub
    · refine map_le _ (fun r W => ?_) W
      exact ih _ _ _ _ _ W fun _ m => m
theorem answered : Answered := fun E F T N C A test => by
  unfold forge Env.Pr
  rw [Out.law_random, Out.law_random]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (step_le _ (fun y W => rest_le F T N C test _ _ _ _ _ W fun _ m => m) _)
end Graupel.IdealKeygen
