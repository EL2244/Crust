import Flurry.Proof.BoxDefs
import Common.Laws
import Common.OracleGames.Statement.Hide
import Common.Dist
import Common.OracleGames.Proof.Law
import Common.Prog
import Common.Tools.Mean
import Common.Oracle
/-! # World false of the box's host is the late world

Each value at a number and each secret is read first at the step where the late world draws it. -/
noncomputable section
open Common
namespace Flurry.Box
open Classical Function
open scoped ENNReal
variable {St Sd : Type} {Y : St → Type} [Fintype Sd] [Nonempty Sd] (ν : (s : St) → PMF (Y s)) (m : ℕ)

theorem put_other {Z : Type} {V : Z → Type} {i : DecidableEq Z} {T : Tab V} {z z' : Z} {v : Option (V z)} (e : z' ≠ z) :
    @update _ _ i T z v z' = T z' := update_of_ne e ..
theorem put_same {Z : Type} {V : Z → Type} {i : DecidableEq Z} {T : Tab V} {z : Z} {v : Option (V z)} :
    @update _ _ i T z v z = v := update_self ..
/-- The tables agree at openings, and what the host has still to read first is undrawn. -/
structure Alike (B : Box Sd Y) (T : Tab (Bot Sd Y)) (T' : Tab (Ans Sd Y)) : Prop where
  seeds : ∀ p, T (.inr (p.1, .inl p.2)) = T' p
  values : ∀ s n, B.next ≤ n → T (.inr (s, .inr n)) = none
  secrets : ∀ s n, B.next ≤ n ∨ B.made n ≠ none → T (.inl (s, n)) = none
  made : ∀ n, B.made n ≠ none → n < B.next
theorem alike_step (c : Hide.Call (Msg St) (St × Sd)) {B : Box Sd Y} {T T'} (h : Alike B T T')
    (F : (c.Reply (Msg.Reply Sd Y) (Ans Sd Y) × Box Sd Y) × Tab (Bot Sd Y) → ℝ≥0∞)
    (F' : (c.Reply (Msg.Reply Sd Y) (Ans Sd Y) × Box Sd Y) × Tab (Ans Sd Y) → ℝ≥0∞)
    (hF : ∀ r U U', Alike r.2 U U' → F (r, U) = F' (r, U')) :
    mean (lazyT (botLaw ν) ((host ν m).answer false c B) T) F =
      mean (lazyT (V := Ans Sd Y) (fun p => ν p.1) (world ν m true c B) T') F' := by
  have reads (p : St × Sd) (E : Y p.1 × Tab (Bot Sd Y) → ℝ≥0∞) (E' : Y p.1 × Tab (Ans Sd Y) → ℝ≥0∞)
      (hE : ∀ v U U', Alike B U U' → E (v, U) = E' (v, U')) : mean (lazyT (botLaw ν) (read m false B p) T) E =
      mean (lazyT (V := Ans Sd Y) (fun p => ν p.1) ((B.cells p).elim (call p) pure) T') E' := by
    unfold read
    cases B.cells p with
    | some v => exact (mean_pure _ _).trans ((hE v T T' h).trans (mean_pure _ _).symm)
    | none =>
      show mean (lazyT _ (call (Sum.inr (p.1, Sum.inl p.2))) T) E = mean (lazyT _ (call p) T') E'
      cases e : T' p with
      | some v =>
        rw [lazyT_call_some _ e, lazyT_call_some (z := Sum.inr (p.1, Sum.inl p.2)) _ ((h.seeds p).trans e), mean_pure,
          mean_pure]
        exact hE v T T' h
      | none =>
        rw [lazyT_call_none _ e, lazyT_call_none (z := Sum.inr (p.1, Sum.inl p.2)) _ ((h.seeds p).trans e), mean_map,
          mean_map]
        refine mean_congr _ fun v _ => hE v _ _ ⟨fun q => ?_, fun s n hn => ?_, fun s n hn => ?_, h.made⟩
        · by_cases x : q = p
          · subst x; exact put_same.trans (put_same (T := T') (z := q)).symm
          · exact (put_other fun y => x (by simpa [Prod.ext_iff] using y)).trans ((h.seeds q).trans (put_other x).symm)
        · exact (put_other (by simp)).trans (h.values s n hn)
        · exact (put_other (by simp)).trans (h.secrets s n hn)
  rcases c with (⟨s, n⟩ | n) | p | p
  · change mean (lazyT _ (send m (.close s n) B) T) F = _
    unfold send world
    by_cases e : B.next ≤ n ∧ n < m
    · simp only [if_pos e, if_true, lazyT_bind, lazyT_sample, lazyT_pure, mean_bind, mean_map, mean_pure]
      refine mean_congr _ fun sd _ => ?_
      rw [lazyT_call_none (z := Sum.inr (s, Sum.inr n)) _ (h.values s n e.1), mean_map]
      refine mean_congr _ fun v _ => hF _ _ _ ⟨fun q => ?_, fun s' j hj => ?_, fun s' j hj => ?_, fun j hj => ?_⟩
      all_goals dsimp only at *
      · exact (put_other (T := T) (z := Sum.inr (s, Sum.inr n)) (by simp)).trans (h.seeds q)
      · have : n + 1 ≤ j := hj
        exact (put_other (T := T) (z := Sum.inr (s, Sum.inr n)) (by simp; omega)).trans (h.values s' j (by omega))
      · refine (put_other (T := T) (z := Sum.inr (s, Sum.inr n)) (by simp)).trans ?_
        by_cases x : j = n
        · exact h.secrets s' j (.inl (x ▸ e.1))
        · exact h.secrets s' j (hj.imp (fun y : n + 1 ≤ j => by omega) fun y => by simpa [update_of_ne x] using y)
      · show j < n + 1
        by_cases x : j = n
        · omega
        · have := h.made j (by simpa [update_of_ne x] using hj)
          omega
    · simp only [if_neg e, lazyT_pure, mean_pure]
      exact hF _ _ _ h
  · change mean (lazyT _ (send m (.reveal n) B) T) F = _
    unfold send world
    rcases e : B.made n with _ | ⟨s, x, v⟩
    · simp only [e, Option.elim, lazyT_pure, mean_pure]
      exact hF _ _ _ h
    · have hm : B.made n ≠ none := by simp [e]
      simp only [e, Option.elim, if_true, lazyT_bind, lazyT_sample, lazyT_pure, mean_bind, mean_map, mean_pure]
      rw [lazyT_call_none (z := Sum.inl (s, n)) _ (h.secrets s n (.inr hm)), mean_map]
      have other {j} (hj : update B.made n none j ≠ none) : j ≠ n ∧ B.made j ≠ none := by
        by_cases y : j = n
        · subst y; simp at hj
        · exact ⟨y, by rwa [update_of_ne y] at hj⟩
      refine mean_congr _ fun sd _ => hF _ _ _ ⟨fun q => ?_, fun s' j hj => ?_, fun s' j hj => ?_, fun j hj => ?_⟩
      all_goals dsimp only at *
      · exact (put_other (T := T) (z := Sum.inl (s, n)) (by simp)).trans (h.seeds q)
      · exact (put_other (T := T) (z := Sum.inl (s, n)) (by simp)).trans (h.values s' j hj)
      · have lt := h.made n hm
        have ne : j ≠ n := hj.elim (fun y : B.next ≤ j => by omega) fun y => (other y).1
        exact (put_other (T := T) (z := Sum.inl (s, n)) (by simp [ne])).trans (h.secrets s' j (hj.imp id fun y => (other y).2))
      · exact h.made j (other hj).2
  all_goals
    change mean (lazyT _ ((·, B) <$> read m false B p) T) F =
      mean (lazyT _ ((·, B) <$> (B.cells p).elim (call p) pure) T') F'
    rw [lazyT_map, lazyT_map, mean_map, mean_map]
    exact reads p _ _ fun v U U' hU => hF (v, B) U U' hU
theorem alike_run (fin : Bool → ℝ≥0∞) (D : Player Sd Y Bool) : ∀ (B : Box Sd Y) T T', Alike B T T' →
    lval (botLaw ν) ((host ν m).answer false) (fun b _ _ => fin b) D B T =
      lval (V := Ans Sd Y) (fun p => ν p.1) (world ν m true) (fun b _ _ => fin b) D B T' := by
  induction D with
  | ret b => intro B T T' _; exact (lval_ret ..).trans (lval_ret _ _ (fun b _ _ => fin b) b B T').symm
  | draw p k ih => exact fun B T T' h => (lval_draw ..).trans ((mean_congr _ fun b _ => ih b B T T' h).trans (lval_draw ..).symm)
  | ask c k ih =>
    intro B T T' h
    exact (lval_ask ..).trans ((alike_step ν m c h _ _ fun r U U' hU => ih r.1 r.2 U U' hU).trans (lval_ask ..).symm)
theorem later : Later := fun St Sd Y _ _ ν m D => by
  have h := alike_run ν m (fun b => ind (b = true)) D Box.empty (fun _ => none) (fun _ => none)
    ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ e => absurd rfl e⟩
  refine le_of_eq (congrArg ENNReal.toReal ((lazy_run _ _ D _ _ _ true).trans (Eq.trans ?_ (h.trans (Eq.trans ?_
    (lazy_run _ _ D _ _ (fun r => pure _) True).symm)))))
  · congr 1; funext b _ _; cases b <;> simp [out, lazy_pure, ind]
  · congr 1; funext b _ _; cases b <;> simp [lazy_pure, ind]
end Flurry.Box
