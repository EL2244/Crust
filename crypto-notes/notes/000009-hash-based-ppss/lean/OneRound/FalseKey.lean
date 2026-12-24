import OneRound.Plain

/-! A false key needs a second point of `H₂` with the check value. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

theorem Pr_le_of_slices {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B] (e : A × B ≃ Ω) {p : Ω → Prop} {r : ℝ}
    (pos : 0 ≤ r) (h : ∀ a, Pr (fun b => p (e (a, b))) ≤ r) : Pr p ≤ r := by
  rw [← Pr_equiv e, Pr_prod]
  exact expect_le_of_nonneg pos fun a _ => h a

theorem Pr_congr {Ω : Type} {i j : Fintype Ω} {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : @Pr Ω i p = @Pr Ω j q := by
  rw [Subsingleton.elim i j, funext fun ω => propext (h ω)]

namespace Scheme.Game

variable {X : Type} {Y : X → Type} {Server W V Pt : Type} {T : ℕ} {P : Scheme Y Server T W V} {G : P.Game}
  (hpt : X → Option Pt) (cpt : P.Client → (Server → Option P.Rep) → Option Pt)

/-- The point of `H₂` that a move reads: `hpt` gives it for a query, `cpt` for a step of a client. -/
noncomputable def Run.point (s : G.Run) : G.Move → Option Pt
  | .query y _ => hpt y
  | .advance c _ =>
    match s.client c with
    | none => none
    | some now => if s.Waits c then none else cpt now (s.replies c)
  | _ => none

def Col (H : Pt → V × V) (y₀ : Pt) (s : G.Run) (x : G.Move) : Prop :=
  ∃ y, s.point hpt cpt x = some y ∧ y ≠ y₀ ∧ (H y).1 = (H y₀).1

variable {hpt cpt} {qS qH qU : ℕ}

theorem point_advance {s : G.Run} {c m now} (e : s.client c = some now) (w : ¬ s.Waits c) :
    s.point hpt cpt (.advance c m) = cpt now (s.replies c) := by simp [Run.point, e, w]

theorem Pr_col [Fintype (Pt → V × V)] [Fintype V] [Nonempty V] (y₀ : Pt) (A : V × V → Alg (Move.Seen (G := G)) Bool)
    (H : (Pt → V × V) → G.Plain) (Link : (Pt → V × V) → G.C → Option P.Client → (Server → Option P.Req) → Prop)
    (init : ∀ h c, Link h c none fun _ => none)
    (start : ∀ h c S sent, Link h c none sent → Link h c (some (P.start S)) sent)
    (next : ∀ h c m now sent replies, Link h c (some now) sent → (H h).From c sent replies →
      Link h c (some ((H h).next c m now replies).1) ((H h).next c m now replies).2.1)
    (ask : ∀ h h' y, (∀ p, hpt y = some p → h' p = h p) → (H h').ask y = (H h).ask y)
    (rest : ∀ h h', h' y₀ = h y₀ → (H h').serve = (H h).serve ∧ (H h').key = (H h).key ∧ (H h').hide = (H h).hide)
    (step : ∀ h h' c m now r, (∀ p, cpt now r = some p → h' p = h p) → (H h').next c m now r = (H h).next c m now r)
    (counted : ∀ y, hpt y ≠ none → P.Counted y)
    (tests : ∀ h (s : G.Run) c now, Link h c (some now) (s.sent c) → cpt now (s.replies c) ≠ none → s.Tests c) :
    Pr (fun h => (A (h y₀)).Ever (H h).step (·.Within qS qH qU) (Col hpt cpt h y₀) (Run.init G)) ≤
      (qH + qU) / Fintype.card V := by
  refine (Pr_collision y₀ A (fun h => (H h).step) _ (Run.point hpt cpt) (fun h => (H h).Sound (Link h))
    (fun s => s.hashes + s.tests) (qH + qU) _ (fun h => .init (init h)) rfl
    (fun h s x hs => hs.step x (start h) (next h)) ?_ ?_ fun s hs => Nat.add_le_add hs.2.1 hs.2.2).trans_eq (by simp)
  · intro h h' s x e₀ e
    obtain ⟨a, b, c⟩ := rest h h' e₀
    refine Plain.step_congr _ _ _ _ (fun y hy ex => ask h h' y (by subst ex; exact e)) a fun c' m now ex hc w => ?_
    subst ex
    rw [point_advance hc w] at e
    rw [step h h' _ _ _ _ e, b, c]
    exact ⟨rfl, rfl⟩
  · intro h s x hs
    have mono := (H h).le_step s x
    split_ifs with e
    · omega
    · cases x with
      | query y hy => simp [Plain.step, Run.hashes, counted y e]
      | advance c m =>
        cases hc : s.client c with
        | none => simp [Run.point, hc] at e
        | some now =>
          by_cases w : s.Waits c
          · simp [Run.point, hc, w] at e
          · rw [point_advance hc w] at e
            have := tests h s c now (hc ▸ (hs c).2) e
            simp only [Plain.step, hc, w, ite_false, Run.moved, ite_eq_left this, Run.hashes]
            omega
      | _ => simp [Run.point] at e

theorem not_wrong {h : Pt → V × V} {y₀ : Pt} {H : G.Plain} {ok : G.Run → Prop}
    {Link : G.C → Option P.Client → (Server → Option P.Req) → Prop} (init : ∀ c, Link c none fun _ => none)
    (start : ∀ c S sent, Link c none sent → Link c (some (P.start S)) sent)
    (next : ∀ c m now sent replies, Link c (some now) sent → H.From c sent replies →
      Link c (some (H.next c m now replies).1) (H.next c m now replies).2.1)
    (false_key : ∀ c m now sent replies k, Link c (some now) sent → H.From c sent replies →
      (H.next c m now replies).2.2 = some (some k) → k ≠ H.key →
      ∃ y, cpt now replies = some y ∧ y ≠ y₀ ∧ (h y).1 = (h y₀).1)
    (A : Alg (Move.Seen (G := G)) Bool) (never : ¬ A.Ever H.step ok (Col hpt cpt h y₀) (Run.init G)) :
    ¬ (A.drive H.step ok (Run.init G)).2.wrong := by
  refine (Alg.drive_inv (Good := fun s => H.Sound Link s ∧ ¬ s.wrong) (fun s x hs _ good => ⟨hs.1.step x start next, ?_⟩)
    A _ ⟨.init init, id⟩ never).2
  cases x with
  | advance c m =>
    simp only [Plain.step]
    split
    · exact hs.2
    · rename_i now hc
      split_ifs with w
      · exact hs.2
      · rintro (e | ⟨k, e, ne⟩)
        · exact hs.2 e
        · exact good (by
            rw [Col, point_advance hc w]
            exact false_key c m now _ _ k (hc ▸ (hs.1 c).2) (hs.1.replies c) e ne)
  | _ => simp only [Plain.step]; (try split) <;> (try split_ifs) <;> exact hs.2

end Scheme.Game

end OneRound
