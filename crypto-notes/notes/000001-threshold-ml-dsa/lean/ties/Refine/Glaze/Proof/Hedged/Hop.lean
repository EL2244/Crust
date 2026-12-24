import Refine.Glaze.Statement.Hedged
import Common.Tools.Law
/-! # Seeds from a hash under a secret give way to uniform seeds -/
noncomputable section
namespace Refine.Glaze.Play.Hop
open Rust Classical Function Common
open scoped ENNReal
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {Q σ α Ω : Type} {R : Q → Type}
abbrev Label (Y : Setup) := Party Y.ρ × ℕ × Bytes
variable (draws : Q → Option (Label Y)) (refused : (y : Q) → Option (R y)) (fresh : B32 → Q → B32)
  (Early : (y : Q) → R y → Prop) (plain : (y : Q) → σ → PMF (R y × σ))
  (seeding : (y : Q) → B32 → σ → PMF (R y × σ)) (pt : Ω → Label Y → B32 → Bytes)
/-- The host that reads its seeds at the points of own. -/
def host (own : Ω) : (y : Bytes ⊕ Q × B32) → σ × HedgeCells Y → PMF (Two (fun _ => B32) (fun y : Q × B32 => R y.1) y × σ × HedgeCells Y)
  | .inl x, (s, e, used) => (cell e x).map fun r => (r.1, s, r.2, used)
  | .inr (y, u), (s, e, used) => match draws y, refused y with
    | some p, some no => if (p, fresh u y) ∈ used ∨ 2 ^ 61 ≤ p.2.2.length then .pure (no, s, e, used) else
      if ∀ z ∈ (plain y s).support, Early y z.1 then (plain y s).map fun z => (z.1, z.2, e, used) else
      (cell e (pt own p (fresh u y))).bind fun r => (seeding y r.1 s).map fun z => (z.1, z.2, r.2, insert (p, fresh u y) used)
    | _, _ => (plain y s).map fun z => (z.1, z.2, e, used)
/-- A label that some call draws on, with a short message. -/
def Fine (p : Label Y) : Prop := (∃ y, draws y = some p) ∧ p.2.2.length < 2 ^ 61
def Hit (own : Ω) (x : Bytes) : Prop := ∃ p u, Fine draws p ∧ pt own p u = x
/-- The tables agree off the points of own, and points that are not used have no cell. -/
def Near (own : Ω) (e : Bytes → Option B32) (t : HedgeCells Y) : Prop :=
  (∀ x, ¬ Hit draws pt own x → e x = t.1 x) ∧ ∀ p u, Fine draws p → (p, u) ∉ t.2 → e (pt own p u) = none

theorem hop (ν : PMF Ω) {δ : ℝ≥0∞} (φ : α × σ → ℝ≥0∞) (hφ : ∀ r, φ r ≤ 1)
    (seeded : ∀ y s, plain y s = (unif B32).bind (seeding y · s))
    (blind : ∀ y s v, ∀ z ∈ (seeding y v s).support, Early y z.1 → ∀ v', seeding y v' s = .pure z)
    (inj : ∀ own p u p' u', Fine draws p → Fine draws p' → pt own p u = pt own p' u' → (p, u) = (p', u'))
    (guess : ∀ x, mean ν (fun own => ind (Hit draws pt own x)) ≤ δ)
    (p : Prog (Bytes ⊕ Q × B32) (Two (fun _ => B32) fun y : Q × B32 => R y.1) α) :
    ∀ (n : ℕ) s (t : HedgeCells Y) (e : Ω → Bytes → Option B32) (G : Ω → Prop), Law.Calls Sum.isLeft p n →
      (∀ own, G own → Near draws pt own (e own) t) →
      mean ν (fun own => ind (G own) * mean (lawWith (host draws refused fresh Early plain seeding pt own) p (s, e own, t.2)) fun r => φ (r.1, r.2.1)) ≤
        mean (lawWith plain (p.serve (hedging draws refused fresh Early) t) s) (fun r => φ (r.1.1, r.2)) + n * δ := by
  have swap {β : Type} (l : PMF β) (G : Ω → Prop) (f : Ω → β → ℝ≥0∞) :
      mean ν (fun own => ind (G own) * mean l (f own)) = mean l fun b => mean ν fun own => ind (G own) * f own b := by
    rw [← mean_comm]; exact congrArg _ (funext fun own => (mean_mul ..).symm)
  induction p with
  | ret a =>
    intro n s t e G _ _
    refine le_trans (mean_le _ fun own _ => ?_) le_self_add
    simp only [lawWith, Prog.serve, mean_pure]
    exact mul_le_of_le_one_left' (ind_le_one _)
  | draw l k ih =>
    intro n s t e G c near
    simp only [lawWith, Prog.serve, mean_bind]
    rw [swap, ← mean_add_const]
    exact mean_mono _ fun b hb => ih b n s t e G (c b hb) near
  | ask y k ih =>
    intro n s t e G c near
    have pass (y : Q) (u) (k : R y → _) (ih : ∀ r n s (t : HedgeCells Y) (e : Ω → Bytes → Option B32) (G : Ω → Prop), Law.Calls Sum.isLeft (k r) n →
        (∀ own, G own → Near draws pt own (e own) t) → mean ν (fun own => ind (G own) *
          mean (lawWith (host draws refused fresh Early plain seeding pt own) (k r) (s, e own, t.2)) fun r => φ (r.1, r.2.1)) ≤
        mean (lawWith plain ((k r).serve (hedging draws refused fresh Early) t) s) (fun r => φ (r.1.1, r.2)) + n * δ)
        (c : ∀ r, Law.Calls Sum.isLeft (k r) n)
        (h₁ : ∀ own, host draws refused fresh Early plain seeding pt own (.inr (y, u)) (s, e own, t.2) = (plain y s).map fun z => (z.1, z.2, e own, t.2))
        (h₂ : hedging draws refused fresh Early (.inr (y, u)) t = (·, t) <$> call (R := R) y) :
        mean ν (fun own => ind (G own) * mean (lawWith (host draws refused fresh Early plain seeding pt own) (.ask (.inr (y, u)) k) (s, e own, t.2))
          fun r => φ (r.1, r.2.1)) ≤
        mean (lawWith plain ((Prog.ask (.inr (y, u)) k).serve (hedging draws refused fresh Early) t) s) (fun r => φ (r.1.1, r.2)) + n * δ := by
      simp only [lawWith, Prog.serve, h₁, h₂, mean_bind, mean_map]
      rw [swap]
      refine le_trans (mean_mono _ fun z _ => ih z.1 n z.2 t e G (c _) near) ?_
      rw [mean_add_const]
      exact add_le_add_left (mean_bind _ _ _).ge _
    rcases y with x | ⟨y, u⟩
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := c.1; simp at this; omega⟩
      let l : PMF B32 := (t.1 x).elim (unif B32) .pure
      have one (own) : ind (G own) * mean (lawWith (host draws refused fresh Early plain seeding pt own) (.ask (.inl x) k) (s, e own, t.2))
          (fun r => φ (r.1, r.2.1)) ≤ ind (G own ∧ ¬ Hit draws pt own x) * mean l (fun v =>
            mean (lawWith (host draws refused fresh Early plain seeding pt own) (k v) (s, update (e own) x (some v), t.2)) fun r => φ (r.1, r.2.1)) +
            ind (Hit draws pt own x) := by
        by_cases hit : Hit draws pt own x
        · rw [ind_pos hit]
          exact le_add_left (mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => hφ _))
        by_cases g : G own
        · rw [ind_pos g, ind_pos ⟨g, hit⟩]
          refine le_trans (le_of_eq ?_) le_self_add
          simp only [lawWith, host, cell, mean_bind, mean_map, (near own g).1 x hit, l]
        · rw [ind_neg g, zero_mul]; exact zero_le
      refine (mean_mono _ fun own _ => one own).trans ?_
      rw [mean_add, swap, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      refine add_le_add (le_trans (mean_mono _ fun v _ => ih v n s (update t.1 x (some v), t.2) (fun own => update (e own) x (some v)) _
        (c.2 v) fun own g => ⟨fun z hz => ?_, fun p u f h => ?_⟩) ?_) (guess x)
      · by_cases h : z = x
        · subst h; simp
        · simp only [update_of_ne h]; exact (near own g.1).1 z hz
      · rw [update_of_ne fun h => g.2 ⟨p, u, f, h⟩]; exact (near own g.1).2 p u f h
      · rw [mean_add_const]
        refine add_le_add_left (le_of_eq ?_) _
        show _ = mean ((cell t.1 x).bind _) _
        simp only [cell, mean_bind, mean_map, l]; rfl
    have c' : ∀ r, Law.Calls Sum.isLeft (k r) n := c.2
    cases hd : draws y with
    | none => exact pass y u k ih c' (fun own => by simp only [host, hd]) (by simp only [hedging, hd])
    | some p =>
      cases hr : refused y with
      | none => exact pass y u k ih c' (fun own => by simp only [host, hd, hr]) (by simp only [hedging, hd, hr])
      | some no =>
        by_cases stop : (p, fresh u y) ∈ t.2 ∨ 2 ^ 61 ≤ p.2.2.length
        · simp only [lawWith, Prog.serve, host, hedging, hd, hr, if_pos stop, mean_bind, mean_pure]
          exact ih no n s t e G (c' _) near
        have f : Fine draws p := ⟨⟨y, hd⟩, by omega⟩
        by_cases idle : ∀ z ∈ (plain y s).support, Early y z.1
        · simp only [lawWith, Prog.serve, host, hedging, hd, hr, if_neg stop, if_pos idle, mean_bind, mean_map]
          rw [swap]
          refine le_trans (mean_mono _ fun z _ => ih z.1 n z.2 t e G (c' _) near) ?_
          rw [mean_add_const]
          refine add_le_add_left (le_of_eq ?_) _
          show _ = mean ((plain y s).bind _) _
          rw [mean_bind]
          refine mean_congr _ fun z hz => ?_
          show _ = mean (lawWith plain ((k z.1).serve _ (t.1, if Early y z.1 then t.2 else _)) z.2) _
          rw [if_pos (idle z hz)]
        have late (v) (z) (hz : z ∈ (seeding y v s).support) : ¬ Early y z.1 := fun h => idle fun z' hz' => by
          rw [seeded, show (seeding y · s) = fun _ => .pure z from funext (blind y s v z hz h), PMF.bind_const, PMF.support_pure] at hz'
          exact hz' ▸ h
        generalize hu : fresh u y = u' at stop
        have one (own) : ind (G own) * mean (lawWith (host draws refused fresh Early plain seeding pt own) (.ask (.inr (y, u)) k) (s, e own, t.2))
            (fun r => φ (r.1, r.2.1)) = ind (G own) * mean ((unif B32).bind fun v => (seeding y v s).map (v, ·)) fun z =>
              mean (lawWith (host draws refused fresh Early plain seeding pt own) (k z.2.1) (z.2.2, update (e own) (pt own p u') (some z.1),
                insert (p, u') t.2)) fun r => φ (r.1, r.2.1) := by
          by_cases g : G own
          · simp only [lawWith, host, hd, hr, hu, if_neg stop, if_neg idle, cell, (near own g).2 p u' f (not_or.1 stop).1, Option.elim, mean_bind, mean_map]
          · rw [ind_neg g, zero_mul, zero_mul]
        rw [funext one, swap]
        refine le_trans (mean_mono _ fun z _ => ih z.2.1 n z.2.2 (t.1, insert (p, u') t.2)
          (fun own => update (e own) (pt own p u') (some z.1)) G (c' _) fun own g => ⟨fun x hx => ?_, fun p' u₂ f' h => ?_⟩) ?_
        · rw [update_of_ne fun h => hx ⟨p, u', f, h.symm⟩]; exact (near own g).1 x hx
        · rw [Finset.mem_insert, not_or] at h
          rw [update_of_ne fun e' => h.1 (inj own _ _ _ _ f' f e')]; exact (near own g).2 p' u₂ f' h.2
        · rw [mean_add_const]
          refine add_le_add_left (le_of_eq ?_) _
          simp only [Prog.serve, hedging, hd, hr, hu, if_neg stop]
          show _ = mean ((plain y s).bind _) _
          simp only [seeded, mean_bind, mean_map]
          refine mean_congr _ fun v _ => mean_congr _ fun z hz => ?_
          show _ = mean (lawWith plain ((k z.1).serve _ (t.1, if Early y z.1 then t.2 else _)) z.2) _
          rw [if_neg (late v z hz)]
end Refine.Glaze.Play.Hop
