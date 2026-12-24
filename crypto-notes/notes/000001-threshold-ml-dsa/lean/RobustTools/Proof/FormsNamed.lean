import RobustTools.Statement.Forms
import SeedEngine.Proof.ChainTable
/-! Chains of digests where the values under a name are those of the first call on it. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Checks
open SeedEngine (Hashing)
open SeedEngine.Proof.Chain
open scoped ENNReal

namespace Kept
variable {Name Val Dg Str Coins : Type} [Fintype Dg] [Nonempty Dg] [Fintype Coins] [Nonempty Coins]
  {Caught Wins : Name → Val → Dg → List (Str × Coins) → Prop} {ε : ℝ≥0∞}

/-- The state of a transcript on the values that `s` keeps. -/
def On (Caught : Name → Val → Dg → List (Str × Coins) → Prop) (s : Name → Option Val) (x : Name) (g : Dg) (t : List (Str × Coins)) : Prop :=
  ∀ v, s x = some v → Caught x v g t

omit [Fintype Dg] [Nonempty Dg] in
theorem rounds_on (hr : ∀ v, Rounds (fun x => Caught x v) ε) (s : Name → Option Val) : Rounds (On Caught s) ε := fun x g t e h => by
  cases k : s x with
  | none => exact mean_le _ fun c _ => (ind_neg fun n => n fun v hv => by simp [k] at hv).le.trans zero_le
  | some v =>
    refine le_trans (mean_ind_mono _ (E' := fun c => ¬ Caught x v g (t ++ [(e, c)])) fun c _ n ok => n fun v' hv' => ?_)
      (hr v x g t e (h v k))
    rw [k] at hv'
    cases hv'
    exact ok

/-- One call, and a bound on the rest of the run from each clean and safe table. -/
theorem step_le {C : Name → Dg → List (Str × Coins) → Prop} (h0 : ∀ x g, C x g []) (hr : Rounds C ε) {T : Tb Name Dg Str Coins}
    (hc : Clean T) (hs : Safe T C) (z : Hashing Name Dg Str) (m : ℕ) (φ : Hashing.Ans Coins z × Tb Name Dg Str Coins → ℝ≥0∞)
    (one : ∀ r, φ r ≤ 1) (rest : ∀ r ∈ (ro (answer Coins) z T).support, Clean r.2 → Safe r.2 C →
      φ r ≤ m * ε + m * (2 * sz r.2 + m) / Fintype.card Dg) :
    mean (ro (answer Coins) z T) φ ≤ (m + 1 : ℕ) * ε + (m + 1 : ℕ) * (2 * sz T + (m + 1 : ℕ)) / Fintype.card Dg := by
  refine (mean_mono _ (g' := fun r => ind (¬ (Clean r.2 ∧ Safe r.2 C)) +
    (m * ε + m * (2 * (sz T + 1) + m) / Fintype.card Dg)) fun r hr => ?_).trans ?_
  · by_cases a : Clean r.2 ∧ Safe r.2 C
    · refine ((rest r hr a.1 a.2).trans ?_).trans le_add_self
      have := sz_ro hr
      gcongr
    · rw [ind_pos a]; exact (one r).trans le_self_add
  · rw [mean_add_const]
    refine (add_le_add_left (fresh_call h0 hr hc hs z) _).trans ?_
    calc _ = (m + 1) * ε + (2 * sz T + m * (2 * (sz T + 1) + m)) / (Fintype.card Dg : ℝ≥0∞) := by
          simp only [ENNReal.add_div]; ring
      _ ≤ _ := by
          refine add_le_add (le_of_eq (by push_cast; rfl)) ?_
          gcongr ?_ / _
          exact le_self_add.trans (le_of_eq (show _ + 1 = _ by push_cast; ring))

/-- The end of the game. -/
def tail (Wins : Name → Val → Dg → List (Str × Coins) → Prop) (r : (Name × List Str) × (Name → Option Val)) :
    Prog (Hashing Name Dg Str) (Hashing.Ans Coins) Prop := do
  let g : Dg ← call (Hashing.name r.1.1)
  let t ← Hashing.walk Coins r.1.2 g []
  pure (∃ v, r.2 r.1.1 = some v ∧ Wins r.1.1 v g t)

theorem run (h0 : ∀ x v g, Caught x v g []) (hr : ∀ v, Rounds (fun x => Caught x v) ε) (no : ∀ x v g t, Caught x v g t → ¬ Wins x v g t)
    (A : Prog (Named.Ask Name Val Dg Str) (Named.Ask.Ans Coins) (Name × List Str)) (s : Name → Option Val) {m : ℕ}
    (hp : ((A.serve (Named.keep Coins) s).bind (tail Wins)).Calls (fun _ => true) m) {T : Tb Name Dg Str Coins} (hc : Clean T)
    (hs : Safe T (On Caught s)) (named : ∀ x, s x = none → T (.name x) = none) :
    mean (lawWith (ro (answer Coins)) ((A.serve (Named.keep Coins) s).bind (tail Wins)) T) (fun r => ind r.1) ≤
      m * ε + m * (2 * sz T + m) / Fintype.card Dg := by
  induction A generalizing s m T with
  | ret y =>
    refine le_trans (mean_ind_mono _ fun r hr win good => ?_)
      (run_safe (fun x g v _ => h0 x v g) (rounds_on hr s) (tail Wins (y, s)) hp hc hs)
    change r ∈ (lawWith _ (tail Wins (y, s)) T).support at hr
    obtain ⟨g, h2, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨o, h3, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    rw [lawWith_call] at h2
    obtain ⟨g', c⟩ := walk_leads _ h3 (.base (ro_holds h2))
    obtain ⟨v, hv, win⟩ := win
    exact no _ _ _ _ (good.2 _ _ _ _ c v hv) win
  | draw p k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b s (hp b) hc hs named)
  | ask z k ih =>
    cases z with
    | name x v =>
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hp.1; simp at this; omega⟩
      have safe : Safe T (On Caught (update s x (s x <|> some v))) := fun x' g₀ g t c v' hv' => by
        by_cases e : x' = x
        · subst e
          cases k : s x' with
          | none => have := c.name; rw [named _ k] at this; cases this
          | some w => rw [update_self, k] at hv'; exact hs _ _ _ _ c v' (k.trans hv')
        · rw [update_of_ne e] at hv'; exact hs _ _ _ _ c v' hv'
      refine (mean_bind _ _ _).le.trans (step_le (fun x g v _ => h0 x v g) (rounds_on hr _) hc safe (.name x) m _
        (fun _ => mean_ind_le_one ..) fun r hr hc' hs' => ih r.1 _ (hp.2 r.1) hc' hs' fun x' hx' => ?_)
      change update s x (s x <|> some v) x' = none at hx'
      have e : x' ≠ x := by
        rintro rfl
        cases k : s x' <;> simp [k] at hx'
      rw [update_of_ne e] at hx'
      rw [(mem_ro _ hr).1, update_of_ne (by simpa using e)]
      exact named _ hx'
    | step n g e =>
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hp.1; simp at this; omega⟩
      refine (mean_bind _ _ _).le.trans (step_le (fun x g v _ => h0 x v g) (rounds_on hr _) hc hs (.step n g e) m _
        (fun _ => mean_ind_le_one ..) fun r hr hc' hs' => ih r.1 _ (hp.2 r.1) hc' hs' fun x' hx' => ?_)
      rw [(mem_ro _ hr).1, update_of_ne (by simp)]
      exact named _ hx'
end Kept

/-- **From rounds to calls, on values that are named at the first call.** Let the empty transcript be caught, let uniform coins free a
caught transcript with chance at most `ε`, and let no caught transcript win. -/
theorem named_le {Name Val Dg Str Coins : Type} [Fintype Dg] [Nonempty Dg] [Fintype Coins] [Nonempty Coins]
    {Caught Wins : Name → Val → Dg → List (Str × Coins) → Prop} {ε : ℝ≥0∞} (h0 : ∀ x v g, Caught x v g [])
    (hr : ∀ x v g t e, Caught x v g t → mean (unif Coins) (fun c => ind (¬ Caught x v g (t ++ [(e, c)]))) ≤ ε)
    (no : ∀ x v g t, Caught x v g t → ¬ Wins x v g t)
    (A : Prog (Named.Ask Name Val Dg Str) (Named.Ask.Ans Coins) (Name × List Str)) (Q : ℕ)
    (hQ : (Named.cheats Coins Wins A).Calls (fun _ => true) Q) :
    (Hashing.oracle Coins).law (Named.cheats Coins Wins A) True ≤ Q * ε + Q ^ 2 / Fintype.card Dg := by
  have := Kept.run h0 (fun v x g t e => hr x v g t e) no A (fun _ => none) hQ (T := fun _ => none) (fun _ _ _ _ h => nomatch h)
    (fun _ _ _ _ c => nomatch c.name) fun _ _ => rfl
  rw [oracle_eq, Env.law_true]
  refine (mean_pure _ _).le.trans (this.trans (le_of_eq ?_))
  rw [sz_empty, mul_zero, zero_add, sq]

theorem accountsSound_of (h : AccountRounds) : AccountsSound := by
  intro G Name Dg _ _ claim ok A Q game hQ
  have step (x : Name) (v : Dg → G.Hand) (g : Dg) (t : G.Talk) (e : G.Part) (c : Valid (claim x) → Caught (claim x) t (v g)) :
      mean (unif G.Coins) (fun a => ind (¬ (Valid (claim x) → Caught (claim x) (t ++ [(e, a)]) (v g)))) ≤ G.perCall := by
    by_cases valid : Valid (claim x)
    · simpa only [valid, true_implies] using (h G _ t _ ok valid (c valid)).2 e
    · exact mean_le _ fun a _ => (ind_neg fun n => n fun k => absurd k valid).le.trans zero_le
  have := named_le (Caught := fun x (v : Dg → G.Hand) g t => Valid (claim x) → Caught (claim x) t (v g))
    (Wins := fun x v g t => Fooled (claim x) t (v g)) (fun _ _ _ _ => .inl rfl) step
    (fun x v g t c w => (h G _ t _ ok w.1 (c w.1)).1 w) A Q hQ
  exact this.trans (add_le_add_right (sq_le _ _) _)
end RobustTools.Proof
