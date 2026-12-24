import LowerBounds.Trapdoor.Hedged.Proof.Swap
/-! # A seed that the game may read: one hybrid per request -/
noncomputable section
namespace LowerBounds.Trapdoor.Hedged
open Classical Function Common
open scoped ENNReal
variable {Γ : Scheme} {N D K Rnd α : Type} [Fintype N] [Nonempty N] [Fintype K] [Nonempty K] [Fintype Rnd] [Nonempty Rnd]
  (ν : Nonced Γ N D) (F : K → Rnd × D → N)

/-- Hybrid `k`: the first `k` requests get uniform nonces, the others hedged ones under the seed `κ`. -/
def hyb (k : ℕ) (κ : K) : ℕ → D → Unit → PMF (N × Unit) := fun i d t =>
  if i < k then (unif N).map (·, t) else (unif Rnd).map fun r => (F κ (r, d), t)
/-- Hybrid `j` with the `rnd` of request `j` drawn first. -/
def hybAt (j : ℕ) (κ : K) (r₀ : Rnd) : ℕ → D → Unit → PMF (N × Unit) := fun i d t =>
  if i < j then (unif N).map (·, t) else if i = j then PMF.pure (F κ (r₀, d), t) else (unif Rnd).map fun r => (F κ (r, d), t)
/-- Hybrid `j` with request `j` answered by a lazily drawn function. -/
def hybLazy (j : ℕ) (κ : K) : ℕ → D → (K × D → Option N) → PMF (N × (K × D → Option N)) := fun i d T =>
  if i < j then (unif N).map (·, T) else if i = j then distr (keeps (fun _ => unif N) (Sum.inr (κ, d)) T)
    else (unif Rnd).map fun r => (F κ (r, d), T)

omit [Fintype K] [Nonempty K] in
theorem hyb_zero (κ : K) : hyb (Rnd := Rnd) F 0 κ = hedging F κ := by
  funext i d t; simp [hyb]
omit [Fintype K] [Nonempty K] in
/-- Once `l.length + m ≤ k`, a run with at most `m` requests sees only uniform nonces. -/
theorem hyb_done (κ : K) (sk : Γ.SK) (p : Asks Γ α) (l : Log Γ) (m k : ℕ) (hp : p.Calls Sum.isRight m)
    (hl : l.length + m ≤ k) (Φ : α × Log Γ → ℝ≥0∞) :
    val ν (hyb (Rnd := Rnd) F k κ) sk p l () Φ = val ν (uniformly N D) sk p l () Φ := by
  induction p generalizing l m with
  | ret a => rfl
  | draw q f ih => exact congrArg (ex q) (funext fun b => ih b l m (hp b) hl)
  | ask x f ih =>
    rcases x with x | m₀
    · exact x.elim
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hp.1; simp at this; omega⟩
    show ex _ _ = ex _ _
    rw [show hyb (Rnd := Rnd) F k κ l.length (ν.digest sk m₀) () = (unif N).map (·, ()) from if_pos (by omega)]
    exact congrArg (ex _) (funext fun r => ih _ _ m (by simpa using hp.2 _) (by simp; omega))
omit [Fintype K] [Nonempty K] in
/-- Drawing the `rnd` of request `j` first changes nothing. -/
theorem hybAt_mean (j : ℕ) (κ : K) (sk : Γ.SK) (p : Asks Γ α) (l : Log Γ) (Φ : α × Log Γ → ℝ≥0∞) :
    (ex (unif Rnd) fun r₀ => val ν (hybAt F j κ r₀) sk p l () Φ) = val ν (hyb F j κ) sk p l () Φ := by
  induction p generalizing l with
  | ret a => exact ex_const _ _
  | draw q f ih => exact (ex_comm _ _ _).trans (congrArg (ex q) (funext fun b => ih b l))
  | ask x f ih =>
    rcases x with x | m₀
    · exact x.elim
    have late : ∀ r₀ (l' : Log Γ) (p' : Asks Γ α), j < l'.length →
        val ν (hybAt F j κ r₀) sk p' l' () Φ = val ν (hyb F j κ) sk p' l' () Φ := fun r₀ l' p' c =>
      val_congr ν _ _ sk p' l' () Φ fun i d t c' => by
        simp only [hybAt, hyb, show ¬ i < j by omega, show i ≠ j by omega, if_false]
    rcases lt_trichotomy l.length j with c | c | c
    · show (ex (unif Rnd) fun r₀ => ex _ _) = ex _ _
      simp only [hybAt, hyb, if_pos c]
      rw [ex_comm]
      exact congrArg (ex _) (funext fun r => ih _ _)
    · show (ex (unif Rnd) fun r₀ => ex _ _) = ex _ _
      simp only [hybAt, hyb, c, lt_irrefl, if_false, if_true, ex_pure, ex_map]
      exact congrArg (ex _) (funext fun r₀ => late r₀ _ _ (by simp [c]))
    · refine (congrArg (ex _) (funext fun r₀ => late r₀ _ _ c)).trans (ex_const _ _)
omit [Fintype K] [Nonempty K] in
/-- Request `j` meets the lazily drawn function at a point it has not drawn, so it gets a uniform value. -/
theorem hybLazy_eq (j : ℕ) (κ : K) (sk : Γ.SK) (p : Asks Γ α) (l : Log Γ) (T : K × D → Option N)
    (hT : l.length ≤ j → T = fun _ => none) (Φ : α × Log Γ → ℝ≥0∞) :
    val ν (hybLazy (Rnd := Rnd) F j κ) sk p l T Φ = val ν (hyb (Rnd := Rnd) F (j + 1) κ) sk p l () Φ := by
  induction p generalizing l T with
  | ret a => rfl
  | draw q f ih => exact congrArg (ex q) (funext fun b => ih b l T hT)
  | ask x f ih =>
    rcases x with x | m₀
    · exact x.elim
    show ex _ _ = ex _ _
    rcases lt_trichotomy l.length j with c | c | c
    · simp only [hybLazy, hyb, if_pos c, if_pos (show l.length < j + 1 by omega), ex_map]
      exact congrArg (ex _) (funext fun r => ih _ _ _ fun c' => hT (by simp at c'; omega))
    · have e := hT c.le
      subst e
      simp only [hybLazy, hyb, c, lt_irrefl, if_false, if_true, show j < j + 1 by omega]
      simp only [keeps]
      rw [distr_map, distr_sample, ex_map, ex_map]
      exact congrArg (ex _) (funext fun r => ih _ _ _ fun c' => by simp [c] at c')
    · simp only [hybLazy, hyb, if_neg (show ¬ l.length < j by omega), if_neg (show l.length ≠ j by omega),
        if_neg (show ¬ l.length < j + 1 by omega), ex_map]
      exact congrArg (ex _) (funext fun r => ih _ _ _ fun c' => by simp at c'; omega)

namespace Game
variable (G : Game Γ) (seed : G.Z → K)
/-- The value of hybrid `k`. -/
def V (k : ℕ) : ℝ := (ex G.first fun z => val ν (hyb (Rnd := Rnd) F k (seed z)) (G.key z) (G.play z) [] () (G.J z)).toReal
omit [Fintype K] [Nonempty K] in
theorem advantageRnd_eq (j : ℕ) : G.advantageRnd ν F seed j = G.V ν F seed j - G.V ν F seed (j + 1) := by
  unfold advantageRnd prf V
  congr 1
  · refine congrArg ENNReal.toReal ((congrArg (· True) (distr_draw (unif Rnd) _)).trans ((bind_apply_ex _ _ _).trans ?_))
    refine (congrArg (ex _) (funext fun r₀ => ?_)).trans ((ex_comm _ _ _).trans (congrArg (ex _) (funext fun z =>
      hybAt_mean ν F j (seed z) (G.key z) (G.play z) [] (G.J z))))
    refine ((congrArg (· True) (distr_via _ _)).trans (true_eq_ex _)).trans ((ex_map _ _ _).trans ?_)
    refine (ex_withSource ν G _ _ ()).trans (congrArg (ex _) (funext fun z => congrArg
      (fun h => val ν h (G.key z) (G.play z) [] () (G.J z)) (funext fun i => funext fun d => funext fun t => ?_)))
    simp only [hybAt]
    split_ifs
    · exact lawWith_sample _ _ _
    · show ((distr (.ret (F (seed z) (r₀, d)) : Prog Empty (fun _ => Unit) N)).map (·, t)).bind _ = _
      rw [distr_ret, PMF.pure_map, PMF.pure_bind]; rfl
    · rw [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · refine congrArg ENNReal.toReal ((congrArg (· True) ((distr_map _ _).trans (congrArg (PMF.map Prod.fst)
      (distr_serve _ _ _)))).trans ((true_eq_ex _).trans ((ex_map _ _ _).trans ?_)))
    refine (ex_withSource ν G _ _ _).trans (congrArg (ex _) (funext fun z => ?_))
    refine (congrArg (fun h => val ν h (G.key z) (G.play z) [] (fun _ => none) (G.J z))
      (funext fun i => funext fun d => funext fun T => ?_)).trans
      (hybLazy_eq ν F j (seed z) (G.key z) (G.play z) [] _ (fun _ => rfl) (G.J z))
    simp only [hybLazy]
    split_ifs
    · exact lawWith_sample _ _ _
    · exact PMF.bind_pure _
    · rw [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
end Game

theorem known_claim : KnownClaim := by
  intro Γ N D K Rnd _ _ _ _ _ _ G ν F seed q hν hq
  have h0 : G.known ν F seed = G.V ν F seed 0 := by
    rw [Game.known_eq, Game.V]; simp only [hyb_zero]
  have hq' : G.uniform = G.V ν F seed q := by
    rw [Game.uniform_eq ν G hν, Game.V]
    exact congrArg _ (congrArg (ex _) (funext fun z =>
      (hyb_done ν F (seed z) (G.key z) (G.play z) [] q q (hq z) (by simp) (G.J z)).symm))
  rw [h0, hq']
  simp only [Game.advantageRnd_eq]
  exact (Finset.sum_range_sub' _ q).symm

end LowerBounds.Trapdoor.Hedged
