import LowerBounds.Trapdoor.Hedged.Proof.Val
/-! # A seed that the game does not see

Under its key, the distinguisher is the game beside the hedged signer. Under a lazily drawn function it is the game beside
the signer on uniform nonces, until a value `rnd` repeats. -/
noncomputable section
namespace LowerBounds.Trapdoor.Hedged
open Classical Function Common
open scoped ENNReal
variable {Γ : Scheme} {N D K Rnd α : Type} [Fintype N] [Nonempty N] [Fintype K] [Nonempty K] [Fintype Rnd] [Nonempty Rnd]
  (ν : Nonced Γ N D)

/-- The source of the distinguisher under a function drawn as it is read. -/
def lazily (N : Type) [Fintype N] [Nonempty N] (Rnd : Type) [Fintype Rnd] [Nonempty Rnd] (_ : ℕ) (d : D)
    (T : Rnd × D → Option N) : PMF (N × (Rnd × D → Option N)) :=
  (unif Rnd).bind fun r => match T (r, d) with
    | some v => PMF.pure (v, T)
    | none => (unif N).map fun v => (v, @update _ _ (fun a b => Classical.propDecidable (a = b)) T (r, d) (some v))

theorem ex_unif_mem (U : Finset Rnd) : (ex (unif Rnd) fun r => ind (r ∈ U)) ≤ U.card * (Fintype.card Rnd : ℝ≥0∞)⁻¹ :=
  mean_ind_mem_le (unif Rnd) (fun a => le_of_eq (PMF.uniformOfFintype_apply a)) (↑U) U.card (by simp)

/-- **Until a repeat.** The lazily drawn function gives nonces as the uniform signer does, up to the chance that
`rnd` repeats one of `U` or of the calls still to come. -/
theorem near (sk : Γ.SK) (p : Asks Γ α) (l : Log Γ) (T : Rnd × D → Option N) (U : Finset Rnd)
    (hT : ∀ r d v, T (r, d) = some v → r ∈ U) (m : ℕ) (hp : p.Calls Sum.isRight m) (Φ : α × Log Γ → ℝ≥0∞)
    (hΦ : ∀ r, Φ r ≤ 1) :
    val ν (lazily N Rnd) sk p l T Φ ≤ val ν (uniformly N D) sk p l () Φ +
        ((m * (U.card + m) : ℕ) : ℝ≥0∞) * (Fintype.card Rnd : ℝ≥0∞)⁻¹ ∧
      val ν (uniformly N D) sk p l () Φ ≤ val ν (lazily N Rnd) sk p l T Φ +
        ((m * (U.card + m) : ℕ) : ℝ≥0∞) * (Fintype.card Rnd : ℝ≥0∞)⁻¹ := by
  set c := (Fintype.card Rnd : ℝ≥0∞)⁻¹
  induction p generalizing l T U m with
  | ret a => exact ⟨le_self_add, le_self_add⟩
  | draw q k ih =>
    refine ⟨?_, ?_⟩
    · exact (ex_mono q fun b => (ih b l T U hT m (hp b)).1).trans (by rw [ex_add, ex_const]; rfl)
    · exact (ex_mono q fun b => (ih b l T U hT m (hp b)).2).trans (by rw [ex_add, ex_const]; rfl)
  | ask x k ih =>
    rcases x with x | m₀
    · exact x.elim
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hp.1; simp at this; omega⟩
    have hk : ∀ y, (k y).Calls Sum.isRight m := fun y => by simpa using hp.2 y
    let d := ν.digest sk m₀
    let W : N → ℝ≥0∞ := fun y => val ν (uniformly N D) sk (k (ν.answer sk m₀ y)) ((m₀, ν.answer sk m₀ y) :: l) () Φ
    let V : Rnd → ℝ≥0∞ := fun r => ex (match T (r, d) with
        | some v => PMF.pure (v, T)
        | none => (unif N).map fun v => (v, @update _ _ (fun a b => Classical.propDecidable (a = b)) T (r, d) (some v))) fun s =>
      val ν (lazily N Rnd) sk (k (ν.answer sk m₀ s.1)) ((m₀, ν.answer sk m₀ s.1) :: l) s.2 Φ
    have eL : val ν (lazily N Rnd) sk (.ask (.inr m₀) k) l T Φ = ex (unif Rnd) V := ex_bind _ _ _
    have eR : val ν (uniformly N D) sk (.ask (.inr m₀) k) l () Φ = ex (unif N) W := ex_map _ _ _
    have e' : ((m * (U.card + 1 + m) : ℕ) : ℝ≥0∞) * c + ind True * 0 = ((m * (U.card + 1 + m) : ℕ) : ℝ≥0∞) * c := by simp
    have one : ∀ r, V r ≤ ex (unif N) W + ((m * (U.card + 1 + m) : ℕ) : ℝ≥0∞) * c + ind (r ∈ U) ∧
        ex (unif N) W ≤ V r + ((m * (U.card + 1 + m) : ℕ) : ℝ≥0∞) * c + ind (r ∈ U) := fun r => by
      by_cases hr : r ∈ U
      · rw [ind_pos hr]
        exact ⟨(ex_le_one _ fun _ => val_le_one ν _ _ _ _ _ hΦ).trans le_add_self,
          (ex_le_one _ fun _ => val_le_one ν _ _ _ _ _ hΦ).trans le_add_self⟩
      · have hn : T (r, d) = none := by
          rcases e : T (r, d) with _ | v
          · rfl
          · exact absurd (hT r d v e) hr
        have hT' : ∀ v, ∀ r' d' w, @update _ _ (fun a b => Classical.propDecidable (a = b)) T (r, d) (some v) (r', d') = some w →
            r' ∈ insert r U := fun v r' d' w e => by
          by_cases c' : (r', d') = (r, d)
          · rw [Finset.mem_insert]; exact .inl (congrArg Prod.fst c')
          · rw [@update_of_ne _ _ (fun a b => Classical.propDecidable (a = b)) _ _ c' _ _] at e
            exact Finset.mem_insert_of_mem (hT r' d' w e)
        have card : (m * ((insert r U).card + m) : ℕ) ≤ m * (U.card + 1 + m) :=
          Nat.mul_le_mul_left _ (by have := Finset.card_insert_le r U; omega)
        have V_eq : V r = ex (unif N) fun v => val ν (lazily N Rnd) sk (k (ν.answer sk m₀ v))
            ((m₀, ν.answer sk m₀ v) :: l) (@update _ _ (fun a b => Classical.propDecidable (a = b)) T (r, d) (some v)) Φ := by
          show ex (match T (r, d) with | some v => _ | none => _) _ = _
          rw [hn]; exact ex_map _ _ _
        simp only [ind_neg hr, add_zero]
        rw [V_eq]
        refine ⟨?_, ?_⟩
        · refine (ex_mono _ fun v => (ih _ _ _ (insert r U) (hT' v) m (hk _)).1.trans
            (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 card) le_rfl))).trans ?_
          rw [ex_add, ex_const]
        · refine (ex_mono _ fun v => (ih _ _ _ (insert r U) (hT' v) m (hk _)).2.trans
            (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 card) le_rfl))).trans ?_
          rw [ex_add, ex_const]
    have tot : ((m * (U.card + 1 + m) : ℕ) : ℝ≥0∞) * c + U.card * c ≤ (((m + 1) * (U.card + (m + 1)) : ℕ) : ℝ≥0∞) * c := by
      rw [← add_mul]; refine mul_le_mul' ?_ le_rfl; norm_cast; nlinarith
    rw [eL, eR]
    refine ⟨(ex_mono _ fun r => (one r).1).trans ?_, ?_⟩
    · rw [ex_add, ex_add, ex_const, ex_const, add_assoc]
      exact add_le_add le_rfl ((add_le_add le_rfl (ex_unif_mem U)).trans tot)
    · refine (le_of_eq (ex_const (unif Rnd) _).symm).trans ((ex_mono _ fun r => (one r).2).trans ?_)
      rw [ex_add, ex_add, ex_const, add_assoc]
      exact add_le_add le_rfl ((add_le_add le_rfl (ex_unif_mem U)).trans tot)

theorem distr_map {β : Type} (f : α → β) (p : Prog Empty (fun _ => Unit) α) : distr (f <$> p) = (distr p).map f :=
  (distr_bind _ _).trans (congrArg _ (funext fun a => distr_ret (f a)))
theorem distr_sample (p : PMF α) : distr (sample p : Prog Empty (fun _ => Unit) α) = p :=
  (distr_draw p _).trans ((congrArg p.bind (funext fun a => distr_ret a)).trans (PMF.bind_pure p))
theorem distr_via {Q' : Type} {R' : Q' → Type} (h : (x : Q') → Prog Empty (fun _ => Unit) (R' x)) (p : Prog Q' R' α) :
    distr (p.via h) = (lawWith (fun x (t : Unit) => (distr (h x)).map (·, t)) p ()).map Prod.fst := by
  induction p with
  | ret a => exact (distr_ret a).trans (PMF.pure_map Prod.fst (a, ())).symm
  | draw q k ih => exact (distr_draw q _).trans ((congrArg q.bind (funext ih)).trans (PMF.map_bind _ _ _).symm)
  | ask x k ih =>
    refine (distr_bind _ _).trans ?_
    show _ = PMF.map _ ((PMF.map _ (distr (h x))).bind _)
    rw [PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext ih)
theorem distr_serve {Q' σ : Type} {R' : Q' → Type} (h : (x : Q') → σ → Prog Empty (fun _ => Unit) (R' x × σ))
    (p : Prog Q' R' α) (s : σ) : distr (p.serve h s) = lawWith (fun x s => distr (h x s)) p s := by
  induction p generalizing s with
  | ret a => exact distr_ret _
  | draw q k ih => exact (distr_draw q _).trans (congrArg q.bind (funext fun b => ih b s))
  | ask x k ih => exact (distr_bind _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))

namespace Game
variable (G : Game Γ) (F : K → Rnd × D → N)
theorem real_eq : G.advantage ν F = G.hidden ν F - Env.closed.Pr (aside (fun _ => unif N) (G.byKey (Rnd := Rnd) ν)) := by
  unfold advantage prf
  congr 1
  rw [hidden_eq]
  refine congrArg ENNReal.toReal ((congrArg (· True) (distr_draw (unif K) _)).trans ((bind_apply_ex _ _ _).trans
    (congrArg (ex _) (funext fun κ => ?_))))
  refine ((congrArg (· True) (distr_via _ (G.byKey (Rnd := Rnd) ν))).trans (true_eq_ex _)).trans ((ex_map _ _ _).trans ?_)
  refine (ex_withSource ν G _ _ ()).trans (congrArg (ex _) (funext fun z => congrArg
    (fun h => val ν h (G.key z) (G.play z) [] () (G.J z)) (funext fun i => funext fun d => funext fun t => ?_)))
  show (unif Rnd).bind _ = (unif Rnd).map _
  rw [← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  show ((distr (.ret (F κ (r, d)) : Prog Empty (fun _ => Unit) N)).map (·, t)).bind _ = _
  rw [distr_ret, PMF.pure_map, PMF.pure_bind]; rfl
theorem ideal_eq : Env.closed.Pr (aside (fun _ => unif N) (G.byKey (Rnd := Rnd) ν)) =
    (ex G.first fun z => val ν (lazily N Rnd) (G.key z) (G.play z) [] (fun _ => none) (G.J z)).toReal := by
  refine congrArg ENNReal.toReal ((congrArg (· True) ((distr_map _ _).trans (congrArg (PMF.map Prod.fst)
    (distr_serve _ _ _)))).trans ((true_eq_ex _).trans ((ex_map _ _ _).trans ?_)))
  refine (ex_withSource ν G _ _ _).trans (congrArg (ex _) (funext fun z => congrArg
    (fun h => val ν h (G.key z) (G.play z) [] (fun _ => none) (G.J z)) (funext fun i => funext fun d => funext fun T => ?_)))
  show (unif Rnd).bind _ = (unif Rnd).bind _
  refine congrArg _ (funext fun r => ?_)
  show (distr (keeps (fun _ => unif N) (Sum.inr (r, d)) T)).bind _ = _
  rcases e : T (r, d) with _ | v
  · simp only [keeps, e]
    show ((distr ((fun v => (v, @update _ _ (fun a b => Classical.propDecidable (a = b)) T (r, d) (some v))) <$>
      sample (unif N))).bind fun r => PMF.pure (r.1, r.2)) = _
    rw [distr_map, distr_sample]; exact PMF.bind_pure _
  · simp only [keeps, e]
    show ((distr (.ret (v, T) : Prog Empty (fun _ => Unit) _)).bind fun r => PMF.pure (r.1, r.2)) = _
    rw [distr_ret, PMF.pure_bind]
end Game

theorem swap_claim : SwapClaim := by
  intro Γ N D K Rnd _ _ _ _ _ _ G ν F q hν hq
  have ad : G.advantage ν F = G.hidden ν F - Env.closed.Pr (aside (fun _ => unif N) (G.byKey (Rnd := Rnd) ν)) := by
    exact Game.real_eq ν G F
  rw [ad, Game.uniform_eq ν G hν, Game.ideal_eq]
  have a := fun z => near (N := N) (Rnd := Rnd) ν (G.key z) (G.play z) [] (fun _ => none) ∅ (fun _ _ _ h => by simp at h) q (hq z) (G.J z)
    (G.J_le_one z)
  simp only [Finset.card_empty, zero_add] at a
  set c := (((q * q : ℕ) : ℝ≥0∞) * (Fintype.card Rnd : ℝ≥0∞)⁻¹)
  have h1 := (ex_mono G.first fun z => (a z).1).trans (le_of_eq (by rw [ex_add, ex_const]))
  have h2 := (ex_mono G.first fun z => (a z).2).trans (le_of_eq (by rw [ex_add, ex_const]))
  have b1 := ex_le_one G.first fun z => val_le_one ν (uniformly N D) (G.key z) (G.play z) [] () (G.J_le_one z)
  have b2 := ex_le_one G.first fun z => val_le_one ν (lazily N Rnd) (G.key z) (G.play z) [] (fun _ => none) (G.J_le_one z)
  have ct : c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)
  have r1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top b1, ct⟩) h1
  have r2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top b2, ct⟩) h2
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top b1) ct] at r1
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top b2) ct] at r2
  have cq : c.toReal = q ^ 2 / Fintype.card Rnd := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]; push_cast; ring
  rw [cq] at r1 r2
  rw [abs_le]; constructor <;> linarith

end LowerBounds.Trapdoor.Hedged
