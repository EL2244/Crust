import Common.OracleGames.Proof.DenseCoin
import Common.Prog
import Common.Oracle
/-! # Proofs of Dense and Shadows -/
noncomputable section
namespace Common
open Classical Approx
open scoped ENNReal
variable {Q α β σ : Type} {R : Q → Type}

theorem exists_coin_support (p : PMF β) {η : ℝ≥0∞} (h : 0 < η) : ∃ (N : ℕ) (φ : Fin (N + 1) → β),
    (∀ i, φ i ∈ p.support) ∧ far p ((unif (Fin (N + 1))).map φ) ≤ η := by
  obtain ⟨N, φ, hφ⟩ := exists_coin p h
  obtain ⟨b0, h0⟩ := p.support_nonempty
  let r (b : β) : β := if b ∈ p.support then b else b0
  have e : p.bind (fun b => .pure (r b)) = p := by
    conv_rhs => rw [← p.bind_pure]
    ext c
    simp only [PMF.bind_apply]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ p.support
    · simp only [r, if_pos hb]
    · rw [PMF.mem_support_iff, not_not] at hb; simp [hb]
  refine ⟨N, r ∘ φ, fun i => ?_, ?_⟩
  · simp only [Function.comp, r]; split_ifs <;> assumption
  · have := far_bind p _ (fun b => .pure (r b)) (fun b => .pure (r b)) 0 (fun b => (far_self _).le) |>.trans
      (add_le_add le_rfl hφ)
    rw [e, zero_add] at this
    rwa [← PMF.map_comp]
theorem exists_close_calls (p : Prog Q R α) : ∀ η : ℝ≥0∞, 0 < η → ∃ c : Coin.Prog Q R α,
    (∀ o n, Law.Calls o p n → c.Calls o n) ∧
    ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ), far (lawWith h p s) (lawWith h (ofCoins c) s) ≤ η := by
  induction p with
  | ret a => exact fun η _ => ⟨.ret a, fun _ _ _ => trivial, fun σ h s => by simp [ofCoins, far_self]⟩
  | draw p k ih =>
    intro η hη
    have h2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
    choose c hk hc using fun b => ih b _ h2
    obtain ⟨N, φ, sup, hφ⟩ := exists_coin_support p h2
    refine ⟨.coin N fun i => c (φ i), fun o n h i => hk _ o n (h _ (sup i)), fun σ h s => ?_⟩
    have e : lawWith h (ofCoins (.coin N fun i => c (φ i))) s =
        ((unif (Fin (N + 1))).map φ).bind fun b => lawWith h (ofCoins (c b)) s := by
      rw [PMF.bind_map]; rfl
    rw [e]
    exact (far_bind _ _ _ _ _ fun b => hc b σ h s).trans ((add_le_add le_rfl hφ).trans (ENNReal.add_halves η).le)
  | ask x k ih =>
    intro η hη
    choose c hk hc using fun r => ih r _ hη
    refine ⟨.ask x c, fun o n h => ⟨h.1, fun r => hk r o _ (h.2 r)⟩, fun σ h s => ?_⟩
    exact (far_bind (h x s) (h x s) _ _ η fun r => hc r.1 σ h r.2).trans (by rw [far_self, add_zero])
theorem dense : Dense := fun _ _ _ p ε hε =>
  (exists_close_calls p (.ofReal ε) (ENNReal.ofReal_pos.2 hε)).imp fun _ hc =>
    ⟨hc.1, fun σ h s E => event_le _ _ E hε.le (hc.2 σ h s)⟩

theorem lawWith_readAll (h : (x : Q) → σ → PMF (R x × σ)) (g : σ → (x : Q) → Option (R x)) (t : σ) (l : List Q)
    (hl : ∀ x ∈ l, ∃ r, g t x = some r ∧ h x t = .pure (r, t)) (k : ((x : Q) → Option (R x)) → Prog Q R α) :
    lawWith h ((readAll l).bind k) t = lawWith h (k fun x => if x ∈ l then g t x else none) t := by
  induction l generalizing k with
  | nil => simp [readAll, Prog.bind]
  | cons x l ih =>
    have assoc : ∀ (p : Prog Q R ((x : Q) → Option (R x))) (f : ((x : Q) → Option (R x)) → (x : Q) → Option (R x)),
        (p.bind fun a => .ret (f a)).bind k = p.bind fun a => k (f a) := fun p f => by
      induction p with
      | ret a => rfl
      | draw p c ih => exact congrArg _ (funext fun b => ih b)
      | ask y c ih => exact congrArg _ (funext fun b => ih b)
    change (h x t).bind (fun r => lawWith h (((readAll l).bind fun a => .ret (Function.update a x (some r.1))).bind k) r.2) = _
    obtain ⟨r, gr, hr⟩ := hl x List.mem_cons_self
    rw [hr, PMF.pure_bind, assoc, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
    congr 2; funext y
    by_cases e : y = x
    · subst e; simp [gr]
    · simp [e]
theorem shadows : Shadows := fun _ _ _ _ M h g t hh => by
  have all (n : ℕ) : ∀ s t, lawWith h (M.run n s) t = M.law h g n s t := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro s t
      refine (lawWith_readAll h g t M.points (fun x hx => hh x hx t) _).trans ?_
      refine congrArg _ (funext ?_)
      rintro ⟨s', x | a⟩
      · exact congrArg _ (funext fun r => ih _ _)
      · rfl
  exact all _ _ _
end Common
