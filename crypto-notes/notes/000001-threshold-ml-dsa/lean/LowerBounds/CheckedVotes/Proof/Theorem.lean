import LowerBounds.CheckedVotes.Proof.Chance
/-! # Proof of Theorem 1

Uniqueness is the definition of pinned contributions: two accepted outputs that differ are two accepted votes with
different contributions. For unpredictability, the reduction's run is the predictor's run with each call passed on to
party i. If the predictor is right on a view that it did not ask about, comb of the named parties' contributions and
the guess is what the honest certificate of the named parties and party i opens to, which is the seed unless honest
certificates disagree there. A uniform string equals it with chance one over the number of strings. -/
noncomputable section
namespace LowerBounds.CheckedVotes
open Classical Finset Common
open scoped ENNReal

variable {N : ℕ} {Ω Pub X V Sd C : Type} {S : Scheme N Ω Pub X V Sd}

/-- The reduction's run is the predictor's run, with party i's name put on each call. -/
theorem runLog_relay (P : Pins S C) (i : Fin N) (ω : Ω) (p : Prog X (fun _ => C × V) (X × C)) :
    runLog (S.honest ω) (P.relay i (S.pub ω) p) =
      (runLog (P.eval i ω) p).map fun r => ((r.1.1, (S.pub ω, r.1.1, r.1.2)), r.2.map fun x => (i, x)) := by
  induction p with
  | ret r => simp [Pins.relay, runLog, PMF.pure_map]
  | draw q k ih => simp only [Pins.relay, runLog, ih, PMF.map_bind]
  | ask x k ih =>
    simp only [Pins.relay, runLog, PMF.map_comp]
    rw [show S.honest ω (i, x) = S.vote ω i x from rfl, ih]
    simp only [PMF.map_comp]
    rfl

/-- Theorem 1, uniqueness. -/
theorem unique : ClaimUnique := by
  rintro N Ω Pub X V Sd C S P i ⟨pb, x, ⟨y, π⟩, ⟨y', π'⟩⟩ ⟨⟨h1, rfl⟩, ⟨h2, rfl⟩, h3⟩
  exact ⟨h1, h2, h3⟩

/-- Theorem 1, completeness. -/
theorem complete : ClaimComplete := fun _ _ _ _ _ _ _ _ _ h i ω x => ⟨h ω i x, rfl⟩

/-- A uniform string passes the reduction's test with chance at most one over the number of strings. -/
theorem hiding_false_le [Fintype Sd] [Nonempty Sd] (P : Pins S C) (i : Fin N) (Q₀ named : Finset (Fin N))
    (A : Predictor Pub X V C) :
    prob (S.hiding Q₀ (P.reduction i named A) false) ≤ (Fintype.card Sd : ℝ)⁻¹ := by
  unfold prob Scheme.hiding
  have h : (S.μ.bind fun ω => (runLog (S.honest ω) ((P.reduction i named A).pick (S.pub ω))).bind fun r =>
      (if false = true then PMF.pure (S.seed Q₀ ω r.1.1) else PMF.uniformOfFintype Sd).map fun s =>
        (∀ q ∈ r.2, q.2 ≠ r.1.1) ∧ (P.reduction i named A).guess r.1.2 (fun j => S.vote ω j r.1.1) s) True
      ≤ (Fintype.card Sd : ℝ≥0∞)⁻¹ :=
    bind_true_le _ _ _ fun ω => bind_true_le _ _ _ fun r => by
      simp only [Bool.false_eq_true, if_false]
      exact uniform_true_le _ _ fun s hs => hs.2
  have hne : (Fintype.card Sd : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp)
  calc _ ≤ ((Fintype.card Sd : ℝ≥0∞)⁻¹).toReal := ENNReal.toReal_mono hne h
    _ = (Fintype.card Sd : ℝ)⁻¹ := by rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Theorem 1, unpredictability. -/
theorem predict : ClaimPredict := by
  intro N T Ω Pub X V Sd C _ _ S P i Q₀ named A hT hpass hfac hi hcard
  set J := S.μ.bind fun ω => (runLog (P.eval i ω) (A (S.pub ω))).map fun r => (ω, r) with hJ
  have joint : ∀ (E : Ω → (X × C) × List X → Prop),
      (S.μ.bind fun ω => (runLog (P.eval i ω) (A (S.pub ω))).map (E ω)) = J.map fun q => E q.1 q.2 := by
    intro E
    rw [hJ, PMF.map_bind]
    congr 1
    funext ω
    rw [PMF.map_comp]
    rfl
  have hWin : P.predicts i A = prob (J.map fun q => q.2.1.1 ∉ q.2.2 ∧ q.2.1.2 = (P.eval i q.1 q.2.1.1).1) := by
    unfold Pins.predicts
    rw [joint (fun ω r => r.1.1 ∉ r.2 ∧ r.1.2 = (P.eval i ω r.1.1).1)]
  let Bad : Ω × (X × C) × List X → Prop := fun q =>
    (∀ q' ∈ q.2.2.map (fun x => (i, x)), q'.2 ≠ q.2.1.1) ∧
      S.opening (S.pub q.1) q.2.1.1 (insert i named) (fun j => S.vote q.1 j q.2.1.1) ≠ S.seed Q₀ q.1 q.2.1.1
  have hBad : P.disagrees i Q₀ named A = prob (J.map Bad) := by
    unfold Pins.disagrees
    rw [← joint (fun ω r => Bad (ω, r))]
    congr 2
    funext ω
    change (runLog (S.honest ω) (P.relay i (S.pub ω) (A (S.pub ω)))).map _ = _
    rw [runLog_relay, PMF.map_comp]
    rfl
  let Real : Ω × (X × C) × List X → Prop := fun q =>
    (∀ q' ∈ q.2.2.map (fun x => (i, x)), q'.2 ≠ q.2.1.1) ∧
      (P.reduction i named A).guess (S.pub q.1, q.2.1.1, q.2.1.2) (fun j => S.vote q.1 j q.2.1.1)
        (S.seed Q₀ q.1 q.2.1.1)
  have hReal : prob (S.hiding Q₀ (P.reduction i named A) true) = prob (J.map Real) := by
    unfold Scheme.hiding
    simp only [if_true, PMF.pure_map]
    rw [← joint (fun ω r => Real (ω, r))]
    congr 2
    funext ω
    have hb : ∀ {α β : Type} (p : PMF α) (f : α → β), (p.bind fun a => PMF.pure (f a)) = p.map f :=
      fun p f => PMF.bind_pure_comp f p
    rw [hb]
    change (runLog (S.honest ω) (P.relay i (S.pub ω) (A (S.pub ω)))).map _ = _
    rw [runLog_relay, PMF.map_comp]
    rfl
  have hcard' : #(insert i named) = T := by rw [card_insert_of_notMem hi, hcard]; omega
  have key : ∀ q ∈ J.support, (q.2.1.1 ∉ q.2.2 ∧ q.2.1.2 = (P.eval i q.1 q.2.1.1).1) → Real q ∨ Bad q := by
    rintro ⟨ω, ⟨x, y⟩, L⟩ _ ⟨hx, hy⟩
    dsimp only [Pins.eval] at hx hy
    have fresh : ∀ q' ∈ L.map (fun x => (i, x)), q'.2 ≠ x := by
      intro q' hq'
      obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hq'
      intro h
      simp only at h
      exact hx (h ▸ hx')
    by_cases hb : S.opening (S.pub ω) x (insert i named) (fun j => S.vote ω j x) = S.seed Q₀ ω x
    · left
      refine ⟨fresh, ?_⟩
      show S.seed Q₀ ω x = P.comb (S.pub ω) x (insert i named) fun j =>
        if h : j.1 = i then y else P.cont (S.pub ω) j x (S.vote ω j x)
      have hf : (fun j : (insert i named : Finset (Fin N)) =>
          if h : j.1 = i then y else P.cont (S.pub ω) j x (S.vote ω j x)) =
          fun j => P.cont (S.pub ω) j.1 x (S.vote ω j.1 x) := by
        funext j
        split_ifs with h
        · rw [h, hy]
        · rfl
      rw [hf, ← hfac (S.pub ω) x (insert i named) (fun j => S.vote ω j.1 x) hcard' fun j => hpass ω j x]
      exact hb.symm
    · exact Or.inr ⟨fresh, hb⟩
  have hsum := prob_le_add J _ Real Bad key
  have hfalse := hiding_false_le P i Q₀ named A
  unfold Scheme.advantage
  rw [hReal, hBad]
  rw [← hWin] at hsum
  linarith

/-- With the seed opened by the named parties and i, the run never disagrees. -/
theorem quorum : ClaimQuorum := by
  intro N Ω Pub X V Sd C S P i named A
  unfold Pins.disagrees
  have : ∀ ω, ((runLog (S.honest ω) ((P.reduction i named A).pick (S.pub ω))).map fun r =>
    (∀ q ∈ r.2, q.2 ≠ r.1.1) ∧ S.opening (S.pub ω) r.1.1 (insert i named) (fun j => S.vote ω j r.1.1) ≠
      S.seed (insert i named) ω r.1.1) = PMF.pure False := by
    intro ω
    rw [← PMF.map_const (runLog (S.honest ω) ((P.reduction i named A).pick (S.pub ω))) False]
    congr 1
    funext r
    simp [Scheme.seed]
  simp only [this, PMF.bind_const]
  simp [prob]

/-- Agreement against all programs bounds the disagreement of the run. -/
theorem agrees : ClaimAgrees := by
  intro N T Ω Pub X V Sd C S P i Q₀ named δ A hT hagr hi hcard
  have hcard' : #(insert i named) = T := by rw [card_insert_of_notMem hi, hcard]; omega
  refine le_trans ?_ (hagr fun pb => Prod.fst <$> (P.reduction i named A).pick pb)
  set J := S.μ.bind fun ω => (runLog (S.honest ω) ((P.reduction i named A).pick (S.pub ω))).map fun r => (ω, r)
  have joint : ∀ (E : Ω → (X × Pub × X × C) × List (Fin N × X) → Prop),
      (S.μ.bind fun ω => (runLog (S.honest ω) ((P.reduction i named A).pick (S.pub ω))).map (E ω)) =
        J.map fun q => E q.1 q.2 := fun E => by
    simp only [J, PMF.map_bind, PMF.map_comp]; rfl
  simp only [runLog_map, PMF.map_comp]
  unfold Pins.disagrees
  rw [joint, joint]
  exact prob_mono _ _ _ fun q _ h => ⟨_, hcard', h.2⟩

/-- Theorem 1, cost. -/
theorem cost : ClaimCost := by
  intro N Ω Pub X V Sd C S P i named A n hA pb
  show (P.relay i pb (A pb)).Calls (fun _ => true) n
  have : ∀ (p : Prog X (fun _ => C × V) (X × C)) (m : ℕ), p.Calls (fun _ => true) m →
      (P.relay i pb p).Calls (fun _ => true) m := by
    intro p
    induction p with
    | ret r => intro m _; trivial
    | draw q k ih => intro m h b; exact ih b m (h b)
    | ask x k ih => intro m h; exact ⟨h.1, fun v => ih _ _ (h.2 _)⟩
  exact this _ n (hA pb)

/-- Theorem 1, selective form. -/
theorem selective : ClaimSelective := by
  intro N Ω Pub X V Sd C S P i named A x₀ hA pb
  show Names Prod.fst x₀ (P.relay i pb (A pb))
  have : ∀ p : Prog X (fun _ => C × V) (X × C), Names Prod.fst x₀ p → Names Prod.fst x₀ (P.relay i pb p) := by
    intro p
    induction p with
    | ret r => intro h; exact h
    | draw q k ih => intro h b; exact ih b (h b)
    | ask x k ih => intro h v; exact ih _ (h _)
  exact this _ (hA pb)

theorem claim : Claim := ⟨unique, complete, predict, quorum, agrees, cost, selective⟩

end LowerBounds.CheckedVotes
