import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyFresh
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadyRisk` at the constants of ML-DSA-87.
/-! # The weights of a fixed target -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (C : Finset (Party Γ.ρ))
variable {C} {K : Set Dig} {t t' : LowSt Γ} {y : LowOp Γ} {p : PMF (LowSt Γ × Prop)} {id : B32} {τ : Target Γ}

theorem mean_sum_smul {F : Type} [Field F] [Fintype F] [DecidableEq F] {e : Fin 4 → F} (h : e ≠ 0) :
    mean (Common.unif (Fin 4 → Fin 3 → F)) (fun r => ind (∑ j, e j • r j = 0)) ≤ ((Fintype.card F : ℝ≥0∞) ^ 3)⁻¹ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  rw [Late.mean_redraw j, mean_comm]
  refine mean_le _ fun v _ => (mean_unif_set {k | ∑ i, e i • update v j k i = 0} 1 (Set.encard_le_one_iff.2 fun a b ha hb => ?_)).trans ?_
  · have (k : Fin 3 → F) : ∑ i, e i • update v j k i = e j • k + ∑ i ∈ univ.erase j, e i • v i := by
      rw [← add_sum_erase _ _ (mem_univ j), update_self]
      exact congrArg _ (sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)])
    exact smul_right_injective _ hj (add_right_cancel ((this a).symm.trans (ha.trans (hb.symm.trans (this b)))))
  · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_one, one_div]
/-- The chance that new weights hide a given error. -/
@[irreducible] def chance : ℝ≥0∞ := ((prime : ℝ≥0∞) ^ 3)⁻¹
theorem mean_weigh {e : Four} (h : e ≠ 0) : mean (Common.unif (Fin 4 → Ext)) (fun r => ind (weigh e r = 0)) ≤ chance := by
  have := mean_sum_smul h
  rw [ZMod.card] at this
  unfold chance; exact this
/-- The chance that the weights of the target hide its error, as far as it is known in `t`. -/
def risk (t : LowSt Γ) (id : B32) (τ : Target Γ) : ℝ≥0∞ :=
  if ∃ r, Reached t id τ r then ind (∃ r, Reached t id τ r ∧ weigh τ.gap r = 0) else chance
theorem risk_same (h : ∀ r, Reached t' id τ r ↔ Reached t id τ r) : risk t' id τ = risk t id τ := by simp only [risk, h]
/-- No commitment of the target waits for its secret. -/
def Settled (t : LowSt Γ) (id : B32) (τ : Target Γ) : Prop :=
  ∀ l ∈ τ.set, t.sec.names (1, id, l) = none → ∀ x, t.sec.made (1, id, l) ≠ some (x, τ.commits l)
theorem Settled.avoids (s : Settled t id τ) (hK : ∀ l ∈ τ.set, τ.commits l ∈ K) (a : Avoids K t t') : Settled t' id τ :=
  fun l hl n x e => s l hl (by
    by_contra c; obtain ⟨v, c⟩ := Option.ne_none_iff_exists'.1 c; simp [a.names _ v c] at n) x (a.made _ _ _ (hK l hl) e)
theorem Settled.reached (s : Settled t id τ) (hK : ∀ l ∈ τ.set, τ.commits l ∈ K) (a : Avoids K t t') (r : Fin 4 → Ext) :
    Reached t' id τ r ↔ ∃ (sd : Party Γ.ρ → B32) (seed : Dig), (∀ l ∈ τ.set, t.sec.table ((1, id, l), 0, sd l) = some (τ.commits l)) ∧
      t'.toss.table (.checkSeed id τ.seed (onSet τ.set fun l => (τ.commits l, sd l))) = some seed ∧
      t'.toss.table (.weights seed τ.n) = some r :=
  exists₂_congr fun _ _ => and_congr_left' (forall₂_congr fun l hl =>
    ⟨fun e => (a.table _ _ _ _ (hK l hl) e).resolve_right fun c => s l hl c.1 _ c.2, a.kept _ _⟩)
theorem mean_risk (h : ∀ r ∈ p.support, ¬ r.2 → ∀ w, Reached r.1 id τ w ↔ Reached t id τ w) :
    mean p (fun r => ind (¬ r.2) * risk r.1 id τ) ≤ risk t id τ := mean_le _ fun r hr => by
  by_cases c : r.2
  · simp [ind_neg (not_not.2 c)]
  · rw [ind_pos c, one_mul, risk_same (h r hr c)]
theorem Shape.risk (h : Shape K t y p) (a : Apart t) (s : Settled t id τ) (hK : ∀ l ∈ τ.set, τ.commits l ∈ K) (gap : τ.gap ≠ 0) :
    mean p (fun r => ind (¬ r.2) * risk r.1 id τ) ≤ risk t id τ := by
  have iff r hr new := s.reached hK (h.fresh a r hr new).2
  cases h with
  | still b => exact mean_risk fun r hr new w => by rw [iff r hr new, (b r hr).1.toss]; rfl
  | ask _ b | make b | shows _ _ b =>
    refine mean_risk fun r hr new w => ?_
    rw [iff r hr new]
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [(b v).1.toss]; rfl
  | fix b =>
    refine mean_risk fun r hr new w => ?_
    rw [iff r hr new]
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    simp only [(b v).1.toss, Reached, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
  | @read z g e b =>
    by_cases hit : ∃ (sd : Party Γ.ρ → B32) (seed : Dig), (∀ l ∈ τ.set, t.sec.table ((1, id, l), 0, sd l) = some (τ.commits l)) ∧
        t.toss.table (.checkSeed id τ.seed (onSet τ.set fun l => (τ.commits l, sd l))) = some seed ∧ z = .weights seed τ.n
    · obtain ⟨sd, seed, c₁, c₂, rfl⟩ := hit
      have one {sd' : Party Γ.ρ → B32} {seed' : Dig} (d₁ : ∀ l ∈ τ.set, t.sec.table ((1, id, l), 0, sd' l) = some (τ.commits l))
          (d₂ : t.toss.table (.checkSeed id τ.seed (onSet τ.set fun l => (τ.commits l, sd' l))) = some seed') : seed' = seed := by
        rw [show onSet τ.set (fun l => (τ.commits l, sd' l)) = onSet τ.set fun l => (τ.commits l, sd l) from funext fun l => by
          unfold onSet; split_ifs with hl
          exacts [by simp only [(a.table _ _ _ _ _ _ (d₁ l hl) (c₁ l hl)).2], rfl], c₂] at d₂
        exact (Option.some.inj d₂).symm
      have new : Links.risk t id τ = chance := if_neg fun ⟨r, _, _, d₁, d₂, d₃⟩ => by rw [one d₁ d₂, e] at d₃; cases d₃
      rw [new, mean_map]
      refine le_trans (mean_mono _ fun v hv => ?_) (mean_weigh gap)
      have fresh : ¬ (g v).2 := by simp [(b v).2, digestOf]
      have iff := iff _ ((PMF.mem_support_map_iff ..).2 ⟨v, hv, rfl⟩) fresh
      simp only [(b v).1.toss, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne] at iff
      rw [ind_pos fresh, one_mul, Links.risk, if_pos ⟨v, (iff v).2 ⟨sd, seed, c₁, c₂, update_self ..⟩⟩]
      refine ind_mono fun ⟨w, hw, zero⟩ => ?_
      obtain ⟨_, _, d₁, d₂, d₃⟩ := (iff w).1 hw
      rw [one d₁ d₂, update_self] at d₃
      exact Option.some.inj d₃ ▸ zero
    · refine mean_risk fun r hr new w => ?_
      rw [iff r hr new]
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rw [(b v).1.toss]
      refine exists₂_congr fun sd seed => and_congr_right fun c => ⟨fun ⟨d₂, d₃⟩ => ?_, .imp (update_kept e v) (update_kept e v)⟩
      rcases update_some d₂ with ⟨-, d₂⟩ | ⟨rfl, rfl⟩
      · exact ⟨d₂, by rwa [update_of_ne fun c' => hit ⟨sd, seed, c, d₂, c'.symm⟩] at d₃⟩
      · rw [update_of_ne (by simp)] at d₃
        exact absurd ((b v).2.2 ⟨v, rfl, .inr (.inr (.inr (.inr ⟨τ.n, fun n => by cases n.symm.trans d₃⟩)))⟩) new
theorem Ok.risk {q : Low Γ α} {n : ℕ} {f : Prop} (h : Ok C q t n) (a : Apart t) (s : Settled t id τ) (hK : ∀ l ∈ τ.set, τ.commits l ∈ K)
    (gap : τ.gap ≠ 0) : mean (lawWith (watched C K) q (t, f)) (fun r => ind (¬ r.2.2) * risk r.2.1 id τ) ≤ risk t id τ := by
  refine (h.potential (Inv := fun _ t f => ¬ f → Apart t ∧ Settled t id τ) (Ψ := fun t f => ind (¬ f) * Links.risk t id τ) (δ := 0)
    (fun _ _ _ _ _ sh _ i r hr new => ?_) (fun _ _ f _ p sh _ i => ?_) fun _ => ⟨a, s⟩).trans ?_
  · obtain ⟨a, s⟩ := i fun c => new (.inl c)
    exact (sh.fresh a r hr fun c => new (.inr c)).imp_right (s.avoids hK)
  · by_cases c : f
    · simp [c]
    · simpa [c] using sh.risk (i c).1 (i c).2 hK gap
  · simpa using mul_le_of_le_one_left' (ind_le_one _)

end Glaze.Game.Hybrid.Links
