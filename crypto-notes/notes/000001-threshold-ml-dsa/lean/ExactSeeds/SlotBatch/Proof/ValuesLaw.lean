import ExactSeeds.SlotBatch.Proof.ValuesLawLines
/-! # The distribution of a batch -/
noncomputable section
namespace ExactSeeds.SlotBatch.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.SlotBatch.Batch
open Common hiding shown law
open LowerBounds.Exact (law)
open ExactSeeds.Proof
open scoped BigOperators ENNReal
variable {N : ℕ} {G : Program N}

/-- The mean of a test over summands, sums of gates and masks, at given values of all else. -/
def inner (G : Program N) (r : BatchReq N) (g : Opened × Parts × (ℕ → PerSlot Fp) → ℝ≥0∞) (top : ℕ → ℕ) (D : ℕ → Vec 6 Fq)
    (sh : Use → ℕ → Option ℕ) (θ : Use → ℕ → ℕ → Option ℕ) (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) : ℝ≥0∞ :=
  mean (many r.gates (unif Gate) 0) fun γ => mean (many r.gates (unif (Vec 6 Fq)) 0) fun e =>
    mean (law (masks G.slots r)) fun ζ => g (⟨top, D, sh, θ, e⟩, Opened.parts G ⟨top, D, sh, θ, e⟩ r k f γ, ζ)

theorem inner_congr (r : BatchReq N) (g) (top D sh θ) {k k' : ℕ → Vec 3 ℤ} {f f' : ℕ → Vec 2 ℤ}
    (hk : ∀ i, Full G r top .kept i → k i = k' i) (hf : ∀ i, Full G r top .fresh i → f i = f' i) :
    inner G r g top D sh θ k f = inner G r g top D sh θ k' f' := by
  have e (γ e) : Opened.parts G ⟨top, D, sh, θ, e⟩ r k f γ = Opened.parts G ⟨top, D, sh, θ, e⟩ r k' f' γ := by
    unfold Opened.parts
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl) <;> dsimp only <;> split_ifs with h
    exacts [congrArg some (hk i ⟨h.1, h.2.2 nofun⟩), rfl, congrArg some (hf i ⟨h.1, h.2.2 nofun⟩), rfl]
  simp only [inner, e]

/-- The left side, with the sums of gates made uniform. -/
theorem mean_real (s : Start G) (g : Opened × Parts × (ℕ → PerSlot Fp) → ℝ≥0∞) :
    (mean (draw G s.r) fun ξ => g (openedBy s ξ, partsBy s ξ, ξ.mask)) =
    mean (many (G.lines s.r) (unif Fq) 0) fun y => mean (many s.r.attempts.length (unif (Vec 6 Fq)) 0) fun x =>
      mean (unif ((u : Use) → Fin (G.digits s.r u) → Fp)) fun d =>
        inner G s.r g (topOf G s.r y) (diffBy s y x) (shownOf G s.r fun u => spread 0 (d u))
          (thetaBy s y fun u => spread 0 (d u)) (keptBy G s.r y) (freshBy G s.r y) := by
  simp only [draw_eq, mean_bind, mean_pure]
  refine congrArg _ (funext fun y => congrArg _ (funext fun x => congrArg _ (funext fun d => ?_)))
  rw [mean_comm]
  simp only [mean_comm (law (masks G.slots s.r))]
  rw [mean_comm]
  refine congrArg _ (funext fun γ => ?_)
  exact mean_many_sub s.r.gates (fun i k =>
    ∑ d, ((Function.update (s.known.summand i k) (s.known.lacks i k) (γ i k) (some d)).val : Fq)) fun e =>
      let o : Opened := ⟨topOf G s.r y, diffBy s y x, shownOf G s.r fun u => spread 0 (d u),
        thetaBy s y fun u => spread 0 (d u), e⟩
      mean (law (masks G.slots s.r)) fun ζ => g (o, o.parts G s.r (keptBy G s.r y) (freshBy G s.r y) γ, ζ)

/-- The right side. -/
theorem mean_ideal (r : BatchReq N) (g : Opened × Parts × (ℕ → PerSlot Fp) → ℝ≥0∞) :
    (mean (openings G r) fun o => mean (ideal G r) fun v => g (o, o.parts G r v.1 v.2.1 v.2.2.1, v.2.2.2)) =
    mean (many (G.lines r) (unif Fq) 0) fun y => mean (many r.attempts.length (unif (Vec 6 Fq)) 0) fun x =>
      mean (unif ((u : Use) → Fin (G.digits r u) → Fp)) fun d => mean (unif (Sums G r)) fun θ =>
        mean (many r.kept (nonce 3) 0) fun k => mean (many r.fresh (nonce 2) 0) fun f =>
        inner G r g (topOf G r y) x (shownOf G r fun u => spread 0 (d u))
          (thetaOf G r (shownOf G r fun u => spread 0 (d u)) θ) k f := by
  simp only [openings, draw_eq, ideal_eq, mean_bind, mean_bind', mean_pure, mean_pure', mean_const]
  refine congrArg _ (funext fun y => congrArg _ (funext fun x => congrArg _ (funext fun d => ?_)))
  rw [mean_comm]
  refine congrArg _ (funext fun θ => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun k => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun f => ?_)
  rw [mean_comm]
  rfl

/-- The distribution of what opens, the new parts, the summands and the masks, as functions of uniform residues. -/
theorem plain_law (hG : G.Sound) (s : Start G) :
    (draw G s.r).map (fun ξ => (openedBy s ξ, partsBy s ξ, ξ.mask)) = (do
      let o ← openings G s.r; let (k, f, g, ζ) ← ideal G s.r
      pure (o, o.parts G s.r k f g, ζ)) := ext_mean fun g => by
  simp only [mean_map, mean_bind', mean_pure']
  refine (mean_real s g).trans (Eq.trans ?_ (mean_ideal s.r g).symm)
  refine Eq.trans (congrArg _ (funext fun y => ?_)) ((nonce_law G s.r hG (fun top k f =>
    mean (many s.r.attempts.length (unif (Vec 6 Fq)) 0) fun x =>
      mean (unif ((u : Use) → Fin (G.digits s.r u) → Fp)) fun d => mean (unif (Sums G s.r)) fun θ =>
        inner G s.r g top x (shownOf G s.r fun u => spread 0 (d u))
          (thetaOf G s.r (shownOf G s.r fun u => spread 0 (d u)) θ) k f)
    fun top k k' f f' hk hf => by simp only [inner_congr s.r g top _ _ _ hk hf]).trans ?_)
  · refine (mean_many_sub s.r.attempts.length (fun a k => 4190208 - 16 * s.A.app (modq (nonceBy s y a)) k) fun x =>
      mean (unif ((u : Use) → Fin (G.digits s.r u) → Fp)) fun d =>
        inner G s.r g (topOf G s.r y) x (shownOf G s.r fun u => spread 0 (d u))
          (thetaBy s y fun u => spread 0 (d u)) (keptBy G s.r y) (freshBy G s.r y)).trans (congrArg _ (funext fun x => ?_))
    exact digit_law G s.r (fun u i j e => (G.lay u.1).place (flagBy s y u.1 i) j (u.shift + e)) fun sh θ =>
      inner G s.r g (topOf G s.r y) x sh θ (keptBy G s.r y) (freshBy G s.r y)
  · refine congrArg _ (funext fun y => ?_)
    simp only [mean_comm (many s.r.kept (nonce 3) 0)]
    simp only [mean_comm (many s.r.fresh (nonce 2) 0)]
end ExactSeeds.SlotBatch.Proof.Batch

namespace ExactSeeds.SlotBatch.Proof
open Common ExactSeeds.SlotBatch.Batch Batch
theorem batchLaw : BatchLaw := fun _ G s rule hG h => by
  rw [← plain_law hG s]
  refine ext_mean fun g => ?_
  simp only [mean_bind', mean_pure', mean_map]
  refine congrArg _ (funext fun ξ => ?_)
  rw [mean_congr _ (g' := fun _ => g (openedBy s ξ, partsBy s ξ, ξ.mask)) fun T hT => by
    rw [opened_eq hG (h ξ T hT), parts_eq hG (h ξ T hT _) (h ξ T hT _)], mean_const]
end ExactSeeds.SlotBatch.Proof
