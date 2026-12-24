import ExactSeeds.SlotSpecified.Proof.Plan
import ExactSeeds.Specified.Proof.TopTools
import ExactSeeds.SlotBatch.Proof.Prep.All
/-! # The steps put together -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Specified (Lots Sizes behind beneath layerCost)
open ExactSeeds.Joined.Specified.Proof (near_world share_pos)
open scoped ENNReal

theorem le_of_near {p p' : PMF Prop} {e : ℝ} (h : statDist p p' ≤ e) : p True ≤ p' True + .ofReal e := by
  have a := (abs_le.1 ((abs_apply_sub_le p p' True).trans h)).2
  rw [← ENNReal.ofReal_toReal (p.apply_ne_top True), ← ENNReal.ofReal_toReal (p'.apply_ne_top True),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ((statDist_nonneg _ _).trans h)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem typed_eq (m : SeedEngine.Setting.Counts) :
    ({ raw m with hashes := (raw m).hashes + m.hashes + (raw m).steps } : SeedEngine.Setting.Counts) = typed m := by
  simp only [raw, typed, Nat.zero_add]

/-- Under the planted key, from the engine as specified to the game for one ideal key. -/
theorem planted (h₁ : ToKeyed) (h₂ : EnvKeeps) (h₃ : Late) (h₄ : ToSeat) {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S}
    (H : Bytes → Out) {C : Finset G.H} (cap strong) {z : Sizes} (rho : Rho) (s : Pair)
    {D : Prog (Handed Z (S.K.expandA rho)) Handed.Ans (Bytes × Sig)} {n c} (fits : Z.Fits S.K.expandA C z) (tally : Tally D n c) :
    alone (cell Z C rho H cap strong s) D ≤
      mean (unif (Lots (Z.Y (S.K.expandA rho)) × (Z.low (S.K.expandA rho)).long.Streams))
        (fun y => alone (seated Z C rho H cap strong s y.1 y.2) D) + .ofReal (reading Z (S.K.expandA rho) z n c) := by
  obtain ⟨fit, reads, timed, enough, most⟩ := fits.batches (S.K.expandA rho)
  have a := le_of_near (SeedEngine.Specified.toPlain _ _ _ _ (fun x y e => (fit.programs x y e).2.2.1) _ z reads timed enough most
    (mem_singleton_self _) (filling (Z.fill _)) (Classical.arbitrary _) _ _ _ _ _ (h₂ Γ G S Z H C cap strong rho s D n c tally))
  rw [typed_eq] at a
  have δ0 := reads.pos
  have η0 := share_pos enough
  rw [h₁ Γ G S Z H C cap strong rho s D]
  refine a.trans ((add_le_add ((h₃ Γ G S Z H C cap strong z rho s D n c fits tally).trans
    (add_le_add (h₄ Γ G S Z H C cap strong z rho s D n c fits tally) le_rfl)) le_rfl).trans ?_)
  rw [add_assoc, add_assoc, ← ENNReal.ofReal_add (by positivity) (by unfold layerCost SeedEngine.Setting.readCost; positivity),
    ← ENNReal.ofReal_add (by positivity) (by unfold layerCost SeedEngine.Setting.readCost; positivity)]
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  simp only [reading, raw]
  ring

theorem reduces_of (core : Core) (h₀ : Filters) (h₁ : ToCells) (h₂ : CellsMirror) (h₃ : Around) (h₄ : ToKeyed) (h₅ : EnvKeeps)
    (h₆ : Late) (h₇ : ToSeat) (h₈ : BackIs) (hc : Counted) : Reduces := by
  intro H E Γ G S Z P T F B RB opens V C cap r t β z η strong A m n fits keeps few steps cost
  obtain rfl := fits.keys.1.matrix
  obtain ⟨fk, ⟨reads, timed, enough, most⟩, link⟩ := fits.keys
  have w := near_world T S.X (fun x y e => (fk.programs x y e).2.2.1) (filling Z.fill₀) F opens V z reads timed enough most
    (by rw [fk.sets.2.1, fk.sets.2.2]; exact map_subset_map.2 fits.runs.1.corrupt) (S.π.world S.X)
    ((hc H Γ G S Z P B RB C A m n t keeps).1 cap strong β steps) fun D hD =>
      link ▸ Prep.keyRealized S.K S.π S.X fk.design ⟨fk.rings.1, fk.rings.2.1, fk.rings.2.2.1, fun x z hz =>
        let ⟨a, b, c, d, _⟩ := fk.programs x z hz; ⟨a, b, c, d⟩⟩ z.k fk.rings.2.2.2.1 fk.rings.2.2.2.2 _ D _ hD
  let Φ : Filtered T F opens V := ⟨fun x => (h₀ Γ G S Z P B RB T F opens V x.1 x.2).choose,
    fun x => (h₀ Γ G S Z P B RB T F opens V x.1 x.2).choose_spec.1, fun x => (h₀ Γ G S Z P B RB T F opens V x.1 x.2).choose_spec.2⟩
  have η0 : 0 ≤ η := by
    obtain ⟨-, reads, -, enough, -⟩ := fits.batches (S.K.expandA 0)
    have := reads.pos
    have := share_pos enough
    exact le_trans (by unfold reading layerCost SeedEngine.Setting.readCost; positivity) (cost (S.K.expandA 0))
  let F' := cells Z C H cap strong
  have one (rho : Rho) (s : Pair) (j : ℕ) (x) (f : Front Z V) :
      inside (Φ.at' x) C F' (cell Z C rho H cap strong s) (image (S.K.expandA rho) s) j A f ≤
        mean (unif (Lots (Z.Y (S.K.expandA rho)) × (Z.low (S.K.expandA rho)).long.Streams)) (fun y =>
          inside (Φ.at' x) C F' (seated Z C rho H cap strong s y.1 y.2) (image (S.K.expandA rho) s) j A f) + .ofReal η := by
    obtain ⟨D, cD, eD⟩ := h₃ Γ G S Z P B RB C _ (Φ.at' x) f F' rho (image (S.K.expandA rho) s) j A m n t keeps
    simp only [eD]
    exact (planted h₄ h₅ h₆ h₇ H cap strong rho s fits cD).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (cost _)))
  have calls : A.Calls Act.oracles (n.batch.hashes + n.hashes) := (keeps.batchHashes.or keeps.hashes).of_le (by
    intro c h
    cases c
    case under kid x => cases x <;> first | rfl | cases h
    all_goals cases h)
  have c (x) (f : Front Z V) := core Γ G S Z P B RB _ C z.k fk fits.runs.1 _ (Φ.at' x) f F' (cell Z C · H cap strong)
    (fun rho s => (h₂ Γ G S Z H C cap strong rho s).some) A r _ (keeps.keyNames.mono Subset.rfl few) calls
  have a := h₁ Γ G S Z P B RB T F opens V Φ H C cap strong z A fits
  have b := h₈ Γ G S Z P B RB T F opens V Φ H C cap strong r A
  set L := (World.plain H S.K.expandA).env.law (game S.J H S.K.expandA C cap strong (toOne T F opens V H C r A)) True with hL
  have total := a.trans (mean_mono _ fun x _ => mean_mono _ fun v _ => (c x _).trans (sum_le_sum fun j _ =>
    add_le_add (mean_mono _ fun rho _ => mean_mono _ fun s _ => one rho s j x _) le_rfl))
  have turn {α β γ δ : Type} (p : PMF α) (p' : PMF β) (q : PMF γ) (q' : PMF δ) (g : α → β → γ → δ → ℝ≥0∞) :
      mean p (fun a => mean p' fun b => mean q fun c => mean q' fun d => g a b c d) =
        mean q fun c => mean q' fun d => mean p fun a => mean p' fun b => g a b c d := by
    rw [mean_congr p fun a _ => mean_comm p' q _, mean_comm p q]
    refine mean_congr q fun c _ => ?_
    rw [mean_congr p fun a _ => mean_comm p' q' _, mean_comm p q']
  simp only [mean_add_const, mean_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at total
  rw [sum_congr rfl fun j _ => turn _ _ _ _ _, b, ← mul_add, ← mul_add] at total
  have fin : L ≠ ⊤ := PMF.apply_ne_top _ _
  have div : ((n.batch.hashes + n.hashes : ℕ) : ℝ≥0∞) / 2 ^ 256 ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)
  have real := ENNReal.toReal_mono (by finiteness) total
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) div, ENNReal.toReal_add fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal η0, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, Nat.cast_add r, Nat.cast_one] at real
  refine w.trans (add_le_add le_rfl (real.trans (le_of_eq ?_)))
  change _ = (r + 1) * (L.toReal + _ + η)
  ring
end ExactSeeds.SlotBatch.Joined.Specified.Proof
