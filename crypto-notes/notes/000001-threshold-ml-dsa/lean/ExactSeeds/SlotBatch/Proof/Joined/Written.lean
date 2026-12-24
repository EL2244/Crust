import ExactSeeds.SlotBatch.Proof.Joined.WrittenClerk
import ExactSeeds.SlotBatch.Proof.Joined.Final
import ExactSeeds.SlotBatch.Proof.Joined.Whole
import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsOne
/-! # The claims for the reduction that runs the written draw -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common

theorem opens_written {E : SeedEngine.Setting} [E.Chosen] {N : ℕ} {B : Batch.Program N} {Δ : Batch.Dealing B} (K : Prep.Link E Δ)
    (L : Prep.Reading E N) (A : Mat) (sound : B.Sound) (s rid) (R : E.Record) : Prep.opens K L A s rid R = (do
      let P := R.req.prog
      let r := L.req P
      let o ← Batch.openings B r; let (k, f, g, ζ) ← Batch.ideal B r
      let y : Prep.Page K := ⟨o, ← K.spare P, Classical.arbitrary _, R, false, false⟩
      let start := (y.note _ L A s rid).start (Batch.heldParts (L.start Δ.rule P R.car) r)
      let ξ ← LowerBounds.Exact.law (Batch.drawAtSpoil start o (o.parts B r k f g))
      let κ ← Δ.rest r
      pure { y with a := K.build P (SeedEngine.Setting.known (s.streams P rid)) y.ε { ξ with mask := ζ } κ }) := by
  rw [Prep.Proof.opens_eq K L A s rid R sound]
  unfold Prep.Proof.opensGiven
  refine bind_congr_support _ fun o ho => bind_congr_support _ fun ⟨k, f, g, ζ⟩ hv => bind_congr_support _ fun ε _ => ?_
  have w (st : Batch.Start B) (e : L.req R.req.prog = st.r) : Batch.redraw B st o (o.parts B (L.req R.req.prog) k f g) =
      LowerBounds.Exact.law (Batch.drawAtSpoil st o (o.parts B (L.req R.req.prog) k f g)) := by
    rw [e] at ho hv ⊢
    exact (SlotBatch.Proof.written _ B st sound o ho k f g ζ hv).symm
  dsimp only
  rw [w _ rfl]
theorem nameDraw : NameDraw := fun _ _ J h ok =>
  opens_written (J.link h) _ _ ⟨batch_forms.1, batch_forms.2.2.1 _ ok.most.1 ok.most.2.1, ok.cover⟩
theorem sameDraw : SameDraw := fun W _ _ J h C cap strong B ok =>
  Lined.game_second W C cap strong _ fun pk => Lined.holds_simulated (Lined.through_holds
    ⟨batch_forms.1, batch_forms.2.2.1 _ (ok _).most.1 (ok _).most.2.1, (ok _).cover⟩ (B pk))
theorem toWritten_le {H E Γ G J h C Q k strong B n ε} (fits : Fits (Γ := Γ) (G := G) J C B n k ε) :
    (World.plain H E).Pr (game J H E C Q strong B) ≤ (World.plain H E).Pr (Protocol.game _ Γ (written J h) C Q strong
      (toWritten J h _ C B)) + G.bound n.runs k + ε := by
  rw [sameDraw _ Γ G J h C Q strong B fun A => (fits.batches A).design]
  exact (reduces H E Γ G J h C Q k strong B n ε fits).trans (add_le_add (SlotRuns.reduces H E Γ G (rule J h) C Q k strong
    (toShares J h _ B) n.runs fits.runs fun pk => counted _ Γ G J h _ _ _ n (fits.keeps pk)) le_rfl)
theorem writtenUnforgeable : WrittenUnforgeable := by
  intro H E Γ G J h C Q L k B n ε fits small W S B'
  have u := ExactSeeds.unforgeable H E Γ (written J h) C Q L (toWritten J h W C B) fits.runs.profile
    (SlotRuns.Proof.card_le fits.runs) small
  refine ⟨((toWritten_le (h := h) fits).trans (add_le_add (add_le_add u.1 le_rfl) le_rfl)).trans_eq ?_,
    ((toWritten_le (h := h) fits).trans (add_le_add (add_le_add u.2 le_rfl) le_rfl)).trans_eq ?_,
    online_asks W S L Q _ (bounded W Γ _ C Q _)⟩
  all_goals exact (add_comm _ _).trans ((congrArg _ (add_comm _ _)).trans (add_assoc _ _ _).symm)
theorem writtenStandard : WrittenStandard := by
  intro X b Γ G J h C strong Q L M k B n ε pre solver fits small tries ball W S F derived hidden
  have w := as_written X b S strong Q L M _ pre solver (bounded W Γ _ C Q (toWritten J h W C B)) small tries ball
  have p := ExactSeeds.reduces _ _ Γ (written J h) C Q strong (toWritten J h W C B) fits.runs.profile (SlotRuns.Proof.card_le fits.runs)
  refine ⟨((toWritten_le (h := h) fits).trans (add_le_add (add_le_add (p.trans w.1) le_rfl) le_rfl)).trans_eq ?_, w.2⟩
  exact (add_comm _ _).trans ((congrArg _ (add_comm _ _)).trans (add_assoc _ _ _).symm)
theorem writtenWhole : WrittenWhole := by
  intro H expandA Γ G S h Y P T F W C Q L k r q apart δ η ε B m n ok fits batches runs reads keeps names price terms small
  have step (strong : Bool) :=
    wholeReduces H expandA Γ G S Y P T F W C Q k r q apart δ η strong B m n ok fits batches runs reads keeps names price
  have counts := wholeCounted H Γ G S Y P T F W C r q B m n keeps
  obtain ⟨B₀, e⟩ : ∃ B₀, Suite.toOne Y T F W H C r B = B₀ := ⟨_, rfl⟩
  rw [e] at step counts ⊢
  have u := writtenUnforgeable H expandA Γ G S.J h C Q L k B₀ n ε ⟨batches, runs, counts, terms⟩ small
  have pos : (0 : ℝ) ≤ r + 1 := by positivity
  have key {a e g t c d : ℝ} (h : a ≤ e + g + t) : a + c + d ≤ c + d + e + g + t := by linarith
  exact ⟨(step false).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (key u.1) pos)),
    (step true).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (key u.2.1) pos)), u.2.2⟩
end ExactSeeds.SlotBatch.Joined.Proof
