import Whiteout.Hints.Ledger
import Whiteout.Hints.Smooth
import Whiteout.Hints.Unround
/-! # The calls of the machine and their requirements -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [DecidableEq ι] [DecidableEq κ] [DecidableEq κ']
variable {X A Rec : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Rec] [MeasurableSingletonClass Rec]
variable {G : Type} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
variable {J : Type} [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]

lemma le_of_room {α : ℝ} (hα : 0 ≤ α) {sg : κ → ℝ} (hs : ∀ i, 0 < sg i) {Γ : Matrix κ κ ℝ}
    (hΓ : Γ.PosSemidef)
    (room : ((diagonal fun i => sg i ^ 2) - Γ - α ^ 2 • (1 : Matrix κ κ ℝ)).PosSemidef) (i : κ) :
    α ≤ sg i := by
  have h1 := room.diag_nonneg (i := i)
  have h2 := hΓ.diag_nonneg (i := i)
  simp only [Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
    mul_one] at h1
  exact (pow_le_pow_iff_left₀ hα (hs i).le two_ne_zero).1 (by linarith)

lemma diag_split (α : ℝ) (sg : κ → ℝ) (Γ : Matrix κ κ ℝ) :
    Γ + ((diagonal fun i => sg i ^ 2) - Γ - α ^ 2 • (1 : Matrix κ κ ℝ)) =
      diagonal fun i => sg i ^ 2 - α ^ 2 := by
  ext i j; by_cases e : i = j
  · subst e; simp; ring
  · simp [diagonal_apply_ne _ e, one_apply_ne e]

theorem draw_close {α : ℝ} (hα : 1 ≤ α) {sg : κ → ℝ} (hs : ∀ i, 0 < sg i) {Γ : Matrix κ κ ℝ}
    (hΓ : Γ.PosSemidef)
    (room : ((diagonal fun i => sg i ^ 2) - Γ - α ^ 2 • (1 : Matrix κ κ ℝ)).PosSemidef) (μ : E κ) :
    Within (er0 α κ) (D sg μ.ofLp) (drawK α sg Γ ∘ₘ N μ Γ) := by
  rw [drawK, ← Measure.comp_assoc, linK_one_comp μ hΓ room, diag_split]
  exact discrete_within_rounded hα (le_of_room (by linarith) hs hΓ room) μ

structure RingItems (L : Layout ι κ X (κ → ℤ) Rec G J) (α : ℝ) (Abar : (κ → ℤ) →+ G) where
  sg : Rec → κ → ℝ
  hsg : Measurable sg
  ct : Rec → G
  sg_pos : ∀ r i, 0 < sg r i
  Γ_pos : ∀ r, (L.item.Γ r).PosDef
  room : ∀ r, ((diagonal fun i => sg r i ^ 2) - L.item.Γ r -
    α ^ 2 • (1 : Matrix κ κ ℝ)).PosSemidef
  K_eq : ∀ r u, L.item.K (r, u) = drawK α (sg r) (L.item.Γ r) u
  π_eq : ∀ r z, L.π (r, z) = Abar z - ct r

structure HintData {Z : Type} [MeasurableSpace Z] (c : Call ι κ' X A Z Rec G J) (α : ℝ) where
  o : X → E κ'
  sg : X → κ' → ℝ
  ho : Measurable o
  hsg : Measurable sg
  out : Kernel (X × (κ' → ℤ)) X
  markov : IsMarkovKernel out
  sg_pos : ∀ x i, 0 < sg x i
  Γ_pos : ∀ x, (c.hint.Γ x).PosDef
  room : ∀ x, ((diagonal fun i => sg x i ^ 2) - c.hint.Γ x -
    α ^ 2 • (1 : Matrix κ' κ' ℝ)).PosSemidef
  K_eq : ∀ x u, c.hint.K (x, u) = (RR α ∘ₘ N (u + o x) ((diagonal fun i => sg x i ^ 2) -
    c.hint.Γ x - α ^ 2 • (1 : Matrix κ' κ' ℝ))).bind fun z => out (x, z)

variable {L : Layout ι κ X (κ → ℤ) Rec G J} {c : Call ι κ' X A (κ → ℤ) Rec G J} {α : ℝ} {Abar : (κ → ℤ) →+ G}

noncomputable def RingItems.real (I : RingItems L α Abar) (s : E ι) : Kernel Rec (κ → ℤ) where
  toFun r := D (I.sg r) (mv (L.item.C r) s).ofLp
  measurable' := measurable_D₂ I.hsg
    ((WithLp.measurable_ofLp 2 _).comp (measurable_mv L.item.hC measurable_const))

instance (I : RingItems L α Abar) (s : E ι) : IsMarkovKernel (I.real s) :=
  ⟨fun r => isProbabilityMeasure_D (I.sg_pos r) _⟩

lemma RingItems.Kat_eq (I : RingItems L α Abar) (r : Rec) :
    L.item.Kat r = drawK α (I.sg r) (L.item.Γ r) := Kernel.ext fun u => I.K_eq r u

lemma RingItems.close (I : RingItems L α Abar) (hα : 1 ≤ α) (s : E ι) (r : Rec) :
    Within (er0 α κ) (I.real s r) (L.item.Kat r ∘ₘ N (mv (L.item.C r) s) (L.item.Γ r)) := by
  rw [I.Kat_eq]
  exact draw_close hα (I.sg_pos r) (I.Γ_pos r).posSemidef (I.room r) _

noncomputable def HintData.sample (d : HintData c α) (s : E ι) : Kernel X (κ' → ℤ) where
  toFun x := D (d.sg x) (mv (c.hint.C x) s + d.o x).ofLp
  measurable' := measurable_D₂ d.hsg
    ((WithLp.measurable_ofLp 2 _).comp ((measurable_mv c.hint.hC measurable_const).add d.ho))

instance (d : HintData c α) (s : E ι) : IsMarkovKernel (d.sample s) :=
  ⟨fun x => isProbabilityMeasure_D (d.sg_pos x) _⟩

noncomputable def HintData.real (d : HintData c α) (s : E ι) : Kernel X X :=
  d.out ∘ₖ (Kernel.id ×ₖ d.sample s)

instance (d : HintData c α) (s : E ι) : IsMarkovKernel (d.real s) := by
  have := d.markov
  unfold HintData.real; infer_instance

lemma HintData.close (d : HintData c α) (hα : 1 ≤ α) (s : E ι) (x : X) :
    Within (er0 α κ') (d.real s x) (c.hint.real s x) := by
  have := d.markov
  have hRR := isMarkovKernel_RR (ι := κ') (α := α) (by linarith)
  have hA : Measurable fun z => d.out (x, z) := d.out.measurable.comp measurable_prodMk_left
  have e1 : d.real s x = (Dz (d.sg x) (mv (c.hint.C x) s + d.o x)).bind fun z => d.out (x, z) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [HintData.real, Kernel.lintegral_comp _ _ _ hf, Kernel.lintegral_id_prod hf.lintegral_kernel,
      Measure.lintegral_bind hA.aemeasurable hf.aemeasurable]
    rfl
  have e2 : c.hint.real s x = (RR α ∘ₘ N (mv (c.hint.C x) s + d.o x)
      (diagonal fun i => d.sg x i ^ 2 - α ^ 2)).bind fun z => d.out (x, z) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hg : Measurable fun z => ∫⁻ x', f x' ∂(d.out (x, z)) :=
      hf.lintegral_kernel.comp measurable_prodMk_left
    rw [Step.lintegral_real _ s x hf, Measure.lintegral_bind hA.aemeasurable hf.aemeasurable,
      Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable,
      ← diag_split α (d.sg x) (c.hint.Γ x),
      ← lintegral_N_shift (d.Γ_pos x).posSemidef (d.room x) _ _ hg.lintegral_kernel]
    congr 1 with u
    rw [d.K_eq, Measure.lintegral_bind hA.aemeasurable hf.aemeasurable,
      Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
  rw [e1, e2]
  have h1 : Within (er0 α κ') _ _ := discrete_within_rounded hα
    (le_of_room (by linarith) (d.sg_pos x) (d.Γ_pos x).posSemidef (d.room x))
    (mv (c.hint.C x) s + d.o x)
  have h2 := Within.bind (c := 1) hA hA h1 (Filter.Eventually.of_forall fun _ => Within.refl _)
  rwa [mul_one] at h2

lemma er0_mono (hα : 1 ≤ α) (h : Fintype.card κ' ≤ Fintype.card κ) : er0 α κ' ≤ er0 α κ :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (r0_mono hα h))

noncomputable def loG (α ε : ℝ) (κ G : Type) [Fintype κ] [Fintype G] : ℝ≥0∞ :=
  ENNReal.ofReal (loS α ε (Fintype.card κ) / Fintype.card G)

noncomputable def hiG (α ε : ℝ) (κ G : Type) [Fintype κ] [Fintype G] : ℝ≥0∞ :=
  ENNReal.ofReal (hiS α ε (Fintype.card κ) / Fintype.card G)

lemma loG_le_hiG {ε : ℝ} (hα : 1 ≤ α) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    loG α ε κ G ≤ hiG α ε κ G := by
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hl := loS_pos (α := α) hε1 (Fintype.card κ)
  have h := hi_div_lo hα hε0 hε1 (Fintype.card κ)
  have h1 : 1 ≤ Real.exp (lam1 α ε (Fintype.card κ)) := by
    refine Real.one_le_exp (add_nonneg (r0_nonneg hα _) (Real.log_nonneg ?_))
    rw [le_div_iff₀ (by linarith)]; linarith
  rw [← h, le_div_iff₀ hl, one_mul] at h1
  exact h1

def RingItems.IsSmooth (I : RingItems L α Abar) {T : Type} (s' : T → κ → ℝ) (η : ℝ) (r : Rec) :
    Prop :=
  ∃ i, ((diagonal fun j => I.sg r j ^ 2) - (1 - η) • L.item.Γ r -
    diagonal fun j => s' i j ^ 2).PosSemidef

structure SmoothAt (Abar : (κ → ℤ) →+ G) {T : Type} (s' : T → κ → ℝ) (ε : ℝ) : Prop where
  onto : Function.Surjective Abar
  pos : ∀ i j, 0 < s' i j
  nonneg : 0 ≤ ε
  lt_one : ε < 1
  eps_le : ∀ i, eps Abar (s' i) ≤ ENNReal.ofReal ε

theorem RingItems.smooth (I : RingItems L α Abar) (hα : 1 ≤ α) {T : Type} {s' : T → κ → ℝ} {ε η : ℝ}
    (hL : SmoothAt Abar s' ε) {r : Rec} (h : I.IsSmooth s' η r) {K : Kernel (E κ) (κ → ℤ)}
    (hK : ∀ u, K u = L.item.K (r, u)) {p : (κ → ℤ) → G} (hp : ∀ z, p z = L.π (r, z)) :
    Smooth η (loG α ε κ G) (hiG α ε κ G) (L.item.Γ r) K p := by
  obtain ⟨i, hi⟩ := h
  have e1 : K = drawK α (I.sg r) (L.item.Γ r) := Kernel.ext fun u => (hK u).trans (I.K_eq r u)
  have e2 : p = fun z => Abar z - I.ct r := funext fun z => (hp z).trans (I.π_eq r z)
  rw [e1, e2]
  exact fun μ S hS hSη om =>
    smooth_item hL.onto (hL.pos i) hL.nonneg (hL.eps_le i) hα (I.room r) hi (I.ct r) μ hS hSη om

noncomputable def Layout.ledger (L : Layout ι κ X (κ → ℤ) Rec G J) (W : Matrix ι ι ℝ)
    (B0 k β : ℝ) (x : X) : Matrix ι ι ℝ := (B0 + k * β) • W - L.P x

def Call.PlainReq (c : Call ι κ' X A (κ → ℤ) Rec G J) (I : RingItems L α Abar) {T : Type}
    (s' : T → κ → ℝ) (W : Matrix ι ι ℝ) (B0 k β : ℝ) (x : X) : Prop :=
  let Tm := L.ledger W B0 k β
  let dl : Rec → Matrix ι ι ℝ := fun r => Dl (L.item.C r) (L.item.Γ r)
  (c.op x = 0 → (B0 • W - (Tm x + Dl (c.hint.C x) (c.hint.Γ x))).PosSemidef ∧
    ∀ u, ∀ᵐ x' ∂(c.hint.K (x, u)),
      Tm x' = Tm x + Dl (c.hint.C x) (c.hint.Γ x) ∧ ∀ i, L.Same i x x') ∧
  (c.op x = 1 →
    ((∃ b1, 0 ≤ b1 ∧ b1 ≤ β ∧ (B0 • W - (Tm x + b1 • W)).PosSemidef ∧ (c.sel L).pbar x ≠ 0 ∧
        ∀ a, (∃ om, c.acc.w ((x, a), om) ≠ 0) → (b1 • W - dl (c.mkRec (x, a))).PosSemidef ∧
          I.IsSmooth s' (k / (k + 1)) (c.mkRec (x, a))) ∨
      ∀ a, (∀ om, c.acc.w ((x, a), om) = 1) ∧
        (B0 • W - (Tm x + dl (c.mkRec (x, a)))).PosSemidef) ∧
    ∀ a om, ∀ᵐ x' ∂(c.afterOpen ((x, a), om)), L.live (c.slot x) x' ∧
      L.record (c.slot x) x' = (c.mkRec (x, a), om) ∧ Tm x' = Tm x + dl (c.mkRec (x, a)) ∧
      ∀ i, i ≠ c.slot x → L.Same i x x') ∧
  (c.op x = 2 → L.live (c.slot x) x ∧ ∀ z, ∀ᵐ x' ∂(c.afterReveal (x, z)),
      ¬ L.live (c.slot x) x' ∧ Tm x' = Tm x ∧ ∀ i, i ≠ c.slot x → L.Same i x x') ∧
  (c.op x = 3 → L.live (c.slot x) x ∧ (B0 • W - Tm x).PosSemidef ∧
    (β • W - dl (c.rc L x).1).PosSemidef ∧ I.IsSmooth s' (k / (k + 1)) (c.rc L x).1 ∧
    ∀ᵐ x' ∂(c.afterWithdraw x), ¬ L.live (c.slot x) x' ∧ Tm x' = Tm x - dl (c.rc L x).1 ∧
      ∀ i, i ≠ c.slot x → L.Same i x x')

section
variable {W P P' D : Matrix ι ι ℝ} {B0 k β b1 : ℝ}

lemma led_sub (h : (B0 + k * β) • W - P' = (B0 + k * β) • W - P + D) : P' = P - D := by
  have : P' = (B0 + k * β) • W - ((B0 + k * β) • W - P') := by abel
  rw [this, h]; abel

lemma led_add (h : (B0 + k * β) • W - P' = (B0 + k * β) • W - P - D) : P' = P + D := by
  have : P' = (B0 + k * β) • W - ((B0 + k * β) • W - P') := by abel
  rw [this, h]; abel

lemma led_gap (h : (B0 • W - ((B0 + k * β) • W - P + D)).PosSemidef) :
    (P - D - (k * β) • W).PosSemidef := by
  have : P - D - (k * β) • W = B0 • W - ((B0 + k * β) • W - P + D) := by rw [add_smul]; abel
  rwa [this]

lemma led_posDef (hW : W.PosDef) (hkβ : 0 < k * β) (h : (P - D - (k * β) • W).PosSemidef) :
    (P - D).PosDef := by
  have : P - D = (k * β) • W + (P - D - (k * β) • W) := by abel
  rw [this]; exact (hW.smul hkβ).add_posSemidef h

lemma led_posDef' (h : (P - D).PosDef) (hD : D.PosSemidef) : P.PosDef := by
  have : P = (P - D) + D := by abel
  rw [this]; exact h.add_posSemidef hD

lemma led_open (hW : W.PosSemidef) (hk : 0 ≤ k) (hb : b1 ≤ β)
    (h : (P - b1 • W - (k * β) • W).PosSemidef) (hD : (b1 • W - D).PosSemidef) :
    (P - D - k • D).PosSemidef := by
  have : P - D - k • D = (P - b1 • W - (k * β) • W) + (b1 • W - D) +
      k • ((β - b1) • W + (b1 • W - D)) := by
    simp only [smul_add, smul_sub, sub_smul, mul_smul]; abel
  rw [this]
  exact (h.add hD).add (((hW.smul (sub_nonneg.2 hb)).add hD).smul hk)

end

theorem Call.req_of_plain (c : Call ι κ' X A (κ → ℤ) Rec G J) (I : RingItems L α Abar)
    (d : HintData c α) (hα : 1 ≤ α) {T : Type} {s' : T → κ → ℝ} {ε : ℝ} (hL : SmoothAt Abar s' ε)
    {W : Matrix ι ι ℝ} (hW : W.PosDef) {B0 k β : ℝ} (hk : 0 < k) (hβ : 0 < β) {x : X}
    (h : c.PlainReq I s' W B0 k β x) : c.Req L k (loG α ε κ G) (hiG α ε κ G) x := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hkβ := mul_pos hk hβ
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · obtain ⟨a1, a2⟩ := h0 e
    have g := led_posDef hW hkβ (led_gap a1)
    exact ⟨⟨led_posDef' g (delta_psd _ (d.Γ_pos x)), d.Γ_pos x, g.posSemidef,
      fun u => (a2 u).mono fun _ hx => led_sub hx.1⟩, fun u => (a2 u).mono fun _ hx => hx.2⟩
  · obtain ⟨a1, a2⟩ := h1 e
    refine ⟨?_, fun a om => (a2 a om).mono fun _ hx =>
      ⟨hx.1, hx.2.1, led_sub hx.2.2.1, hx.2.2.2⟩⟩
    rcases a1 with ⟨b1, b0, bβ, g1, g2, g3⟩ | a1
    · have g := led_gap g1
      refine Or.inl ⟨led_posDef' (led_posDef hW hkβ g) (hW.posSemidef.smul b0), g2, fun a ha => ?_⟩
      exact ⟨I.Γ_pos _, led_open hW.posSemidef hk.le bβ g (g3 a ha).1,
        I.smooth hα hL (g3 a ha).2 (fun _ => rfl) (fun _ => rfl)⟩
    · have := c.markov_mu
      obtain ⟨a⟩ : Nonempty A := nonempty_of_isProbabilityMeasure (c.mu x)
      refine Or.inr ⟨led_posDef' (led_posDef hW hkβ (led_gap (a1 a).2)) (delta_psd _ (I.Γ_pos _)),
        fun a => ⟨(a1 a).1, I.Γ_pos _, (led_posDef hW hkβ (led_gap (a1 a).2)).posSemidef⟩⟩
  · obtain ⟨a1, a2⟩ := h2 e
    exact ⟨a1, fun z => (a2 z).mono fun _ hx => ⟨hx.1, sub_right_injective hx.2.1, hx.2.2⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h3 e
    have g : (L.P x - 0 - (k * β) • W).PosSemidef :=
      led_gap (B0 := B0) (by simpa [Layout.ledger] using a2)
    refine ⟨a1, ⟨by simpa using led_posDef hW hkβ g, I.Γ_pos _, ?_,
      I.smooth hα hL a4 (fun _ => rfl) (fun _ => rfl)⟩,
      a5.mono fun _ hx => ⟨hx.1, led_add hx.2.1, hx.2.2⟩⟩
    have : L.P x - k • Dl (L.item.C (c.rc L x).1) (L.item.Γ (c.rc L x).1) =
        (L.P x - 0 - (k * β) • W) +
          k • (β • W - Dl (L.item.C (c.rc L x).1) (L.item.Γ (c.rc L x).1)) := by
      simp only [smul_sub, mul_smul]; abel
    change (L.P x - k • Dl (L.item.C (c.rc L x).1) (L.item.Γ (c.rc L x).1)).PosSemidef
    rw [this]; exact g.add (a3.smul hk.le)

theorem Call.close_of_req (c : Call ι κ' X A (κ → ℤ) Rec G J) (I : RingItems L α Abar)
    (d : HintData c α) (hα : 1 ≤ α) (hm : Fintype.card κ' ≤ Fintype.card κ) (s : E ι) {k : ℝ}
    (hk : 0 ≤ k) {lo hi : ℝ≥0∞} (hlo : lo ≠ 0) {x : X} (h : c.Req L k lo hi x) :
    c.Close L (er0 α κ) (d.real s) (I.real s) s x := by
  refine ⟨fun _ => (d.close hα s x).mono (er0_mono hα hm), fun e => ⟨?_, fun a => I.close hα s _⟩⟩
  rcases (h.2.1 e).1 with g | g
  · exact (c.sel L).mass_real_ne_zero s hk hlo g
  · rw [(c.sel L).mass_real_one s fun a om => (g.2 a).1 om]; exact one_ne_zero

end AdaptiveHints.Proof
