import GyreHelped.Proof.Blame.LazyGlue
import GyreHelped.Proof.Layer.Abs
/-! # Public blame: the two bounds on a served run

Under the kernel, every step of the run is a mixture of refills, so the run's law of any event that reads no hidden key is
that of the run with fresh keys at each step. There the potentials of `LazyBound` rise only at new batches, which bounds
the chance that a signer takes a false sum (`SgBound`) and that an honest coordinator takes a false message (`CoBound`). -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Mix
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

/-- The host of the served run, as a law. -/
def hostL (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × Hidden) :
    PMF (Two (W H expandA).R Ask.Reply x × (State N r × Hidden)) :=
  law (parties (fun y => call y) Γ (trueEngine Γ.a.2 sh) x z)

theorem real_of_kern {z : State N r × Hidden} (hz : ∀ s ∈ (kern Γ z).support, Real Γ sh s.1) (K : ℕ → BKeys N r) :
    Real Γ sh (fill Γ z.1 K) := hz _ (fill_mem_kern Γ z K)

/-- **Every step of the served run is a mixture of refills.** -/
theorem mix_hostL (hT : Γ.C.card < Γ.T) (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × Hidden)
    (hz : ∀ s ∈ (kern Γ z).support, Real Γ sh s.1) :
    ((kern Γ z).bind (hostL H expandA Γ sh x)).bind (refill Γ) = (kern Γ z).bind (hostL H expandA Γ sh x) := by
  have hzK : ∀ K, Real Γ sh (fill Γ z.1 K) := real_of_kern Γ sh hz
  rcases x with y | x
  · refine mix_of_commute Γ _ z (fun K => ?_) ?_
    · simp only [parties]; rfl
    · simp only [parties]; exact leaves_map_all _ _ fun _ => rfl
  · cases x with
    | batch S honest sg co => exact mix_batch Γ sh _ Γ.a.2 z S honest sg co
    | prepare b d sg co => exact mix_prepare Γ sh _ Γ.a.2 z b d sg co
    | request b β => exact mix_request Γ sh _ Γ.a.2 z b β
    | bind b j β => exact mix_bind Γ sh _ Γ.a.2 z b j β
    | start b a β => exact mix_start Γ sh _ Γ.a.2 hT z hzK b a β
    | first b a j => exact mix_first Γ sh _ Γ.a.2 z hzK b a j
    | second b a i s₁ => exact mix_second Γ sh _ Γ.a.2 z hzK b a i s₁
    | third b a i s₂ s₃ => exact mix_third Γ sh _ Γ.a.2 z hzK b a i s₂ s₃
    | fourth b a i s₄ => exact mix_fourth Γ sh _ Γ.a.2 z hzK b a i s₄
    | deliver b a row j m => exact mix_deliver Γ sh _ Γ.a.2 z hzK b a row j m

theorem real_hostL (hT : Γ.C.card < Γ.T) (x : (W H expandA).Q ⊕ Ask N r) (s : State N r × Hidden)
    (hs : Real Γ sh s.1) : ∀ v ∈ (hostL H expandA Γ sh x s).support, Real Γ sh v.2.1 :=
  leaves_law' (parties_real _ _ hT x s hs)

/-- **The served run's law of an event that reads no hidden key** is that of the run with fresh keys at each step. -/
theorem served_mean (hT : Γ.C.card < Γ.T)
    (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) (Bytes × Sig))
    {F : (Bytes × Sig) × (State N r × Hidden) → ℝ≥0∞} (hF : ∀ v (K : ℕ → BKeys N r), F (v.1, fill Γ v.2.1 K, v.2.2) = F v) :
    mean (law (served H expandA Γ sh p)) F =
      mean (lawWith (fun x z => (kern Γ z).bind (hostL H expandA Γ sh x)) p ([], 0)) F := by
  have e : law (served H expandA Γ sh p) = lawWith (fun x z => hostL H expandA Γ sh x z) p ([], 0) :=
    Layer.law_serve (parties (fun y => call y) Γ (trueEngine Γ.a.2 sh)) p ([], 0)
  rw [e]
  exact lazy_mean Γ (fun s => Real Γ sh s.1) (fun x s hs v hv => real_hostL H expandA Γ sh hT x s hs v hv)
    (fun x z hz => mix_hostL H expandA Γ sh hT x z hz) p 0 (by intro b B h; simp at h) hF
end Mix


section Inactive
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat) (δ : ℝ≥0∞)

theorem psi_second_inact (s : State N r) (X : Hidden) (b a : ℕ) (i : Fin N) (s₁ : Vec 6 Fq × Tag r)
    (hna : ¬ ∃ B t β s', find s b a = some (B, t) ∧ t.under i = some β ∧ received B t .digits i s₁ = some s' ∧
      B.cert (some i) = none ∧ t.took i .digits = none) :
    Leaves (fun v => PsiLe Γ δ s v.2.1) (parties up Γ (trueEngine A sh) (.inr (.second b a i s₁)) (s, X)) := by
  simp only [parties]
  split
  · rename_i B t hf
    split
    · rename_i β s' hu hr
      split
      · rename_i hc; exact absurd ⟨B, t, β, s', hf, hu, hr, hc⟩ hna
      · exact psiLe_refl Γ δ s
    · exact psiLe_refl Γ δ s
  · exact psiLe_refl Γ δ s

theorem psi_third_inact (s : State N r) (X : Hidden) (b a : ℕ) (i : Fin N) (s₂ s₃ : Vec 6 Fq × Tag r)
    (hna : ¬ ∃ B t β E₁ s₂' s₃', find s b a = some (B, t) ∧ t.under i = some β ∧ t.took i .digits = some E₁ ∧
      received B t .nonce i s₂ = some s₂' ∧ received B t .rounding i s₃ = some s₃' ∧ B.cert (some i) = none ∧
      t.took i .nonce = none) :
    Leaves (fun v => PsiLe Γ δ s v.2.1) (parties up Γ (trueEngine A sh) (.inr (.third b a i s₂ s₃)) (s, X)) := by
  simp only [parties]
  split
  · rename_i B t hf
    split
    · rename_i β E₁ s₂' s₃' hu hE hr₂ hr₃
      split
      · rename_i hc; exact absurd ⟨B, t, β, E₁, s₂', s₃', hf, hu, hE, hr₂, hr₃, hc⟩ hna
      · exact psiLe_refl Γ δ s
    · exact psiLe_refl Γ δ s
  · exact psiLe_refl Γ δ s

theorem psi_fourth_inact (s : State N r) (X : Hidden) (b a : ℕ) (i : Fin N) (s₄ : Vec 6 Fq × Tag r)
    (hna : ¬ ∃ B t β m₀ v s₄', find s b a = some (B, t) ∧ t.under i = some β ∧ t.sent i .mask = some m₀ ∧
      t.viewOf Γ i = some v ∧ received B t .mask i s₄ = some s₄' ∧ B.cert (some i) = none ∧ t.took i .mask = none) :
    Leaves (fun v => PsiLe Γ δ s v.2.1) (parties up Γ (trueEngine A sh) (.inr (.fourth b a i s₄)) (s, X)) := by
  simp only [parties]
  split
  · rename_i B t hf
    split
    · rename_i β m₀ v s₄' hu hm hv hr
      split
      · rename_i hc; exact absurd ⟨B, t, β, m₀, v, s₄', hf, hu, hm, hv, hr, hc⟩ hna
      · exact psiLe_refl Γ δ s
    · exact psiLe_refl Γ δ s
  · exact psiLe_refl Γ δ s

theorem psi_deliver_inact (s : State N r) (X : Hidden) (b a : ℕ) (row : Row) (j : Fin N) (m : Msg N r)
    (hna : ¬ ∃ B t m', find s b a = some (B, t) ∧
      (if j ∈ Γ.C then some m else if rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S) then t.sent j row
        else none) = some m' ∧
      (B.honest = true ∧ B.cert none = none ∧ j ∈ B.S ∧ t.Due Γ B.S row ∧ t.got j row = none)) :
    Leaves (fun v => PsiLe Γ δ s v.2.1) (parties up Γ (trueEngine A sh) (.inr (.deliver b a row j m)) (s, X)) := by
  simp only [parties]
  split
  · rename_i B t hf
    split
    · rename_i m' hm'
      split
      · rename_i hc; exact absurd ⟨B, t, m', hf, hm', hc⟩ hna
      · exact psiLe_refl Γ δ s
    · exact psiLe_refl Γ δ s
  · exact psiLe_refl Γ δ s
end Inactive

section KStep
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

/-- The chance of one false value passing a fresh key. -/
def dq (r : ℕ) : ℝ≥0∞ := ((q : ℝ≥0∞) ^ r)⁻¹

theorem dq_ne_top : dq r ≠ ⊤ := by
  unfold dq; exact ENNReal.inv_ne_top.2 (pow_ne_zero _ (by norm_num [q]))

theorem mean_le_of_leaves {α : Type} {p : LowerBounds.Exact.Plain α} {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : Leaves (fun v => f v ≤ c) p) : mean (law p) f ≤ c :=
  mean_le _ fun v hv => leaves_law' h v hv

theorem mean_add_le_of_leaves {α : Type} {p : LowerBounds.Exact.Plain α} {f : α → ℝ≥0∞} {d c : ℝ≥0∞}
    (h : Leaves (fun v => f v + d ≤ c) p) : mean (law p) f + d ≤ c := by
  rw [← mean_add_const]; exact mean_le _ fun v hv => leaves_law' h v hv

/-- The kernel's law of the state as a mean over fresh keys. -/
theorem mean_kern_eq (z : State N r × Hidden) (G : State N r × Hidden → ℝ≥0∞) :
    mean (kern Γ z) G = mean (unif (Fin z.1.length → BKeys N r)) fun Kf => G (fill Γ z.1 (extK Kf), z.2) := by
  unfold kern kernAt; rw [mean_map]

/-- A term of at most `dq r` on the right cancels against `dq r` on the left. -/
theorem cancel_dq {a c e : ℝ≥0∞} (h : a + dq r ≤ c + e) (he : e ≤ dq r) : a ≤ c := by
  have : a + dq r ≤ c + dq r := h.trans (by gcongr)
  exact (ENNReal.add_le_add_iff_right dq_ne_top).1 this
end KStep

section SecondK
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

/-- **Round 2 keeps the signers' potential in the mean over fresh keys.** -/
theorem kstep_second_S (z : State N r × Hidden) (hz : ∀ K, Real Γ sh (fill Γ z.1 K)) (b a : ℕ) (i : Fin N)
    (s₁ : Vec 6 Fq × Tag r) :
    mean ((kern Γ z).bind (hostL H expandA Γ sh (.inr (.second b a i s₁)))) (fun v => PsiS Γ (dq r) v.2.1) ≤
      PsiS Γ (dq r) z.1 := by
  set st₀ := fill Γ z.1 (fun _ => 0)
  have hk : kern Γ z = kern Γ (st₀, z.2) := (kern_fill Γ z.1 z.2 _).symm
  have hz₀ : ∀ K, Real Γ sh (fill Γ st₀ K) := fun K => by rw [fill_fill]; exact hz K
  have hψ : PsiS Γ (dq r) z.1 = PsiS Γ (dq r) st₀ := (psiS_fill (dq r) z.1 _).symm
  rw [hk, hψ, mean_bind, mean_kern_eq]
  have hfd : ∀ B t K, find st₀ b a = some (B, t) → find (fill Γ st₀ K) b a = some (fillB Γ B (K b), fillA Γ B (K b) t) :=
    fun B t K hf => by rw [fill_find, hf]; rfl
  by_cases hact : ∃ B t β s', find st₀ b a = some (B, t) ∧ t.under i = some β ∧ received B t .digits i s₁ = some s' ∧
      B.cert (some i) = none ∧ t.took i .digits = none
  · obtain ⟨B, t, β, s', hf, hu, hr, hc, htk⟩ := hact
    obtain ⟨hb, ha⟩ := find_some hf
    have hbl : b < st₀.length := (List.getElem?_eq_some_iff.1 hb).1
    have hiS : i ∈ B.S \ Γ.C := (((hz₀ (fun _ => 0)) b _ (by rw [fill_get, hb]; rfl)).att _ (mem_fillB.2
      ⟨t, List.mem_of_getElem? ha, rfl⟩) |>.under i (by simp [fillA, hu])).1
    have hact' := fun (K : ℕ → BKeys N r) => psi_second_act (Q₀ := (W H expandA).Q) (R₀ := (W H expandA).R) (Q := (W H expandA).Q)
      (R := (W H expandA).R) Γ sh (fun y => call y) Γ.a.2 (dq r) (fill Γ st₀ K) (hz₀ K) z.2 b a i s₁ (hfd B t K hf)
        (show (fillA Γ B (K b) t).under i = some β from hu) (by rw [received_fill]; exact hr) ⟨hc, htk⟩
    by_cases hD : HidS Γ B i ∧ ¬ (s'.1 = sumTrue B t .digits 0 ∧ s'.2 = tagTrue B t .digits 0 i)
    · -- a false sum passes with chance q^-r, and the signer is decided
      have hM : ∀ (K : ℕ → BKeys N r), ¬ (s'.1 = sumTrue (fillB Γ B (K b)) (fillA Γ B (K b) t) .digits 0 ∧
          s'.2 = sumTag (fillB Γ B (K b)) (fillA Γ B (K b) t) i .digits 0 s'.1) := fun K ⟨h1, h2⟩ => by
        rw [sumTrue_fill] at h1
        apply hD.2
        refine ⟨h1, ?_⟩
        rw [h2, h1, ← sumTrue_fill (Γ := Γ) (K := K b) (t := t), sumTag_true_of_real Γ sh (hz₀ K) (hfd B t K hf)
          (mem_sdiff.1 hiS).1]
        simp only [tagTrue, message_fill, fillB_S]
      have hstep : ∀ Kf : Fin st₀.length → BKeys N r,
          mean (hostL H expandA Γ sh (.inr (.second b a i s₁)) (fill Γ st₀ (extK Kf), z.2))
            (fun v => PsiS Γ (dq r) v.2.1) + dq r ≤
          PsiS Γ (dq r) st₀ + ind (mac ((Kf ⟨b, hbl⟩).1 i) (s'.1 - sumTrue B t .digits 0) =
            s'.2 - tagTrue B t .digits 0 i ∧ s'.1 ≠ sumTrue B t .digits 0) := fun Kf => by
        refine mean_add_le_of_leaves (leaves_mono'' (hact' (extK Kf)) fun v hv => ?_)
        have := hv.2.1 ((hidS_fill i).2 hD.1) (hM (extK Kf))
        rw [psiS_fill] at this
        refine this.trans (add_le_add le_rfl (ind_mono fun h => ?_))
        obtain ⟨h1, h2⟩ := h
        rw [sumTrue_fill] at h1
        refine ⟨?_, h1⟩
        have hK : extK Kf b = Kf ⟨b, hbl⟩ := by simp [extK, hbl]
        have hT' : tagTrue (fillB Γ B (extK Kf b)) (fillA Γ B (extK Kf b) t) .digits 0 i = tagTrue B t .digits 0 i := by
          simp only [tagTrue, message_fill, fillB_S]
        rw [h2, sumTag_of_real Γ sh (hz₀ _) (hfd B t _ hf) (mem_sdiff.1 hiS).1, sumTrue_fill, hT', fillB_sg_pos hD.1,
          add_sub_cancel_right, hK]
      have hmean := mean_mono (unif (Fin st₀.length → BKeys N r)) fun Kf _ => hstep Kf
      rw [mean_add_const, mean_add, mean_const] at hmean
      refine cancel_dq hmean ?_
      by_cases hne : s'.1 = sumTrue B t .digits 0
      · simp [hne, ind]
      · exact (mean_mono _ fun Kf _ => ind_mono fun h => h.1).trans (mean_mac_le (sub_ne_zero.2 hne) _ ⟨b, hbl⟩ i)
    · -- otherwise the potential does not rise
      refine mean_le _ fun Kf _ => mean_le_of_leaves (leaves_mono'' (hact' (extK Kf)) fun v hv => ?_)
      rw [← psiS_fill (dq r) st₀ (extK Kf)]
      refine hv.2.2 fun hH => ?_
      have hH' := (hidS_fill i).1 hH
      have hd : s'.1 = sumTrue B t .digits 0 ∧ s'.2 = tagTrue B t .digits 0 i := by
        by_contra h; exact hD ⟨hH', h⟩
      refine ⟨by rw [sumTrue_fill]; exact hd.1, ?_⟩
      rw [hd.1, ← sumTrue_fill (Γ := Γ) (K := extK Kf b) (t := t), sumTag_true_of_real Γ sh (hz₀ _) (hfd B t _ hf)
        (mem_sdiff.1 hiS).1, hd.2]
      simp only [tagTrue, message_fill, fillB_S]
  · refine mean_le _ fun Kf _ => mean_le_of_leaves (leaves_mono'' (psi_second_inact (Q₀ := (W H expandA).Q)
      (R₀ := (W H expandA).R) (Q := (W H expandA).Q) (R := (W H expandA).R) Γ sh (fun y => call y) Γ.a.2 (dq r) _ z.2 b a i s₁
      fun ⟨B', t', β, s', hf', hu, hr, hc, htk⟩ => ?_) fun v hv => ?_)
    · rw [fill_find] at hf'
      obtain ⟨⟨B, t⟩, hf, e⟩ := Option.map_eq_some_iff.1 hf'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hact ⟨B, t, β, s', hf, hu, by rwa [received_fill] at hr, hc, htk⟩
    · rw [← psiS_fill (dq r) st₀ (extK Kf)]; exact hv.1
end SecondK

section FourthK
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

/-- **Round 4 keeps the signers' potential in the mean over fresh keys.** -/
theorem kstep_fourth_S (z : State N r × Hidden) (hz : ∀ K, Real Γ sh (fill Γ z.1 K)) (b a : ℕ) (i : Fin N)
    (s₁ : Vec 6 Fq × Tag r) :
    mean ((kern Γ z).bind (hostL H expandA Γ sh (.inr (.fourth b a i s₁)))) (fun v => PsiS Γ (dq r) v.2.1) ≤
      PsiS Γ (dq r) z.1 := by
  set st₀ := fill Γ z.1 (fun _ => 0)
  have hk : kern Γ z = kern Γ (st₀, z.2) := (kern_fill Γ z.1 z.2 _).symm
  have hz₀ : ∀ K, Real Γ sh (fill Γ st₀ K) := fun K => by rw [fill_fill]; exact hz K
  have hψ : PsiS Γ (dq r) z.1 = PsiS Γ (dq r) st₀ := (psiS_fill (dq r) z.1 _).symm
  rw [hk, hψ, mean_bind, mean_kern_eq]
  have hfd : ∀ B t K, find st₀ b a = some (B, t) → find (fill Γ st₀ K) b a = some (fillB Γ B (K b), fillA Γ B (K b) t) :=
    fun B t K hf => by rw [fill_find, hf]; rfl
  by_cases hact : ∃ B t β m₀ v s', find st₀ b a = some (B, t) ∧ t.under i = some β ∧ t.sent i .mask = some m₀ ∧
      t.viewOf Γ i = some v ∧ received B t .mask i s₁ = some s' ∧ B.cert (some i) = none ∧ t.took i .mask = none
  · obtain ⟨B, t, β, m₀, v, s', hf, hu, hm, hv, hr, hc, htk⟩ := hact
    obtain ⟨hb, ha⟩ := find_some hf
    have hbl : b < st₀.length := (List.getElem?_eq_some_iff.1 hb).1
    have hiS : i ∈ B.S \ Γ.C := (((hz₀ (fun _ => 0)) b _ (by rw [fill_get, hb]; rfl)).att _ (mem_fillB.2
      ⟨t, List.mem_of_getElem? ha, rfl⟩) |>.under i (by simp [fillA, hu])).1
    have hact' := fun (K : ℕ → BKeys N r) => psi_fourth_act (Q₀ := (W H expandA).Q) (R₀ := (W H expandA).R) (Q := (W H expandA).Q)
      (R := (W H expandA).R) Γ sh (fun y => call y) Γ.a.2 (dq r) (fill Γ st₀ K) (hz₀ K) z.2 b a i s₁ (hfd B t K hf)
        (show (fillA Γ B (K b) t).under i = some β from hu) (show (fillA Γ B (K b) t).sent i .mask = some m₀ from hm)
        (show (fillA Γ B (K b) t).viewOf Γ i = some v from hv) (by rw [received_fill]; exact hr) ⟨hc, htk⟩
    by_cases hD : HidS Γ B i ∧ ¬ (s'.1 = sumTrue B t .mask 0 ∧ s'.2 = tagTrue B t .mask 0 i)
    · -- a false sum passes with chance q^-r, and the signer is decided
      have hM : ∀ (K : ℕ → BKeys N r), ¬ (s'.1 = sumTrue (fillB Γ B (K b)) (fillA Γ B (K b) t) .mask 0 ∧
          s'.2 = sumTag (fillB Γ B (K b)) (fillA Γ B (K b) t) i .mask 0 s'.1) := fun K ⟨h1, h2⟩ => by
        rw [sumTrue_fill] at h1
        apply hD.2
        refine ⟨h1, ?_⟩
        rw [h2, h1, ← sumTrue_fill (Γ := Γ) (K := K b) (t := t), sumTag_true_of_real Γ sh (hz₀ K) (hfd B t K hf)
          (mem_sdiff.1 hiS).1]
        simp only [tagTrue, message_fill, fillB_S]
      have hstep : ∀ Kf : Fin st₀.length → BKeys N r,
          mean (hostL H expandA Γ sh (.inr (.fourth b a i s₁)) (fill Γ st₀ (extK Kf), z.2))
            (fun v => PsiS Γ (dq r) v.2.1) + dq r ≤
          PsiS Γ (dq r) st₀ + ind (mac ((Kf ⟨b, hbl⟩).1 i) (s'.1 - sumTrue B t .mask 0) =
            s'.2 - tagTrue B t .mask 0 i ∧ s'.1 ≠ sumTrue B t .mask 0) := fun Kf => by
        refine mean_add_le_of_leaves (leaves_mono'' (hact' (extK Kf)) fun v hv => ?_)
        have := hv.2.1 ((hidS_fill i).2 hD.1) (hM (extK Kf))
        rw [psiS_fill] at this
        refine this.trans (add_le_add le_rfl (ind_mono fun h => ?_))
        obtain ⟨h1, h2⟩ := h
        rw [sumTrue_fill] at h1
        refine ⟨?_, h1⟩
        have hK : extK Kf b = Kf ⟨b, hbl⟩ := by simp [extK, hbl]
        have hT' : tagTrue (fillB Γ B (extK Kf b)) (fillA Γ B (extK Kf b) t) .mask 0 i = tagTrue B t .mask 0 i := by
          simp only [tagTrue, message_fill, fillB_S]
        rw [h2, sumTag_of_real Γ sh (hz₀ _) (hfd B t _ hf) (mem_sdiff.1 hiS).1, sumTrue_fill, hT', fillB_sg_pos hD.1,
          add_sub_cancel_right, hK]
      have hmean := mean_mono (unif (Fin st₀.length → BKeys N r)) fun Kf _ => hstep Kf
      rw [mean_add_const, mean_add, mean_const] at hmean
      refine cancel_dq hmean ?_
      by_cases hne : s'.1 = sumTrue B t .mask 0
      · simp [hne, ind]
      · exact (mean_mono _ fun Kf _ => ind_mono fun h => h.1).trans (mean_mac_le (sub_ne_zero.2 hne) _ ⟨b, hbl⟩ i)
    · -- otherwise the potential does not rise
      refine mean_le _ fun Kf _ => mean_le_of_leaves (leaves_mono'' (hact' (extK Kf)) fun v hv => ?_)
      rw [← psiS_fill (dq r) st₀ (extK Kf)]
      refine hv.2.2 fun hH => ?_
      have hH' := (hidS_fill i).1 hH
      have hd : s'.1 = sumTrue B t .mask 0 ∧ s'.2 = tagTrue B t .mask 0 i := by
        by_contra h; exact hD ⟨hH', h⟩
      refine ⟨by rw [sumTrue_fill]; exact hd.1, ?_⟩
      rw [hd.1, ← sumTrue_fill (Γ := Γ) (K := extK Kf b) (t := t), sumTag_true_of_real Γ sh (hz₀ _) (hfd B t _ hf)
        (mem_sdiff.1 hiS).1, hd.2]
      simp only [tagTrue, message_fill, fillB_S]
  · refine mean_le _ fun Kf _ => mean_le_of_leaves (leaves_mono'' (psi_fourth_inact (Q₀ := (W H expandA).Q)
      (R₀ := (W H expandA).R) (Q := (W H expandA).Q) (R := (W H expandA).R) Γ sh (fun y => call y) Γ.a.2 (dq r) _ z.2 b a i s₁
      fun ⟨B', t', β, m₀, v, s', hf', hu, hm, hv, hr, hc, htk⟩ => ?_) fun v hv => ?_)
    · rw [fill_find] at hf'
      obtain ⟨⟨B, t⟩, hf, e⟩ := Option.map_eq_some_iff.1 hf'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hact ⟨B, t, β, m₀, v, s', hf, hu, hm, hv, by rwa [received_fill] at hr, hc, htk⟩
    · rw [← psiS_fill (dq r) st₀ (extK Kf)]; exact hv.1
end FourthK

section ThirdK
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

/-- **Round 3 keeps the signers' potential in the mean over fresh keys.** -/
theorem kstep_third_S (z : State N r × Hidden) (hz : ∀ K, Real Γ sh (fill Γ z.1 K)) (b a : ℕ) (i : Fin N)
    (s₂ s₃ : Vec 6 Fq × Tag r) :
    mean ((kern Γ z).bind (hostL H expandA Γ sh (.inr (.third b a i s₂ s₃)))) (fun v => PsiS Γ (dq r) v.2.1) ≤
      PsiS Γ (dq r) z.1 := by
  set st₀ := fill Γ z.1 (fun _ => 0)
  have hk : kern Γ z = kern Γ (st₀, z.2) := (kern_fill Γ z.1 z.2 _).symm
  have hz₀ : ∀ K, Real Γ sh (fill Γ st₀ K) := fun K => by rw [fill_fill]; exact hz K
  have hψ : PsiS Γ (dq r) z.1 = PsiS Γ (dq r) st₀ := (psiS_fill (dq r) z.1 _).symm
  rw [hk, hψ, mean_bind, mean_kern_eq]
  have hfd : ∀ B t K, find st₀ b a = some (B, t) → find (fill Γ st₀ K) b a = some (fillB Γ B (K b), fillA Γ B (K b) t) :=
    fun B t K hf => by rw [fill_find, hf]; rfl
  by_cases hact : ∃ B t β E₁ s₂' s₃', find st₀ b a = some (B, t) ∧ t.under i = some β ∧ t.took i .digits = some E₁ ∧
      received B t .nonce i s₂ = some s₂' ∧ received B t .rounding i s₃ = some s₃' ∧ B.cert (some i) = none ∧
      t.took i .nonce = none
  · obtain ⟨B, t, β, E₁, s₂', s₃', hf, hu, hE, hr₂, hr₃, hc, htk⟩ := hact
    obtain ⟨hb, ha⟩ := find_some hf
    have hbl : b < st₀.length := (List.getElem?_eq_some_iff.1 hb).1
    have hiS : i ∈ B.S \ Γ.C := (((hz₀ (fun _ => 0)) b _ (by rw [fill_get, hb]; rfl)).att _ (mem_fillB.2
      ⟨t, List.mem_of_getElem? ha, rfl⟩) |>.under i (by simp [fillA, hu])).1
    set c := t.chalOf Γ i
    have hact' := fun (K : ℕ → BKeys N r) => psi_third_act (Q₀ := (W H expandA).Q) (R₀ := (W H expandA).R)
      (Q := (W H expandA).Q) (R := (W H expandA).R) Γ sh (fun y => call y) Γ.a.2 (dq r) (fill Γ st₀ K) (hz₀ K) z.2
      b a i s₂ s₃ (hfd B t K hf) (show (fillA Γ B (K b) t).under i = some β from hu)
      (show (fillA Γ B (K b) t).took i .digits = some E₁ from hE) (by rw [received_fill]; exact hr₂)
      (by rw [received_fill]; exact hr₃) ⟨hc, htk⟩
    have htrue : ∀ (K : ℕ → BKeys N r) (row : Row) (M : Vec 6 Fq), M = sumTrue B t row c →
        sumTag (fillB Γ B (K b)) (fillA Γ B (K b) t) i row c M = tagTrue B t row c i := fun K row M hM => by
      rw [hM, ← sumTrue_fill (Γ := Γ) (K := K b) (t := t), sumTag_true_of_real Γ sh (hz₀ K) (hfd B t K hf)
        (mem_sdiff.1 hiS).1]
      simp only [tagTrue, message_fill, fillB_S]
    have hmac : ∀ (Kf : Fin st₀.length → BKeys N r) (row : Row) (M : Vec 6 Fq) (T : Tag r), HidS Γ B i →
        T = sumTag (fillB Γ B (extK Kf b)) (fillA Γ B (extK Kf b) t) i row c M →
        mac ((Kf ⟨b, hbl⟩).1 i) (M - sumTrue B t row c) = T - tagTrue B t row c i := fun Kf row M T hH h => by
      have hK : extK Kf b = Kf ⟨b, hbl⟩ := by simp [extK, hbl]
      have hT' : tagTrue (fillB Γ B (extK Kf b)) (fillA Γ B (extK Kf b) t) row c i = tagTrue B t row c i := by
        simp only [tagTrue, message_fill, fillB_S]
      rw [h, sumTag_of_real Γ sh (hz₀ _) (hfd B t _ hf) (mem_sdiff.1 hiS).1, sumTrue_fill, hT', fillB_sg_pos hH,
        add_sub_cancel_right, hK]
    by_cases hD : HidS Γ B i ∧ ¬ (s₂'.1 = sumTrue B t .nonce c ∧ s₃'.1 = sumTrue B t .rounding c ∧
        s₂'.2 = tagTrue B t .nonce c i ∧ s₃'.2 = tagTrue B t .rounding c i)
    · have hM : ∀ (K : ℕ → BKeys N r), ¬ (s₂'.1 = sumTrue (fillB Γ B (K b)) (fillA Γ B (K b) t) .nonce c ∧
          s₃'.1 = sumTrue (fillB Γ B (K b)) (fillA Γ B (K b) t) .rounding c ∧
          s₂'.2 = sumTag (fillB Γ B (K b)) (fillA Γ B (K b) t) i .nonce c s₂'.1 ∧
          s₃'.2 = sumTag (fillB Γ B (K b)) (fillA Γ B (K b) t) i .rounding c s₃'.1) := fun K ⟨h1, h2, h3, h4⟩ => by
        rw [sumTrue_fill] at h1 h2
        exact hD.2 ⟨h1, h2, by rw [h3, htrue K _ _ h1], by rw [h4, htrue K _ _ h2]⟩
      set PF : (Fin st₀.length → BKeys N r) → Prop := fun Kf =>
        (mac ((Kf ⟨b, hbl⟩).1 i) (s₂'.1 - sumTrue B t .nonce c) = s₂'.2 - tagTrue B t .nonce c i ∧
          s₂'.1 ≠ sumTrue B t .nonce c) ∨
        (mac ((Kf ⟨b, hbl⟩).1 i) (s₃'.1 - sumTrue B t .rounding c) = s₃'.2 - tagTrue B t .rounding c i ∧
          s₂'.1 = sumTrue B t .nonce c ∧ s₃'.1 ≠ sumTrue B t .rounding c)
      have hstep : ∀ Kf : Fin st₀.length → BKeys N r,
          mean (hostL H expandA Γ sh (.inr (.third b a i s₂ s₃)) (fill Γ st₀ (extK Kf), z.2))
            (fun v => PsiS Γ (dq r) v.2.1) + dq r ≤ PsiS Γ (dq r) st₀ + ind (PF Kf) := fun Kf => by
        refine mean_add_le_of_leaves (leaves_mono'' (hact' (extK Kf)) fun v hv => ?_)
        have := hv.2.1 ((hidS_fill i).2 hD.1) (hM (extK Kf))
        rw [psiS_fill] at this
        refine this.trans (add_le_add le_rfl (ind_mono fun h => ?_))
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · rw [sumTrue_fill] at h1
          exact Or.inl ⟨hmac Kf _ _ _ hD.1 h2, h1⟩
        · rw [sumTrue_fill] at h1 h2
          exact Or.inr ⟨hmac Kf _ _ _ hD.1 h3, h1, h2⟩
      have hmean := mean_mono (unif (Fin st₀.length → BKeys N r)) fun Kf _ => hstep Kf
      rw [mean_add_const, mean_add, mean_const] at hmean
      refine cancel_dq hmean ?_
      by_cases hn : s₂'.1 = sumTrue B t .nonce c
      · by_cases hr' : s₃'.1 = sumTrue B t .rounding c
        · refine (mean_mono _ fun Kf _ => ind_mono (p' := False) fun h => ?_).trans (by simp [ind])
          simp only [PF] at h
          rcases h with ⟨-, h⟩ | ⟨-, -, h⟩
          · exact h hn
          · exact h hr'
        · refine (mean_mono _ fun Kf _ => ind_mono fun h => ?_).trans
            (mean_mac_le (sub_ne_zero.2 hr') (s₃'.2 - tagTrue B t .rounding c i) ⟨b, hbl⟩ i)
          simp only [PF] at h
          rcases h with ⟨-, h⟩ | ⟨h, -, -⟩
          · exact absurd hn h
          · exact h
      · refine (mean_mono _ fun Kf _ => ind_mono fun h => ?_).trans
          (mean_mac_le (sub_ne_zero.2 hn) (s₂'.2 - tagTrue B t .nonce c i) ⟨b, hbl⟩ i)
        simp only [PF] at h
        rcases h with ⟨h, -⟩ | ⟨-, h, -⟩
        · exact h
        · exact absurd h hn
    · refine mean_le _ fun Kf _ => mean_le_of_leaves (leaves_mono'' (hact' (extK Kf)) fun v hv => ?_)
      rw [← psiS_fill (dq r) st₀ (extK Kf)]
      refine hv.2.2 fun hH => ?_
      have hH' := (hidS_fill i).1 hH
      have hd : s₂'.1 = sumTrue B t .nonce c ∧ s₃'.1 = sumTrue B t .rounding c ∧
          s₂'.2 = tagTrue B t .nonce c i ∧ s₃'.2 = tagTrue B t .rounding c i := by
        by_contra h; exact hD ⟨hH', h⟩
      simp only [chalOf_fill]
      refine ⟨by rw [sumTrue_fill]; exact hd.1, by rw [sumTrue_fill]; exact hd.2.1, ?_, ?_⟩
      · rw [htrue _ _ _ hd.1, hd.2.2.1]
      · rw [htrue _ _ _ hd.2.1, hd.2.2.2]
  · refine mean_le _ fun Kf _ => mean_le_of_leaves (leaves_mono'' (psi_third_inact (Q₀ := (W H expandA).Q)
      (R₀ := (W H expandA).R) (Q := (W H expandA).Q) (R := (W H expandA).R) Γ sh (fun y => call y) Γ.a.2 (dq r) _ z.2
      b a i s₂ s₃ fun ⟨B', t', β, E₁, s₂', s₃', hf', hu, hE, hr₂, hr₃, hc, htk⟩ => ?_) fun v hv => ?_)
    · rw [fill_find] at hf'
      obtain ⟨⟨B, t⟩, hf, e⟩ := Option.map_eq_some_iff.1 hf'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hact ⟨B, t, β, E₁, s₂', s₃', hf, hu, hE, by rwa [received_fill] at hr₂, by rwa [received_fill] at hr₃, hc, htk⟩
    · rw [← psiS_fill (dq r) st₀ (extK Kf)]; exact hv.1
end ThirdK

section DeliverK
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

theorem shareTag_of_real {s : State N r} (hR : Real Γ sh s) {b a : ℕ} {B : Batch N r} {t : Attempt N r}
    (hf : find s b a = some (B, t)) {j : Fin N} (hj : j ∈ B.S) (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq)
    (tags : Fin N → Tag r) :
    shareTag B t j row c M tags = mac B.co.key (M - (message B t j row c).1) +
      macTags B.co.tagKey B.S (tags - (message B t j row c).2.1) + (message B t j row c).2.2 := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hB := hR b B hb
  obtain ⟨X, hX⟩ := (hB.att t (List.mem_of_getElem? ha)).pub
  exact shareTag_eq hB.pub hX hj row c M tags

/-- **The coordinator's take keeps its potential in the mean over fresh keys.** -/
theorem kstep_deliver_C (z : State N r × Hidden) (hz : ∀ K, Real Γ sh (fill Γ z.1 K)) (b a : ℕ) (row : Row)
    (j : Fin N) (m : Msg N r) :
    mean ((kern Γ z).bind (hostL H expandA Γ sh (.inr (.deliver b a row j m)))) (fun v => PsiC Γ (dq r) v.2.1) ≤
      PsiC Γ (dq r) z.1 := by
  set st₀ := fill Γ z.1 (fun _ => 0)
  have hk : kern Γ z = kern Γ (st₀, z.2) := (kern_fill Γ z.1 z.2 _).symm
  have hz₀ : ∀ K, Real Γ sh (fill Γ st₀ K) := fun K => by rw [fill_fill]; exact hz K
  have hψ : PsiC Γ (dq r) z.1 = PsiC Γ (dq r) st₀ := (psiC_fill (dq r) z.1 _).symm
  rw [hk, hψ, mean_bind, mean_kern_eq]
  have hfd : ∀ B t K, find st₀ b a = some (B, t) → find (fill Γ st₀ K) b a = some (fillB Γ B (K b), fillA Γ B (K b) t) :=
    fun B t K hf => by rw [fill_find, hf]; rfl
  by_cases hact : ∃ B t m', find st₀ b a = some (B, t) ∧
      (if j ∈ Γ.C then some m else if rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S) then t.sent j row
        else none) = some m' ∧
      (B.honest = true ∧ B.cert none = none ∧ j ∈ B.S ∧ t.Due Γ B.S row ∧ t.got j row = none)
  · obtain ⟨B, t, m', hf, hm', hc⟩ := hact
    obtain ⟨hb, ha⟩ := find_some hf
    have hbl : b < st₀.length := (List.getElem?_eq_some_iff.1 hb).1
    set c₀ := t.chal0 Γ B.S
    have hact' := fun (K : ℕ → BKeys N r) => psi_deliver_act (Q₀ := (W H expandA).Q) (R₀ := (W H expandA).R)
      (Q := (W H expandA).Q) (R := (W H expandA).R) Γ sh (fun y => call y) Γ.a.2 (dq r) (fill Γ st₀ K) (hz₀ K) z.2
      b a row j m (hfd B t K hf) hm' hc
    have htm : ∀ (K : ℕ → BKeys N r), TrueM (fillB Γ B (K b)) (fillA Γ B (K b) t) j row
        ((fillA Γ B (K b) t).chal0 Γ (fillB Γ B (K b)).S) m' ↔ TrueM B t j row c₀ m' := fun K => by
      unfold TrueM; simp only [message_fill, fillB_S, chal0_fill]; exact Iff.rfl
    have hst : ∀ (K : ℕ → BKeys N r) (M : Vec 6 Fq) (tags : Fin N → Tag r),
        shareTag (fillB Γ B (K b)) (fillA Γ B (K b) t) j row (rowChal row c₀) M tags =
          mac (fillB Γ B (K b)).co.key (M - (message B t j row c₀).1) +
            macTags (fillB Γ B (K b)).co.tagKey B.S (tags - (message B t j row c₀).2.1) +
            (message B t j row c₀).2.2 := fun K M tags => by
      rw [shareTag_of_real Γ sh (hz₀ K) (hfd B t K hf) (by simpa using hc.2.2.1) row _ M tags]
      simp only [message_fill, fillB_S, message_rowChal]
    by_cases hD : HidC Γ B ∧ ¬ (TrueM B t j row c₀ m' ∧ m'.2.2 = (message B t j row c₀).2.2)
    · have hM : ∀ (K : ℕ → BKeys N r), ¬ (TrueM (fillB Γ B (K b)) (fillA Γ B (K b) t) j row
          ((fillA Γ B (K b) t).chal0 Γ (fillB Γ B (K b)).S) m' ∧
          m'.2.2 = shareTag (fillB Γ B (K b)) (fillA Γ B (K b) t) j row
            (rowChal row ((fillA Γ B (K b) t).chal0 Γ (fillB Γ B (K b)).S)) m'.1 m'.2.1) := fun K ⟨h1, h2⟩ => by
        rw [htm] at h1
        apply hD.2
        refine ⟨h1, ?_⟩
        rw [h2, show (fillA Γ B (K b) t).chal0 Γ (fillB Γ B (K b)).S = c₀ from rfl, hst, h1.1, sub_self, mac_zero]
        have : macTags (fillB Γ B (K b)).co.tagKey B.S (m'.2.1 - (message B t j row c₀).2.1) = 0 := by
          rw [macTags_congr _ (u := 0) fun i hi => by simp [h1.2 i hi]]
          funext l; simp [macTags]
        rw [this, zero_add, zero_add]
      set PF : (Fin st₀.length → BKeys N r) → Prop := fun Kf =>
        mac (Kf ⟨b, hbl⟩).2.1 (m'.1 - (message B t j row c₀).1) +
          macTags (Kf ⟨b, hbl⟩).2.2 B.S (m'.2.1 - (message B t j row c₀).2.1) =
            m'.2.2 - (message B t j row c₀).2.2 ∧ ¬ TrueM B t j row c₀ m'
      have hstep : ∀ Kf : Fin st₀.length → BKeys N r,
          mean (hostL H expandA Γ sh (.inr (.deliver b a row j m)) (fill Γ st₀ (extK Kf), z.2))
            (fun v => PsiC Γ (dq r) v.2.1) + dq r ≤ PsiC Γ (dq r) st₀ + ind (PF Kf) := fun Kf => by
        refine mean_add_le_of_leaves (leaves_mono'' (hact' (extK Kf)) fun v hv => ?_)
        have := hv.2.1 (hidC_fill.2 hD.1) (hM (extK Kf))
        rw [psiC_fill] at this
        refine this.trans (add_le_add le_rfl (ind_mono fun h => ?_))
        obtain ⟨h1, h2⟩ := h
        rw [htm] at h1
        refine ⟨?_, h1⟩
        have hK : extK Kf b = Kf ⟨b, hbl⟩ := by simp [extK, hbl]
        rw [h2, show (fillA Γ B (extK Kf b) t).chal0 Γ (fillB Γ B (extK Kf b)).S = c₀ from rfl, hst,
          fillB_co_pos hD.1, hK, add_sub_cancel_right]
      have hmean := mean_mono (unif (Fin st₀.length → BKeys N r)) fun Kf _ => hstep Kf
      rw [mean_add_const, mean_add, mean_const] at hmean
      refine cancel_dq hmean ?_
      by_cases hT : TrueM B t j row c₀ m'
      · refine (mean_mono _ fun Kf _ => ind_mono (p' := False) fun h => ?_).trans (by simp [ind])
        simp only [PF] at h
        exact h.2 hT
      · have hΔ : m'.1 - (message B t j row c₀).1 ≠ 0 ∨ ∃ i ∈ B.S, (m'.2.1 - (message B t j row c₀).2.1) i ≠ 0 := by
          by_contra h
          push_neg at h
          exact hT ⟨sub_eq_zero.1 h.1, fun i hi => sub_eq_zero.1 (h.2 i hi)⟩
        refine (mean_mono _ fun Kf _ => ind_mono fun h => ?_).trans
          (mean_macTags_le hΔ (m'.2.2 - (message B t j row c₀).2.2) ⟨b, hbl⟩)
        simp only [PF] at h
        exact h.1
    · refine mean_le _ fun Kf _ => mean_le_of_leaves (leaves_mono'' (hact' (extK Kf)) fun v hv => ?_)
      rw [← psiC_fill (dq r) st₀ (extK Kf)]
      refine hv.2.2 fun hH => ?_
      have hH' := hidC_fill.1 hH
      have hd : TrueM B t j row c₀ m' ∧ m'.2.2 = (message B t j row c₀).2.2 := by
        by_contra h; exact hD ⟨hH', h⟩
      refine ⟨(htm _).2 hd.1, ?_⟩
      rw [show (fillA Γ B (extK Kf b) t).chal0 Γ (fillB Γ B (extK Kf b)).S = c₀ from rfl, hst, hd.1.1, sub_self,
        mac_zero, hd.2]
      have : macTags (fillB Γ B (extK Kf b)).co.tagKey B.S (m'.2.1 - (message B t j row c₀).2.1) = 0 := by
        rw [macTags_congr _ (u := 0) fun i hi => by simp [hd.1.2 i hi]]
        funext l; simp [macTags]
      rw [this, zero_add, zero_add]
  · refine mean_le _ fun Kf _ => mean_le_of_leaves (leaves_mono'' (psi_deliver_inact (Q₀ := (W H expandA).Q)
      (R₀ := (W H expandA).R) (Q := (W H expandA).Q) (R := (W H expandA).R) Γ sh (fun y => call y) Γ.a.2 (dq r) _ z.2
      b a row j m fun ⟨B', t', m', hf', hm', hc⟩ => ?_) fun v hv => ?_)
    · rw [fill_find] at hf'
      obtain ⟨⟨B, t⟩, hf, e⟩ := Option.map_eq_some_iff.1 hf'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hact ⟨B, t, m', hf, hm', hc⟩
    · rw [← psiC_fill (dq r) st₀ (extK Kf)]; exact hv.2
end DeliverK

section Assemble
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

/-- The mark of a new batch. -/
def isB : (W H expandA).Q ⊕ Ask N r → Bool := Sum.elim (fun _ => false) Ask.isBatch

theorem kstep_of_pointwise (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × Hidden) (Ψ : State N r → ℝ≥0∞)
    (hΨ : ∀ K, Ψ (fill Γ z.1 K) = Ψ z.1) (c : ℝ≥0∞)
    (h : ∀ K, Leaves (fun v => Ψ v.2.1 ≤ Ψ (fill Γ z.1 K) + c)
      (parties (R₀ := (W H expandA).R) (R := (W H expandA).R) (fun y => call y) Γ (trueEngine Γ.a.2 sh) x
        (fill Γ z.1 K, z.2))) :
    mean ((kern Γ z).bind (hostL H expandA Γ sh x)) (fun v => Ψ v.2.1) ≤ Ψ z.1 + c := by
  rw [mean_bind, mean_kern_eq]
  refine mean_le _ fun Kf _ => ?_
  rw [← hΨ (extK Kf)]
  exact mean_le_of_leaves (h (extK Kf))

/-- **The signers' potential rises in the mean only at a new batch**, by its checkers. -/
theorem kstep_S (hT : Γ.C.card < Γ.T) (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × Hidden)
    (hz : ∀ K, Real Γ sh (fill Γ z.1 K)) :
    mean ((kern Γ z).bind (hostL H expandA Γ sh x)) (fun v => PsiS Γ (dq r) v.2.1) ≤
      PsiS Γ (dq r) z.1 + (isB H expandA x).toNat * (Γ.T * dq r) := by
  have hΨ : ∀ K, PsiS Γ (dq r) (fill Γ z.1 K) = PsiS Γ (dq r) z.1 := fun K => psiS_fill _ _ _
  rcases x with y | x
  · simp only [isB, Sum.elim_inl, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
    refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
    simp only [parties]
    exact leaves_map_all _ _ fun _ => le_self_add
  · cases x with
    | batch S honest sg co =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_true, Nat.cast_one, one_mul]
      exact kstep_of_pointwise H expandA Γ sh _ z _ hΨ _ fun K =>
        leaves_mono'' (psi_batch Γ _ _ (dq r) _ z.2 S honest sg co) fun v h => h.1
    | second b a i s₁ =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      exact kstep_second_S H expandA Γ sh z hz b a i s₁
    | third b a i s₂ s₃ =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      exact kstep_third_S H expandA Γ sh z hz b a i s₂ s₃
    | fourth b a i s₄ =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      exact kstep_fourth_S H expandA Γ sh z hz b a i s₄
    | prepare b d sg co =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
      exact leaves_mono'' (psi_prepare Γ _ _ (dq r) _ z.2 b d sg co) fun v h => h.1.trans le_self_add
    | request b β =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
      exact leaves_mono'' (psi_request Γ _ _ (dq r) _ z.2 b β) fun v h => h.1.trans le_self_add
    | bind b j β =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
      exact leaves_mono'' (psi_bind Γ _ _ (dq r) _ z.2 b j β) fun v h => h.1.trans le_self_add
    | start b a β =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
      exact leaves_mono'' (psi_start Γ sh _ _ (dq r) hT _ (hz K) z.2 b a β) fun v h => h.1.trans le_self_add
    | first b a j =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
      exact leaves_mono'' (psi_first Γ sh _ _ (dq r) _ (hz K) z.2 b a j) fun v h => h.1.trans le_self_add
    | deliver b a row j m =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
      by_cases hact : ∃ B t m', find (fill Γ z.1 K) b a = some (B, t) ∧
          (if j ∈ Γ.C then some m else if rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S) then t.sent j row
            else none) = some m' ∧
          (B.honest = true ∧ B.cert none = none ∧ j ∈ B.S ∧ t.Due Γ B.S row ∧ t.got j row = none)
      · obtain ⟨B, t, m', hf, hm', hc⟩ := hact
        exact leaves_mono'' (psi_deliver_act Γ sh _ Γ.a.2 (dq r) _ (hz K) z.2 b a row j m hf hm' hc)
          fun v h => h.1.trans le_self_add
      · exact leaves_mono'' (psi_deliver_inact Γ sh _ Γ.a.2 (dq r) _ z.2 b a row j m hact)
          fun v h => h.1.trans le_self_add

/-- **The coordinators' potential rises in the mean only at a new batch**, by one. -/
theorem kstep_C (hT : Γ.C.card < Γ.T) (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × Hidden)
    (hz : ∀ K, Real Γ sh (fill Γ z.1 K)) :
    mean ((kern Γ z).bind (hostL H expandA Γ sh x)) (fun v => PsiC Γ (dq r) v.2.1) ≤
      PsiC Γ (dq r) z.1 + (isB H expandA x).toNat * dq r := by
  have hΨ : ∀ K, PsiC Γ (dq r) (fill Γ z.1 K) = PsiC Γ (dq r) z.1 := fun K => psiC_fill _ _ _
  rcases x with y | x
  · simp only [isB, Sum.elim_inl, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
    refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
    simp only [parties]
    exact leaves_map_all _ _ fun _ => le_self_add
  · cases x with
    | batch S honest sg co =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_true, Nat.cast_one, one_mul]
      exact kstep_of_pointwise H expandA Γ sh _ z _ hΨ _ fun K =>
        leaves_mono'' (psi_batch Γ _ _ (dq r) _ z.2 S honest sg co) fun v h => h.2
    | deliver b a row j m =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      exact kstep_deliver_C H expandA Γ sh z hz b a row j m
    | prepare b d sg co =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
      exact leaves_mono'' (psi_prepare Γ _ _ (dq r) _ z.2 b d sg co) fun v h => h.2.trans le_self_add
    | request b β =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
      exact leaves_mono'' (psi_request Γ _ _ (dq r) _ z.2 b β) fun v h => h.2.trans le_self_add
    | bind b j β =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
      exact leaves_mono'' (psi_bind Γ _ _ (dq r) _ z.2 b j β) fun v h => h.2.trans le_self_add
    | start b a β =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
      exact leaves_mono'' (psi_start Γ sh _ _ (dq r) hT _ (hz K) z.2 b a β) fun v h => h.2.trans le_self_add
    | first b a j =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
      exact leaves_mono'' (psi_first Γ sh _ _ (dq r) _ (hz K) z.2 b a j) fun v h => h.2.trans le_self_add
    | second b a i s₁ =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
      by_cases hact : ∃ B t β s', find (fill Γ z.1 K) b a = some (B, t) ∧ t.under i = some β ∧
          received B t .digits i s₁ = some s' ∧ B.cert (some i) = none ∧ t.took i .digits = none
      · obtain ⟨B, t, β, s', hf, hu, hr, hc, htk⟩ := hact
        exact leaves_mono'' (psi_second_act Γ sh _ Γ.a.2 (dq r) _ (hz K) z.2 b a i s₁ hf hu hr ⟨hc, htk⟩)
          fun v h => h.1.trans le_self_add
      · exact leaves_mono'' (psi_second_inact Γ sh _ Γ.a.2 (dq r) _ z.2 b a i s₁ hact) fun v h => h.2.trans le_self_add
    | third b a i s₂ s₃ =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
      by_cases hact : ∃ B t β E₁ s₂' s₃', find (fill Γ z.1 K) b a = some (B, t) ∧ t.under i = some β ∧
          t.took i .digits = some E₁ ∧ received B t .nonce i s₂ = some s₂' ∧ received B t .rounding i s₃ = some s₃' ∧
          B.cert (some i) = none ∧ t.took i .nonce = none
      · obtain ⟨B, t, β, E₁, s₂', s₃', hf, hu, hE, hr₂, hr₃, hc, htk⟩ := hact
        exact leaves_mono'' (psi_third_act Γ sh _ Γ.a.2 (dq r) _ (hz K) z.2 b a i s₂ s₃ hf hu hE hr₂ hr₃ ⟨hc, htk⟩)
          fun v h => h.1.trans le_self_add
      · exact leaves_mono'' (psi_third_inact Γ sh _ Γ.a.2 (dq r) _ z.2 b a i s₂ s₃ hact)
          fun v h => h.2.trans le_self_add
    | fourth b a i s₄ =>
      simp only [isB, Sum.elim_inr, Ask.isBatch, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
      refine (kstep_of_pointwise H expandA Γ sh _ z _ hΨ 0 fun K => ?_).trans (by simp)
      by_cases hact : ∃ B t β m₀ v s₄', find (fill Γ z.1 K) b a = some (B, t) ∧ t.under i = some β ∧
          t.sent i .mask = some m₀ ∧ t.viewOf Γ i = some v ∧ received B t .mask i s₄ = some s₄' ∧
          B.cert (some i) = none ∧ t.took i .mask = none
      · obtain ⟨B, t, β, m₀, v, s₄', hf, hu, hm, hv, hr, hc, htk⟩ := hact
        exact leaves_mono'' (psi_fourth_act Γ sh _ Γ.a.2 (dq r) _ (hz K) z.2 b a i s₄ hf hu hm hv hr ⟨hc, htk⟩)
          fun v h => h.1.trans le_self_add
      · exact leaves_mono'' (psi_fourth_inact Γ sh _ Γ.a.2 (dq r) _ z.2 b a i s₄ hact)
          fun v h => h.2.trans le_self_add
end Assemble

section Bounds
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

theorem law_calls_of_calls {Q α : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {m : ℕ} (h : p.Calls o m) :
    Law.Calls o p m := by
  induction p generalizing m with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩

theorem law_calls_false {Q α : Type} {R : Q → Type} (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by simp, fun v => ih v⟩

/-- Each step from fresh keys keeps every filling of its state a state of a run. -/
theorem keep_kern (hT : Γ.C.card < Γ.T) (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × Hidden)
    (hz : ∀ s ∈ (kern Γ z).support, Real Γ sh s.1) :
    ∀ v ∈ ((kern Γ z).bind (hostL H expandA Γ sh x)).support, ∀ s ∈ (kern Γ v.2).support, Real Γ sh s.1 := by
  intro v hv s hs
  have hv' : (v.1, s) ∈ (((kern Γ z).bind (hostL H expandA Γ sh x)).bind (refill Γ)).support := by
    rw [PMF.mem_support_bind_iff]
    exact ⟨v, hv, by unfold refill; rw [PMF.support_map]; exact ⟨s, hs, rfl⟩⟩
  rw [mix_hostL H expandA Γ sh hT x z hz, PMF.mem_support_bind_iff] at hv'
  obtain ⟨s₀, hs₀, hr⟩ := hv'
  exact real_hostL H expandA Γ sh hT x s₀ (hz s₀ hs₀) _ hr

theorem kern_nil_real (X : Hidden) : ∀ s ∈ (kern Γ (([] : State N r), X)).support, Real Γ sh s.1 := by
  rw [kern_nil]; intro s hs; rw [PMF.support_pure, Set.mem_singleton_iff] at hs; subst hs
  intro b B h; simp at h

theorem psiS_nil : PsiS Γ (dq r) ([] : State N r) = 0 := by
  simp [PsiS, cntS, BadS, find, ind]
theorem psiC_nil : PsiC Γ (dq r) ([] : State N r) = 0 := by
  simp [PsiC, cntC, BadCo, find, ind]

/-- **A signer of a served run takes a false sum with chance at most `nb T q^-r`.** -/
theorem sgBound : SgBound := by
  intro H expandA N r nb Γ sh p hT hp
  rw [served_mean H expandA Γ sh hT p (F := fun v => ind (BadS Γ v.2.1)) fun v K => by
    simp only; rw [ind_congr (badS_fill v.2.1 K)]]
  calc mean (lawWith (fun x z => (kern Γ z).bind (hostL H expandA Γ sh x)) p ([], 0)) (fun v => ind (BadS Γ v.2.1))
      ≤ mean (lawWith (fun x z => (kern Γ z).bind (hostL H expandA Γ sh x)) p ([], 0))
          (fun v => PsiS Γ (dq r) v.2.1) := mean_mono _ fun v _ => le_self_add
    _ ≤ PsiS Γ (dq r) ([] : State N r) + nb * (Γ.T * dq r) :=
        mean_lawWith_le_calls (h := fun x z => (kern Γ z).bind (hostL H expandA Γ sh x)) (o := isB H expandA)
          (Ψ := fun z => PsiS Γ (dq r) z.1) (Inv := fun _ z => ∀ s ∈ (kern Γ z).support, Real Γ sh s.1)
          (c := fun _ => false)
          (fun x z n _ hz v hv => keep_kern H expandA Γ sh hT x z hz v hv)
          (fun x z n _ hz => kstep_S H expandA Γ sh hT x z fun K => real_of_kern Γ sh hz K)
          (law_calls_of_calls hp) (law_calls_false p) (kern_nil_real Γ sh 0)
    _ = nb * (Γ.T * ((q : ℝ≥0∞) ^ r)⁻¹) := by rw [psiS_nil, zero_add]; rfl

/-- **An honest coordinator of a served run takes a false message with chance at most `nb q^-r`.** -/
theorem coBound : CoBound := by
  intro H expandA N r nb Γ sh p hT hp
  rw [served_mean H expandA Γ sh hT p (F := fun v => ind (BadCo Γ v.2.1)) fun v K => by
    simp only; rw [ind_congr (badCo_fill v.2.1 K)]]
  calc mean (lawWith (fun x z => (kern Γ z).bind (hostL H expandA Γ sh x)) p ([], 0)) (fun v => ind (BadCo Γ v.2.1))
      ≤ mean (lawWith (fun x z => (kern Γ z).bind (hostL H expandA Γ sh x)) p ([], 0))
          (fun v => PsiC Γ (dq r) v.2.1) := mean_mono _ fun v _ => le_self_add
    _ ≤ PsiC Γ (dq r) ([] : State N r) + nb * dq r :=
        mean_lawWith_le_calls (h := fun x z => (kern Γ z).bind (hostL H expandA Γ sh x)) (o := isB H expandA)
          (Ψ := fun z => PsiC Γ (dq r) z.1) (Inv := fun _ z => ∀ s ∈ (kern Γ z).support, Real Γ sh s.1)
          (c := fun _ => false)
          (fun x z n _ hz v hv => keep_kern H expandA Γ sh hT x z hz v hv)
          (fun x z n _ hz => kstep_C H expandA Γ sh hT x z fun K => real_of_kern Γ sh hz K)
          (law_calls_of_calls hp) (law_calls_false p) (kern_nil_real Γ sh 0)
    _ = nb * ((q : ℝ≥0∞) ^ r)⁻¹ := by rw [psiC_nil, zero_add]; rfl

/-- **Soundness of public blame.** -/
theorem soundness : Soundness := soundness_of_bound coBound
/-- **Completeness of public blame.** -/
theorem completeness : Completeness := completeness_of_bounds coBound sgBound
end Bounds
end GyreHelped.Blame
