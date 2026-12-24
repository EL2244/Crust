import Whiteout.Proof.General.Program.Defs
/-! # Programming the challenge hash: from steps to runs -/

open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General.Program
section
variable {A B : Type}

lemma run_Pr_or (ω : PMF A) (E E' : A → Prop) : Pr ω (fun w => E w ∨ E' w) ≤ Pr ω E + Pr ω E' :=
  MeasureTheory.measure_union_le (μ := ω.toOuterMeasure) _ _

lemma run_cpl_step {R R' : A → B → Prop} {e e' : ℝ≥0∞} {p : PMF A} {q : PMF B} (h : Cpl R e p q)
    (f : A → PMF A) (f' : B → PMF B) (hs : ∀ a b, R a b → Cpl R' e' (f a) (f' b)) :
    Cpl R' (e + e') (p.bind f) (q.bind f') := by
  obtain ⟨μ, rfl, rfl, h3⟩ := h
  rw [PMF.bind_map, PMF.bind_map]
  refine (cpl_bind' μ _ _ (fun x => (if ¬ R x.1 x.2 then 1 else 0) + e') fun x => ?_).mono ?_
  · by_cases hx : R x.1 x.2
    · exact (hs _ _ hx).mono le_add_self
    · exact (cpl_one _ _).mono (by simp [hx])
  · simp only [mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    gcongr
    refine le_trans (le_of_eq ?_) h3
    rw [Pr_eq_tsum]
    refine tsum_congr fun x => ?_
    by_cases hx : R x.1 x.2 <;> simp [hx]

lemma run_cpl (R : ℕ → A → B → Prop) (e : ℕ → ℝ≥0∞) (f : A → PMF A) (f' : B → PMF B)
    (hs : ∀ k a b, R k a b → Cpl (R (k + 1)) (e k) (f a) (f' b)) {p : PMF A} {q : PMF B}
    (h0 : Cpl (R 0) 0 p q) (n : ℕ) :
    Cpl (R n) (∑ k ∈ Finset.range n, e k) (run f p n) (run f' q n) := by
  induction n with
  | zero => simpa [run] using h0
  | succ n ih => rw [Finset.sum_range_succ]; exact run_cpl_step ih f f' (hs n)

lemma run_Pr_le {R : A → B → Prop} {e : ℝ≥0∞} {p : PMF A} {q : PMF B} (h : Cpl R e p q)
    {E : A → Prop} {E' : B → Prop} (hE : ∀ a b, R a b → E a → E' b) : Pr p E ≤ Pr q E' + e := by
  obtain ⟨μ, rfl, rfl, h3⟩ := h
  rw [Pr_map, Pr_map]
  refine (Pr_mono μ (E' := fun x => E' x.2 ∨ ¬ R x.1 x.2) fun x hx => ?_).trans
    ((run_Pr_or _ _ _).trans (by gcongr))
  by_cases hR : R x.1 x.2
  · exact Or.inl (hE _ _ hR hx)
  · exact Or.inr hR

lemma run_bind {Ω : Type} (f : A → PMF A) (ω : PMF Ω) (i : Ω → PMF A) (n : ℕ) :
    run f (ω.bind i) n = ω.bind fun w => run f (i w) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, ih, PMF.bind_bind]

end
variable {τ : Ty} (P : Par τ) (𝒜 : Adv τ)

lemma run_lam (S : Finset τ.Pa) (i : τ.Pa) : P.lam S i = Base.Sharing.lam S P.pt i 0 := by
  unfold Par.lam Base.Sharing.lam
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← neg_sub (P.pt j) (P.pt i), inv_neg, div_eq_mul_inv]; ring

noncomputable def ks3 (s : τ.Z) (a : Fin P.d → τ.V) : τ.G × (τ.Pa → τ.V) :=
  (P.Abar s, fun i => share (P.pr (s + P.δ (P.Abar s))) a (P.pt i))

noncomputable def start3 (s : τ.Z) (a : Fin P.d → τ.V) : S3 τ :=
  ⟨Base.start (P.pub (ks3 P s a)), Ans.start, fun _ _ => none, (ks3 P s a).2, fun _ => none⟩

lemma run_init3 : init3 P = P.Dk.bind fun s => (unif (Fin P.d → τ.V)).map (start3 P s) := by
  unfold init3 Par.keygen
  rw [PMF.map_bind]
  simp only [PMF.map_comp]
  rfl
noncomputable def ext0 (w : P.C → τ.V) : τ.Pa → τ.V := fun i => if h : i ∈ P.C then w ⟨i, h⟩ else 0

lemma run_law (s0 : τ.V) :
    (unif (τ.Pa → τ.V)).map (fun sc i => if i ∈ P.C then sc i else 0) =
      (unif (Fin P.d → τ.V)).map fun a i => if i ∈ P.C then share s0 a (P.pt i) else 0 := by
  have h1 := unif_comp_inj (X := τ.V) (fun j : P.C => (j : τ.Pa)) Subtype.val_injective
  have h2 := Base.Sharing.shamir_privacy (d := P.d) P.C P.pt P.pt_inj.injOn (fun i _ => P.pt_ne i)
    (P.card_C.trans P.f_le) s0
  have e1 : (fun (sc : τ.Pa → τ.V) i => if i ∈ P.C then sc i else 0)
      = ext0 P ∘ fun g => g ∘ fun j : P.C => (j : τ.Pa) := by
    funext sc i; by_cases h : i ∈ P.C <;> simp [ext0, h]
  have e2 : (fun (a : Fin P.d → τ.V) i => if i ∈ P.C then share s0 a (P.pt i) else 0)
      = ext0 P ∘ fun a => fun i : P.C => Base.Sharing.share s0 a (P.pt i) := by
    funext a i; by_cases h : i ∈ P.C <;> simp [ext0, h, share, Base.Sharing.share]
  rw [e1, e2, ← PMF.map_comp, ← PMF.map_comp, h1]
  congr 1
  convert h2.symm <;> rfl

lemma run_rel0 (s : τ.Z) (a : Fin P.d → τ.V) :
    Rel P s 0 (start3 P s a) ((Y4.start (P.pub (ks3 P s a)), fun _ => none), fun _ => 0) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_,
    fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ _ h => h.elim⟩
  · simp [ndef, start3]
  · intro S hS
    simp only [run_lam]
    exact Base.Sharing.shamir_reconstruct (d := P.d) S P.pt P.pt_inj.injOn hS _ a
  · intro j hj; simp [start3, Base.start, Par.pub, hj]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [start3, Base.start, Ans.start, Fr]
  · intro ct _ hc
    left
    have : (P.HS ct).Nonempty := by
      rw [Par.HS, Finset.sdiff_nonempty]
      intro hsub
      have := Finset.card_le_card hsub
      have := P.card_C
      have := P.f_le
      omega
    obtain ⟨j, hj⟩ := this
    exact ⟨j, hj, rfl, rfl⟩

theorem init_cpl (s : τ.Z) :
    Cpl (Rel P s 0) 0 ((unif (Fin P.d → τ.V)).map (start3 P s))
      ((startX P (P.Abar s)).map fun x => (x, fun _ => 0)) := by
  have e : (startX P (P.Abar s)).map (fun x => (x, fun _ : τ.Ct => (0 : τ.Z))) =
      (unif (Fin P.d → τ.V)).map fun a =>
        ((Y4.start (P.pub (ks3 P s a)), fun _ => none), fun _ => 0) := by
    have h := congrArg (PMF.map fun w : τ.Pa → τ.V =>
      (((Y4.start (P.Abar s, w), fun _ => none) : X4 τ), fun _ : τ.Ct => (0 : τ.Z)))
      (run_law P (P.pr (s + P.δ (P.Abar s))))
    rw [PMF.map_comp, PMF.map_comp] at h
    unfold startX
    rw [PMF.map_comp]
    exact h
  rw [e]
  exact cpl_map0 _ _ _ (run_rel0 P s)

lemma run_sum (p2 : ℝ≥0∞) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k * (τ.K2 + 1) : ℕ) : ℝ≥0∞) * p2 ≤ eps4 (τ := τ) p2 n := by
  refine (Finset.sum_le_card_nsmul _ _ (((n * (τ.K2 + 1) : ℕ) : ℝ≥0∞) * p2) fun k hk => ?_).trans ?_
  · have := (Finset.mem_range.1 hk).le
    gcongr
  · rw [Finset.card_range, nsmul_eq_mul, eps4]; push_cast; exact le_of_eq (by ring)

theorem hop34_of_step (hstep : ∀ p1 p2, Entropy P p1 p2 → StepOK P 𝒜 p2 (fun _ => True)) :
    Hop34 P 𝒜 := by
  intro p1 p2 hE n
  have key : ∀ s, Pr (run (step3 P 𝒜) ((unif (Fin P.d → τ.V)).map (start3 P s)) n)
      (fun g => Win P 𝒜 g.b.view) ≤
      Pr (run4 P 𝒜 TT s n) (fun p => Win P 𝒜 p.1.1.b.view) + eps4 (τ := τ) p2 n := fun s =>
    run_Pr_le ((run_cpl (Rel P s) _ _ _ (fun k g p h => hstep p1 p2 hE s k g p h trivial)
      (init_cpl P s) n).mono (run_sum p2 n)) fun g p h hw => by rw [← h.view]; exact hw
  unfold win3 win4
  rw [run_init3, run_bind, Pr_bind, Pr_bind]
  calc _ ≤ ∑' s, P.Dk s * (Pr (run4 P 𝒜 TT s n) (fun p => Win P 𝒜 p.1.1.b.view) + eps4 (τ := τ) p2 n) :=
        ENNReal.tsum_le_tsum fun s => by gcongr; exact key s
    _ = _ := by
        simp only [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, P.Dk.tsum_coe, one_mul]

end Whiteout.General.Program
