import Mathlib
import Parameters
import RejectionSampling
/-! Ver accepts honest closes whose proofs pass the norm checks; witnesses for Lemmas B2, B8 and B9. -/
open Finset Function

namespace FieldChallenge
open OneWordPerRow SlopeRowCount RingModQ
variable {d : ℕ} [NeZero d] {K : Type} [CommRing K] [Algebra ℝ K] {P : Neg d K} {F : Type} [Field F]
  {sp : Scheme P F} {CW Dg Msg : Type} {A : Fin sp.M → sp.Vec} {H : Oracle sp CW Dg Msg}

section honest
/-- π is the proof of a pass of Prove that was kept, for the statement in ξ, the secret s and the noise ε: a mask
y, a response y + κ S for the challenge of (W(y), L η), and the norm checks hold -/
def Proves (A : Fin sp.M → sp.Vec) (H : Oracle sp CW Dg Msg) (ξ : CInput sp CW Dg) (s : Fin sp.n → P.R)
    (ε : Fin sp.M ⊕ Fin sp.M2 ⊕ ξ.ι → P.R) (π : Proof sp.toParams (Fin sp.M2 ⊕ ξ.ι)) : Prop :=
  ∃ (y : Point sp.toParams (Fin sp.M2 ⊕ ξ.ι)) (κ : P.R), sp.φ y.1 = 0 ∧
    sp.φ κ = H (.c { ξ with W := (ξ.stmt A H.vectors).W s ε y, Θ := ξ.L ((ξ.stmt A H.vectors).wd s ε y) }) ∧
    π = (ξ.stmt A H.vectors).proof s ε (y + κ • (1, s, ε)) ∧ π.Norms (ξ.stmt A H.vectors).toRows
/-- the words of the rows of the statement in ξ -/
noncomputable def CInput.words (A : Fin sp.M → sp.Vec) (H : Oracle sp CW Dg Msg) (ξ : CInput sp CW Dg)
    (s : Fin sp.n → P.R) (ε : Fin sp.M ⊕ Fin sp.M2 ⊕ ξ.ι → P.R) (r : Fin sp.M2 ⊕ ξ.ι) : F :=
  sp.μ ((ξ.stmt A H.vectors).row r).ty.D ((ξ.stmt A H.vectors).Γ s ε (.inr r))

theorem verify_honest (hv : sp.Valid) (ξ : CInput sp CW Dg) {s ε π} (h : Proves A H ξ s ε π)
    (hL : ξ.L (ξ.words A H s ε) = ξ.U) : Verify A H (ξ.fill A H.vectors π) π := by
  obtain ⟨y, κ, h0, hc, rfl, hn⟩ := h
  obtain ⟨a, b, c, e⟩ := correct hv.toValid (ξ.stmt A H.vectors) s ε y κ h0 hL hn
  refine ⟨a, b.trans (hc.trans ?_), rfl, rfl⟩
  rw [CInput.fill, c, e]; rfl

/-- Ver accepts an honest close in the general form whose values add up to V in F; μ i are the words of party i. -/
theorem Close.complete (hv : sp.Valid) (cl : Close sp CW Dg Msg) (k3 : 3 ≤ cl.k) (hk : cl.k ≤ sp.cls)
    (hV : |cl.V| < 2 ^ 63) (s : Fin cl.k → _) (ε : ∀ i, _ ⊕ _ ⊕ (cl.input A H i).ι → _)
    (hπ : ∀ i, Proves A H (cl.input A H i) (s i) (ε i) (cl.π i)) (μ : ∀ i, Fin sp.M2 ⊕ Partner i × Bool → F)
    (hμ : ∀ i, (cl.input A H i).words A H (s i) (ε i) = μ i) (v w : Fin cl.k → F) (p ν : Fin cl.k → Fin cl.k → F)
    (sum : ∑ i, v i = cl.V) (h1 : ∀ i, (cl.adv i).off sp.iv = v i - μ i (.inl sp.iv))
    (h2 : ∀ i, (cl.adv i).off sp.iw = w i - μ i (.inl sp.iw))
    (h3 : ∀ i (j : Partner i), μ i (.inr (j, false)) = p i j ∧ μ i (.inr (j, true)) = ν i j)
    (tag : ∀ i, cl.tag i = w i + H (.x0 (cl.adv i)) * v i) (Z : ∀ i, cl.Z i = v i + ∑ j with j ≠ i, p i j)
    (edge : ∀ i j, i < j → cl.P i j = p i j + p j i ∧ cl.Υ i j = ν i j + ν j i ∧
      cl.Y i j = ν i j + cl.x H i j * p i j) : cl.Accepts A H := by
  refine ⟨k3, hk, hV, fun i => verify_honest hv _ (hπ i) ((congrArg _ (hμ i)).trans
    (Prod.ext ?_ (Prod.ext (funext fun j : Partner i => ?_) ?_))), ?_⟩
  · change μ i _ + _ * μ i _ = cl.tag i - _ - _ * _
    rw [tag, h1, h2]; ring
  · change μ i _ + _ * μ i _ = cl.Y' H i j
    rw [(h3 i j).1, (h3 i j).2]
    rcases lt_or_gt_of_ne j.2 with c | c
    · obtain ⟨a, b, e⟩ := edge _ _ c
      rw [Close.Y', if_neg c.not_gt, a, b, e, min_eq_right c.le, max_eq_left c.le]; ring
    · rw [Close.Y', if_pos c, (edge _ _ c).2.2, min_eq_left c.le, max_eq_right c.le]
  · change μ i _ + ∑ j : Partner i, μ i (.inr (j, false)) = cl.Z i - _
    rw [Z, h1, sum_subtype (p := (· ≠ i)) _ (by simp), sum_congr rfl fun j _ => (h3 i j).1]; ring
  · simp only [Z, ← sum]
    rw [sum_congr rfl fun i _ => sum_congr rfl fun j hj => (edge i j (mem_filter.1 hj).2).1, sum_add_distrib,
      BalanceAlgebra.telescope, add_sub_cancel_right]

/-- Ver accepts an honest close in the two-party form whose values add up to V in F. -/
theorem Close2.complete (hv : sp.Valid) (cl : Close2 sp CW Dg Msg) (hV : |cl.V| < 2 ^ 63) (s : Fin 2 → _)
    (ε : ∀ i, _ ⊕ _ ⊕ (cl.input A H i).ι → _) (hπ : ∀ i, Proves A H (cl.input A H i) (s i) (ε i) (cl.π i))
    (μ : Fin 2 → Fin sp.M2 ⊕ Unit → F) (hμ : ∀ i, (cl.input A H i).words A H (s i) (ε i) = μ i) (v w : Fin 2 → F)
    (sum : v 0 + v 1 = cl.V) (h1 : ∀ i, (cl.adv i).off sp.iv = v i - μ i (.inl sp.iv))
    (h2 : ∀ i, (cl.adv i).off sp.iw = w i - μ i (.inl sp.iw))
    (tag : ∀ i, cl.tag i = w i + H (.x0 (cl.adv i)) * v i) (Υ : cl.Υ = μ 0 (.inr ()) + μ 1 (.inr ()))
    (Y : cl.Y = μ 0 (.inr ()) + cl.x H * v 0) : cl.Accepts A H := by
  have hY : ∀ i, cl.Y' H i = μ i (.inr ()) + cl.x H * v i := fun i => by
    fin_cases i <;> simp [Close2.Y', Υ, Y, ← sum]; ring
  refine ⟨hV, fun i => verify_honest hv _ (hπ i) ((congrArg _ (hμ i)).trans (Prod.ext ?_ ?_))⟩
  · change μ i _ + _ * μ i _ = cl.tag i - _ - _ * _
    rw [tag, h1, h2]; ring
  · change μ i _ + _ * μ i _ = cl.Y' H i - _ * _
    rw [hY, h1]; ring
end honest

section extensions
open Tied
variable {k0 : Type} [Field k0] [Algebra k0 F]

/-- the honest relations among the words μ of the rows of t₂, the list rows and the ties -/
structure Tied.Core.Honest {sp : TScheme P F k0} (cl : Core sp CW Dg Msg) (H : OracleT sp CW Dg Msg)
    (μ : Fin cl.k → Fin sp.M2 ⊕ cl.Rows → F) (v : Fin cl.k → k0) (w : Fin cl.k → F) : Prop where
  hk : cl.k ≤ sp.cls
  hV : |cl.V| < 2 ^ 63
  sum : ∑ i, v i = cl.V
  ov : ∀ i, (cl.adv i).off sp.iv = algebraMap k0 F (v i) - μ i (.inl sp.iv)
  ow : ∀ i, (cl.adv i).off sp.iw = w i - μ i (.inl sp.iw)
  tag : ∀ i, cl.tag i = w i + cl.x0 H i * algebraMap k0 F (v i)
  tie : ∀ i t, t.elim (cl.off' i) (cl.off i) =
    (cl.Φ H i).ties H (fun r => μ i (.inr (.inl r))) t - μ i (.inr (.inr t))
  Z : ∀ i, cl.Z i = v i + ∑ j with j ≠ i, sp.pad _ i j fun r => μ i (.inr (.inl r))
  edge : ∀ i j, i < j →
    cl.P i j = (sp.pad _ i j fun r => μ i (.inr (.inl r))) + (sp.pad _ j i fun r => μ j (.inr (.inl r))) ∧
    cl.Υ i j = (sp.blinder _ i j fun r => μ i (.inr (.inl r))) + (sp.blinder _ j i fun r => μ j (.inr (.inl r))) ∧
    cl.Y i j = (sp.blinder _ i j fun r => μ i (.inr (.inl r))) +
      cl.x H i j * algebraMap k0 F (sp.pad _ i j fun r => μ i (.inr (.inl r)))

theorem Tied.Core.Honest.facts {sp : TScheme P F k0} {cl : Core sp CW Dg Msg} {H μ v w} (h : cl.Honest H μ v w) :
    cl.Checks ∧ (∀ i, cl.L H i (μ i) = cl.U H i) ∧ ∀ i (j : Partner i), cl.Y' H i j =
      (sp.blinder _ i j.1 fun r => μ i (.inr (.inl r))) +
        cl.x H (min i j) (max i j) * algebraMap k0 F (sp.pad _ i j.1 fun r => μ i (.inr (.inl r))) := by
  refine ⟨⟨h.hk, h.hV, ?_⟩, fun i => Prod.ext ?_ (funext fun t => ?_), fun i j => ?_⟩
  · simp only [h.Z, ← h.sum]
    rw [sum_congr rfl fun i _ => sum_congr rfl fun j hj => (h.edge i j (mem_filter.1 hj).2).1, sum_add_distrib,
      BalanceAlgebra.telescope fun i j : Fin cl.k => sp.pad _ i j fun r => μ i (.inr (.inl r)), add_sub_cancel_right]
  · change μ i _ + _ * μ i _ = cl.tag i - _ - _ * _
    rw [h.tag, h.ov, h.ow]; ring
  · exact (neg_sub _ _).symm.trans (congrArg _ (h.tie i t).symm)
  · rcases lt_or_gt_of_ne j.2 with c | c
    · obtain ⟨a, b, e⟩ := h.edge _ _ c
      rw [Core.Y', if_neg c.not_gt, a, b, e, min_eq_right c.le, max_eq_left c.le, map_add]; ring
    · rw [Core.Y', if_pos c, (h.edge _ _ c).2.2, min_eq_left c.le, max_eq_right c.le]

/-- Ver accepts an honest close with ties. -/
theorem Tied.CloseT.complete {sp : TScheme P F F} {A} {H : OracleT sp CW Dg Msg} (hv : sp.Valid)
    (cl : CloseT sp CW Dg Msg) (s : Fin cl.k → _) (ε : ∀ i, _ ⊕ _ ⊕ (cl.input A H i).ι → _)
    (hπ : ∀ i, Proves A H.base (cl.input A H i) (s i) (ε i) (cl.π i)) {μ v w}
    (hμ : ∀ i, (cl.input A H i).words A H.base (s i) (ε i) = μ i) (h : cl.Honest H μ v w) : cl.Accepts A H := by
  obtain ⟨a, b, c⟩ := h.facts
  refine ⟨a, fun i => verify_honest hv.base _ (hπ i) ((congrArg _ (hμ i)).trans
    (Prod.ext (b i) (Prod.ext (funext fun j => (c i j).symm) ?_)))⟩
  change μ i _ + (∑ j with j ≠ i, sp.pad _ i j.1) (fun r => μ i (.inr (.inl r))) = cl.Z i - _
  rw [LinearMap.sum_apply, h.Z, h.ov]; simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring

/-- Ver accepts an honest close with ties and digits; m i are the words of the late rows. -/
theorem Tied.CloseD.complete [Finite F] {sp : TScheme P F k0} {A} {H : OracleT sp CW Dg Msg} (hv : sp.Valid)
    {b : Module.Basis (Fin 2) k0 F} (hb : b 0 = 1) (cl : CloseD sp CW Dg Msg) (s : Fin cl.k → _)
    (ε : ∀ i, _ ⊕ _ ⊕ (cl.input b A H i).ι → _) (hπ : ∀ i, Proves A H.base (cl.input b A H i) (s i) (ε i) (cl.π i))
    {μ v w} {m : Fin cl.k → Fin 2 → F} (hμ : ∀ i, (cl.input b A H i).words A H.base (s i) (ε i) =
      Sum.elim (μ i ∘ .inl) (Sum.elim (μ i ∘ .inr) (m i))) (h : cl.Honest H μ v w)
    (hT : ∀ i t, cl.T i t = Algebra.trace k0 F (m i t))
    (hh : ∀ i t, cl.h i t = m i t + ∑ r, cl.γ b H i t r •
      traceForm (cl.rel b H i r) (·.elim (μ i (.inl sp.iv)) fun r => μ i (.inr (.inl r)))) : cl.Accepts b A H := by
  obtain ⟨a, c, e⟩ := h.facts
  refine ⟨a, fun i => verify_honest hv.base _ (hπ i) ((congrArg _ (hμ i)).trans (Prod.ext
    ((congrArg (cl.L H i) (funext fun r => by cases r <;> rfl)).trans (c i)) (funext fun t => ?_))), fun i t => ?_⟩
  · refine .trans ?_ (hh i t).symm
    refine (congrArg _ (LinearMap.sum_apply _ _ _)).trans (congrArg _ (sum_congr rfl fun r _ => ?_))
    exact congrArg (fun μ => cl.γ b H i t r • traceForm (cl.rel b H i r) μ) (funext fun x => by cases x <;> rfl)
  · rw [hh, hT, trace_checks_complete]
    refine congrArg _ (sum_congr rfl fun r _ => congrArg _ ((trace_traceForm _ _).trans ?_))
    rcases r with _ | ⟨j, t⟩
    · change b.coord 0 (μ i _) + (∑ j with j ≠ i, sp.pad _ i j.1) (fun r => μ i (.inr (.inl r))) = cl.Z i - _
      rw [LinearMap.sum_apply, h.Z, h.ov, map_sub, Algebra.algebraMap_eq_smul_one, ← hb]; simp; ring
    · exact congrArg (b.coord t) (e i j).symm

open Assets in
/-- The product check accepts an honest proof: the words satisfy v̄(γ - α) = v, the late row holds g₁, and ω is
-η_v̄ η_α - η_g₁. -/
theorem Assets.complete {sp : AScheme P F} {A} {H : OracleA sp CW Dg Msg} (hv : sp.Valid) (ξ : CInputA sp CW Dg)
    (s ε) (y : Point sp.toParams (Fin sp.M2 ⊕ ξ.ι)) (κ : P.R) {μ η π}
    (hμ : μ = fun r => sp.μ ((ξ.stmt A H.vectors).row r).ty.D ((ξ.stmt A H.vectors).Γ s ε (.inr r)))
    (hη : η = (ξ.stmt A H.vectors).wd s ε y) (hπ : π = (ξ.stmt A H.vectors).proof s ε (y + κ • (1, s, ε)))
    (h0 : sp.φ y.1 = 0) (hn : π.Norms (ξ.stmt A H.vectors).toRows) (holds : ξ.Holds μ)
    (late : ξ.o = -(ξ.ℓ fun r => η (.inr r)) * (ξ.γ - (μ (.inl sp.ia) + ξ.adv.off sp.ia)) -
      (ξ.T - ξ.ℓ fun r => μ (.inr r)) * η (.inl sp.ia) - η (.inl sp.iv) - μ (.inr ξ.late))
    (hc : sp.φ κ = H (.c { ξ with
      W := (ξ.stmt A H.vectors).W s ε y, Θ := ξ.L η
      ω := (ξ.ℓ fun r => η (.inr r)) * η (.inl sp.ia) - η (.inr ξ.late) })) :
    (ξ.fill A H.vectors π).Answers A H.vectors π (H (.c (ξ.fill A H.vectors π))) := by
  obtain ⟨a, b, c, e⟩ := correct hv.base.toValid (ξ.stmt A H.vectors) s ε y κ h0 (hμ ▸ holds.1) (hπ ▸ hn)
  have z := proof_ζ (ξ.stmt A H.vectors).toRows s ε hv.base.toValid y κ
  rw [← hπ] at a b c e z
  rw [← hη] at e z
  rw [← hμ] at z
  have o : ξ.omega (sp.φ π.z0) (π.ζ (ξ.stmt A H.vectors).toRows) =
      (ξ.ℓ fun r => η (.inr r)) * η (.inl sp.ia) - η (.inr ξ.late) := by
    have l : ξ.ℓ (fun r => (η + sp.φ κ • μ) (.inr r)) = (ξ.ℓ fun r => η (.inr r)) + sp.φ κ * ξ.ℓ fun r => μ (.inr r) :=
      (ξ.ℓ.map_add _ _).trans (congrArg _ (ξ.ℓ.map_smul _ _))
    rw [CInputA.omega, z, b, l, late, Asset.om]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination sp.φ κ ^ 2 * holds.2
  have k : sp.φ π.z0 = H (.c (ξ.fill A H.vectors π)) := by
    unfold CInputA.fill CInput.fill
    rw [c, e, o, b]; exact hc
  exact ⟨⟨a, k, rfl, rfl⟩, k ▸ rfl⟩
end extensions

section variants
/-- Lemma B9 needs its bound: on a row whose bound leaves room for a unit vector, one slope gives two words. -/
theorem two_words {pp : Params P F} {S : Rows pp Unit} (o : Opening S) (hl : (S.row ()).ty.list = false)
    (hβ : P.nrm (o.f (.inr ())) + 1 ≤ 2 * (S.row ()).ty.β) :
    ∃ o' : Opening S, o.OneSlope o' ∧ o.word () ≠ o'.word () := by
  refine ⟨{ o with
    f := fun r => o.f r + r.elim (fun _ => 0) fun _ => 1, I := fun r => o.I r + r.elim (fun _ => 0) fun _ => 1
    eq := by rintro (r | r) <;> simp [o.eq]; ring
    hz := by simpa using o.hz
    hf := fun _ => ?_ }, rfl, fun e => ?_⟩
  · have one : P.nrm 1 = 1 := by
      rw [show (1 : K) = P.b 0 by simp [P.hb], Neg.nrm]; simp [Finsupp.single_apply]
    have := norm_add_le (co P (o.f (.inr ()))) (co P 1)
    rw [← map_add, co_norm, co_norm, co_norm, one] at this
    simpa [Row.Bd, hl] using this.trans hβ
  · simpa [Opening.word, o.unit] using e

end variants

/-- a sparse matrix exists whenever δ_A < 1, as it is for the seven sets -/
theorem exists_sparse {b} (h : Good sp b) : ∃ A : Fin sp.M → sp.Vec, Sparse A := by
  by_contra c
  have := h.1.finite
  have := (not_sparse h.1.toValid).trans h.2.1
  rw [show {A | ¬ Sparse A} = Set.univ from Set.eq_univ_of_forall fun A a => c ⟨A, a⟩, dens, Set.ncard_univ,
    div_self (Nat.cast_pos.2 Nat.card_pos).ne'] at this
  norm_num at this

/-- the setting of Lemma B2 at the set of class 2: its field and widths, M̄ = 32, any witness, and the kernel that
does not move -/
theorem prover_exists : ∃ φ : _ →+* ZMod Certificates.pA, IsQuot (std 128) (Fields.gA _) φ ∧ ∀ s ε,
    ∃ S : ExactRejection.Setup (Point (set2.scheme (Fields.gA _) φ).toParams (Fin 3)) (ZMod Certificates.pA),
      (∀ x, S.π x = φ x.1) ∧ (∀ c, ∃ κ : (std 128).R, φ κ = c ∧ S.sh c = κ • ((1, s, ε) : Point _ _)) ∧
      S.Λ = {l | ∃ k, l = (Fields.gA _ * k : (std 128).R) • ((1, s, ε) : Point _ _)} ∧ S.Kf = PMF.pure ∧ S.Kr = PMF.pure ∧ S.Mr = 32 ∧
      ∀ x, S.ρ x = ENNReal.ofReal (Real.exp (-normSq √(873 / 256) (Sum.elim 3175 ![7936, 7936, 36278]) x / 2)) :=
  (Fields.fieldA _).imp fun _ h => ⟨h, fun s ε => ⟨prover (sets128 h).1.1.toValid √(873 / 256)
    (Sum.elim 3175 ![7936, 7936, 36278]) (by positivity) (by rintro (_ | i); exacts [by simp, by fin_cases i <;> simp])
    s ε _ (surjInv_eq h.surj) PMF.pure (fun x z e => ⟨0, by rw [(PMF.mem_support_pure_iff _ _).1 e]; simp⟩) 32
    (by simp) (by simp), fun _ => rfl, fun c => ⟨_, surjInv_eq h.surj c, rfl⟩, rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩

#print axioms prover_exists
#print axioms Close.complete
#print axioms Close2.complete
#print axioms Tied.CloseT.complete
#print axioms Tied.CloseD.complete
#print axioms Assets.complete
#print axioms two_words
#print axioms exists_sparse
end FieldChallenge
