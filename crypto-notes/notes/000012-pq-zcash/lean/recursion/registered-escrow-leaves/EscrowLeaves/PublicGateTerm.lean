import EscrowLeaves.TensorCorrelatedAgreement
/-! Theorem B1: the gates read public values, among them the disclosed array v, and extra rows V_a of degree < D commit to v. -/
open Polynomial Finset Classical
set_option linter.unusedSectionVars false
namespace BinaryTwoChallenge
variable {B K F E σ α ι Λ δ : Type} [Field B] [Field K] [Field F] [Field E] [Algebra B K]
  [Algebra B F] [Algebra K F] [IsScalarTower B K F] [Algebra K E]
  [Fintype σ] [Fintype ι]
namespace IOP
variable (I : IOP B K F σ α ι Λ)
/-- the IOP whose public wires are read from the sent polynomials V by an arbitrary map o -/
def pub (o : (δ → K[X]) → ℕ → K[X]) (V : δ → K[X]) : IOP B K F σ α ι Λ := { I with pw := o V }
def AgrV (U : ι → K → K) (UM : K → E) (UV : δ → K → K) (T : ((ι → K[X]) × E[X]) × (δ → K[X])) (x : K) :
    Prop := I.Agr U UM T.1 x ∧ ∀ a, (T.2 a).eval x = UV a x
def InListV (Dm : Finset K) (A : ℕ) (U : ι → K → K) (UM : K → E) (UV : δ → K → K)
    (T : ((ι → K[X]) × E[X]) × (δ → K[X])) : Prop :=
  (∀ i, (T.1.1 i).natDegree < I.k + I.P) ∧ T.1.2.natDegree < I.k + I.P ∧
    (∀ a, (T.2 a).natDegree < I.k + I.P) ∧ ∃ S ⊆ Dm, A ≤ S.card ∧ ∀ x ∈ S, I.AgrV U UM UV T x
/-- the conclusion of Theorem B1 at one challenge -/
def SoundV (o : (δ → K[X]) → ℕ → K[X]) (Dm : Finset K) (A : ℕ) (U : ι → K → K) (UM : K → E)
    (UV : δ → K → K) (r : F) (θ : E) (c : ι → E) (cM : E) : Prop :=
  ∀ (m : Msg K F E σ ι) (V : δ → K[X]), I.msgFormOK θ m → (∀ a, (V a).natDegree < I.k + I.P) →
    A ≤ (Dm.filter fun x => (I.pub o V).Checks r θ c cM m U UM x ∧ ∀ a, (V a).eval x = UV a x).card →
    ∃ T, I.InListV Dm A U UM UV (T, V) ∧ (I.pub o V).Gates (I.sym T) ∧ I.Glue (I.sym T) ∧
      (∀ p < I.k, ∀ u, m.w p u = aeval r (I.W (I.sym T) p u)) ∧
      ∀ x ∈ Dm, (I.pub o V).Checks r θ c cM m U UM x → (∀ a, (V a).eval x = UV a x) → I.AgrV U UM UV (T, V) x

theorem list_boundV (Dm : Finset K) (A : ℕ) (hP : 0 < I.P) (hA : I.k + I.P ≤ A)
    (hJ : Dm.card * (I.k + I.P - 1) < A ^ 2) (U : ι → K → K) (UM : K → E) (UV : δ → K → K) :
    ∃ L : Finset (((ι → K[X]) × E[X]) × (δ → K[X])), (∀ T, T ∈ L ↔ I.InListV Dm A U UM UV T) ∧
      L.card ≤ Dm.card * (A - (I.k + I.P - 1)) / (A ^ 2 - Dm.card * (I.k + I.P - 1)) := by
  set d := I.k + I.P - 1 with hd
  have key : ∀ L : Finset (((ι → K[X]) × E[X]) × (δ → K[X])), (∀ T ∈ L, I.InListV Dm A U UM UV T) →
      L.card ≤ Dm.card * (A - d) / (A ^ 2 - Dm.card * d) := by
    intro L hL
    have := johnson L Dm (fun T => Dm.filter (I.AgrV U UM UV T)) A d (fun _ _ => filter_subset _ _)
      (fun T hT => by
        obtain ⟨_, _, _, S, h1, h2, h3⟩ := hL T hT
        exact h2.trans (card_le_card fun x hx => mem_filter.2 ⟨h1 hx, h3 x hx⟩))
      (fun T hT T' hT' hne => by
        by_contra hlt
        apply hne
        have m1 : ∀ x ∈ Dm.filter (I.AgrV U UM UV T) ∩ Dm.filter (I.AgrV U UM UV T'),
            I.AgrV U UM UV T x ∧ I.AgrV U UM UV T' x := fun x hx =>
          ⟨(mem_filter.1 (mem_inter.1 hx).1).2, (mem_filter.1 (mem_inter.1 hx).2).2⟩
        refine Prod.ext (Prod.ext (funext fun i => ?_) ?_) (funext fun a => ?_)
        · refine eq_on (RingHom.id K) _ _ _ ?_ ?_ fun x hx =>
            ((m1 x hx).1.1.1 i).trans ((m1 x hx).2.1.1 i).symm
          · have := (hL T hT).1 i; omega
          · have := (hL T' hT').1 i; omega
        · refine eq_on (algebraMap K E) _ _ _ ?_ ?_ fun x hx => (m1 x hx).1.1.2.trans (m1 x hx).2.1.2.symm
          · have := (hL T hT).2.1; omega
          · have := (hL T' hT').2.1; omega
        · refine eq_on (RingHom.id K) _ _ _ ?_ ?_ fun x hx =>
            ((m1 x hx).1.2 a).trans ((m1 x hx).2.2 a).symm
          · have := (hL T hT).2.2.1 a; omega
          · have := (hL T' hT').2.2.1 a; omega) (by omega)
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : d ≤ A := by omega
    rify [hJ.le, h1]
    exact this
  have fin : {T | I.InListV Dm A U UM UV T}.Finite := by
    by_contra hinf
    obtain ⟨L, h1, h2⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Dm.card * (A - d) / (A ^ 2 - Dm.card * d) + 1)
    have := key L fun T hT => h1 hT
    omega
  exact ⟨fin.toFinset, fun T => by simp, key _ fun T hT => by simpa using hT⟩

theorem soundness_pub {G : Type} {dW dQ m} (o : (δ → K[X]) → ℕ → K[X])
    (H : ∀ V, (I.pub o V).Shape dW dQ m) (UV : δ → K → K) (Dm : Finset K) (A : ℕ)
    (hA : I.k + 2 * I.P ≤ A) (hJ : Dm.card * (I.k + I.P - 1) < A ^ 2)
    (U : ι → K → K) (UM : K → E) (Fo : Finset F) (hFo : ∀ r ∈ Fo, aeval r I.Z ≠ 0)
    (Θ : Finset E) (Γ : Finset G) (c : G → ι → E) (cM : G → E) (Eb : ℕ)
    (hM : ∀ θ ∈ Θ, (Γ.filter fun γ => ¬ I.MCAok Dm A U UM θ (c γ) (cM γ)).card ≤ Eb)
    (L : ℕ) (hL : L = Dm.card * (A - (I.k + I.P - 1)) / (A ^ 2 - Dm.card * (I.k + I.P - 1))) :
    ((Fo ×ˢ Θ ×ˢ Γ).filter fun z => ¬ I.SoundV o Dm A U UM UV z.1 z.2.1 (c z.2.2) (cM z.2.2)).card
      ≤ Θ.card * Γ.card * (L * max (2 * dW) (m + dQ))
        + Fo.card * (Θ.card * Eb + Γ.card * (L * I.Ng)) := by
  obtain ⟨Ls, hLs, hc⟩ := I.list_boundV Dm A (H 0).hP (by omega) hJ U UM UV
  rw [← hL] at hc
  let a : F → E × G → Prop := fun r _ => ∃ T ∈ Ls, ¬ (I.pub o T.2).Gates (I.sym T.1) ∧ ∀ p, aeval r ((I.pub o T.2).gatePoly (I.sym T.1) p) = 0
  let b1 : E → G → Prop := fun θ γ => ¬ I.MCAok Dm A U UM θ (c γ) (cM γ)
  let b2 : E → G → Prop := fun θ γ => ∃ T ∈ Ls, ¬ I.Glue (I.sym T.1) ∧ (I.Psi T.1 (c γ) (cM γ)).eval θ = 0
  let b : F → E × G → Prop := fun _ z => b1 z.1 z.2 ∨ b2 z.1 z.2
  have ha := cnt' Fo (Θ ×ˢ Γ) a (L * max (2 * dW) (m + dQ)) fun y _ => by
    have := cntU Fo Ls (fun T r => ¬ (I.pub o T.2).Gates (I.sym T.1) ∧ ∀ p, aeval r ((I.pub o T.2).gatePoly (I.sym T.1) p) = 0) _
      fun T _ => by convert (I.pub o T.2).gate_sz (H T.2) (I.sym T.1) Fo
    exact le_trans (by convert this) (Nat.mul_le_mul_right _ hc)
  have h1 := cnt Θ Γ b1 Eb fun θ h => by convert hM θ h
  have h2 := cnt' Θ Γ b2 (L * I.Ng) fun γ _ => by
    have := cntU Θ Ls (fun T θ => ¬ I.Glue (I.sym T.1) ∧ (I.Psi T.1 (c γ) (cM γ)).eval θ = 0) _
      fun T _ => by convert I.glue_sz T.1 (c γ) (cM γ) Θ
    exact le_trans (by convert this) (Nat.mul_le_mul_right _ hc)
  have hb := cnt Fo (Θ ×ˢ Γ) b (Θ.card * Eb + Γ.card * (L * I.Ng)) fun r _ => by
    refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (add_le_add h1 h2))
    intro z hz
    simp only [mem_union, mem_filter] at hz ⊢
    exact hz.2.imp (fun h => ⟨hz.1, h⟩) fun h => ⟨hz.1, h⟩
  rw [card_product] at ha
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (add_le_add ha hb))
  intro z hz
  obtain ⟨hz, hbad⟩ := mem_filter.1 hz
  simp only [mem_union, mem_filter]
  by_contra hn
  rw [not_or] at hn
  have na : ¬ a z.1 z.2 := fun h => hn.1 ⟨hz, h⟩
  have nb1 : ¬ b1 z.2.1 z.2.2 := fun h => hn.2 ⟨hz, Or.inl h⟩
  have nb2 : ¬ b2 z.2.1 z.2.2 := fun h => hn.2 ⟨hz, Or.inr h⟩
  apply hbad
  intro mm V h0 hV hcard
  obtain ⟨T, ⟨t0, t1'⟩, t2, -, t4, t5⟩ := (I.pub o V).core (H V).hk (H V).hP Dm A hA U UM z.1
    (hFo _ (mem_product.1 hz).1) z.2.1 _ _ (not_not.1 nb1) mm h0 _ (filter_subset _ _) hcard
    fun x hx => (mem_filter.1 hx).2.1
  have t1 : I.InListV Dm A U UM UV (T, V) := ⟨t0.1, t0.2.1, hV, _, filter_subset _ _, hcard,
    fun x hx => ⟨t1' x hx, (mem_filter.1 hx).2.2⟩⟩
  refine ⟨T, t1, ?_, ?_, t2, fun x hx a b => ⟨t1' x (mem_filter.2 ⟨hx, a, b⟩), b⟩⟩
  · by_contra h; exact na ⟨(T, V), (hLs _).2 t1, h, t4⟩
  · by_contra h; exact nb2 ⟨(T, V), (hLs _).2 t1, h, t5⟩

/-- the same as a probability -/
theorem soundness_pub_prob {G : Type} {dW dQ m} (o : (δ → K[X]) → ℕ → K[X])
    (H : ∀ V, (I.pub o V).Shape dW dQ m) (UV : δ → K → K) (Dm : Finset K) (A : ℕ)
    (hA : I.k + 2 * I.P ≤ A) (hJ : Dm.card * (I.k + I.P - 1) < A ^ 2)
    (U : ι → K → K) (UM : K → E) (Fo : Finset F) (hFo : ∀ r ∈ Fo, aeval r I.Z ≠ 0)
    (Θ : Finset E) (Γ : Finset G) (c : G → ι → E) (cM : G → E) (Eb : ℕ)
    (hM : ∀ θ ∈ Θ, (Γ.filter fun γ => ¬ I.MCAok Dm A U UM θ (c γ) (cM γ)).card ≤ Eb)
    (L : ℕ) (hL : L = Dm.card * (A - (I.k + I.P - 1)) / (A ^ 2 - Dm.card * (I.k + I.P - 1)))
    (n1 : Fo.Nonempty) (n2 : Θ.Nonempty) (n3 : Γ.Nonempty) :
    (((Fo ×ˢ Θ ×ˢ Γ).filter fun z => ¬ I.SoundV o Dm A U UM UV z.1 z.2.1 (c z.2.2) (cM z.2.2)).card : ℝ)
      / (Fo ×ˢ Θ ×ˢ Γ).card
      ≤ (L * max (2 * dW) (m + dQ) : ℕ) / Fo.card + Eb / Γ.card + (L * I.Ng : ℕ) / Θ.card := by
  have h := I.soundness_pub o H UV Dm A hA hJ U UM Fo hFo Θ Γ c cM Eb hM L hL
  have p1 : (0 : ℝ) < Fo.card := by exact_mod_cast n1.card_pos
  have p2 : (0 : ℝ) < Θ.card := by exact_mod_cast n2.card_pos
  have p3 : (0 : ℝ) < Γ.card := by exact_mod_cast n3.card_pos
  generalize L * max (2 * dW) (m + dQ) = a at *
  generalize L * I.Ng = b at *
  rw [card_product, card_product, div_le_iff₀ (by push_cast; positivity)]
  refine le_trans (Nat.cast_le.2 h) (le_of_eq ?_)
  push_cast; field_simp; ring

/-- The same with l independent challenges combined as a tensor: an integer certificate replaces the hypothesis hM -/
theorem soundness_pub_tensor (p : ℕ) [Fact p.Prime] [CharP E p] {dW dQ m} (o : (δ → K[X]) → ℕ → K[X])
    (H : ∀ V, (I.pub o V).Shape dW dQ m) (UV : δ → K → K)
    (Dm : Finset K) (A : ℕ) (hA : I.k + 2 * I.P ≤ A) (hAn : A ≤ Dm.card)
    (hJ : Dm.card * (I.k + I.P - 1) < A ^ 2) (m' Bb Hh : ℕ)
    (hc : CorrAgreeCount.Cert Dm.card (I.k + I.P - 1) A m' Bb Hh)
    (l : ℕ) (ix : Option (Option ι) → Idx l) (hix : Function.Injective ix) (h0 : ix none = zero l)
    (U : ι → K → K) (UM : K → E) (Fo : Finset F) (hFo : ∀ r ∈ Fo, aeval r I.Z ≠ 0) (Θ Γ : Finset E)
    (L : ℕ) (hL : L = Dm.card * (A - (I.k + I.P - 1)) / (A ^ 2 - Dm.card * (I.k + I.P - 1)))
    (n1 : Fo.Nonempty) (n2 : Θ.Nonempty) (n3 : Γ.Nonempty) :
    (((Fo ×ˢ Θ ×ˢ ChS Γ l).filter fun z => ¬ I.SoundV o Dm A U UM UV z.1 z.2.1
        (fun i => tc l z.2.2 (ix (some (some i)))) (tc l z.2.2 (ix (some none)))).card : ℝ)
      / (Fo ×ˢ Θ ×ˢ ChS Γ l).card
      ≤ (L * max (2 * dW) (m + dQ) : ℕ) / Fo.card
        + ((2 ^ l - 1) * CorrAgreeCount.bound Dm.card (I.k + I.P - 1) A Bb Hh : ℕ) / Γ.card
        + (L * I.Ng : ℕ) / Θ.card := by
  have hP : 0 < I.P := (H 0).hP
  have g0 := n3.card_pos
  set N := CorrAgreeCount.bound Dm.card (I.k + I.P - 1) A Bb Hh
  have hN : ∀ f g : K → E, (Γ.filter fun z => ¬ LineOK Dm (I.k + I.P) A f g z).card ≤ N := by
    intro f g
    have := line p Dm (I.k + I.P - 1) A m' Bb Hh (by omega) hAn hc f g Γ
    rwa [show I.k + I.P - 1 + 1 = I.k + I.P by omega] at this
  have := I.soundness_pub_prob o H UV Dm A hA hJ U UM Fo hFo Θ (ChS Γ l)
    (fun γ i => tc l γ (ix (some (some i)))) (fun γ => tc l γ (ix (some none)))
    ((2 ^ l - 1) * N * Γ.card ^ l / Γ.card) (fun θ _ => by
      obtain ⟨u, hu⟩ := I.mca_of_TOK Dm A l ix hix h0 U UM θ
      rw [Nat.le_div_iff_mul_le g0]
      refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (tensor Dm _ A N Γ hN l u)
      intro γ hγ
      exact mem_filter.2 ⟨(mem_filter.1 hγ).1, fun h => (mem_filter.1 hγ).2 (hu γ h)⟩)
    L hL n1 n2 (card_pos.1 (by rw [card_ChS]; positivity))
  refine this.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  have g1 : (0 : ℝ) < Γ.card := by exact_mod_cast g0
  rw [card_ChS, div_le_iff₀ (by positivity)]
  refine Nat.cast_div_le.trans (le_of_eq ?_)
  generalize (2 ^ l - 1) * N = a
  push_cast; ring

/-- Both challenges together. Let the first challenge z fail the conclusion of Theorem B1 with probability at most e1, let the prover answer it with any message, and let the verifier draw one position in each of t disjoint strata of size b. The probability that it accepts, while no tuple in the oracle's list satisfies the gates and the glue and explains the message, is at most e1 + ((A - 1)/(t b))^t. -/
theorem accept_bound {X : Type} (o : (δ → K[X]) → ℕ → K[X]) (Dm : Finset K) (A : ℕ) (hA : 0 < A)
    (U : ι → K → K) (UM : K → E) (UV : δ → K → K) (Ξ : Finset X) (n1 : Ξ.Nonempty)
    (r : X → F) (θ : X → E) (c : X → ι → E) (cM : X → E) (e1 : ℝ)
    (h1 : ((Ξ.filter fun z => ¬ I.SoundV o Dm A U UM UV (r z) (θ z) (c z) (cM z)).card : ℝ) / Ξ.card ≤ e1)
    (t b : ℕ) (ht : 0 < t) (hb : 0 < b) (St : Fin t → Finset K) (hc : ∀ j, (St j).card = b)
    (hdis : ∀ i j, i ≠ j → Disjoint (St i) (St j)) (hS : ∀ j, St j ⊆ Dm)
    (m : X → Msg K F E σ ι) (V : X → δ → K[X]) :
    (((Ξ ×ˢ Fintype.piFinset St).filter fun z =>
      (I.msgFormOK (θ z.1) (m z.1) ∧ (∀ a, (V z.1 a).natDegree < I.k + I.P) ∧
        ∀ j, (I.pub o (V z.1)).Checks (r z.1) (θ z.1) (c z.1) (cM z.1) (m z.1) U UM (z.2 j) ∧
          ∀ a, (V z.1 a).eval (z.2 j) = UV a (z.2 j)) ∧
      ¬ ∃ T, I.InListV Dm A U UM UV (T, V z.1) ∧ (I.pub o (V z.1)).Gates (I.sym T) ∧ I.Glue (I.sym T) ∧
        ∀ p < I.k, ∀ u, (m z.1).w p u = aeval (r z.1) (I.W (I.sym T) p u)).card : ℝ)
      / (Ξ ×ˢ Fintype.piFinset St).card ≤ e1 + (((A : ℝ) - 1) / (t * b)) ^ t := by
  have N0 : (0 : ℝ) < (Fintype.piFinset St).card := by
    rw [Fintype.card_piFinset]; simp only [hc, prod_const]; positivity
  have X0 : (0 : ℝ) < Ξ.card := by exact_mod_cast n1.card_pos
  have A1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have e0 : 0 ≤ (((A : ℝ) - 1) / (t * b)) ^ t := pow_nonneg (div_nonneg (by linarith) (by positivity)) _
  rw [div_le_iff₀ X0] at h1
  rw [card_filter, sum_product, card_product, Nat.cast_mul, div_le_iff₀ (by positivity), Nat.cast_sum]
  refine (sum_le_sum (g := fun z => (if ¬ I.SoundV o Dm A U UM UV (r z) (θ z) (c z) (cM z) then 1 else 0) *
    ((Fintype.piFinset St).card : ℝ) + (((A : ℝ) - 1) / (t * b)) ^ t * (Fintype.piFinset St).card) fun z _ => ?_).trans ?_
  · rw [← card_filter]
    split_ifs with hs
    · rw [zero_mul, zero_add]
      set S := Dm.filter fun x => (I.pub o (V z)).Checks (r z) (θ z) (c z) (cM z) (m z) U UM x ∧
        ∀ a, (V z a).eval x = UV a x
      by_cases hS' : S.card < A
      · have := strata t b A ht hb St hc hdis S hS'
        rw [div_le_iff₀ N0] at this
        refine le_trans (Nat.cast_le.2 (card_le_card fun J hJ => ?_)) this
        obtain ⟨j1, j2⟩ := mem_filter.1 hJ
        exact mem_filter.2 ⟨j1, fun j => mem_filter.2 ⟨hS j (Fintype.mem_piFinset.1 j1 j), j2.1.2.2 j⟩⟩
      · rw [filter_eq_empty_iff.2, card_empty, Nat.cast_zero]
        · positivity
        · rintro J - ⟨⟨f, d, -⟩, n⟩
          obtain ⟨T, a1, a2, a3, a4, -⟩ := hs (m z) (V z) f d (not_lt.1 hS')
          exact n ⟨T, a1, a2, a3, a4⟩
    · rw [one_mul]
      exact (Nat.cast_le.2 (card_filter_le _ _)).trans (le_add_of_nonneg_right (by positivity))
  · rw [sum_add_distrib, ← sum_mul, sum_boole, sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right h1 N0.le
    refine le_trans (add_le_add (le_trans (by convert le_rfl) this) le_rfl) (le_of_eq (by ring))

end IOP

/-- Family (T) holds exactly for the value of Z and the Lagrange values at r. -/
theorem lagrange_table_forced {F Λ : Type} [Field F] [Fintype Λ] [Nonempty Λ] (h : Λ → F) (hh : Function.Injective h)
    (r : F) (hr : ∀ l, r ≠ h l) (lam : Λ → F) (z : F) :
    ((∀ l, lam l * ((r - h l) * (derivative (Lagrange.nodal univ h)).eval (h l)) = z) ∧ ∑ l, lam l = 1) ↔
      z = (Lagrange.nodal univ h).eval r ∧ ∀ l, lam l = (Lagrange.basis univ h l).eval r := by
  have w : ∀ l, (derivative (Lagrange.nodal univ h)).eval (h l) = (Lagrange.nodalWeight univ h l)⁻¹ := fun l => by
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ l), inv_inv]
  have w0 := fun l => Lagrange.nodalWeight_ne_zero (s := univ) hh.injOn (mem_univ l)
  have r0 := fun l => sub_ne_zero.2 (hr l)
  have b := fun l => Lagrange.eval_basis_not_at_node (s := univ) (mem_univ l) (hr l)
  have s1 : ∑ l, (Lagrange.basis univ h l).eval r = 1 := by
    rw [← eval_finsetSum, Lagrange.sum_basis hh.injOn univ_nonempty, eval_one]
  have n0 : (Lagrange.nodal univ h).eval r ≠ 0 := Lagrange.eval_nodal_not_at_node fun l _ => hr l
  simp only [w]
  constructor
  · rintro ⟨h1, h2⟩
    have e : ∀ l, lam l * (Lagrange.nodal univ h).eval r = z * (Lagrange.basis univ h l).eval r := fun l => by
      rw [b, ← h1 l]; field_simp [w0 l, r0 l]
    have hz : (Lagrange.nodal univ h).eval r = z := by
      have := sum_congr rfl fun l (_ : l ∈ univ) => e l
      rwa [← sum_mul, ← mul_sum, h2, s1, one_mul, mul_one] at this
    exact ⟨hz.symm, fun l => mul_right_cancel₀ n0 (by rw [e, hz, mul_comm])⟩
  · rintro ⟨rfl, h2⟩
    exact ⟨fun l => by rw [h2, b]; field_simp [w0 l, r0 l], by simp only [h2, s1]⟩
end BinaryTwoChallenge
#print axioms BinaryTwoChallenge.IOP.soundness_pub_prob
#print axioms BinaryTwoChallenge.IOP.soundness_pub_tensor
#print axioms BinaryTwoChallenge.IOP.accept_bound
#print axioms BinaryTwoChallenge.lagrange_table_forced
