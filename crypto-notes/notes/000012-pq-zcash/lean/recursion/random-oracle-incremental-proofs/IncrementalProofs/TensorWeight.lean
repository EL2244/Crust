import IncrementalProofs.ArithmeticCircuits
import IncrementalProofs.RootBatch
/-! Gam's weight stays a tensor down the recursion; Nx gives a layered circuit. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
section
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
variable {Cf Cq : Type} [AddCommGroup Cf] [Module K Cf] [AddCommGroup Cq] [Module K Cq]

def ThT {lam : ℕ} : ∀ j n, Th K lam j n → Prop
  | 0, n, th => Tens n th
  | j+1, n, th => ThT j (n+1) th
theorem tw_merge {b n m : ℕ} (h : b + n = m) (θ : Ten K m) (t d) :
    tw θ (merge h t d) = tw (low h θ) t * tw (high h θ) d := by
  subst h
  simp only [tw, Fin.prod_univ_add, merge, low, high]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by simp; rfl
  · exact Finset.prod_congr rfl fun i _ => by simp; rfl
namespace Sys
variable {S : Sys K Cf Cq}
theorem thT_thOf (hnum : ∀ d, (S.num d : ℕ) = IncrementalProofs.num d) : ∀ j n (w : ℕ → S.R n → K)
    (θ : Ten K (bits S.lam j)) (W : S.R n → K), Tens n W → (∀ t y, w (IncrementalProofs.num t) y = tw θ t * W y) →
    ThT j n (S.thOf j n w)
  | 0, n, w, θ, W, hW, h => by
      have : w 0 = W := funext fun y => by
        have e : tw θ Fin.elim0 = 1 := Fin.prod_univ_zero _
        have := h Fin.elim0 y
        rw [e, one_mul] at this; exact this
      show Tens n (w 0)
      rwa [this]
  | j+1, n, w, θ, W, hW, h => by
      have e : bits S.lam j + S.lam = bits S.lam (j+1) := Nat.add_comm _ _
      refine thT_thOf hnum j (n+1) _ (low e θ) (fun p => tw (high e θ) p.1 * W p.2)
        ⟨_, W, hW, fun _ => rfl⟩ fun t p => ?_
      rw [hnum, L_pow, ← num_merge _ _ _ e, h, tw_merge, mul_assoc]
theorem thT_thB (hnum : ∀ d, (S.num d : ℕ) = IncrementalProofs.num d) (j : ℕ) (θ : Ten K (bits S.lam j)) :
    ThT j 0 (S.thB j (tw θ)) :=
  thT_thOf hnum j 0 _ θ (fun _ => 1) trivial fun t _ => by rw [num_inj.extend_apply, mul_one]
end Sys
end

variable {K : Type} [Field K]
section
variable {A B ι : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
/-- a product of two affine forms -/
def Pr2 (K : Type) [Field K] [Module K A] (q : A → K) : Prop :=
  ∃ (f g : A →ₗ[K] K) (c d : K), ∀ x, q x = (f x + c) * (g x + d)
theorem Pr2.lin (f : A →ₗ[K] K) : Pr2 K f := ⟨f, 0, 0, 1, by simp⟩
theorem Pr2.aff {q : A → K} (φ : B →ₗ[K] A) (a : A) : Pr2 K q → Pr2 K fun x => q (φ x + a)
  | ⟨f, g, c, d, h⟩ => ⟨f.comp φ, g.comp φ, f a + c, g a + d, fun x => by simp [h, add_assoc]⟩
/-- wires after i layers; the input is carried along -/
def wires (q : ℕ → A × (ι → K) → ι → K) (a : A) : ℕ → ι → K
  | 0 => 0
  | i+1 => q i (a, wires q a i)
/-- a layer (a,z) ↦ (a,q(a,z)) is Quad -/
theorem quad_layer [Fintype ι] {q : A × (ι → K) → ι → K} (h : ∀ j, Pr2 K fun x => q x j) :
    Quad K fun x : A × (ι → K) => (x.1, q x) := by
  choose f g c d e using h
  intro v w
  have := ((PD.line (K := K) ((v.1, 0) : A × (ι → K)) (w.1, 0)).mono (by norm_num : 1 ≤ 2)).add
    (quad_of_affine Finset.univ f g c d (fun j => ((0, Pi.single j 1) : A × (ι → K))) v w)
  convert this using 2 with X
  simp only [← e]
  ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
end

def prL (K A ι κ : Type) [Field K] [AddCommGroup A] [Module K A] : A × (ι ⊕ κ → K) →ₗ[K] A × (ι → K) :=
  LinearMap.id.prodMap (LinearMap.funLeft K K Sum.inl)
def prR (K A ι κ : Type) [Field K] [AddCommGroup A] [Module K A] : A × (ι ⊕ κ → K) →ₗ[K] A × (κ → K) :=
  LinearMap.id.prodMap (LinearMap.funLeft K K Sum.inr)

/-- d layers on s wires, every wire one product of two affine forms, an affine read-out -/
theorem Nx.layered {T A M : Type} [AddCommGroup A] [Module K A] [AddCommGroup M] [Module K M]
    {inp : T → A} {d s : ℕ} {f : T → M} (h : Nx K inp d s f) :
    ∃ (ι : Type) (_ : Fintype ι) (q : ℕ → A × (ι → K) → ι → K) (φ : A × (ι → K) →ₗ[K] M) (c : M),
      Fintype.card ι = s ∧ (∀ i j, Pr2 K fun x => q i x j) ∧
      ∀ t, f t = φ (inp t, wires q (inp t) d) + c := by
  induction h with
  | aff inp φ c d s =>
    exact ⟨Fin s, inferInstance, fun _ _ _ => 0, φ.comp (LinearMap.fst _ _ _), c, by simp,
      fun _ _ => Pr2.lin 0, fun _ => rfl⟩
  | mul0 f g =>
    exact ⟨Unit, inferInstance, fun _ x _ => x.1.1 * x.1.2,
      (LinearMap.proj ()).comp (LinearMap.snd _ _ _), 0, rfl,
      fun _ _ => ⟨(LinearMap.fst _ _ _).comp (LinearMap.fst _ _ _),
        (LinearMap.snd _ _ _).comp (LinearMap.fst _ _ _), 0, 0, by simp⟩, fun _ => by simp [wires]⟩
  | @pair A _ _ M _ _ M' _ _ inp d s s' f g _ _ a b =>
    obtain ⟨ι, _, q, φ, c, h1, h2, h3⟩ := a
    obtain ⟨κ, _, q', φ', c', h1', h2', h3'⟩ := b
    refine ⟨ι ⊕ κ, inferInstance, fun i x => Sum.elim (q i (prL K A ι κ x)) (q' i (prR K A ι κ x)),
      (φ.comp (prL K A ι κ)).prod (φ'.comp (prR K A ι κ)), (c, c'), by simp [h1, h1'], ?_, fun t => ?_⟩
    · rintro i (j | j)
      · simpa using (h2 i j).aff (prL K A ι κ) 0
      · simpa using (h2' i j).aff (prR K A ι κ) 0
    · have : ∀ i, wires (fun i x => Sum.elim (q i (prL K A ι κ x)) (q' i (prR K A ι κ x))) (inp t) i
          = Sum.elim (wires q (inp t) i) (wires q' (inp t) i) := by
        intro i; induction i with
        | zero => funext j; rcases j with j | j <;> rfl
        | succ i ih => rw [wires, ih]; rfl
      rw [this]; exact Prod.ext (h3 t) (h3' t)
  | @comp A _ _ M _ _ M' _ _ inp d s d' s' f g _ _ a b =>
    obtain ⟨ι, _, q, φ, c, h1, h2, h3⟩ := a
    obtain ⟨κ, _, q', φ', c', h1', h2', h3'⟩ := b
    let ψ : A × (ι ⊕ κ → K) →ₗ[K] M × (κ → K) :=
      (φ.comp (prL K A ι κ)).prod ((LinearMap.snd _ _ _).comp (prR K A ι κ))
    let Q : ℕ → A × (ι ⊕ κ → K) → ι ⊕ κ → K := fun i x =>
      if i < d then Sum.elim (q i (prL K A ι κ x)) 0
      else Sum.elim (fun j => x.2 (Sum.inl j)) (q' (i - d) (ψ x + (c, 0)))
    refine ⟨ι ⊕ κ, inferInstance, Q, φ'.comp ψ, φ' (c, 0) + c', by simp [h1, h1'], ?_, fun t => ?_⟩
    · intro i j
      simp only [Q]
      split_ifs <;> rcases j with j | j
      · simpa using (h2 i j).aff (prL K A ι κ) 0
      · exact Pr2.lin 0
      · exact Pr2.lin ((LinearMap.proj (φ := fun _ => K) (Sum.inl j)).comp (LinearMap.snd K A (ι ⊕ κ → K)))
      · exact (h2' _ j).aff ψ (c, 0)
    · have e0 : ∀ z, ψ (inp t, Sum.elim (wires q (inp t) d) z) + (c, 0) = (f t, z) := fun z =>
        Prod.ext (h3 t).symm (add_zero _)
      have e1 : ∀ i ≤ d, wires Q (inp t) i = Sum.elim (wires q (inp t) i) 0 := by
        intro i; induction i with
        | zero => intro _; funext j; rcases j with j | j <;> rfl
        | succ i ih => intro hi; rw [wires, ih (by omega)]; exact if_pos hi
      have e2 : ∀ i, wires Q (inp t) (d + i) = Sum.elim (wires q (inp t) d) (wires q' (f t) i) := by
        intro i; induction i with
        | zero => exact e1 d le_rfl
        | succ i ih =>
          rw [← add_assoc, wires, ih]
          simp only [Q, if_neg (show ¬ d + i < d by omega), e0, Nat.add_sub_cancel_left]; rfl
      rw [e2, h3', ← e0, map_add, add_assoc]; rfl

#print axioms Sys.thT_thB
#print axioms Nx.layered
#print axioms quad_layer
end IncrementalProofs
