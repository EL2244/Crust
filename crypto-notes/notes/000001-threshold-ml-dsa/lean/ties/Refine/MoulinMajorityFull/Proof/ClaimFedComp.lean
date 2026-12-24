import Common.OracleGames.Proof.WholeTop
import Refine.MoulinMajorityFull.Proof.ClaimFedDist
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open Common (Layer Nothing Game)
variable {I Q α I' Q' α' T β : Type} {R : Q → Type} {R' : Q' → Type}

def ans1 {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : (z : Empty ⊕ Z) → Two Nothing V z
  | .inl e => e.elim
  | .inr z => g z
def both {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) (g' : (z : Z') → V' z) : (z : Z ⊕ Z') → Two V V' z
  | .inl z => g z
  | .inr z => g' z
theorem fixed_raise {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog (Empty ⊕ Z) (Two Nothing V) β) :
    fixed g (Hop.raise p) = fixed (ans1 g) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih =>
    rcases z with e | z
    · exact e.elim
    · exact ih (g z)
theorem fixed_right {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} (g₀ : (z : Z₀) → V₀ z) (g : (z : Z) → V z)
    (p : Prog (Empty ⊕ Z) (Two Nothing V) β) : fixed (ans1 (both g₀ g)) (right (V₀ := V₀) p) = fixed (ans1 g) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih =>
    rcases z with e | z
    · exact e.elim
    · exact ih (g z)
theorem fixed_fmap {Z γ : Type} {V : Z → Type} (g : (z : Z) → V z) (f : β → γ) (p : Prog Z V β) :
    fixed g (f <$> p) = (fixed g p).map f := by
  induction p with
  | ret a => exact (PMF.pure_map f a).symm
  | draw p k ih => show p.bind (fun b => fixed g (f <$> k b)) = _; simp only [ih, fixed, PMF.map_bind]
  | ask z k ih => exact ih _
def innerDist (M : Game I' R' α') {Z₀ : Type} {V₀ : Z₀ → Type} (g₀ : (z : Z₀) → V₀ z) (g : (z : M.Z) → M.V z) :
    (y : Q' ⊕ Z₀) → M.σ → PMF (Two R' V₀ y × M.σ)
  | .inl y, t => fixed (ans1 g) (M.host y t)
  | .inr z, t => .pure (g₀ z, t)
theorem comp_fixed (U : Layer I R α I' R' α') (M : Game I' R' α') (gU : (z : U.Z) → U.V z) (g : (z : M.Z) → M.V z)
    (x : Q) (sU : U.σ) (sM : M.σ) :
    fixed (ans1 (both gU g)) ((U.comp M).host x (sU, sM)) =
      (lawWith (innerDist M gU g) (U.host x sU) sM).map fun r => (r.1.1, r.1.2, r.2) := by
  show fixed _ ((fun r => (r.1.1, r.1.2, r.2)) <$> (U.host x sU).serve (M.inner U.V) sM) = _
  rw [fixed_fmap, fixed_serve]
  congr 2
  funext y t
  rcases y with y | z
  · exact fixed_right gU g (M.host y t)
  · rfl

structure Lens (σ₀ σ T : Type) where
  (inj : σ₀ → List T → σ) (proj : σ → σ₀ × List T)
  (proj_inj : ∀ s l, proj (inj s l) = (s, l)) (inj_proj : ∀ s, inj (proj s).1 (proj s).2 = s)
def FairGame (T : Type) [Fintype T] [Nonempty T] (M₀ M : Game I' R' α') (g₀ : (z : M₀.Z) → M₀.V z) (g : (z : M.Z) → M.V z)
    (c : Lens M₀.σ M.σ T) : Prop :=
  ∃ hC : CountHost Q' R' M₀.σ, (∀ y t, (hC y t).map (fun r => (r.1, r.2.1)) = fixed (ans1 g₀) (M₀.host y t)) ∧
    Fair T (fun y t l => (fixed (ans1 g) (M.host y (c.inj t l))).map fun r => (r.1, c.proj r.2)) hC
theorem distC_drop {σ : Type} {hC : CountHost Q R σ} {h0 : (x : Q) → σ → PMF (R x × σ)}
    (h : ∀ x s, (hC x s).map (fun r => (r.1, r.2.1)) = h0 x s) (p : Prog Q R β) :
    ∀ s, (distC hC p s).map (fun r => (r.1, r.2.1)) = lawWith h0 p s := by
  induction p with
  | ret a => intro s; simp [distC, lawWith, PMF.pure_map]
  | draw p k ih => intro s; simp only [distC, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    intro s
    simp only [distC, lawWith, PMF.map_bind, ← h x s, map_bind_eq]
    refine congrArg _ (funext fun r => ?_)
    show PMF.map _ _ = lawWith h0 (k r.1) r.2.1
    rw [← ih, PMF.map_comp]
    rfl
theorem distWith_lens {σ₀ σ : Type} (c : Lens σ₀ σ T) (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R β) :
    ∀ s, (lawWith h p s).map (fun r => (r.1, c.proj r.2)) =
      distF (fun x t l => (h x (c.inj t l)).map fun r => (r.1, c.proj r.2)) p (c.proj s).1 (c.proj s).2 := by
  induction p with
  | ret a => intro s; simp [lawWith, distF, PMF.pure_map]
  | draw p k ih => intro s; simp only [lawWith, distF, PMF.map_bind, ih]
  | ask x k ih =>
    intro s
    simp only [lawWith, distF, PMF.map_bind, c.inj_proj, map_bind_eq]
    refine congrArg _ (funext fun r => ?_)
    rw [ih]
    simp
def Lens.under {σ₀ σ : Type} (c : Lens σ₀ σ T) (τ : Type) : Lens (τ × σ₀) (τ × σ) T :=
  ⟨fun s l => (s.1, c.inj s.2 l), fun s => ((s.1, (c.proj s.2).1), (c.proj s.2).2),
    fun s l => by simp [c.proj_inj], fun s => by simp [c.inj_proj]⟩
def innerCount {Z₀ σ₀ : Type} {V₀ : Z₀ → Type} (hC : CountHost Q' R' σ₀) (g₀ : (z : Z₀) → V₀ z) : CountHost (Q' ⊕ Z₀) (Two R' V₀) σ₀
  | .inl y, t => hC y t
  | .inr z, t => .pure (g₀ z, t, 0)
theorem fairGame_comp [Fintype T] [Nonempty T] (U : Layer I R α I' R' α') {M₀ M : Game I' R' α'} {g₀ : (z : M₀.Z) → M₀.V z}
    {g : (z : M.Z) → M.V z} {c : Lens M₀.σ M.σ T} (h : FairGame T M₀ M g₀ g c) (gU : (z : U.Z) → U.V z) :
    FairGame T (U.comp M₀) (U.comp M) (both gU g₀) (both gU g) (c.under U.σ) := by
  obtain ⟨hC, hmap, hfair⟩ := h
  have fair' : Fair T (fun y t l => (innerDist M gU g y (c.inj t l)).map fun r => (r.1, c.proj r.2)) (innerCount hC gU) := by
    intro y t n
    rcases y with y | z
    · exact hfair y t n
    · simp only [innerDist, innerCount, PMF.pure_map, c.proj_inj, PMF.pure_bind, Nat.sub_zero]
      rfl
  have drop' : ∀ y t, (innerCount hC gU y t).map (fun r => (r.1, r.2.1)) = innerDist M₀ gU g₀ y t := by
    intro y t
    rcases y with y | z
    · exact hmap y t
    · simp [innerCount, innerDist, PMF.pure_map]
  refine ⟨fun x s => (distC (innerCount hC gU) (U.host x s.1) s.2).map fun r => (r.1.1, (r.1.2, r.2.1), r.2.2), ?_, ?_⟩
  · intro x s
    rw [PMF.map_comp]
    show _ = fixed (ans1 (both gU g₀)) ((U.comp M₀).host x (s.1, s.2))
    rw [comp_fixed, ← distC_drop drop' (U.host x s.1) s.2, PMF.map_comp]
    rfl
  · intro x s n
    show (unifList T n).bind (fun l => (fixed (ans1 (both gU g)) ((U.comp M).host x (s.1, c.inj s.2 l))).map _) = _
    simp only [comp_fixed]
    have e : ∀ l, ((lawWith (innerDist M gU g) (U.host x s.1) (c.inj s.2 l)).map (fun r => (r.1.1, r.1.2, r.2))).map
        (fun r => (r.1, (c.under U.σ).proj r.2)) =
        (distF (fun y t l => (innerDist M gU g y (c.inj t l)).map fun r => (r.1, c.proj r.2)) (U.host x s.1) s.2 l).map
          (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) := by
      intro l
      have := distWith_lens c (innerDist M gU g) (U.host x s.1) (c.inj s.2 l)
      rw [c.proj_inj] at this
      rw [PMF.map_comp, ← this, PMF.map_comp]
      rfl
    refine (congrArg (PMF.bind (unifList T n)) (funext e)).trans ?_
    rw [← PMF.map_bind, fair_lift fair' (U.host x s.1) s.2 n, PMF.map_bind, map_bind_eq]
    refine congrArg _ (funext fun r => ?_)
    rw [PMF.map_comp]
    rfl
theorem fairGame_mean [Fintype T] [Nonempty T] {M₀ M : Game I' R' α'} {g₀ : (z : M₀.Z) → M₀.V z} {g : (z : M.Z) → M.V z}
    {c : Lens M₀.σ M.σ T} (h : FairGame T M₀ M g₀ g c) (y : Q') (t : M₀.σ) (n : ℕ) :
    (unifList T n).bind (fun l => (fixed (ans1 g) (M.host y (c.inj t l))).map fun r => (r.1, (c.proj r.2).1)) =
      fixed (ans1 g₀) (M₀.host y t) := by
  obtain ⟨hC, hmap, hfair⟩ := h
  rw [← hmap y t]
  refine Eq.trans (congrArg (PMF.bind (unifList T n)) (funext fun l => (PMF.map_comp
    (fun (r : R' y × M.σ) => (r.1, c.proj r.2)) _ (fun (r : R' y × M₀.σ × List T) => (r.1, r.2.1))).symm)) ?_
  refine ((PMF.map_bind _ _ _).symm).trans ?_
  refine (congrArg (PMF.map _) (hfair y t n)).trans ?_
  rw [PMF.map_bind, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  rw [PMF.map_comp]
  exact PMF.map_const (unifList T (n - r.2.2)) (r.1, r.2.1)
theorem unif_bind_ofFn [Fintype T] [Nonempty T] {γ : Type} (n : ℕ) (F : List T → PMF γ) :
    (PMF.uniformOfFintype (Fin n → T)).bind (fun u => F (List.ofFn u)) = (unifList T n).bind F :=
  (map_bind_eq _ _ F).symm
end Refine.MoulinMajorityFull
