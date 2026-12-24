import Common.OracleGames.Proof.WholeTop
import Refine.MoulinHelped.Core.Proof.Encode.Math
import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Fips.BitsMath
import Refine.MoulinHelped.Core.Proof.Stream.Kept
import MoulinHelped.Proof.Packed.Base
/-! # A game fed from a list of uniform values keeps its distribution

popFeed changes a program so that each uniform draw of one type takes the next value of a list. A game whose state holds
such a list, filled with uniform values, has the distribution of the plain game, and each layer above it keeps that. -/
noncomputable section
namespace Refine.Helped.Fed
open Classical Function Shared.Games Common
open Common (Layer Nothing Game)

section
variable {Q T α β σ : Type} {R : Q → Type}
/-- Uniform values of Fin (m + 1) → T are a uniform first value and uniform others. -/
theorem unif_succ (T : Type) [Fintype T] [Nonempty T] (m : ℕ) (q : (Fin (m + 1) → T) → PMF α) :
    (PMF.uniformOfFintype (Fin (m + 1) → T)).bind q =
      (PMF.uniformOfFintype T).bind fun x => (PMF.uniformOfFintype (Fin m → T)).bind fun v => q (Fin.cons x v) := by
  ext a
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => T).sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.card_fun, Fintype.card_fin, pow_succ', Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero)) (Or.inl (by simp)), mul_assoc]
  rfl

/-- Each uniform draw of type T takes the next value of the list, and once the list is empty it is drawn from its distribution. The
result comes with the values that are left. -/
def popFeed (T : Type) [Fintype T] [Nonempty T] : Prog Q R α → List T → Prog Q R (α × List T)
  | .ret a, l => .ret (a, l)
  | .ask x k, l => .ask x fun r => popFeed T (k r) l
  | .draw (β := γ) p k, l => if h : ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T) then (match l with
      | x :: l' => popFeed T (k (cast h.choose.symm x)) l'
      | [] => .draw p fun b => popFeed T (k b) [])
    else .draw p fun b => popFeed T (k b) l

variable [Fintype T] [Nonempty T]
/-- n uniform values of T, as a list. -/
def unifList (T : Type) [Fintype T] [Nonempty T] (n : ℕ) : PMF (List T) := (PMF.uniformOfFintype (Fin n → T)).map List.ofFn
theorem unifList_zero : unifList T 0 = PMF.pure [] := by
  have e : (List.ofFn : (Fin 0 → T) → List T) = Function.const _ [] := funext fun v => by simp
  rw [unifList, e, PMF.map_const]
theorem unifList_succ (n : ℕ) :
    unifList T (n + 1) = (PMF.uniformOfFintype T).bind fun x => (unifList T n).map (x :: ·) := by
  unfold unifList
  rw [PMF.map, unif_succ]
  refine congrArg _ (funext fun x => ?_)
  rw [PMF.map_comp, PMF.map]
  refine congrArg _ (funext fun v => ?_)
  simp [List.ofFn_succ, Function.comp_def]
theorem map_bind_eq {γ δ : Type} (p : PMF β) (f : β → γ) (h : γ → PMF δ) : (p.map f).bind h = p.bind (h ∘ f) := by
  rw [← PMF.bind_pure_comp, PMF.bind_bind]
  simp [PMF.pure_bind, Function.comp_def]

/-! ## Fed hosts -/
/-- A host fed from a list: a call's distribution, with the values left. -/
abbrev FedHost (Q : Type) (R : Q → Type) (σ T : Type) := (x : Q) → σ → List T → PMF (R x × σ × List T)
/-- A counted host: a call's distribution, with the count of values that it took. -/
abbrev CountHost (Q : Type) (R : Q → Type) (σ : Type) := (x : Q) → σ → PMF (R x × σ × ℕ)
/-- The fed host on n uniform values is the counted host followed by a uniform rest. -/
def Fair (T : Type) [Fintype T] [Nonempty T] (hF : FedHost Q R σ T) (hC : CountHost Q R σ) : Prop :=
  ∀ x s n, (unifList T n).bind (hF x s) = (hC x s).bind fun r => (unifList T (n - r.2.2)).map fun w => (r.1, r.2.1, w)
/-- A program's distribution over a fed host. -/
def distF (hF : FedHost Q R σ T) : Prog Q R α → σ → List T → PMF (α × σ × List T)
  | .ret a, s, l => .pure (a, s, l)
  | .draw p k, s, l => p.bind fun b => distF hF (k b) s l
  | .ask x k, s, l => (hF x s l).bind fun r => distF hF (k r.1) r.2.1 r.2.2
/-- A program's distribution over a counted host, with the count of values taken in all. -/
def distC (hC : CountHost Q R σ) : Prog Q R α → σ → PMF (α × σ × ℕ)
  | .ret a, s => .pure (a, s, 0)
  | .draw p k, s => p.bind fun b => distC hC (k b) s
  | .ask x k, s => (hC x s).bind fun r => (distC hC (k r.1) r.2.1).map fun y => (y.1, y.2.1, r.2.2 + y.2.2)
/-- A program over a fair host is fair. -/
theorem fair_lift {hF : FedHost Q R σ T} {hC : CountHost Q R σ} (h : Fair T hF hC) (p : Prog Q R α) :
    ∀ s n, (unifList T n).bind (distF hF p s) =
      (distC hC p s).bind fun r => (unifList T (n - r.2.2)).map fun w => (r.1, r.2.1, w) := by
  induction p with
  | ret a => intro s n; rw [distC, PMF.pure_bind, Nat.sub_zero]; rfl
  | draw p k ih =>
    intro s n
    simp only [distF, distC]
    rw [PMF.bind_comm, PMF.bind_bind]
    exact congrArg p.bind (funext fun b => ih b s n)
  | ask x k ih =>
    intro s n
    simp only [distF, distC]
    rw [← PMF.bind_bind (unifList T n) (hF x s), h x s n, PMF.bind_bind, PMF.bind_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [map_bind_eq, map_bind_eq]
    refine (ih r.1 r.2.1 (n - r.2.2)).trans (congrArg _ (funext fun y => ?_))
    simp only [Function.comp_def, Nat.sub_sub]

/-! ## The base: popFeed -/
/-- A program's distribution over a host of distributions, where each uniform draw of type T counts one. -/
def distCount (T : Type) [Fintype T] [Nonempty T] (h0 : (x : Q) → σ → PMF (R x × σ)) : Prog Q R α → σ → PMF (α × σ × ℕ)
  | .ret a, s => .pure (a, s, 0)
  | .ask x k, s => (h0 x s).bind fun r => distCount T h0 (k r.1) r.2
  | .draw (β := γ) p k, s => p.bind fun b => (distCount T h0 (k b) s).map fun y =>
      (y.1, y.2.1, (if ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T) then 1 else 0) + y.2.2)
theorem popFeed_pop {γ : Type} {p : PMF γ} {k : γ → Prog Q R α} (h : ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T)) (x : T)
    (l : List T) : popFeed T (.draw p k) (x :: l) = popFeed T (k (cast h.choose.symm x)) l := by rw [popFeed, dif_pos h]
theorem popFeed_empty {γ : Type} {p : PMF γ} {k : γ → Prog Q R α} (h : ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T)) :
    popFeed T (.draw p k) [] = .draw p fun b => popFeed T (k b) [] := by rw [popFeed, dif_pos h]
theorem popFeed_plain {γ : Type} {p : PMF γ} {k : γ → Prog Q R α} (h : ¬ ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T))
    (l : List T) : popFeed T (.draw p k) l = .draw p fun b => popFeed T (k b) l := by rw [popFeed, dif_neg h]
theorem distCount_draw {γ : Type} (h0 : (x : Q) → σ → PMF (R x × σ)) {p : PMF γ} {k : γ → Prog Q R α} (s : σ) (c : ℕ)
    (h : (if ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T) then 1 else 0) = c) :
    distCount T h0 (.draw p k) s = p.bind fun b => (distCount T h0 (k b) s).map fun y => (y.1, y.2.1, c + y.2.2) := by
  simp only [distCount, h]
/-- popFeed's program, fed from uniform values, is fair beside any host of distributions. -/
theorem fair_popFeed (h0 : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) : ∀ s n,
    (unifList T n).bind (fun l => (lawWith h0 (popFeed T p l) s).map fun r => (r.1.1, r.2, r.1.2)) =
      (distCount T h0 p s).bind fun r => (unifList T (n - r.2.2)).map fun w => (r.1, r.2.1, w) := by
  induction p with
  | ret a => intro s n; simp only [popFeed, lawWith, distCount, PMF.pure_bind, PMF.pure_map, Nat.sub_zero]; rfl
  | ask x k ih =>
    intro s n
    simp only [popFeed, lawWith, distCount, PMF.map_bind]
    rw [PMF.bind_comm, PMF.bind_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2 n)
  | @draw γ p k ih =>
    intro s n
    by_cases hγ : ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T)
    · rw [distCount_draw h0 s 1 (if_pos hγ)]
      obtain ⟨e, he⟩ := id hγ
      subst e
      cases eq_of_heq he
      cases n with
      | zero =>
        rw [unifList_zero, PMF.pure_bind, popFeed_empty hγ]
        show (PMF.map _ (PMF.bind _ fun b => lawWith h0 (popFeed γ (k b) []) s)) = _
        rw [PMF.map_bind, PMF.bind_bind]
        refine congrArg _ (funext fun b => ?_)
        have := ih b s 0
        rw [unifList_zero, PMF.pure_bind] at this
        rw [this, map_bind_eq]
        simp [Function.comp_def]
      | succ m =>
        rw [unifList_succ, PMF.bind_bind, PMF.bind_bind]
        refine congrArg _ (funext fun b => ?_)
        rw [map_bind_eq, map_bind_eq]
        simp only [Function.comp_def, popFeed_pop hγ, cast_eq]
        rw [ih b s m]
        congr 1
        funext r
        congr 2
        omega
    · rw [distCount_draw h0 s 0 (if_neg hγ)]
      simp only [popFeed_plain hγ, lawWith, PMF.map_bind, zero_add]
      rw [PMF.bind_comm, PMF.bind_bind]
      refine congrArg _ (funext fun b => ?_)
      rw [ih b s n, map_bind_eq]
      rfl
end

section
variable {Q T α σ : Type} {R : Q → Type}
theorem distWith_fmap {γ : Type} (h0 : (x : Q) → σ → PMF (R x × σ)) (f : α → γ) (p : Prog Q R α) :
    ∀ s, lawWith h0 (f <$> p) s = (lawWith h0 p s).map fun (r : α × σ) => (f r.1, r.2) := by
  induction p with
  | ret a => intro s; simp [lawWith, PMF.pure_map]; rfl
  | draw p k ih => intro s; simp only [lawWith, PMF.map_bind]; exact congrArg p.bind (funext fun b => ih b s)
  | ask x k ih => intro s; simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun (r : R x × σ) => ih r.1 r.2)
theorem distCount_drop [Fintype T] [Nonempty T] (h0 : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) :
    ∀ s, (distCount T h0 p s).map (fun r => (r.1, r.2.1)) = lawWith h0 p s := by
  induction p with
  | ret a => intro s; simp [distCount, lawWith, PMF.pure_map]
  | ask x k ih => intro s; simp only [distCount, lawWith, PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
  | draw p k ih =>
    intro s
    simp only [distCount, lawWith, PMF.map_bind, PMF.map_comp]
    exact congrArg p.bind (funext fun b => (congrArg (PMF.map · _) rfl).trans (ih b s))

end

variable {I Q α I' Q' α' T β : Type} {R : Q → Type} {R' : Q' → Type}
/-- Answers to a game's program, from its own oracles. -/
def ans1 {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : (z : Empty ⊕ Z) → Two Nothing V z
  | .inl e => e.elim
  | .inr z => g z
/-- The oracles of a layer above a game, from the layer's and the game's. -/
def pairT {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) (g' : (z : Z') → V' z) : (z : Z ⊕ Z') → Two V V' z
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
    (p : Prog (Empty ⊕ Z) (Two Nothing V) β) : fixed (ans1 (pairT g₀ g)) (right (V₀ := V₀) p) = fixed (ans1 g) p := by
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
/-- The distributions of a game's steps, and of the layer's own oracles, as answers to the layer's calls. -/
def innerDist (M : Game I' R' α') {Z₀ : Type} {V₀ : Z₀ → Type} (g₀ : (z : Z₀) → V₀ z) (g : (z : M.Z) → M.V z) :
    (y : Q' ⊕ Z₀) → M.σ → PMF (Two R' V₀ y × M.σ)
  | .inl y, t => fixed (ans1 g) (M.host y t)
  | .inr z, t => .pure (g₀ z, t)
/-- At fixed oracles, a step of a layer above a game is the layer's program over the game's steps. -/
theorem comp_fixed (U : Layer I R α I' R' α') (M : Game I' R' α') (gU : (z : U.Z) → U.V z) (g : (z : M.Z) → M.V z)
    (x : Q) (sU : U.σ) (sM : M.σ) :
    fixed (ans1 (pairT gU g)) ((U.comp M).host x (sU, sM)) =
      (lawWith (innerDist M gU g) (U.host x sU) sM).map fun r => (r.1.1, r.1.2, r.2) := by
  show fixed _ ((fun r => (r.1.1, r.1.2, r.2)) <$> (U.host x sU).serve (M.inner U.V) sM) = _
  rw [fixed_fmap, fixed_serve]
  congr 2
  funext y t
  rcases y with y | z
  · exact fixed_right gU g (M.host y t)
  · rfl

/-! ## Fed games -/
/-- Where a list sits in a state: inj puts it in, and proj takes it out. -/
structure Lens (σ₀ σ T : Type) where
  (inj : σ₀ → List T → σ) (proj : σ → σ₀ × List T)
  (proj_inj : ∀ s l, proj (inj s l) = (s, l)) (inj_proj : ∀ s, inj (proj s).1 (proj s).2 = s)
/-- The fed game M, read through the lens, is the plain game M₀ with a counted step, followed by a uniform rest. -/
def FairGame (T : Type) [Fintype T] [Nonempty T] (M₀ M : Game I' R' α') (g₀ : (z : M₀.Z) → M₀.V z) (g : (z : M.Z) → M.V z)
    (c : Lens M₀.σ M.σ T) : Prop :=
  ∃ hC : CountHost Q' R' M₀.σ, (∀ y t, (hC y t).map (fun r => (r.1, r.2.1)) = fixed (ans1 g₀) (M₀.host y t)) ∧
    Fair T (fun y t l => (fixed (ans1 g) (M.host y (c.inj t l))).map fun r => (r.1, c.proj r.2)) hC
/-- A counted distribution gives the plain distribution. -/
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
/-- A program over a host whose state holds a list, read through the lens, is its distribution over the fed host. -/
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
/-- The lens of a game's state, under a layer's state. -/
def Lens.under {σ₀ σ : Type} (c : Lens σ₀ σ T) (τ : Type) : Lens (τ × σ₀) (τ × σ) T :=
  ⟨fun s l => (s.1, c.inj s.2 l), fun s => ((s.1, (c.proj s.2).1), (c.proj s.2).2),
    fun s l => by simp [c.proj_inj], fun s => by simp [c.inj_proj]⟩
/-- The counted answers to a layer's calls: the game's counted steps, and the layer's own oracles, which take no value. -/
def innerCount {Z₀ σ₀ : Type} {V₀ : Z₀ → Type} (hC : CountHost Q' R' σ₀) (g₀ : (z : Z₀) → V₀ z) : CountHost (Q' ⊕ Z₀) (Two R' V₀) σ₀
  | .inl y, t => hC y t
  | .inr z, t => .pure (g₀ z, t, 0)
/-- A layer above a fairly fed game is fairly fed. -/
theorem fairGame_comp [Fintype T] [Nonempty T] (U : Layer I R α I' R' α') {M₀ M : Game I' R' α'} {g₀ : (z : M₀.Z) → M₀.V z}
    {g : (z : M.Z) → M.V z} {c : Lens M₀.σ M.σ T} (h : FairGame T M₀ M g₀ g c) (gU : (z : U.Z) → U.V z) :
    FairGame T (U.comp M₀) (U.comp M) (pairT gU g₀) (pairT gU g) (c.under U.σ) := by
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
    show _ = fixed (ans1 (pairT gU g₀)) ((U.comp M₀).host x (s.1, s.2))
    rw [comp_fixed, ← distC_drop drop' (U.host x s.1) s.2, PMF.map_comp]
    rfl
  · intro x s n
    show (unifList T n).bind (fun l => (fixed (ans1 (pairT gU g)) ((U.comp M).host x (s.1, c.inj s.2 l))).map _) = _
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
/-- A fairly fed game, on n uniform values with the rest of the list dropped, has the plain game's distribution. -/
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
end Refine.Helped.Fed
