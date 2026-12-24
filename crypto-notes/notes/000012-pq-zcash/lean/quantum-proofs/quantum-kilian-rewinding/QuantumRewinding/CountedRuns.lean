import QuantumRewinding.FillCallCounts
import QuantumRewinding.EffectIndependence
/-! Circuits that reach a parameter (the prover and the hash) only through gates, with a count of their uses, and the counts for Dephase and Test. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding
open Classical

variable {E F G H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- 1 ⊕ A. -/
def side (A : F →ₗ[ℂ] G) : Pr H F →ₗ[ℂ] Pr H G where
  toFun x := pr x.fst (A x.snd)
  map_add' x y := by rw [pr_add, ← map_add]; rfl
  map_smul' c x := by rw [RingHom.id_apply, pr_smul, ← map_smul]; rfl

/-- The gates through which a circuit reaches the parameter u : P.  Gate o acts on a register I o and the space E. -/
structure Gates (P E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  O : Type
  I : O → Type
  [fin : ∀ o, Fintype (I o)]
  W : ∀ o, P → Reg (I o) E →ₗ[ℂ] Reg (I o) E
attribute [instance] Gates.fin

variable {P : Type} (𝒲 : Gates P E)
/-- A u is the Kraus operator of one circuit, the same for every u, with at most n uses of the gates, each
possibly inverted or controlled.  Operators that do not depend on u are free. -/
inductive Runs : ℕ → ∀ {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y], (P → X →ₗ[ℂ] Y) → Prop
  | free {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y] (A : X →ₗ[ℂ] Y) :
      (∀ x, ‖A x‖ ^ 2 ≤ ‖x‖ ^ 2) → Runs 0 fun _ => A
  | call (o : 𝒲.O) : Runs 1 (𝒲.W o)
  | adj {n : ℕ} {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y] {A : P → X →ₗ[ℂ] Y} :
      Runs n A → Runs n fun u => (A u)†
  | comp {m n : ℕ} {X Y Z : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
      [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z] {A : P → X →ₗ[ℂ] Y} {B : P → Y →ₗ[ℂ] Z} :
      Runs m A → Runs n B → Runs (m + n) fun u => B u ∘ₗ A u
  | amp {n : ℕ} {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y] {A : P → X →ₗ[ℂ] Y} (ι : Type) [Fintype ι] :
      Runs n A → Runs n fun u => (amp (A u) : Reg ι X →ₗ[ℂ] Reg ι Y)
  | ctl {n : ℕ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X] {A : P → X →ₗ[ℂ] X}
      {ι : Type} [Fintype ι] (c : ι → Prop) : Runs n A → Runs n fun u => blk fun i => if c i then A u else 1
  | side {n : ℕ} {X Y : Type} (Z : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
      [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z] {A : P → X →ₗ[ℂ] Y} :
      Runs n A → Runs n fun u => (side (A u) : Pr Z X →ₗ[ℂ] Pr Z Y)
  | more {m n : ℕ} {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y] {A : P → X →ₗ[ℂ] Y} :
      m ≤ n → Runs m A → Runs n A
/-- p and q give the same outcomes and states, histories of weight zero apart. -/
def Prog.Same {α : Type} (p q : Prog F G α) : Prop := ∀ f : α → G → ℝ, (∀ a, f a 0 = 0) → ∀ ψ, p.ex f ψ = q.ex f ψ
/-- A program with at most n uses of the gates in every execution: measurements, chosen by earlier outcomes. -/
inductive PRuns : ℕ → ∀ {X Y α : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y], (P → Prog X Y α) → Prop
  | meas {n : ℕ} {X Y α ι : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y] [Fintype ι] (o : ι → α)
      {K : P → ι → X →ₗ[ℂ] Y} : Runs 𝒲 n (fun u => col (K u)) → PRuns n fun u => Prog.meas o (K u)
  | bind {m n : ℕ} {X Y Z α β : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
      [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
      {p : P → Prog X Y α} {q : P → α → Prog Y Z β} :
      PRuns m p → (∀ a, PRuns n fun u => q u a) → PRuns (m + n) fun u => (p u).bind (q u)
  | same {m n : ℕ} {X Y α : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y] {p q : P → Prog X Y α} :
      m ≤ n → PRuns m p → (∀ u, (q u).Same (p u)) → PRuns n q
/-- A game with at most n uses of the gates in its two stages.  The digest and the measured register are functions
of the outcomes alone, and the second stage accepts on the Kraus operator A. -/
def GRuns {Str Dg : Type} (n : ℕ) (g : P → Game F G Str Dg) : Prop :=
  ∃ (β : Type) (p : P → Prog F G β) (dig : β → Dg) (B : β → Str → G →ₗ[ℂ] G) (T : P → β → G →ₗ[ℂ] G) (a b : ℕ),
    a + b ≤ n ∧ PRuns 𝒲 a p ∧
    (∀ x, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
      (A : P → G →ₗ[ℂ] H), Runs 𝒲 b A ∧ ∀ u, T u x = (A u)† ∘ₗ A u) ∧
    ∀ u, (g u).Same ((p u).bind fun x => Prog.one ⟨dig x, B x, T u x⟩ 1)

variable {𝒲}
/-- A circuit with no use of the gates does not depend on u. -/
theorem Runs.zero {n} {A : P → F →ₗ[ℂ] G} (h : Runs 𝒲 n A) (e : n = 0) (u v : P) : A u = A v := by
  induction h with
  | free => rfl
  | call => cases e
  | adj _ ih | amp _ _ ih | ctl _ _ ih | side _ _ ih => simp only [ih e]
  | comp _ _ a b => simp only [a (by omega), b (by omega)]
  | more _ _ ih => exact ih (by omega)
theorem PRuns.zero {n α} {p : P → Prog F G α} (h : PRuns 𝒲 n p) (e : n = 0) (u v : P) : (p u).Same (p v) := by
  induction h with
  | meas o k =>
    intro f _ ψ
    exact sum_congr rfl fun i _ => congrArg (f _) (congrArg (fun A => A ψ i) (k.zero e u v))
  | bind _ _ a b =>
    intro f f0 ψ
    simp only [Prog.ex_bind, fun x => b x (by omega) f f0]
    exact a (by omega) _ (fun x => by simp [Prog.ex, f0]) ψ
  | same _ _ s ih => exact fun f f0 ψ => (s u f f0 ψ).trans ((ih (by omega) f f0 ψ).trans (s v f f0 ψ).symm)

theorem Runs.of {n m} {A B : P → F →ₗ[ℂ] G} (h : Runs 𝒲 n A) (e : ∀ u, B u = A u) (k : n ≤ m := by omega) : Runs 𝒲 m B :=
  (funext e : B = A) ▸ h.more k
theorem Runs.pre {n} {A : P → F →ₗ[ℂ] G} (h : Runs 𝒲 n A) (B : H →ₗ[ℂ] F) (b : ∀ x, ‖B x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    Runs 𝒲 n fun u => A u ∘ₗ B := ((Runs.free B b).comp h).more (by omega)
theorem Runs.post {n} {A : P → F →ₗ[ℂ] G} (h : Runs 𝒲 n A) (B : G →ₗ[ℂ] H) (b : ∀ x, ‖B x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    Runs 𝒲 n fun u => B ∘ₗ A u := h.comp (Runs.free B b)
theorem PRuns.more {m n α} {p : P → Prog F G α} (h : PRuns 𝒲 m p) (k : m ≤ n) : PRuns 𝒲 n p :=
  h.same k fun _ _ _ _ => rfl
theorem PRuns.one {n α} (a : α) {A : P → F →ₗ[ℂ] G} (h : Runs 𝒲 n A) : PRuns 𝒲 n fun u => Prog.one a (A u) :=
  PRuns.meas (ι := Unit) (fun _ => a) (K := fun u _ => A u)
    ((h.post (col fun _ : Unit => 1) fun x => by simp [col_norm]).of fun _ => rfl)
theorem PRuns.free {α ι} [Fintype ι] (o : ι → α) (K : ι → F →ₗ[ℂ] G) (h : ∀ x, ∑ i, ‖K i x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    PRuns 𝒲 0 fun _ => Prog.meas o K := PRuns.meas o (Runs.free _ fun x => (col_norm K x).trans_le (h x))
theorem PRuns.after' {m n α} {Str Dg : Type} {p : P → Prog H F α} {g : P → α → Game F G Str Dg} (h : PRuns 𝒲 m p)
    {a b : ℕ} (k : ∀ x, ∃ (β : Type) (p : P → Prog F G β) (dig : β → Dg) (B : β → Str → G →ₗ[ℂ] G) (T : P → β → G →ₗ[ℂ] G),
    PRuns 𝒲 a p ∧ (∀ x, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
      (A : P → G →ₗ[ℂ] H), Runs 𝒲 b A ∧ ∀ u, T u x = (A u)† ∘ₗ A u) ∧
    ∀ u, (g u x).Same ((p u).bind fun x => Prog.one ⟨dig x, B x, T u x⟩ 1)) (e : m + a + b ≤ n) :
    GRuns 𝒲 n fun u => (p u).bind (g u) := by
  choose β q dig B T a1 a2 a3 using k
  refine ⟨Σ x, β x, fun u => (p u).bind fun x => (q x u).bind fun y => Prog.one ⟨x, y⟩ 1, fun z => dig z.1 z.2,
    fun z => B z.1 z.2, fun u z => T z.1 u z.2, _, b, e, h.bind fun x => (a1 x).bind fun y =>
      PRuns.one _ (Runs.free 1 fun _ => le_rfl), fun z => a2 z.1 z.2, fun u f f0 ψ => ?_⟩
  simp only [Prog.ex_bind, Prog.ex_one, fun x => a3 x u f f0, Module.End.one_apply]

theorem cmp_apply {ι : Type} [Fintype ι] (i : ι) (ξ : Reg ι F) : cmp i ξ = ξ i := rfl
theorem side_ap (A : F →ₗ[ℂ] G) (x : Pr H F) : side A x = pr x.fst (A x.snd) := rfl
theorem adj_side (A : F →ₗ[ℂ] G) : (side A : Pr H F →ₗ[ℂ] _)† = side A† := by
  symm; rw [eq_adjoint_iff]; intro x y
  rw [side_ap, pr_inner, adjoint_inner_left]; rfl
/-- x ↦ (A x, B x). -/
def pair (A : F →ₗ[ℂ] H) (B : F →ₗ[ℂ] G) : F →ₗ[ℂ] Pr H G where
  toFun x := pr (A x) (B x)
  map_add' x y := by rw [pr_add, map_add, map_add]
  map_smul' c x := by rw [RingHom.id_apply, pr_smul, map_smul, map_smul]
theorem pair_ap (A : F →ₗ[ℂ] H) (B : F →ₗ[ℂ] G) (x : F) : pair A B x = pr (A x) (B x) := rfl
theorem adj_pair (A : F →ₗ[ℂ] H) (B : F →ₗ[ℂ] G) (y : Pr H G) : (pair A B)† y = A† y.fst + B† y.snd :=
  ext_inner_left ℂ fun x => by rw [adjoint_inner_right, pair_ap, pr_inner, inner_add_right, adjoint_inner_right,
    adjoint_inner_right]
theorem iso_norm {a : F →ₗ[ℂ] G} (h : a† ∘ₗ a = 1) (x : F) : ‖a x‖ ^ 2 = ‖x‖ ^ 2 := by rw [← ev_gram', h, ev_one]
theorem pr_ext {x y : Pr F G} (a : x.fst = y.fst) (b : x.snd = y.snd) : x = y :=
  (WithLp.ext_iff _).2 (Prod.ext a b)

variable (𝒲) in
/-- An isometry that costs one use, and the reflection about its range two. -/
structure Iso (α : P → F →ₗ[ℂ] G) : Prop where
  iso : ∀ u, (α u)† ∘ₗ α u = 1
  one : Runs 𝒲 1 α
  two : Runs 𝒲 2 fun u => 2 * (α u ∘ₗ (α u)†) - 1
theorem Iso.ap {α : P → F →ₗ[ℂ] G} (h : Iso 𝒲 α) (u x) : (α u)† (α u x) = x := LinearMap.congr_fun (h.iso u) x
theorem Iso.gate (o : 𝒲.O) (hW : ∀ u, Uni (𝒲.W o u)) {a : F →ₗ[ℂ] Reg (𝒲.I o) E} (ha : a† ∘ₗ a = 1) :
    Iso 𝒲 fun u => 𝒲.W o u ∘ₗ a := by
  have r := (Uni.refl (piso_of ha rfl).tgt).neg
  refine ⟨fun u => ?_, (Runs.call o).pre a fun x => (iso_norm ha x).le,
    (((Runs.call o).adj.post _ fun x => (r.norm x).le).comp (Runs.call o)).of fun u => ?_⟩
  · rw [adjoint_comp, comp_assoc, ← comp_assoc a, show _ ∘ₗ _ = _ from (hW u).left]; exact ha
  · ext1 x
    have := LinearMap.congr_fun (hW u).right x
    simp only [adjoint_comp, two_mul, neg_sub, LinearMap.sub_apply, LinearMap.add_apply, comp_apply, map_sub, map_add,
      Module.End.one_apply, Module.End.mul_apply] at this ⊢
    rw [this]
theorem Iso.amp {α : P → F →ₗ[ℂ] G} (h : Iso 𝒲 α) (ι : Type) [Fintype ι] :
    Iso 𝒲 fun u => (amp (α u) : Reg ι F →ₗ[ℂ] Reg ι G) :=
  ⟨fun u => by rw [adj_amp]; ext1 x; ext1 i; exact h.ap u _, h.one.amp ι,
    (h.two.amp ι).of fun u => by rw [adj_amp, two_mul, two_mul]; rfl⟩
theorem Iso.side {α : P → F →ₗ[ℂ] G} (h : Iso 𝒲 α) : Iso 𝒲 fun u => (side (α u) : Pr H F →ₗ[ℂ] Pr H G) :=
  ⟨fun u => by rw [adj_side]; ext1 x; exact pr_ext rfl (h.ap u _), h.one.side H,
    (h.two.side H).of fun u => by
      rw [adj_side, two_mul, two_mul]; ext1 x; exact pr_ext (add_sub_cancel_right _ _) rfl⟩
theorem Iso.post {α : P → F →ₗ[ℂ] G} (h : Iso 𝒲 α) {a : G →ₗ[ℂ] H} (ha : a† ∘ₗ a = 1) : Iso 𝒲 fun u => a ∘ₗ α u := by
  have q := (piso_of ha rfl).tgt
  have n : ∀ x, ‖(1 - a ∘ₗ a†) x‖ ^ 2 + ‖a† x‖ ^ 2 = ‖x‖ ^ 2 := fun x => by
    rw [← q.pyth x, comp_apply, iso_norm ha, add_comm]
  refine ⟨fun u => ?_, h.one.post a fun x => (iso_norm ha x).le,
    ((((h.two.side H).pre (pair (1 - a ∘ₗ a†) a†) fun x => ((pr_norm _ _).trans (n x)).le).comp
      (Runs.free (pair (-(1 - a ∘ₗ a†)) a†) fun x => ((pr_norm _ _).trans ?_).le).adj)).of fun u => ?_⟩
  · rw [adjoint_comp, comp_assoc, ← comp_assoc (α u), ha]; exact h.iso u
  · rw [LinearMap.neg_apply, norm_neg, n]
  · ext1 x
    have := q.compl.ap x
    simp only [comp_apply, adj_pair, side_ap, pair_ap, pr_fst, pr_snd, map_neg, sym_adj q.compl.sym, adjoint_adjoint,
      LinearMap.neg_apply, this]
    simp only [adjoint_comp, two_mul, LinearMap.sub_apply, LinearMap.add_apply, comp_apply, map_sub, map_add,
      Module.End.one_apply]
    abel
theorem Runs.pows {c} {R : P → F →ₗ[ℂ] F} (h : Runs 𝒲 c R) (n : ℕ) :
    Runs 𝒲 ((n - 1) * c) fun u => blk fun j : Fin n => R u ^ j.1 := by
  have : ∀ m, Runs 𝒲 (m * c) fun u => blk fun j : Fin n => R u ^ min j.1 m := fun m => by
    induction m with
    | zero => exact (Runs.free 1 fun _ => le_rfl).of fun u => by simp [blk_one]
    | succ m ih =>
      refine (ih.comp (h.ctl fun j : Fin n => m < j.1)).of (fun u => ?_) (by rw [Nat.succ_mul])
      refine (congrArg blk (funext fun j => ?_)).trans (blk_mul _ _).symm
      split_ifs with c
      · rw [min_eq_right c.le, min_eq_right c, pow_succ']
      · rw [min_eq_left (by omega), min_eq_left (by omega), one_mul]
  exact (this (n - 1)).of fun u => congrArg blk (funext fun j => by rw [min_eq_left (by have := j.2; omega)])
theorem Iso.rot {α : P → F →ₗ[ℂ] G} (h : Iso 𝒲 α) {d} {Y : P → G →ₗ[ℂ] G} (k : Runs 𝒲 d fun u => 1 - 2 * Y u) :
    Runs 𝒲 (d + 2) fun u => Rot (α u) (Y u) := k.comp h.two
theorem weights {ι : Type} [Fintype ι] (c : ι → ℝ) (h : ∑ i, c i ^ 2 ≤ 1) (x : F) :
    ‖col (fun i => (c i : ℂ) • (1 : F →ₗ[ℂ] F)) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  simp only [col_norm, LinearMap.smul_apply, nsmul, Module.End.one_apply, ← sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) h
theorem fourier {n : ℕ} (hn : 2 ≤ n) (ξ : Reg (Fin n) F) :
    ‖col (fun g : Fin n => row fun j : Fin n => ((((√n)⁻¹ : ℝ) : ℂ) * (root n ^ g.1) ^ j.1) • (1 : F →ₗ[ℂ] F)) ξ‖ ^ 2
      ≤ ‖ξ‖ ^ 2 := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  let b := stdOrthonormalBasis ℂ F
  let a : _ → ℕ → ℂ := fun i j => if h : j < n then ⟪b i, ξ ⟨j, h⟩⟫_ℂ else 0
  rw [col_norm, reg_norm]
  simp only [← b.sum_sq_norm_inner_right]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin n)))]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  have := parseval (root_prim hn) (cis_norm _) (a i)
  simp only [sum_range, a, Fin.is_lt, dif_pos, Fin.eta] at this
  simp only [row_ap, LinearMap.smul_apply, Module.End.one_apply, inner_sum, inner_smul_right, mul_assoc, ← mul_sum,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_sq, mul_comm ((root n ^ _) ^ _), this]
  field_simp
theorem Iso.ret {α : P → F →ₗ[ℂ] G} (h : Iso 𝒲 α) {Y : G →ₗ[ℂ] G} (hY : Proj Y) (C : ℕ) :
    PRuns 𝒲 (2 * C + 1) fun u => ret (α u) Y C := by
  induction C with
  | zero => exact (PRuns.free _ _ fun x => by simp).more (by omega)
  | succ C ih =>
    have s : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt two_pos.le, one_div]
    have m : Runs 𝒲 2 fun u => col fun b : Bool => if b then α u ∘ₗ (α u)† else 1 - α u ∘ₗ (α u)† := by
      refine (((h.two.ctl fun b : Bool => b = true).pre _ (weights (fun _ => (√2)⁻¹) (by simp [s]))).post
        (col fun b : Bool => (((√2)⁻¹ : ℝ) : ℂ) • if b then cmp false + cmp true else cmp false - cmp true)
        fun x => ?_).of fun u => ?_
      · simp only [col_norm, reg_norm x, Fintype.sum_bool, LinearMap.smul_apply, nsmul, s, if_true, Bool.false_eq_true,
          if_false, LinearMap.add_apply, LinearMap.sub_apply, nadd, nsub]
        exact le_of_eq (by show _ = ‖cmp true x‖ ^ 2 + ‖cmp false x‖ ^ 2; ring)
      · have s' : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
          rw [← Complex.ofReal_mul, ← sq, s]; norm_num
        ext1 x; ext1 b
        cases b <;> simp only [col_ap, comp_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
          cmp_apply, blk_ap, if_true, if_false, Bool.false_eq_true, two_mul, Module.End.one_apply,
          map_smul]
        · linear_combination (norm := module) s' • ((-2 : ℂ) • (x - α u ((α u)† x)))
        · linear_combination (norm := module) s' • ((-2 : ℂ) • α u ((α u)† x))
    refine PRuns.same (by omega) ((PRuns.free (fun _ : Bool => ()) (fun b => if b then Y else 1 - Y)
      fun x => by simpa using (hY.pyth x).le).bind fun _ => (PRuns.meas (fun b : Bool => b) m).bind
        (q := fun u b => if b then Prog.one () (α u)† else QuantumRewinding.ret (α u) Y C) (n := 2 * C + 1) fun b => ?_) fun u f _ ψ => ?_
    · cases b
      exacts [ih, (PRuns.one () h.one.adj).more (by omega)]
    · simp [QuantumRewinding.ret, h.ap]
theorem Iso.dephase {α : P → F →ₗ[ℂ] G} (h : Iso 𝒲 α) {Y : G →ₗ[ℂ] G} (hY : Proj Y) {n : ℕ} (hn : 2 ≤ n) (C : ℕ) :
    PRuns 𝒲 (2 * n + 2 * C) fun u => dephase (α u) Y n C := by
  have r := (h.rot (Runs.free _ fun x => ((Uni.refl hY).norm x).le)).pows n
  refine ((PRuns.meas _ (((h.one.post _ (weights (fun j : Fin n => win n j) ?_)).comp r).post _ (fourier hn) |>.of
    (fun u => ?_) le_rfl)).bind fun e => (h.ret hY C).bind fun _ => PRuns.one e (Runs.free 1 fun _ => le_rfl)).more (m := _) ?_
  · rw [← sum_range fun j => win n j ^ 2, win_sq hn]
  · ext1 x; ext1 g
    simp only [winK, sum_range, col_ap, comp_apply, row_ap, blk_ap, LinearMap.smul_apply, LinearMap.sum_apply, smul_sum,
      smul_smul, map_smul, Module.End.one_apply]
    exact sum_congr rfl fun j _ => by congr 1; ring
  · exact le_refl _ |>.trans (by omega)
theorem Iso.test {α : P → F →ₗ[ℂ] G} (h : Iso 𝒲 α) {Y : P → G →ₗ[ℂ] G} (k : Runs 𝒲 2 fun u => 1 - 2 * Y u)
    {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ) : Runs 𝒲 (1 + (n - 1) * 4) fun u => testK (Rot (α u) (Y u)) μ n ∘ₗ α u := by
  have N0 : 0 ≤ ∑ j ∈ range n, μ ^ j := by positivity
  have s : ∀ j : ℕ, √((∑ j ∈ range n, μ ^ j)⁻¹ * μ ^ j) ^ 2 = (∑ j ∈ range n, μ ^ j)⁻¹ * μ ^ j := fun j =>
    Real.sq_sqrt (by positivity)
  have w := weights (F := G) (fun j : Fin n => √((∑ j ∈ range n, μ ^ j)⁻¹ * μ ^ j.1)) (by
    simp only [s]; rw [← mul_sum, ← sum_range fun j => μ ^ j]; exact inv_mul_le_one)
  refine (((h.one.post _ w).comp ((h.rot k).pows n)).comp (Runs.free _ w).adj).of fun u => ?_
  ext1 x
  simp only [testK, adj_col, sum_range, col_ap, comp_apply, row_ap, blk_ap, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_sum, smul_smul, map_smul, Module.End.one_apply, sym_adj (sym_rsmul sym_one _), ← Complex.ofReal_mul, ← sq]
  simp only [← sum_range fun j => μ ^ j, ← Complex.ofReal_pow, s]

end QuantumRewinding
