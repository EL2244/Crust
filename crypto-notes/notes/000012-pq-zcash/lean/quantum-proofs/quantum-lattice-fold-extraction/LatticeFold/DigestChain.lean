import LatticeFold.ShortBound
/-! A chain of collapsing maps collapses. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical
variable {E F K X Lb Lb' Y Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype K] [Fintype X] [Fintype Y] [Fintype Z]

/-- The projector on the values with the property p. -/
def piece (B : X → F →ₗ[ℂ] F) (p : X → Prop) : F →ₗ[ℂ] F := ∑ m ∈ univ.filter p, B m
/-- A hybrid adversary: run the first stage of g, check that the register is valid for V, measure f of it, send the
label lab and the register that holds h of the value, and run the second stage of g. -/
def hybrid (V : Lb → X → Prop) (f : X → Y) (lab : Lb → Y → Lb') (h : X → Z) (g : Game E F X Lb) : Game E F Z Lb' :=
  g.bind fun o => Prog.meas (fun y => ⟨lab o.dig y, fun z => piece o.B (h · = z), o.T⟩)
    fun y => piece o.B fun m => V o.dig m ∧ f m = y

/-- A digest chain under one key: π = short b, and the valid values of the first level, the second level and h. -/
structure Chain (Mv Bt Pi Nu Dg : Type) where
  short : Bt → Pi
  first : Bt → Mv → Prop
  second : Pi → Bt → Prop
  hash : Dg → Pi × Nu → Prop
namespace Chain
variable {Mv Bt Pi Nu Dg : Type} [Fintype Mv] [Fintype Bt] [Fintype Pi] [Fintype Nu] (c : Chain Mv Bt Pi Nu Dg)
/-- (π, ν) of a full preimage (m, b, ν). -/
def top (M : Mv × Bt × Nu) : Pi × Nu := (c.short M.2.1, M.2.2)
/-- M is a valid full preimage of d. -/
def valid (d : Dg) (M : Mv × Bt × Nu) : Prop := c.first M.2.1 M.1 ∧ c.second (c.short M.2.1) M.2.1 ∧ c.hash d (c.top M)
/-- The adversaries against h, the second level and the first level. -/
def toHash (g : Game E F (Mv × Bt × Nu) Dg) : Game E F (Pi × Nu) Dg := hybrid c.valid (fun _ => ()) (fun d _ => d) c.top g
def toSecond (g : Game E F (Mv × Bt × Nu) Dg) : Game E F Bt Pi := hybrid c.valid c.top (fun _ y => y.1) (·.2.1) g
def toFirst (g : Game E F (Mv × Bt × Nu) Dg) : Game E F Mv Bt :=
  hybrid c.valid (fun M => (c.top M, M.2.1)) (fun _ y => y.2) (·.1) g
end Chain
/-- The same program with its output read through f. -/
def readAs {α γ : Type} (c : Prog E F α) (f : α → γ) : Prog E F γ := { H := c.H, out := fun k => f (c.out k), K := c.K }

variable {B : X → F →ₗ[ℂ] F}
theorem piece_mul (o : Orth B) (p q : X → Prop) : piece B p * piece B q = piece B fun m => p m ∧ q m := by
  rw [piece, piece, o.mul_sum, ← filter_and, piece]; congr
theorem piece_none {p : X → Prop} (h : ∀ m, ¬ p m) : piece B p = 0 := sum_eq_zero fun m a => (h m (mem_filter.1 a).2).elim
theorem piece_one {p : X → Prop} {a : X} (h : p a) (u : ∀ m, p m → m = a) : piece B p = B a :=
  sum_eq_single_of_mem a (mem_filter.2 ⟨mem_univ _, h⟩) fun m k ne => (ne (u m (mem_filter.1 k).2)).elim
theorem piece_orth (o : Orth B) {p : Y → X → Prop} (h : ∀ y y' m, p y m → p y' m → y = y') : Orth fun y => piece B (p y) :=
  ⟨fun _ => o.sum _, fun y y' ne => by
    rw [piece_mul o, piece_none fun m k => ne (h _ _ _ k.1 k.2)]⟩
theorem piece_congr {p q : X → Prop} (h : ∀ m, p m ↔ q m) : piece B p = piece B q := by
  rw [show p = q from funext fun m => propext (h m)]
theorem piece_fib (p : X → Prop) (h : X → Z) (s : Finset Z) (k : ∀ m, p m → h m ∈ s) :
    ∑ z ∈ s, piece B (fun m => h m = z ∧ p m) = piece B p := by
  rw [piece, ← sum_fiberwise_of_maps_to (g := h) (t := s) fun m a => k m (mem_filter.1 a).2]
  exact sum_congr rfl fun z _ => by rw [piece, filter_filter]; congr 1; ext; simp [and_comm]

/-- The chance of 1 when the challenger measures f. -/
def seen (V : Lb → X → Prop) (f : X → Y) (g : Game E F X Lb) (ψ : E) : ℝ :=
  g.ex (fun o x => ∑ y, ev o.T (piece o.B (fun m => V o.dig m ∧ f m = y) x)) ψ
variable {V : Lb → X → Prop} {g : Game E F X Lb}
theorem hybrid_fair (hg : Fair g) (f : X → Y) (lab : Lb → Y → Lb') (h : X → Z) : Fair (hybrid V f lab h g) := by
  refine ⟨fun ψ => ?_, fun k => piece_orth (hg.orth k.1) fun _ _ _ a b => a.symm.trans b, fun k => hg.pos k.1, fun k => hg.le k.1⟩
  rw [Prog.wt, hybrid, Prog.ex_bind]
  exact (Prog.ex_mono _ _ fun k => (piece_orth (hg.orth k) fun _ _ _ a b => a.2.symm.trans b.2).sum_le _ _).trans (hg.wt ψ)
theorem hybrid_worlds (hg : Fair g) {f : X → Y} {lab : Lb → Y → Lb'} {h : X → Z} {V' : Lb' → Z → Prop}
    (hV : ∀ l m, V l m → V' (lab l (f m)) (h m)) (ψ : E) :
    world0 V' (hybrid V f lab h g) ψ = seen V f g ψ ∧ world1 V' (hybrid V f lab h g) ψ = seen V (fun m => (f m, h m)) g ψ := by
  rw [world0, world1, hybrid, Prog.ex_bind, Prog.ex_bind]
  constructor <;> refine sum_congr rfl fun k _ => ?_
  · simp only [Prog.ex_meas, keep, Pi.one_apply, one_smul, ← Module.End.mul_apply, piece_mul (hg.orth k),
      ← LinearMap.sum_apply]
    refine sum_congr rfl fun y _ => ?_
    simp only [sum_mul, piece_mul (hg.orth k)]
    rw [piece_fib (fun m => V (g.out k).dig m ∧ f m = y) h _ fun m a => mem_filter.2 ⟨mem_univ _, a.2 ▸ hV _ m a.1⟩]
  · simp only [Prog.ex_meas, Fintype.sum_prod_type, ← Module.End.mul_apply, piece_mul (hg.orth k)]
    refine sum_congr rfl fun y _ => (sum_subset (filter_subset _ _) fun z _ a => ?_).trans (sum_congr rfl fun z _ => ?_)
    · rw [piece_none fun m (b : h m = z ∧ V (g.out k).dig m ∧ f m = y) =>
        a (mem_filter.2 ⟨mem_univ _, b.1 ▸ b.2.2 ▸ hV _ m b.2.1⟩)]; simp
    · rw [piece_congr]; intro m; simp only [Prod.mk.injEq]; tauto
theorem seen_unit (ψ : E) : seen V (fun _ => ()) g ψ = world0 V g ψ := sum_congr rfl fun k _ => by
  simp [keep, piece, LinearMap.sum_apply]
theorem seen_drop (h : X → Z) (ψ : E) : seen V (fun m => ((), h m)) g ψ = seen V h g ψ := sum_congr rfl fun k _ => by
  simp [Fintype.sum_prod_type]
theorem seen_inj {f : X → Y} (i : Function.Injective f) (ψ : E) : seen V f g ψ = world1 V g ψ := sum_congr rfl fun k _ => by
  refine (sum_of_injOn f i.injOn (fun _ _ => mem_univ _) (fun y _ a => ?_) fun m a => ?_).symm
  · rw [piece_none fun m (b : V (g.out k).dig m ∧ f m = y) =>
      a ⟨m, mem_coe.2 (mem_filter.2 ⟨mem_univ _, b.1⟩), b.2⟩]; simp
  · rw [piece_one (p := fun m' => V (g.out k).dig m' ∧ f m' = f m) ⟨(mem_filter.1 a).2, rfl⟩ fun _ b => i b.2]

theorem Chain.split {Mv Bt Pi Nu Dg : Type} [Fintype Mv] [Fintype Bt] [Fintype Pi] [Fintype Nu] (c : Chain Mv Bt Pi Nu Dg)
    {g : Game E F (Mv × Bt × Nu) Dg} (hg : Fair g) (ψ : E) : world0 c.valid g ψ - world1 c.valid g ψ
      = (world0 c.hash (c.toHash g) ψ - world1 c.hash (c.toHash g) ψ)
        + (world0 c.second (c.toSecond g) ψ - world1 c.second (c.toSecond g) ψ)
        + (world0 c.first (c.toFirst g) ψ - world1 c.first (c.toFirst g) ψ) := by
  have a := hybrid_worlds hg (V := c.valid) (f := fun _ => ()) (lab := fun d _ => d) (h := c.top) (V' := c.hash)
    (fun _ _ k => k.2.2) ψ
  have b := hybrid_worlds hg (V := c.valid) (f := c.top) (lab := fun _ y => y.1) (h := (·.2.1)) (V' := c.second)
    (fun _ _ k => k.2.1) ψ
  have d := hybrid_worlds hg (V := c.valid) (f := fun M => (c.top M, M.2.1)) (lab := fun _ y => y.2) (h := (·.1))
    (V' := c.first) (fun _ _ k => k.1) ψ
  rw [seen_unit, seen_drop] at a
  rw [seen_inj (f := fun M => ((c.top M, M.2.1), M.1)) fun M M' e => by
    simp only [Chain.top, Prod.mk.injEq] at e; exact Prod.ext e.2 (Prod.ext e.1.2 e.1.1.2)] at d
  rw [toHash, toSecond, toFirst, a.1, a.2, b.1, b.2, d.1, d.2]; ring

theorem gap_unique {wK : K → ℝ} {V : K → Lb → X → Prop} (u : ∀ κ l m m', V κ l m → V κ l m' → m = m')
    (g : K → Game E F X Lb) (ψ : E) : gap wK V g ψ = 0 := by
  rw [gap, abs_eq_zero]
  refine sum_eq_zero fun κ _ => mul_eq_zero_of_right _ (sub_eq_zero.2 (sum_congr rfl fun k _ => ?_))
  rcases (univ.filter (V κ ((g κ).out k).dig)).eq_empty_or_nonempty with e | ⟨m, e⟩
  · simp [keep, e]
  · have : univ.filter (V κ ((g κ).out k).dig) = {m} :=
      eq_singleton_iff_unique_mem.2 ⟨e, fun m' a => u _ _ _ _ (mem_filter.1 a).2 (mem_filter.1 e).2⟩
    simp [keep, this]
theorem pair_wins (V : Lb → X → Prop) (l : Lb) {a b : X} (ne : a ≠ b) (va : V l a) (vb : V l b) :
    Fair (clashGame V (Prog.one (l, a, b) (1 : ℂ →ₗ[ℂ] ℂ))) ∧
      gap (fun _ : Unit => 1) (fun _ => V) (fun _ => clashGame V (Prog.one (l, a, b) 1)) (1 : ℂ) = 1 / 2 := by
  refine ⟨clash_fair V fun ψ => by simp [Prog.wt], ?_⟩
  simp only [gap, mean, (clash_diff _ _ _).1, (clash_diff _ _ _).2, Prog.pr, Prog.ex_one,
    if_pos (show Clash V (l, a, b) from ⟨ne, va, vb⟩)]
  norm_num [abs_of_pos]
theorem ite_four {p a b c d : Prop} {_ : Decidable p} {_ : Decidable a} {_ : Decidable b} {_ : Decidable c} {_ : Decidable d}
    {x : ℝ} (x0 : 0 ≤ x) (h : p → a ∨ b ∨ c ∨ d) : (if p then x else 0)
      ≤ (if a then x else 0) + ((if b then x else 0) + ((if c then x else 0) + if d then x else 0)) := by
  split_ifs <;> first | linarith | tauto
theorem ite_le_ite_of_imp {p q : Prop} {_ : Decidable p} {_ : Decidable q} {x : ℝ} (x0 : 0 ≤ x) (h : p → q) :
    (if p then x else 0) ≤ if q then x else 0 := by
  split_ifs <;> first | linarith | tauto
theorem clash_mean {wK : K → ℝ} (k0 : ∀ κ, 0 ≤ wK κ) (V : K → Lb → X → Prop) (c : K → Prog E ℂ (Lb × X × X)) (ψ : E) :
    mean wK (fun κ => (c κ).pr (Clash (V κ)) ψ) = 2 * gap wK V (fun κ => clashGame (V κ) (c κ)) ψ := by
  have nn : 0 ≤ mean wK fun κ => (c κ).pr (Clash (V κ)) ψ := sum_nonneg fun κ _ =>
    mul_nonneg (k0 κ) (Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity)
  simp only [gap, (clash_diff _ _ _).1, (clash_diff _ _ _).2, sub_half]
  simp only [div_eq_inv_mul, mean_mul]
  rw [abs_of_nonneg (by positivity)]; ring
/-- The same adversary with its register read through e. -/
def relabel (e : X ≃ Y) (g : Game E F X Lb) : Game E F Y Lb := readAs g fun o => ⟨o.dig, fun y => o.B (e.symm y), o.T⟩
theorem relabel_fair (e : X ≃ Y) (hg : Fair g) : Fair (relabel e g) :=
  ⟨hg.wt, fun k => ⟨fun _ => (hg.orth k).proj _, fun _ _ ne => (hg.orth k).orth _ _ (e.symm.injective.ne ne)⟩, hg.pos, hg.le⟩
theorem relabel_worlds (e : X ≃ Y) {V' : Lb → Y → Prop} (h : ∀ l m, V l m ↔ V' l (e m)) (ψ : E) :
    world0 V' (relabel e g) ψ = world0 V g ψ ∧ world1 V' (relabel e g) ψ = world1 V g ψ :=
  ⟨sum_congr rfl fun k _ => congrArg (ev (g.out k).T) (sum_equiv e (fun m => by rw [mem_filter_univ, mem_filter_univ]; exact h _ _)
      fun m _ => by simp [relabel, readAs]).symm,
    sum_congr rfl fun k _ => (sum_equiv e (fun m => by rw [mem_filter_univ, mem_filter_univ]; exact h _ _) fun m _ => by simp [relabel, readAs]).symm⟩
/-- Measure the remaining registers in a basis and drop them. -/
def dropRest {α : Type} (c : Prog E F α) : Prog E ℂ α :=
  c.bind fun a => Prog.meas (fun _ => a) fun i => innerₛₗ ℂ (stdOrthonormalBasis ℂ F i)
theorem dropRest_ex {α : Type} (c : Prog E F α) (f : α → ℝ) (ψ : E) :
    (dropRest c).ex (fun a x => f a * ‖x‖ ^ 2) ψ = c.ex (fun a x => f a * ‖x‖ ^ 2) ψ := by
  simp only [dropRest, Prog.ex_bind, Prog.ex_meas, ← mul_sum, innerₛₗ_apply_apply,
    (stdOrthonormalBasis ℂ F).sum_sq_norm_inner_right]
end LatticeFold
