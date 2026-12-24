import QuantumRewinding.OperatorTools
/-! The energy chain of the main theorem for one item, for abstract operators. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical in
/-- The conclusion of the Fill bound for a program p, pointwise in the input.  V ω is the effect ι†V_ωι,
s the set of ω in use, and adv the contribution of the input to the collapsing games. -/
structure FillSpec {Ω Tb : Type} (H : E →ₗ[ℂ] E) (V : Ω → E →ₗ[ℂ] E) (s : Finset Ω)
    (full : Tb → Ω → Prop) (ζ : ℝ) (p : Prog E E Tb) (adv : E → ℝ) : Prop where
  bound : ∀ ψ, (‖ψ‖ ^ 2 - p.wt ψ)
    + p.ex (fun tb x => ev (H + ∑ ω ∈ s, V ω - ∑ ω ∈ s.filter (full tb), V ω) x) ψ
      ≤ ev H ψ + ζ * ‖ψ‖ ^ 2 + adv ψ
  wt_le : ∀ ψ, p.wt ψ ≤ ‖ψ‖ ^ 2
  inv : ∀ 𝒦 : Submodule ℂ E, (∀ v ∈ 𝒦, H v ∈ 𝒦) → (∀ ω ∈ s, ∀ v ∈ 𝒦, V ω v ∈ 𝒦) →
    ∀ h, ∀ v ∈ 𝒦, p.K h v ∈ 𝒦

theorem Prog.ex_mono_on {α : Type} (p : Prog E F α) {f g : α → F → ℝ} (ψ : E) (𝒦 : Submodule ℂ F)
    (mem : ∀ k, p.K k ψ ∈ 𝒦) (h : ∀ a, ∀ y ∈ 𝒦, f a y ≤ g a y) : p.ex f ψ ≤ p.ex g ψ :=
  p.ex_mono ψ fun k => h _ _ (mem k)

/-- Data of the run for one item.  Rounds are 0, …, r−1. -/
structure Run (E Ω Tb M : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  r : ℕ
  Pu : E →ₗ[ℂ] E
  V : Ω → E →ₗ[ℂ] E
  full : ℕ → Tb → Ω → Prop
  agree : ℕ → Tb → Ω → Prop
  cut : ℕ → (ℕ → M) → Ω → Prop
  N : ℕ → M → E →ₗ[ℂ] E
  G : ℕ → E →ₗ[ℂ] E
  bad : ℕ → (ℕ → Tb) → (ℕ → M) → Prop
  wit : (ℕ → Tb) → (ℕ → M) → Prop
  η : ℕ → ℝ

namespace Run
open Classical
variable {Ω Tb M : Type} [Fintype Ω] [Fintype M] (R : Run E Ω Tb M)
/-- The ω whose opened places of rounds below i are filled. -/
def cov (i : ℕ) (tb : ℕ → Tb) : Finset Ω := univ.filter fun ω => ∀ k < i, R.full k (tb k) ω
/-- The energy H_i. -/
def H (i : ℕ) (tb : ℕ → Tb) : E →ₗ[ℂ] E := 1 - ∑ ω ∈ R.cov i tb, R.V ω + ∑ j ∈ Ico i R.r, R.G j
/-- V_≠. -/
def Vne (tb : ℕ → Tb) : E →ₗ[ℂ] E :=
  ∑ ω ∈ (R.cov R.r tb).filter fun ω => ¬ ∀ k < R.r, R.agree k (tb k) ω, R.V ω
/-- The supply of round i. -/
def sup (i : ℕ) (tb : ℕ → Tb) (ms : ℕ → M) : Finset Ω := (R.cov i tb).filter (R.cut i ms)
/-- The subspace K_i. -/
def 𝒦 (i : ℕ) (ms : ℕ → M) : Submodule ℂ E where
  carrier := {x | R.Pu x = x ∧ ∀ k < i, R.N k (ms k) x = x}
  add_mem' := fun h h' => ⟨by rw [map_add, h.1, h'.1], fun k hk => by rw [map_add, h.2 k hk, h'.2 k hk]⟩
  zero_mem' := ⟨map_zero _, fun _ _ => map_zero _⟩
  smul_mem' := fun c _ h => ⟨by rw [map_smul, h.1], fun k hk => by rw [map_smul, h.2 k hk]⟩

structure Ok : Prop where
  Vpos : ∀ ω, Pos (R.V ω)
  Vle : ∑ ω, R.V ω ≼ 1
  Gpos : ∀ i, Pos (R.G i)
  η0 : ∀ i, 0 ≤ R.η i
  North : ∀ i, Orth (R.N i)
  Nsum : ∀ i, ∑ m, R.N i m = R.Pu
  NN : ∀ i j m m', R.N i m * R.N j m' = R.N j m' * R.N i m
  NV : ∀ i < R.r, ∀ m ω, R.N i m * R.V ω = R.V ω * R.N i m
  NG : ∀ i j m, i < j → j < R.r → R.N i m * R.G j = R.G j * R.N i m
  PV : ∀ ω, R.Pu * R.V ω = R.V ω * R.Pu
  PG : ∀ j, R.Pu * R.G j = R.G j * R.Pu
  cut0 : ∀ i < R.r, ∀ ms, ∀ x ∈ R.𝒦 i ms, ∀ ω, ¬ R.cut i ms ω → R.V ω x = 0
  loc : ∀ k i tb ms t m, k < i → (R.bad k (Function.update tb i t) (Function.update ms i m) ↔ R.bad k tb ms)
  step : ∀ i < R.r, ∀ tb ms, ∀ x ∈ R.𝒦 i ms,
    ∑ m ∈ univ.filter fun m => R.bad i tb (Function.update ms i m), ‖R.N i m x‖ ^ 2
      ≤ ev (R.G i) x + R.η i * ‖x‖ ^ 2
  fin : ∀ tb ms, (∀ k < R.r, ¬ R.bad k tb ms) → ∀ x ∈ R.𝒦 R.r ms, ∀ ω,
    (∀ k < R.r, R.agree k (tb k) ω) → R.V ω x ≠ 0 → R.wit tb ms

variable (fill : ℕ → (ℕ → Tb) → (ℕ → M) → Prog E E Tb) (adv : ℕ → (ℕ → Tb) → (ℕ → M) → E → ℝ)
/-- k rounds from round i: Fill, then the two measurements. -/
def prog : ℕ → ℕ → (ℕ → Tb) → (ℕ → M) → Prog E E ((ℕ → Tb) × (ℕ → M))
  | 0, _, tb, ms => Prog.one (tb, ms) 1
  | k + 1, i, tb, ms => (fill i tb ms).bind fun t => (Prog.meas (fun m => m) (R.N i)).bind fun m =>
      prog k (i + 1) (Function.update tb i t) (Function.update ms i m)
/-- The game terms of all Fills of the run, summed over histories. -/
def advT : ℕ → ℕ → (ℕ → Tb) → (ℕ → M) → E → ℝ
  | 0, _, _, _, _ => 0
  | k + 1, i, tb, ms, x => adv i tb ms x + (fill i tb ms).ex (fun t y => ∑ m,
      advT k (i + 1) (Function.update tb i t) (Function.update ms i m) (R.N i m y)) x

variable {R}
theorem mem_of_comm {X : E →ₗ[ℂ] E} {i : ℕ} {ms : ℕ → M} (c1 : R.Pu * X = X * R.Pu)
    (c2 : ∀ k < i, R.N k (ms k) * X = X * R.N k (ms k)) : ∀ v ∈ R.𝒦 i ms, X v ∈ R.𝒦 i ms := fun v hv =>
  ⟨(LinearMap.congr_fun c1 v).trans (congrArg X hv.1),
   fun k hk => (LinearMap.congr_fun (c2 k hk) v).trans (congrArg X (hv.2 k hk))⟩
theorem H_comm {D : E →ₗ[ℂ] E} {i : ℕ} (tb : ℕ → Tb) (c1 : ∀ ω, D * R.V ω = R.V ω * D)
    (c2 : ∀ j, i ≤ j → j < R.r → D * R.G j = R.G j * D) : D * R.H i tb = R.H i tb * D :=
  Commute.add_right (Commute.sub_right (Commute.one_right D) (Commute.sum_right _ _ _ fun ω _ => c1 ω))
    (Commute.sum_right _ _ _ fun j hj => c2 j (mem_Ico.1 hj).1 (mem_Ico.1 hj).2)
theorem Ok.Vsub (h : R.Ok) (s : Finset Ω) (x : E) : ev (∑ ω ∈ s, R.V ω) x ≤ ‖x‖ ^ 2 := by
  refine le_trans ?_ ((h.Vle x).trans (ev_one x).le)
  rw [ev_sum, ev_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ s) fun ω _ _ => (h.Vpos ω).nonneg x
theorem Ok.H_pos (h : R.Ok) (i : ℕ) (tb : ℕ → Tb) : Pos (R.H i tb) :=
  Pos.add ⟨sym_one.sub (Pos.sum _ fun ω _ => h.Vpos ω).sym, fun x => by
    rw [ev_sub, ev_one]; linarith [h.Vsub (R.cov i tb) x]⟩ (Pos.sum _ fun j _ => h.Gpos j)
theorem Ok.split (h : R.Ok) {X : E →ₗ[ℂ] E} (i : ℕ) (c : ∀ m, R.N i m * X = X * R.N i m) {x : E}
    (hx : R.Pu x = x) : ∑ m, ev X (R.N i m x) = ev X x := by
  have hP : Proj R.Pu := h.Nsum i ▸ (h.North i).sum univ
  have cP : R.Pu * X = X * R.Pu := h.Nsum i ▸ Commute.sum_left _ _ _ fun m _ => c m
  simp only [fun m => ev_comm ((h.North i).proj m) (c m)]
  rw [← ev_sum, ← Finset.sum_mul, h.Nsum, ← ev_comm hP cP, hx]
/-- On K_i, H'_i = H_(i+1) + G_i. -/
theorem Ok.H_step (h : R.Ok) {i : ℕ} (hi : i < R.r) (tb : ℕ → Tb) (ms : ℕ → M) (t : Tb) {x : E}
    (hx : x ∈ R.𝒦 i ms) :
    ev (R.H i tb + ∑ ω ∈ R.sup i tb ms, R.V ω - ∑ ω ∈ (R.sup i tb ms).filter (R.full i t), R.V ω) x
      = ev (R.H (i + 1) (Function.update tb i t)) x + ev (R.G i) x := by
  have z : ∀ s : Finset Ω, ∑ ω ∈ s.filter (R.cut i ms), ev (R.V ω) x = ∑ ω ∈ s, ev (R.V ω) x := fun s =>
    Finset.sum_filter_of_ne fun ω _ ne => by
      by_contra hc; exact ne (by rw [ev, h.cut0 i hi ms x hx ω hc]; simp)
  have e : R.cov (i + 1) (Function.update tb i t) = (R.cov i tb).filter (R.full i t) := by
    ext ω
    simp only [cov, mem_filter, mem_univ, true_and, Nat.forall_lt_succ_right, Function.update_self]
    exact and_congr_left' (forall₂_congr fun k hk => by rw [Function.update_of_ne hk.ne])
  simp only [H, sup, ev_add, ev_sub, ev_sum, e, Finset.filter_comm (R.cut i ms), z,
    Finset.sum_eq_sum_Ico_succ_bot hi]
  ring

/-- The potential argument. -/
theorem chain (h : R.Ok) (ζ : ℕ → ℝ) (hζ : ∀ i, 0 ≤ ζ i)
    (hf : ∀ i < R.r, ∀ tb ms, FillSpec (R.H i tb) R.V (R.sup i tb ms) (R.full i) (ζ i) (fill i tb ms) (adv i tb ms))
    (k : ℕ) : ∀ i tb ms, i + k = R.r → ∀ x ∈ R.𝒦 i ms,
    (if ∀ j < i, ¬ R.bad j tb ms then ‖x‖ ^ 2 else 0) ≤
      (R.prog fill k i tb ms).ex (fun s y => (if R.wit s.1 s.2 then ‖y‖ ^ 2 else 0) + ev (R.Vne s.1) y) x
        + ev (R.H i tb) x + (∑ j ∈ Ico i R.r, (ζ j + R.η j)) * ‖x‖ ^ 2 + R.advT fill adv k i tb ms x := by
  induction k with
  | zero =>
    rintro i tb ms rfl x hx
    have h1 := (h.H_pos R.r tb).nonneg x
    have h2 : 0 ≤ ev (R.Vne tb) x := (Pos.sum _ fun ω _ => h.Vpos ω).nonneg x
    have h3 : 0 ≤ ‖x‖ ^ 2 := by positivity
    simp only [prog, advT, Prog.ex_one, Module.End.one_apply, Ico_self, sum_empty, Nat.add_zero] at *
    split_ifs with c w <;> try linarith
    have : ev (R.Vne tb) x = ev (∑ ω ∈ R.cov R.r tb, R.V ω) x := by
      rw [Vne, ev_sum, ev_sum]
      exact Finset.sum_filter_of_ne fun ω _ ne a => w (h.fin tb ms c x hx ω a fun z => ne (by rw [ev, z]; simp))
    simp [H, this]
  | succ k ih =>
    intro i tb ms hik x hx
    have hi : i < R.r := by omega
    have f := hf i hi tb ms
    have cP : ∀ m, R.Pu * R.N i m = R.N i m * R.Pu := fun m =>
      h.Nsum i ▸ Commute.sum_left _ _ _ fun m' _ => h.NN i i m' m
    have mem := fun a => f.inv (R.𝒦 i ms) (mem_of_comm (H_comm tb h.PV fun j _ _ => h.PG j) fun l hl =>
      H_comm tb (h.NV l (by omega) _) fun j h1 h2 => h.NG l j _ (by omega) h2)
      (fun ω _ => mem_of_comm (h.PV ω) fun l hl => h.NV l (by omega) _ ω) a x hx
    set c : ℝ := if ∀ j < i, ¬ R.bad j tb ms then 1 else 0 with hc
    set e' := ∑ j ∈ Ico (i + 1) R.r, (ζ j + R.η j) with he
    have e0 : 0 ≤ e' + R.η i := add_nonneg (Finset.sum_nonneg fun j _ => add_nonneg (hζ j) (h.η0 j)) (h.η0 i)
    set post := fun (s : (ℕ → Tb) × (ℕ → M)) (y : E) => (if R.wit s.1 s.2 then ‖y‖ ^ 2 else 0) + ev (R.Vne s.1) y
    have key : ∀ t, ∀ y ∈ R.𝒦 i ms, c * ‖y‖ ^ 2 ≤
        ∑ m, (R.prog fill k (i + 1) (Function.update tb i t) (Function.update ms i m)).ex post (R.N i m y)
        + ev (R.H i tb + ∑ ω ∈ R.sup i tb ms, R.V ω - ∑ ω ∈ (R.sup i tb ms).filter (R.full i t), R.V ω) y
        + (e' + R.η i) * ‖y‖ ^ 2
        + ∑ m, R.advT fill adv k (i + 1) (Function.update tb i t) (Function.update ms i m) (R.N i m y) := by
      intro t y hy
      have s := h.step i hi (Function.update tb i t) ms y hy
      have n1 : ∑ m, ‖R.N i m y‖ ^ 2 = ‖y‖ ^ 2 := by
        simpa using h.split (X := 1) i (fun m => Commute.one_right _) hy.1
      have n2 := h.split i (fun m => H_comm (i := i + 1) (Function.update tb i t) (h.NV i hi m)
        fun j h1 h2 => h.NG i j m (by omega) h2) hy.1
      have t1 := Finset.sum_le_sum fun m (_ : m ∈ univ) =>
        ih (i + 1) (Function.update tb i t) (Function.update ms i m) (by omega) (R.N i m y) (by
          have := mem_of_comm (cP m) (fun l _ => h.NN l i (ms l) m) y hy
          refine ⟨this.1, Nat.forall_lt_succ_right.2 ⟨fun l hl => ?_, ?_⟩⟩
          · rw [Function.update_of_ne hl.ne]; exact this.2 l hl
          · rw [Function.update_self]; exact ((h.North i).proj m).ap y)
      have t2 : c * ‖y‖ ^ 2 ≤ ∑ m, (if ∀ j < i + 1, ¬ R.bad j (Function.update tb i t) (Function.update ms i m)
          then ‖R.N i m y‖ ^ 2 else 0) + ∑ m ∈ univ.filter fun m =>
            R.bad i (Function.update tb i t) (Function.update ms i m), ‖R.N i m y‖ ^ 2 := by
        rw [← n1, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m _ => ?_
        have : 0 ≤ ‖R.N i m y‖ ^ 2 := by positivity
        rw [hc]
        split_ifs with a b d <;> try linarith
        exact absurd (Nat.forall_lt_succ_right.2 ⟨fun j hj => by rw [h.loc j i _ _ _ _ hj]; exact a j hj, by assumption⟩) b
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, n1, n2] at t1
      rw [h.H_step hi tb ms t hy]
      simp only [he, Finset.sum_add_distrib] at *
      linarith
    have t3 := Prog.ex_mono_on (fill i tb ms) x (R.𝒦 i ms) mem key
    have b := f.bound x
    have w := f.wt_le x
    simp only [Prog.ex_plus, Prog.ex_cmul] at t3
    simp only [Prog.wt] at b w
    have c1 : c * ‖x‖ ^ 2 - c * (fill i tb ms).ex (fun _ y => ‖y‖ ^ 2) x
        ≤ ‖x‖ ^ 2 - (fill i tb ms).ex (fun _ y => ‖y‖ ^ 2) x := by rw [hc]; split_ifs <;> linarith
    have c2 : (if ∀ j < i, ¬ R.bad j tb ms then ‖x‖ ^ 2 else 0) = c * ‖x‖ ^ 2 := by rw [hc]; split_ifs <;> simp
    simp only [prog, advT, Prog.ex_bind, Prog.ex_meas, c2, Finset.sum_eq_sum_Ico_succ_bot hi, ← he]
    nlinarith [mul_le_mul_of_nonneg_left w e0]
end Run

end QuantumRewinding
