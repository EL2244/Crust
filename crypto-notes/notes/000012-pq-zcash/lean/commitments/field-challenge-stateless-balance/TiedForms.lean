import Mathlib
import TiedBalance
/-! The verifiers with ties (Section D.2) and with ties and digits (Section D.3), and Theorems 5 and 6 for
balance. An attacker may also close in the two forms of Section C.2, as small rosters do. -/
open Finset Function

namespace FieldChallenge.Tied
open OneWordPerRow SlopeRowCount
variable {d : ℕ} [NeZero d] {K : Type} [CommRing K] [Algebra ℝ K] {P : Neg d K} {F : Type} [Field F]
  {CW Dg Msg : Type}

/-- the entries of a word vector at the places e, and its entry at j -/
abbrev pick (k0 : Type) [Field k0] [Algebra k0 F] {J J' : Type} (e : J → J') : (J' → F) →ₗ[k0] J → F :=
  LinearMap.funLeft k0 F e
abbrev entry (k0 : Type) [Field k0] [Algebra k0 F] {J : Type} (j : J) : (J → F) →ₗ[k0] F := LinearMap.proj j

section either
variable {k0 : Type} [Field k0] [Algebra k0 F] {sp : TScheme P F k0} {α : Type}
/-- Ver's queries and the winning event, for a close in a form of Section C.2 or in a new form -/
def orReads (Reads : (Fin sp.M → sp.Vec) → OracleT sp CW Dg Msg → α → QueryT sp CW Dg Msg → Prop)
    (A : Fin sp.M → sp.Vec) (H : OracleT sp CW Dg Msg) : Output sp.toScheme CW Dg Msg ⊕ α → QueryT sp CW Dg Msg → Prop
  | .inl a, ξ => ∃ η, ξ = .base η ∧ a.Reads A H.base η
  | .inr a, ξ => Reads A H a ξ
def orWins (Wins : (Fin sp.M → sp.Vec) → (CW → ℤ → F → Prop) → OracleT sp CW Dg Msg → α → Prop)
    (A : Fin sp.M → sp.Vec) (C : CW → ℤ → F → Prop) (H : OracleT sp CW Dg Msg) : Output sp.toScheme CW Dg Msg ⊕ α → Prop
  | .inl a => a.Wins A C H.base
  | .inr a => Wins A C H a

theorem base_good [DecidableEq (QueryT sp CW Dg Msg)] {A C} {H : OracleT sp CW Dg Msg} {l}
    (good : ∀ ξ ∈ l, H ξ ∉ bad A C ξ (before l ξ) H) {η} (h : .base η ∈ l) :
    H.base η ∉ FieldChallenge.bad A C η H.base.vectors := good _ h

theorem base_loses [DecidableEq (QueryT sp CW Dg Msg)] (hv : sp.Valid) {A C} {H : OracleT sp CW Dg Msg} {l}
    (a : Output sp.toScheme CW Dg Msg) (reads : ∀ ξ, (∃ η, ξ = .base η ∧ a.Reads A H.base η) → ξ ∈ l)
    (good : ∀ ξ ∈ l, H ξ ∉ bad A C ξ (before l ξ) H) : ¬ a.Wins A C H.base := by
  rcases a with ⟨cl, v⟩ | ⟨cl, v⟩ <;>
    exact fun ⟨a, b, c⟩ => c (cl.balance hv.base _ v a b fun η h => base_good good (reads _ ⟨η, rfl, h⟩))
end either

section ties
variable {sp : TScheme P F F} (A : Fin sp.M → sp.Vec) (Commits : CW → ℤ → F → Prop) (H : OracleT sp CW Dg Msg)

structure CloseT (sp : TScheme P F F) (CW Dg Msg : Type) extends Core sp CW Dg Msg where
  π : Fin k → Proof sp.toParams (Fin sp.M2 ⊕ toCore.Rows)

namespace CloseT
variable (cl : CloseT sp CW Dg Msg)
/-- the relations of party i: the tag, the ties, each Y_ij, and Z_i -/
noncomputable def input (i : Fin cl.k) : CInput sp.toScheme CW Dg := CInput.fill A
  { ctx := H (.base (.ctx (cl.lab H) cl.V cl.msg)), adv := cl.adv i, lab := cl.lab H, k := cl.k, rank := i
    ι := cl.Rows, rows := (cl.Φ H i).rows
    Y := (F × (Option (Fin sp.T0) → F)) × (Partner i → F) × F
    L := (cl.L H i).prod (LinearMap.prod
      (.pi fun j => (sp.blinder _ i j.1 + cl.x H (min i j) (max i j) • sp.pad _ i j.1) ∘ₗ
        pick F fun r => .inr (.inl r))
      (entry F (.inl sp.iv) + (∑ j with j ≠ i, sp.pad _ i j.1) ∘ₗ pick F fun r => .inr (.inl r)))
    U := (cl.U H i, fun j => cl.Y' H i j, cl.Z i - (cl.adv i).off sp.iv)
    W := 0, Θ := 0 } H.base.vectors (cl.π i)
def Accepts : Prop := cl.Checks ∧ ∀ i, Verify A H.base (cl.input A H i) (cl.π i)
def Reads (ξ : QueryT sp CW Dg Msg) : Prop := cl.toCore.Reads H ξ ∨ ∃ i, ξ = .base (.c (cl.input A H i))

variable {A Commits H} in
/-- Theorem 5, deterministic part -/
theorem balance [Finite F] [DecidableEq (QueryT sp CW Dg Msg)] (hv : sp.Valid) (v : Fin cl.k → ℤ) {l}
    (reads : ∀ ξ, cl.Reads A H ξ → ξ ∈ l) (good : ∀ ξ ∈ l, H ξ ∉ bad A Commits ξ (before l ξ) H)
    (acc : cl.Accepts A H) (early : ∀ i, Early Commits H.base (cl.adv i) (cl.tag i) (v i)) : ∑ i, v i = cl.V := by
  have ex : ∀ i, ∃ μ : Fin sp.M2 ⊕ cl.Rows → F, (cl.input A H i).L μ = (cl.input A H i).U ∧
      (cl.adv i).Straight A H.base.vectors ∧ (cl.Φ H i).Words A H = {fun r => μ (.inr (.inl r))} ∧
      ∀ r, (cl.adv i).Bound A H.base.vectors ((cl.adv i).row _ r) (μ (.inl r)) := fun i => by
    obtain ⟨o, e⟩ : ∃ o : Opening ((cl.input A H i).stmt A H.base.vectors).toRows, (cl.input A H i).L o.word = _ := by
      by_contra hc; exact base_good good (reads _ (.inr ⟨i, rfl⟩)) ⟨hc, _, acc.2 i⟩
    obtain ⟨a, b⟩ := Core.party good hv cl.toCore (fun ξ h => reads ξ (.inl h)) i o id (fun _ => rfl) (fun _ => rfl)
      ((congrArg (cl.L H i) (funext fun r => by cases r <;> rfl)).trans (congrArg Prod.fst e))
    exact ⟨o.word, e, a, b, fun r => opening_bound o (.inl r)⟩
  choose μ e st hw hb using ex
  refine Core.balance good hv cl.toCore (fun ξ h => reads ξ (.inl h)) .id rfl v acc.1 early _
    (fun i => μ i (.inl sp.iv) + (cl.adv i).off sp.iv) (fun i => μ i (.inl sp.iw) + (cl.adv i).off sp.iw) st hw
    (fun i => by rw [Advert.Word, add_sub_cancel_right]; exact hb i _)
    (fun i => by rw [Advert.Word, add_sub_cancel_right]; exact hb i _) (fun i => ?_) (fun i j h => ?_) fun i => ?_
  · have : μ i (.inl sp.iw) + cl.x0 H i * μ i (.inl sp.iv) = _ - _ - _ := congrArg (·.1.1) (e i)
    linear_combination -this
  · exact (congrFun (congrArg (·.2.1) (e i)) ⟨j, h.symm⟩).symm
  · have : μ i (.inl sp.iv) + (∑ j with j ≠ i, sp.pad _ i j.1) (fun r => μ i (.inr (.inl r))) = _ - _ :=
      congrArg (·.2.2) (e i)
    rw [LinearMap.sum_apply] at this
    rw [LinearMap.id_apply]; linear_combination -this
end CloseT

def readsT (a : Σ cl : CloseT sp CW Dg Msg, Fin cl.k → ℤ) := a.1.Reads A H
def winsT (a : Σ cl : CloseT sp CW Dg Msg, Fin cl.k → ℤ) : Prop :=
  a.1.Accepts A H ∧ (∀ i, Early Commits H.base (a.1.adv i) (a.1.tag i) (a.2 i)) ∧ ∑ i, a.2 i ≠ a.1.V

/-- Theorem 5, balance: the bound gains n_L³/(6 N^(2T₀)) in the maximum, and Q² over the number of digests. -/
theorem balance_ties [Finite F] [Finite Dg] {nw : ℕ} (hv : sp.Valid)
    (G : Generator F (Set.Ico (-2 ^ 51 : ℤ) (2 ^ 51)) 52 nw) (H0 : OracleT sp (Bits 568) Dg Msg)
    (Dom : Finset (QueryT sp (Bits 568) Dg Msg)) (Q : ℕ) (T : Setup sp.toScheme 52 nw → Alg _ _ _)
    (hT : ∀ s, (T s).Within Dom Q (orReads readsT s.1)) :
    dens {p : Setup sp.toScheme 52 nw × Oracles H0 Dom |
      orWins winsT p.1.1 (G.Commits p.1.2) p.2.1 ((T p.1).run p.2.1)} ≤
      1 / 2 ^ 133 + sp.δA + (Q * sp.ε + Q ^ 2 / Nat.card Dg) :=
  bound hv (Nat.le_self_pow two_ne_zero _) G H0 Dom Q T _ _ hT fun _ _ _ a _ reads good => by
    rcases a with a | ⟨cl, v⟩
    exacts [base_loses hv a reads good, fun ⟨a, b, c⟩ => c (cl.balance hv v reads good a b)]
end ties

section digits
/-- the ring R -/
abbrev Coef {k0 : Type} [Field k0] [Algebra k0 F] (_ : TScheme P F k0) := P.R
variable {k0 : Type} [Field k0] [Algebra k0 F] [Finite F] {sp : TScheme P F k0} (b : Module.Basis (Fin 2) k0 F)
  (A : Fin sp.M → sp.Vec) (Commits : CW → ℤ → F → Prop) (H : OracleT sp CW Dg Msg)

open Classical in
/-- the vector l with Tr⟨l, μ⟩ = f μ -/
noncomputable def traceForm {J : Type} [Fintype J] (f : (J → F) →ₗ[k0] k0) : (J → F) →ₗ[F] F :=
  ∑ j, (digit_trace (f.comp (.single k0 (fun _ => F) j))).choose • entry F j
theorem trace_traceForm {J : Type} [Fintype J] (f : (J → F) →ₗ[k0] k0) (μ : J → F) :
    Algebra.trace k0 F (traceForm f μ) = f μ := by
  classical
  simp only [traceForm, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, map_sum]
  rw [sum_congr rfl fun j _ => ((digit_trace _).choose_spec (μ j)).symm]
  simp only [LinearMap.comp_apply, ← map_sum]
  convert congrArg f (univ_sum_single μ)
  rw [LinearMap.coe_single]

/-- each party adds st, two late rows, and the values T_b and h_b -/
structure CloseD (sp : TScheme P F k0) (CW Dg Msg : Type) extends Core sp CW Dg Msg where
  st : Fin k → Dg
  late : Fin k → Fin 2 → Coef sp
  T : Fin k → Fin 2 → k0
  h : Fin k → Fin 2 → F
  π : Fin k → Proof sp.toParams (Fin sp.M2 ⊕ toCore.Rows ⊕ Fin 2)

namespace CloseD
variable (cl : CloseD sp CW Dg Msg)
/-- the relations over the prime field: both digits of each Y_ij, and Z_i, which reads the first digit of v -/
noncomputable def rel (i : Fin cl.k) : Option (Partner i × Fin 2) → (Option (Fin (sp.rows cl.k)) → F) →ₗ[k0] k0
  | some (j, t) => b.coord t ∘ₗ (sp.blinder _ i j.1 + LinearMap.mulLeft k0 (cl.x H (min i j) (max i j)) ∘ₗ
      Algebra.linearMap k0 F ∘ₗ sp.pad _ i j.1) ∘ₗ pick k0 some
  | none => b.coord 0 ∘ₗ entry k0 none + (∑ j with j ≠ i, sp.pad _ i j.1) ∘ₗ pick k0 some
noncomputable def val (i : Fin cl.k) : Option (Partner i × Fin 2) → k0
  | some (j, t) => b.coord t (cl.Y' H i j)
  | none => cl.Z i - b.coord 0 ((cl.adv i).off sp.iv)
noncomputable def G (i : Fin cl.k) : GInput sp CW Dg :=
  { Φ := cl.Φ H i, st := cl.st i, late := cl.late i, R := Option (Partner i × Fin 2)
    l := fun r => traceForm (cl.rel b H i r), U := cl.val b H i, T := cl.T i }
noncomputable def γ (i : Fin cl.k) : Fin 2 → Option (Partner i × Fin 2) → k0 := H (.γ (cl.G b H i))
/-- the relations in L: the tag, the ties, and h_b = m_b + ∑ γ_br ⟨l_r, μ⟩ -/
noncomputable def input (i : Fin cl.k) : CInput sp.toScheme CW Dg := CInput.fill A
  { ctx := H (.base (.ctx (cl.lab H) cl.V cl.msg)), adv := cl.adv i, lab := cl.lab H, k := cl.k, rank := i
    ι := cl.Rows ⊕ Fin 2
    rows := Sum.elim (cl.Φ H i).rows fun t => (sp.edge, cl.st i, .late t, cl.late i t)
    Y := (F × (Option (Fin sp.T0) → F)) × (Fin 2 → F)
    L := (cl.L H i ∘ₗ pick F (Sum.map id .inl)).prod (.pi fun t => entry F (.inr (.inr t)) +
      ∑ r, cl.γ b H i t r • traceForm (cl.rel b H i r) ∘ₗ pick F (·.elim (.inl sp.iv) fun r => .inr (.inl (.inl r))))
    U := (cl.U H i, cl.h i)
    W := 0, Θ := 0 } H.base.vectors (cl.π i)
def Accepts : Prop := cl.Checks ∧ (∀ i, Verify A H.base (cl.input b A H i) (cl.π i)) ∧
  ∀ i t, Algebra.trace k0 F (cl.h i t) = cl.T i t + ∑ r, cl.γ b H i t r * cl.val b H i r
def Reads (ξ : QueryT sp CW Dg Msg) : Prop :=
  cl.toCore.Reads H ξ ∨ ∃ i, ξ = .base (.c (cl.input b A H i)) ∨ ξ = .γ (cl.G b H i)

variable {A Commits H b} in
/-- Theorem 6, deterministic part -/
theorem balance [DecidableEq (QueryT sp CW Dg Msg)] (hv : sp.Valid) (hb : b 0 = 1) (v : Fin cl.k → ℤ) {l}
    (reads : ∀ ξ, cl.Reads b A H ξ → ξ ∈ l) (good : ∀ ξ ∈ l, H ξ ∉ bad A Commits ξ (before l ξ) H)
    (acc : cl.Accepts b A H) (early : ∀ i, Early Commits H.base (cl.adv i) (cl.tag i) (v i)) : ∑ i, v i = cl.V := by
  have ex : ∀ i, ∃ μ : Fin sp.M2 ⊕ cl.Rows → F, cl.L H i μ = cl.U H i ∧
      (cl.adv i).Straight A H.base.vectors ∧ (cl.Φ H i).Words A H = {fun r => μ (.inr (.inl r))} ∧
      (∀ r, (cl.adv i).Bound A H.base.vectors ((cl.adv i).row _ r) (μ (.inl r))) ∧
      ∀ r, cl.rel b H i r (·.elim (μ (.inl sp.iv)) fun r => μ (.inr (.inl r))) = cl.val b H i r := fun i => by
    obtain ⟨o, e⟩ : ∃ o : Opening ((cl.input b A H i).stmt A H.base.vectors).toRows,
        (cl.input b A H i).L o.word = _ := by
      by_contra hc; exact base_good good (reads _ (.inr ⟨i, .inl rfl⟩)) ⟨hc, _, acc.2.1 i⟩
    obtain ⟨a, w⟩ := Core.party good hv cl.toCore (fun ξ h => reads ξ (.inl h)) i o .inl (fun _ => rfl) (fun _ => rfl)
      (congrArg Prod.fst e)
    refine ⟨o.word ∘ Sum.map id .inl, congrArg Prod.fst e, a, w, fun r => opening_bound o (.inl r), fun r => ?_⟩
    by_contra ne
    refine good _ (reads _ (.inr ⟨i, .inr rfl⟩)) ⟨a, _, _, fun t => o.word (.inr (.inr t)), w,
      opening_bound o (.inl sp.iv), fun t => opening_bound o (.inr (.inr t)),
      ⟨r, fun h => ne ((trace_traceForm _ _).symm.trans h)⟩, fun t => .trans (congrArg _ ?_) (acc.2.2 i t)⟩
    refine .trans ?_ (congrFun (congrArg Prod.snd e) t)
    refine (congrArg _ (sum_congr rfl fun r _ => ?_)).trans (congrArg _ (LinearMap.sum_apply _ _ _).symm)
    exact congrArg (fun μ => cl.γ b H i t r • traceForm (cl.rel b H i r) μ) (funext fun x => by cases x <;> rfl)
  choose μ e st hw hb' hr using ex
  refine Core.balance good hv cl.toCore (fun ξ h => reads ξ (.inl h)) (b.coord 0) (by simp [← hb]) v acc.1 early _
    (fun i => μ i (.inl sp.iv) + (cl.adv i).off sp.iv) (fun i => μ i (.inl sp.iw) + (cl.adv i).off sp.iw) st hw
    (fun i => by rw [Advert.Word, add_sub_cancel_right]; exact hb' i _)
    (fun i => by rw [Advert.Word, add_sub_cancel_right]; exact hb' i _) (fun i => ?_) (fun i j h => ?_) fun i => ?_
  · have : μ i (.inl sp.iw) + cl.x0 H i * μ i (.inl sp.iv) = _ - _ - _ := congrArg (·.1) (e i)
    linear_combination -this
  · exact b.ext_elem fun t => (hr i (some (⟨j, h.symm⟩, t))).symm
  · have : b.coord 0 (μ i (.inl sp.iv)) + (∑ j with j ≠ i, sp.pad _ i j.1) (fun r => μ i (.inr (.inl r))) = _ - _ :=
      hr i none
    rw [LinearMap.sum_apply] at this
    rw [map_add]; linear_combination -this
end CloseD

def readsD (a : Σ cl : CloseD sp CW Dg Msg, Fin cl.k → ℤ) := a.1.Reads b A H
def winsD (a : Σ cl : CloseD sp CW Dg Msg, Fin cl.k → ℤ) : Prop :=
  a.1.Accepts b A H ∧ (∀ i, Early Commits H.base (a.1.adv i) (a.1.tag i) (a.2 i)) ∧ ∑ i, a.2 i ≠ a.1.V

/-- Theorem 6, balance: the bound of Theorem 5, for a basis (1, θ) of F over k₀. -/
theorem balance_digits [Finite Dg] {nw : ℕ} (hv : sp.Valid) (hb : b 0 = 1)
    (G : Generator F (Set.Ico (-2 ^ 51 : ℤ) (2 ^ 51)) 52 nw) (H0 : OracleT sp (Bits 568) Dg Msg)
    (Dom : Finset (QueryT sp (Bits 568) Dg Msg)) (Q : ℕ) (T : Setup sp.toScheme 52 nw → Alg _ _ _)
    (hT : ∀ s, (T s).Within Dom Q (orReads (readsD b) s.1)) :
    dens {p : Setup sp.toScheme 52 nw × Oracles H0 Dom |
      orWins (winsD b) p.1.1 (G.Commits p.1.2) p.2.1 ((T p.1).run p.2.1)} ≤
      1 / 2 ^ 133 + sp.δA + (Q * sp.ε + Q ^ 2 / Nat.card Dg) :=
  bound hv (by rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun]; simp) G H0 Dom Q T _ _ hT
    fun _ _ _ a _ reads good => by
      rcases a with a | ⟨cl, v⟩
      exacts [base_loses hv a reads good, fun ⟨a, c, e⟩ => e (cl.balance hv hb v reads good a c)]
end digits

#print axioms CloseT.balance
#print axioms balance_ties
#print axioms CloseD.balance
#print axioms balance_digits
end FieldChallenge.Tied
