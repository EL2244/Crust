import SetW.WalletProof
/-! Rows that hold a fixed key in W's layout and test one bit of the statement; the honest prover, compiled. -/
open Finset Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section
namespace SetW
open QueryEngine FlatLedger.PaymentProof LedgerJoin
section prover
variable {Inst : Type} {P : Par F2 GB GK G32 Inst} (S : Sev P) (X : Inst) (ω : P.Orc)
/-- The answer to the coins of rounds 0 to i. -/
def ans (ρ : ℕ → S.Chal) : ℕ → P.Msg
  | 0 => ⟨S.gg (ρ 0).1 ω, 0, 0, 0, 0⟩
  | 1 => ⟨0, Lagrange.interpolate univ id (P.T0 X (ρ 1).2.2.u (P.tab ω.1)), 0, 0, 0⟩
  | 2 => ⟨0, Lagrange.interpolate univ id (P.T1 X (ρ 1).2.2.u (P.tab ω.1) (ρ 2).2.2.r0), 0, 0, 0⟩
  | 3 => ⟨0, Lagrange.interpolate univ id (P.T2 X (ρ 1).2.2.u (P.tab ω.1) (ρ 2).2.2.r0 (ρ 3).2.2.r1), 0, 0, 0⟩
  | 4 => ⟨0, 0, P.w (P.tab ω.1) ![(ρ 2).2.2.r0, (ρ 3).2.2.r1, (ρ 4).2.2.r2], P.w0 (P.tab ω.1) ![(ρ 2).2.2.r0, (ρ 3).2.2.r1, (ρ 4).2.2.r2], 0⟩
  | _ => ⟨0, 0, 0, 0, ∑ i, S.mult ![(ρ 2).2.2.r0, (ρ 3).2.2.r1, (ρ 4).2.2.r2] (ρ 5).2.2.θ (ρ 5).2.2.ξ (ρ 5).2.1 i * ω.1 i⟩
theorem ans_loc {ρ ρ'} (i) (h : ∀ j ≤ i, ρ j = ρ' j) : ans S X ω ρ i = ans S X ω ρ' i := by
  rcases i with _ | _ | _ | _ | _ | i <;> simp (disch := omega) only [ans, zero_add, Nat.reduceAdd, h]
variable {S X ω} {H : P.Hid} {wt} (rel : P.Rel X wt) (hon : S.Hon H wt ω) (ρ : ℕ → S.Chal)
include rel hon
theorem checks : S.Accept X (ρ 0).1 (ρ 5).2.1 (Par.coinsOf (ρ 1).2.2 (ρ 2).2.2 (ρ 3).2.2 (ρ 4).2.2 (ρ 5).2.2 (ρ 6).2.2)
    (S.view X (ρ 0).1 (ρ 5).2.1 (Par.coinsOf (ρ 1).2.2 (ρ 2).2.2 (ρ 3).2.2 (ρ 4).2.2 (ρ 5).2.2 (ρ 6).2.2) ω) := S.complete _ _ _ rel hon
/-- Completeness, also on a statement X' with the same tables when the batched right sides agree. -/
theorem accept {X' : Inst} (γ : P.Γ X' = P.Γ X) (y : ∑ ι, P.lam (ρ 1).2.2.u ι * P.y X' ι = ∑ ι, P.lam (ρ 1).2.2.u ι * P.y X ι) (f)
    (hf : ∀ p < P.ℓ, f p = P.colAt ω p) : S.V X' [(ρ 5, ans S X ω ρ 5), (ρ 4, ans S X ω ρ 4), (ρ 3, ans S X ω ρ 3), (ρ 2, ans S X ω ρ 2),
      (ρ 1, ans S X ω ρ 1), (ρ 0, ans S X ω ρ 0)] (ρ 6) f := by
  obtain ⟨⟨a, b⟩, c⟩ := checks rel hon ρ
  refine (S.V_iff X' _ _ _ _ _ _ _ _).2 ⟨⟨a, b.dg, fun i => ?_, b.dz, b.dv, b.c1.trans y.symm, b.c2, b.c2', b.c3.trans (by
    simp only [Par.gate, γ]; rfl), b.c4⟩, fun q => by dsimp only; rw [hf _ (P.pt_lt _ _)]; exact c q⟩
  have := b.dp i
  fin_cases i <;> exact this
theorem ans_deg (n : ℕ) (a : P.kk + S.m ≤ n) (b : ∀ i, P.d i < n) (c : P.kk + 128 * P.μ ≤ n) (i) :
    (ans S X ω ρ i).g.natDegree < n ∧ (ans S X ω ρ i).p.natDegree < n ∧ (ans S X ω ρ i).z.natDegree < n := by
  obtain ⟨⟨g, k⟩, -⟩ := checks rel hon ρ
  have n0 : 0 < n := (Nat.zero_le _).trans_lt (b 0)
  have z : ∀ {A : Type} [Semiring A], (0 : A[X]).natDegree < n := by intros; simpa
  have d : ∀ {A : Type} [Semiring A] {p : A[X]} {m : ℕ}, p.degree < m → m ≤ n → p.natDegree < n := fun {A} _ p m h l => by
    by_cases e : p = 0
    exacts [e ▸ z, ((natDegree_lt_iff_degree_lt e).2 h).trans_le l]
  rcases i with _ | _ | _ | _ | _ | i
  exacts [⟨d g a, z, z⟩, ⟨z, (k.dp 0).trans_lt (b 0), z⟩, ⟨z, (k.dp 1).trans_lt (b 1), z⟩, ⟨z, (k.dp 2).trans_lt (b 2), z⟩, ⟨z, z, z⟩,
    ⟨z, z, d k.dz (by rw [rkK]; exact c)⟩]
end prover

def R0 : Rows GK := (rows_exist 3 le_rfl (by norm_num)).choose
theorem cel_ex : ∃ c : Fin 16 × Fin 16 → Pt GK, Function.Injective c ∧ ∀ y, (∀ i, c y i ∈ R0.D i) ∧ c y 2 ≠ R0.ν := by
  obtain ⟨e0⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 16) (β := R0.D 0) (by simp [R0.c0])
  obtain ⟨e1⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 16) (β := R0.D 1) (by simp [R0.c1])
  obtain ⟨t, ht, ne⟩ := exists_mem_ne (show 1 < #(R0.D 2) by have := R0.c2; omega) R0.ν
  exact ⟨fun y => ![e0 y.1, e1 y.2, t], fun y y' e => Prod.ext (e0.injective (Subtype.ext (congrFun e 0)))
    (e1.injective (Subtype.ext (congrFun e 1))), fun y => ⟨fun i => by fin_cases i; exacts [(e0 y.1).2, (e1 y.2).2, ht], ne⟩⟩
/-- The cell of component u of polynomial i. -/
def cel : Fin 16 × Fin 16 → Pt GK := cel_ex.choose
theorem cel_inj : Function.Injective cel := cel_ex.choose_spec.1
def ix : Option (Fin 16 × Fin 16) ≃ Fin 257 := Fintype.equivFinOfCardEq (by simp)
variable {Inst : Type} (ok : Inst → Prop) (ky : Fin 16 × Fin 16 → F2)
/-- 256 equations put ky at entry 16 of the components of phase 0 of 16 polynomials; one more says that ok holds. -/
abbrev rows : Rows Inst :=
  { R0 with
    Ic := Fin 16, fI := inferInstance, Sy := Unit, fSy := inferInstance, Eq := Option (Fin 16 × Fin 16), fEq := inferInstance
    sym := fun _ => MvPolynomial.X (.inl 16), sym_deg := fun _ => by simp
    blind := fun _ j hj h => by
      simp only [MvPolynomial.vars_X, mem_singleton, Sum.inl.injEq] at h
      subst h; exact absurd hj (by decide)
    Γ := fun _ ι a _ => if ι.map cel = some a then 1 else 0
    y := fun x ι => ι.elim (if ok x then 0 else 1) fun c => algebraMap F2 GK (ky c)
    nv := 257, mon := fun ι => Finsupp.single (ix ι) 1
    mon_inj := (Finsupp.single_left_injective one_ne_zero).comp ix.injective, mon_ne := fun _ => by simp
    mon_deg := fun _ => by simp
    lc := fun a => (Function.partialInv cel a).map fun c => (c.1, c.2, 0)
    lc_inj := fun a a' _ h h' => by
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨c', hc', e⟩ := Option.map_eq_some_iff.1 h'
      obtain rfl : c' = c := Prod.ext (congrArg (·.1) e) (congrArg (·.2.1) e)
      exact ((Function.partialInv_of_injective cel_inj _ _).1 hc).symm.trans ((Function.partialInv_of_injective cel_inj _ _).1 hc') }
theorem lhs (x w ι) : (rows ok ky).par7.lhs x w ι = ι.elim 0 fun c => algebraMap F2 GK (w (cel c) 16) := by
  rcases ι with _ | c
  · simp [Par.lhs]
  · rw [Par.lhs, sum_eq_single (cel c) (fun a _ n => by simp [n.symm])
      fun n => absurd ((rows ok ky).par7.mem_cells.2 (cel_ex.choose_spec.2 c)) n]
    simp
/-- If the rows hold then ok holds and the key is in place. -/
theorem rows_sound {x w} (h : (rows ok ky).par7.Rel x w) : ok x ∧ ∀ c, w (cel c) 16 = ky c :=
  ⟨by_contra fun n => by simpa [lhs, n] using h.2 none, fun c => by simpa [lhs] using h.2 (some c)⟩
def wt : (rows ok ky).par7.Wit := fun a j => if j = 16 then (Function.partialInv cel a).elim 0 ky else 0
theorem rows_met {x} (h : ok x) : (rows ok ky).par7.Rel x (wt ok ky) := by
  refine ⟨fun a ha => funext fun j => ?_, fun ι => ?_⟩
  · have : Function.partialInv cel a = none := Option.map_eq_none_iff.1 (Option.map_eq_none_iff.1 ha)
    simp [wt, this]
  · rw [lhs]
    rcases ι with _ | c
    · simp [h]
    · simp [wt, Function.partialInv_left cel_inj]
end SetW
