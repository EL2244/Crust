import FlatLedger.ParameterSet
import FlatLedger.PaymentProofClaims
/-! The flat ledger's IOP at its sizes on a row system with a witness: four bits in one row, one gate of degree 4 that holds the
truth table X of the statement, and 128 copy rows that put the bits into the word. The honest prover, on one oracle of the flat ledger's honest set. -/
open Finset Classical Polynomial
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section
namespace LedgerJoin.GateIop
open FlatLedger.PaymentProof
def R0 : Rows GK := (rows_exist 3 le_rfl (by norm_num)).choose
theorem cel_ex : ∃ c : Fin 16 × Fin 8 → Pt GK, Function.Injective c ∧ ∀ y, (∀ i, c y i ∈ R0.D i) ∧ c y 2 ≠ R0.ν := by
  obtain ⟨e0⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 16) (β := R0.D 0) (by simp [R0.c0])
  obtain ⟨e1⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 8) (β := R0.D 1) (by simp [R0.c1])
  obtain ⟨t, ht, ne⟩ := exists_mem_ne (show 1 < #(R0.D 2) by have := R0.c2; omega) R0.ν
  exact ⟨fun y => ![e0 y.1, e1 y.2, t], fun y y' e => Prod.ext (e0.injective (Subtype.ext (congrFun e 0)))
    (e1.injective (Subtype.ext (congrFun e 1))), fun y => ⟨fun i => by fin_cases i; exacts [(e0 y.1).2, (e1 y.2).2, ht], ne⟩⟩
def cel (y : Unit × Fin 16 × Fin 8) : Pt GK := cel_ex.choose y.2
theorem cel_inj : Function.Injective cel := fun _ _ e => Prod.ext rfl (cel_ex.choose_spec.1 e)
def ix : Option (Unit × Fin 16 × Fin 8) ≃ Fin 129 := Fintype.equivFinOfCardEq (by simp)
def plc (j : Fin 7) : Option (Fin 8 × Fin 1664) := if j.1 < 4 then some (j.castSucc, 16) else none
abbrev B4 := Fin 4 → F2
abbrev Cy := Unit × Fin 16 × Fin 8
def a0 : Pt GK := cel ((), 0, 0)
def en (i : Fin 5) : Fin 1664 := ⟨16 + i, by omega⟩
def cp (y : Cy) : Option (Fin 4) := if h : y.2.2 = 0 ∧ y.2.1.1 < 4 then some ⟨_, h.2⟩ else none
def sy : B4 ⊕ Fin 5 → MvPolynomial (Fin 1664 ⊕ R0.Nc) GK
  | .inl s => ∏ i : Fin 4, (MvPolynomial.X (.inl (en i.succ)) + MvPolynomial.C (algebraMap F2 GK (1 + s i)))
  | .inr i => MvPolynomial.X (.inl (en i))
def Γ (X : B4 → Prop) : Option Cy → Pt GK → B4 ⊕ Fin 5 → GK
  | none, a, s => if a = a0 then s.elim (fun s => if X s then 1 else 0) 0 else 0
  | some y, a, s => (if a = cel y then if s = .inr 0 then 1 else 0 else 0) -
      if a = a0 then (cp y).elim 0 fun i => if s = .inr i.succ then 1 else 0 else 0
abbrev R : Rows (B4 → Prop) :=
  { R0 with
    Ic := Unit, fI := inferInstance, Eq := Option (Unit × Fin 16 × Fin 8), fEq := inferInstance
    nv := 129, mon := fun ι => Finsupp.single (ix ι) 1
    mon_inj := (Finsupp.single_left_injective one_ne_zero).comp ix.injective, mon_ne := fun _ => by simp
    mon_deg := fun _ => by simp
    lc := Function.partialInv cel
    lc_inj := fun _ _ _ h h' => ((Function.partialInv_of_injective cel_inj _ _).1 h).symm.trans
      ((Function.partialInv_of_injective cel_inj _ _).1 h')
    Sy := B4 ⊕ Fin 5, fSy := inferInstance, sym := sy
    sym_deg := fun s => by
      cases s
      · refine (MvPolynomial.totalDegree_finset_prod _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ =>
          (MvPolynomial.totalDegree_add _ _).trans (by simp [-map_add])).trans (by simp))
      · simp [sy]
    blind := fun s j hj h => by
      have k : ∀ i, Sum.inl j ∉ (MvPolynomial.X (.inl (en i)) : MvPolynomial (Fin 1664 ⊕ R0.Nc) GK).vars := fun i h => by
        simp only [MvPolynomial.vars_X, mem_singleton, Sum.inl.injEq] at h
        subst h; simp [en] at hj
      cases s
      · obtain ⟨i, -, h⟩ := mem_biUnion.1 (MvPolynomial.vars_prod _ h)
        exact k _ (by simpa [-map_add] using MvPolynomial.vars_add_subset _ _ h)
      · exact k _ h
    Γ := Γ, y := fun _ ι => if ι = none then 1 else 0 }
abbrev Q := R.par
/-- The four bits, read from the rows. -/
def b4 (w : Q.Wit) : B4 := fun i => w a0 (en i.succ)
theorem cel_mem (y) : cel y ∈ Q.cells := Q.mem_cells.2 (cel_ex.choose_spec.2 y.2)
theorem lhs0 (X w) : Q.lhs X w none = if X (b4 w) then 1 else 0 := by
  rw [FlatLedger.PaymentProof.Par.lhs, sum_eq_single a0 (fun a _ n => by simp [Γ, n]) fun n => absurd (cel_mem _) n, Fintype.sum_sum_type]
  have e : ∀ s : B4, ∏ i : Fin 4, (algebraMap F2 GK (w a0 (en i.succ)) + algebraMap F2 GK (1 + s i)) = if s = b4 w then 1 else 0 := fun s => by
    simp only [← map_add, ← map_prod]
    split_ifs with c
    · rw [prod_eq_one fun i _ => by rw [c]; exact (by decide : ∀ a : F2, a + (1 + a) = 1) _, map_one]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 c
      rw [prod_eq_zero (mem_univ i) ((by decide : ∀ a b : F2, b ≠ a → a + (1 + b) = 0) _ _ hi), map_zero]
  simp only [Γ, sy, if_true, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, map_prod,
    MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_C, e, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ]
theorem lhs1 (X w y) : Q.lhs X w (some y) = algebraMap F2 GK (w (cel y) 16 - (cp y).elim 0 (b4 w)) := by
  simp only [FlatLedger.PaymentProof.Par.lhs, Γ, sub_mul, sum_sub_distrib, map_sub]
  rw [sum_eq_single (cel y) (fun a _ n => by simp [n]) fun n => absurd (cel_mem _) n,
    sum_eq_single a0 (fun a _ n => by simp [n]) fun n => absurd (cel_mem _) n]
  cases cp y <;> simp [sy, b4] <;> rfl
/-- The rows hold only if the table accepts the bits, and they copy the bits into the word. -/
theorem sound {X w} (h : Q.Rel X w) : X (b4 w) ∧ ∀ y, w (cel y) 16 = (cp y).elim 0 (b4 w) :=
  ⟨by_contra fun c => by simpa [lhs0, c] using h.2 none, fun y => by simpa [lhs1, sub_eq_zero] using h.2 (some y)⟩
/-- The rows of the bits s. -/
def wt (s : B4) : Q.Wit := fun a j => if j = 16 then ((Function.partialInv cel a).bind cp).elim 0 s else
  if h : a = a0 ∧ ∃ i : Fin 4, en i.succ = j then s h.2.choose else 0
theorem b4_wt (s) : b4 (wt s) = s := funext fun i => by
  have ex : a0 = a0 ∧ ∃ i' : Fin 4, en i'.succ = en i.succ := ⟨rfl, i, rfl⟩
  rw [b4, wt, if_neg (fun c => by have : 16 + (i.1 + 1) = 16 := congrArg Fin.val c; omega), dif_pos ex]
  have : 16 + (ex.2.choose.1 + 1) = 16 + (i.1 + 1) := congrArg Fin.val ex.2.choose_spec
  exact congrArg s (Fin.ext (by omega))
theorem lhs_wt (X s y) : Q.lhs X (wt s) (some y) = 0 := by
  rw [lhs1, b4_wt, wt, if_pos rfl, Function.partialInv_left cel_inj]; simp
theorem met {X : B4 → Prop} {s} (h : X s) : Q.Rel X (wt s) := by
  refine ⟨fun a ha => funext fun j => ?_, fun ι => ?_⟩
  · have : Function.partialInv cel a = none := Option.map_eq_none_iff.1 ha
    rw [wt, this, dif_neg fun c => by rw [c.1, a0, Function.partialInv_left cel_inj] at this; cases this]; simp
  · cases ι
    · rw [lhs0, b4_wt, if_pos h]; rfl
    · exact lhs_wt _ _ _
/-- An oracle of the honest prover on the bits s. -/
def orc (s : B4) : Q.Orc := (R.hid.hon_nonempty (met (X := fun _ => True) (s := s) trivial)).some.1
theorem hon (s) : R.hid.Hon (wt s) (orc s) := (R.hid.hon_nonempty (met (X := fun _ => True) (s := s) trivial)).some.2
/-- Its messages: the answer to the coins of rounds 0 to i. -/
def ans (X : B4 → Prop) (s : B4) (ρ : ℕ → Q.Chal) : ℕ → Q.Msg
  | 0 => ⟨Q.gg (ρ 0).α (orc s), Lagrange.interpolate univ id (Q.T0 X (ρ 0).u (Q.tab (orc s).1)), 0, 0, 0⟩
  | 1 => ⟨0, Lagrange.interpolate univ id (Q.T1 X (ρ 0).u (Q.tab (orc s).1) (ρ 1).r0), 0, 0, 0⟩
  | 2 => ⟨0, Lagrange.interpolate univ id (Q.T2 X (ρ 0).u (Q.tab (orc s).1) (ρ 1).r0 (ρ 2).r1), 0, 0, 0⟩
  | 3 => ⟨0, 0, Q.w (Q.tab (orc s).1) ![(ρ 1).r0, (ρ 2).r1, (ρ 3).r2], Q.w0 (Q.tab (orc s).1) ![(ρ 1).r0, (ρ 2).r1, (ρ 3).r2], 0⟩
  | _ => ⟨0, 0, 0, 0, Q.zz ![(ρ 1).r0, (ρ 2).r1, (ρ 3).r2] (ρ 4).θ (ρ 4).ξ (orc s).1⟩
theorem ans_loc (X s) {ρ ρ'} (i) (h : ∀ j ≤ i, ρ j = ρ' j) : ans X s ρ i = ans X s ρ' i := by
  rcases i with _ | _ | _ | _ | i <;> simp (disch := omega) only [ans, zero_add, Nat.reduceAdd, h]
open FlatLedger.PaymentProof.Par in
theorem pass {X : B4 → Prop} {s} (ρ : Q.Coins) (c : X s ∨ ρ.u (ix none) = 0) : Q.Accept X ρ (Q.view X ρ (orc s)) := by
  have h := hon s
  obtain ⟨⟨a1, -, a3, a4, -, -, -, -, a9⟩, a⟩ := R.hid.complete (met (X := fun _ => True) trivial) h ρ
  refine ⟨⟨a1, fun i => ?_, a3, a4, ?_, ?_, ?_, ?_, a9⟩, a⟩
  · obtain ⟨p, d, e⟩ := TT_pd X ρ.u ρ.r (Q.tab (orc s).1) i
    exact (congrArg natDegree (poly_of (d.trans_lt (R.hid.dq i)) e)).trans_le d
  · simp only [view, poly_eval, TT, Matrix.cons_val_zero]
    rw [Q.total, h.pad, add_zero]
    refine sum_congr rfl fun ι _ => ?_
    rw [R.hid.lhs_eq h.cell]
    rcases c with c | c
    · rw [(met c).2]
    · cases ι
      · simp [lam, c]
      · rw [lhs_wt]; rfl
  · simp only [view, poly_eval]; rfl
  · simp only [view, poly_eval]; rfl
  · simp only [view, poly_eval]
    exact congrArg (Q.Φ X ρ.u (Q.tab (orc s).1)) (eta ρ.r)
/-- Completeness; on a false table the same prover passes when one coin is 0. -/
theorem accept {X : B4 → Prop} {s} (ρ : ℕ → Q.Chal) (c : X s ∨ (ρ 0).u (ix none) = 0) (f) (hf : ∀ p < Q.ℓ, f p = Q.colAt (orc s) p) :
    Q.V X [(ρ 4, ans X s ρ 4), (ρ 3, ans X s ρ 3), (ρ 2, ans X s ρ 2), (ρ 1, ans X s ρ 1), (ρ 0, ans X s ρ 0)] (ρ 5) f := by
  refine (FlatLedger.PaymentProof.Par.V_iff R.half X _ _ _ _ _ _ _).2 (cast (congrArg _ ?_) (pass (FlatLedger.PaymentProof.Par.coinsOf (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) c))
  refine FlatLedger.PaymentProof.Par.View.ext rfl (funext fun i => ?_) rfl rfl rfl (funext fun q => (hf _ (Q.pt_lt _ _)).symm)
  fin_cases i <;> rfl
/-- Messages as vectors. -/
abbrev Vec := (Fin 16384 → GF) × (Fin 16384 → GK) × (Fin 1664 → GK) × (Fin 1664 → GK) × (Fin 16384 → GB)
def toV (m : Q.Msg) : Vec := (toFn _ m.g, toFn _ m.p, m.v, m.v0, toFn _ m.z)
def ofV (v : Vec) : Q.Msg := ⟨ofFn _ v.1, ofFn _ v.2.1, v.2.2.1, v.2.2.2.1, ofFn _ v.2.2.2.2⟩
theorem of_to (X s ρ i) : ofV (toV (ans X s ρ i)) = ans X s ρ i := by
  have k : ∀ m : Q.Msg, m.g.natDegree < 16384 → m.p.natDegree < 16384 → m.z.natDegree < 16384 → ofV (toV m) = m := fun m a b c => by
    simp only [ofV, toV, ofFn_comp_toFn_eq_id_of_natDegree_lt a, ofFn_comp_toFn_eq_id_of_natDegree_lt b,
      ofFn_comp_toFn_eq_id_of_natDegree_lt c]
  have z : ∀ {A : Type} [Semiring A], (0 : A[X]).natDegree < 16384 := by simp
  obtain ⟨⟨a1, -, a3, -⟩, -⟩ := pass (X := fun _ => True) (s := s) (FlatLedger.PaymentProof.Par.coinsOf (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) (.inl trivial)
  have p : ∀ i, (Lagrange.interpolate univ id (Q.TT X (ρ 0).u ![(ρ 1).r0, (ρ 2).r1, (ρ 3).r2] (Q.tab (orc s).1) i)).natDegree < 16384 := fun i => by
    obtain ⟨p, d, e⟩ := FlatLedger.PaymentProof.Par.TT_pd X (ρ 0).u ![(ρ 1).r0, (ρ 2).r1, (ρ 3).r2] (Q.tab (orc s).1) i
    refine ((congrArg natDegree (FlatLedger.PaymentProof.Par.poly_of (d.trans_lt (R.hid.dq i)) e)).trans_le d).trans_lt ?_
    have := (R.card_le i).2
    show 5 * (#(R.D i) - 1) < _; omega
  rcases i with _ | _ | _ | _ | i
  exacts [k _ ((natDegree_le_of_degree_le a1.le).trans_lt (by norm_num [FlatLedger.PaymentProof.Par.kk])) (p 0) z, k _ z (p 1) z, k _ z (p 2) z, k _ z z z,
    k _ z z ((natDegree_le_of_degree_le a3.le).trans_lt (by rw [rkK]; norm_num [FlatLedger.PaymentProof.Par.kk]))]
end LedgerJoin.GateIop
