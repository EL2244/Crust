import Sylvanite.Witness.Quantum.Sanity
/-!
Quantum adversaries are stronger than classical ones: Deutsch's problem and search among four
points are solved with one query.
-/
open ENNReal Matrix
namespace Sylvanite.Quantum
open Final Final.Model

section Classical
variable {Q α : Type} {R : Q → Type}

theorem eval_of_no_query {c : Comp Q R α} (h : c.QBound 0) : ∃ p, ∀ H, c.eval H = p := by
  induction c with
  | pure a => exact ⟨_, fun _ => rfl⟩
  | query q k _ => simpa using h.of_query.1
  | sample p k ih =>
    choose f hf using fun b => ih b (h.of_sample b)
    exact ⟨p.bind f, fun H => by simp [hf]⟩

/-- One classical query: the answer is a random function of one value of `H`. -/
theorem one_query_le {I : Type} [Fintype I] (H : I → ∀ q, R q) (t : I → α) (b : ℝ≥0∞) [Nonempty Q]
    (hb : ∀ q (p : R q → PMF α), ∑ i, p (H i q) (t i) ≤ b) {c : Comp Q R α} (h : c.QBound 1) :
    ∑ i, c.eval (H i) (t i) ≤ b := by
  induction c with
  | pure a => exact hb (Classical.arbitrary Q) fun _ => PMF.pure a
  | query q k _ =>
    choose f hf using fun r => eval_of_no_query (h.of_query.2 r)
    simpa [hf] using hb q f
  | sample p k ih =>
    simp only [Comp.eval_sample, PMF.bind_apply]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp only [← Finset.mul_sum]
    exact ex_le_of_le p fun a _ => ih a (h.of_sample a)

end Classical

/-! ### One query with phase kickback -/

variable {X : Type} [Fintype X] [DecidableEq X]

def sgn (b : Bool) : ℂ := if b then -1 else 1

/-- The state `∑ s x |x⟩ (|0⟩ - |1⟩)` with signs `s`, normalised. -/
noncomputable def signed [Nonempty X] (s : X → Bool) : Ket (X × Bool) :=
  ⟨fun w => sgn (s w.1) * sgn w.2 * ((√(2 * Fintype.card X))⁻¹ : ℝ), by
    have h : ∀ b, ‖sgn b‖ = 1 := fun b => by cases b <;> simp [sgn]
    have : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    simp only [norm_mul, h, one_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs]
    rw [Real.sq_sqrt (by positivity)]
    simp
    field_simp⟩

variable [Nonempty X]

variable (X) in
noncomputable def kickReg : Reg X := { W := X × Bool, D := Finset.univ, init := signed fun _ => false }

/-- `|x, y⟩ ↦ |x, y ⊕ H x⟩`. -/
noncomputable def kick : Query (fun _ : X => Bool) (kickReg X) :=
  .std _ (Equiv.refl _) (fun x => some ⟨x, Finset.mem_univ x⟩) fun _ r =>
    Function.Involutive.toPerm (· ^^ r) fun y => by cases y <;> cases r <;> rfl

theorem perm_kick (H : X → Bool) : (kickReg X).init.perm (kick.σ H) = signed H := by
  apply Subtype.ext
  funext ⟨x, y⟩
  show sgn false * sgn (y ^^ H x) * _ = sgn (H x) * sgn y * _
  cases y <;> cases H x <;> simp [sgn]

theorem eval_readAll_mem {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Nonempty (R q)]
    (H : ∀ q, R q) (l : List Q) :
    ∃ H', (readAll Comp.ask l).eval H = PMF.pure H' ∧ ∀ q ∈ l, H' q = H q := by
  induction l with
  | nil => exact ⟨_, rfl, by simp⟩
  | cons q l ih =>
    obtain ⟨H', e, h⟩ := ih
    refine ⟨Function.update H' q (H q), by simp [readAll, e], fun x hx => ?_⟩
    by_cases e : x = q
    · subst e; simp
    · rw [Function.update_of_ne e, h x (by simpa [e] using hx)]

/-- One query, then the instrument `I`. -/
noncomputable def kickThen (I : Instr (X × Bool)) :
    Prog (fun _ : X => Bool) (kickReg X) X (fun _ => Bool) (Fin I.n) :=
  .query (.inl (.query kick)) fun _ => Comp.ask (Q := Op _ (kickReg X) ⊕ X) (R := SumR OpR _)
    (.inl (.act I))

theorem kickThen_cost (I : Instr (X × Bool)) : (kickThen I).Cost (weight 1 fun _ => 1) 1 :=
  .query' (n := 0) (fun _ => Comp.Cost.ask _) le_rfl

theorem eval_kickThen (I : Instr (X × Bool)) (H : X → Bool) (i)
    (h : I.K i *ᵥ (signed H).1 = (signed H).1) :
    (den Comp.ask (kickThen I)).eval H = PMF.pure i := by
  obtain ⟨H', e, h'⟩ := eval_readAll_mem H (kickReg X).D.toList
  obtain rfl : H' = H := funext fun x => h' x (Finset.mem_toList.2 (Finset.mem_univ x))
  simp only [den, kickThen, Comp.sim_query, Comp.sim_ask, step, Comp.eval_map, Comp.eval_bind, e,
    PMF.pure_map, PMF.pure_bind, Comp.eval_coin, perm_kick]
  exact (congrArg _ (I.born_of_unit _ _ i h)).trans (PMF.pure_map _ _)

/-! ### Deutsch's problem -/

/-- The measurement in the basis `|+⟩, |-⟩` of the input register. -/
noncomputable def deutschI : Instr (Bool × Bool) :=
  .projective (n := 2)
    (fun i => of fun a b => if a.2 = b.2 then (if i = 1 ∧ a.1 ≠ b.1 then -1 else 1) / 2 else 0)
    (fun i => by
      ext ⟨a, b⟩ ⟨c, d⟩; fin_cases i <;> cases a <;> cases b <;> cases c <;> cases d <;> simp)
    (fun i => by
      ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases i <;> cases a <;> cases b <;> cases c <;> cases d <;>
        simp [mul_apply, Fintype.sum_prod_type] <;> norm_num)
    (by
      ext ⟨a, b⟩ ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> simp [Matrix.sum_apply, one_apply] <;> norm_num)

/-- Whether `H` is balanced. -/
def parity (H : Bool → Bool) : Fin 2 := if H false = H true then 0 else 1

theorem deutsch_quantum (H : Bool → Bool) :
    (den Comp.ask (kickThen deutschI)).eval H = PMF.pure (parity H) := by
  refine eval_kickThen deutschI H (parity H) ?_
  funext ⟨a, b⟩
  cases h0 : H false <;> cases h1 : H true <;> cases a <;> cases b <;>
    simp [deutschI, Instr.projective, parity, mulVec, dotProduct, Fintype.sum_prod_type, signed,
      sgn, h0, h1] <;> ring

theorem deutsch_classical {c : Comp Bool (fun _ => Bool) (Fin 2)} (h : c.QBound 1) :
    Ex (PMF.uniformOfFintype (Bool → Bool)) (fun H => c.eval H (parity H)) ≤ 1 / 2 := by
  have := one_query_le (fun H : Bool → Bool => H) parity 2 (fun q p => by
    have s : ∀ r, p r 0 + p r 1 = 1 := fun r => by
      rw [← PMF.tsum_coe (p r), tsum_fintype, Fin.sum_univ_two]
    rw [← (piFinTwoEquiv fun _ => Bool).symm.trans (Equiv.piCongrLeft' _ finTwoEquiv) |>.sum_comp]
    refine le_of_eq_of_le ?_ ((congrArg₂ (· + ·) (s false) (s true)).trans one_add_one_eq_two).le
    cases q <;> simp [Fintype.sum_prod_type, parity, finTwoEquiv, add_comm, add_left_comm]) h
  simp only [Ex, tsum_fintype, PMF.uniformOfFintype_apply, ← Finset.mul_sum]
  refine (mul_le_mul_right this _).trans (le_of_eq ?_)
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ]
  rw [show ((2 ^ 2 : ℕ) : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one, one_div]

/-- The game in a model: the adversary names the parity of the random function. -/
noncomputable def deutschGame {M : Model Bool fun _ => Bool} (A : M.Prog (Fin 2)) : M.Prog Bool := do
  let b ← A
  let x ← hon (Comp.ask false)
  let y ← hon (Comp.ask true)
  pure (b = if x = y then 0 else 1)

/-- One quantum query wins with certainty. -/
theorem deutsch_qrom :
    (qrom _ (kickReg Bool)).run (deutschGame (kickThen deutschI)) = PMF.pure true := by
  rw [qrom_run_den, out, lazy_eq_eager_unif, 
    ← PMF.bind_const (PMF.uniformOfFintype (Bool → Bool)) (PMF.pure true)]
  congr 1
  funext H
  have := congrArg (PMF.map fun b => decide (b = parity H)) (deutsch_quantum H)
  simp only [den, Comp.eval_map, PMF.pure_map, decide_true] at this
  rw [← this]
  simp only [den, deutschGame, Comp.eval_map]
  erw [Comp.sim_bind, Comp.eval_bind, PMF.map_bind, PMF.map_comp]
  exact congrArg _ (funext fun a => PMF.pure_map _ _)

/-- One classical query wins with probability at most one half. -/
theorem deutsch_rom {A : (rom Bool fun _ => Bool).Prog (Fin 2)}
    (h : A.Cost (Sum.elim Empty.elim fun _ => 1) 1) : (rom _ _).run (deutschGame A) true ≤ 1 / 2 := by
  let g : ∀ q : Empty ⊕ Bool, Comp Bool (fun _ => Bool) (SumR Empty.elim (fun _ => Bool) q) := fun
    | .inl e => e.elim
    | .inr q => Comp.ask q
  have run : ∀ c : (rom Bool fun _ => Bool).Prog Bool, (rom _ _).run c =
      (PMF.uniformOfFintype (Bool → Bool)).bind (Comp.subst g c).eval := fun c => by
    rw [← lazy_eq_eager_unif]
    erw [Comp.run_subst]
    refine (PMF.pure_bind _ _).trans (congrArg _ (congrFun (congrFun (congrArg _ ?_) c) []))
    funext q s
    rcases q with e | q
    · exact e.elim
    · exact (Comp.run_ask _ _ _).symm
  refine le_trans (le_of_eq ?_) (deutsch_classical (c := Comp.subst g A)
    (Comp.Cost.subst (fun q => ?_) h))
  · rw [run, PMF.bind_apply, Ex]
    refine tsum_congr fun H => congrArg _ ?_
    have : (Comp.subst g (deutschGame A)).eval H =
        ((Comp.subst g A).eval H).map fun b => decide (b = parity H) := by
      simp only [deutschGame]
      erw [Comp.subst_bind, Comp.eval_bind]
      rfl
    rw [this, PMF.map_apply, tsum_eq_single (parity H)] <;> simp +contextual
  · rcases q with e | q
    · exact e.elim
    · exact Comp.Cost.ask _

/-! ### Search among four points -/

/-- The projections on the four states with one sign flipped: diffusion, then measurement. -/
noncomputable def groverI : Instr (Fin 4 × Bool) :=
  .projective (n := 4)
    (fun i => of fun a b => if a.2 = b.2 then sgn (a.1 = i) * sgn (b.1 = i) / 4 else 0)
    (fun i => by
      ext ⟨a, b⟩ ⟨c, d⟩
      cases b <;> cases d <;> by_cases h1 : a = i <;> by_cases h2 : c = i <;> simp [sgn, h1, h2])
    (fun i => by
      ext ⟨a, b⟩ ⟨c, d⟩
      have : ∀ x : Fin 4, sgn (x = i) * sgn (x = i) = 1 := fun x => by
        by_cases h : x = i <;> simp [sgn, h]
      have e : ∀ x : Fin 4, sgn (a = i) * sgn (x = i) / 4 * (sgn (x = i) * sgn (c = i) / 4) =
          sgn (a = i) * sgn (c = i) / 16 := fun x => by
        linear_combination sgn (a = i) * sgn (c = i) / 16 * this x
      cases b <;> cases d <;> simp [mul_apply, Fintype.sum_prod_type, e] <;> ring)
    (by
      ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases c <;> cases b <;> cases d <;>
        simp [Matrix.sum_apply, one_apply, Fin.sum_univ_four, sgn] <;> norm_num)

/-- The function that marks `m`. -/
def marks (m : Fin 4) (x : Fin 4) : Bool := x = m

theorem grover_quantum (m : Fin 4) :
    (den Comp.ask (kickThen groverI)).eval (marks m) = PMF.pure m := by
  refine eval_kickThen groverI (marks m) m ?_
  funext ⟨a, b⟩
  fin_cases m <;> fin_cases a <;> cases b <;>
    simp [groverI, Instr.projective, marks, mulVec, dotProduct, Fintype.sum_prod_type, signed,
      sgn, Fin.sum_univ_four] <;> ring

theorem grover_classical {c : Comp (Fin 4) (fun _ => Bool) (Fin 4)} (h : c.QBound 1) :
    Ex (PMF.uniformOfFintype (Fin 4)) (fun m => c.eval (marks m) m) ≤ 1 / 2 := by
  have := one_query_le marks id 2 (fun q p => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), ← one_add_one_eq_two]
    refine add_le_add (PMF.coe_le_one _ _) ?_
    rw [← PMF.tsum_coe (p false), tsum_fintype]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_))
      (Finset.sum_le_sum_of_subset (Finset.erase_subset q _))
    simp [marks, (Finset.ne_of_mem_erase hm).symm]) h
  simp only [Ex, tsum_fintype, PMF.uniformOfFintype_apply, ← Finset.mul_sum]
  refine (mul_le_mul_right this _).trans (le_of_eq ?_)
  rw [Fintype.card_fin, show ((4 : ℕ) : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one, one_div]

end Sylvanite.Quantum
