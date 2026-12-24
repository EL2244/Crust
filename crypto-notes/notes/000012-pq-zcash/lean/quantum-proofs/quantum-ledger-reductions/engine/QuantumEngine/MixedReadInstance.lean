import SelectionStatements
import QuantumEngine.ClassicalReplay
import QuantumEngine.BinaryFieldInstances
/-! A toy for the main bound with reads on: a prover in superposition of a true and a false statement, two rounds, one query.
The true statement has a valid word and is always accepted; the false one has none and is accepted on one bad coin. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 300
noncomputable section
namespace QueryEngine

open Classical
namespace MixedToy
section
variable {K : Type} [Fintype K] [Field K] [CharP K 2] [DecidableEq K] (Ω : Fin 1 → K)
/-- The bit c, with amplitude 1/√2 on each value, marks the false statement; the prover asks the point (c, none) and adds ⟨a, Ω⟩ to its register. -/
def T : Two (Bool × K) Unit Unit (Bool × Option K) (Vl K 1 Unit) where
  q := 1
  v _ := pm fun w => (w.1, w.2)
  asks _ w := {(w.1, none)}
  o _ g := pm fun w => (w.1, w.2 + (g (w.1, none)).1 ⬝ᵥ Ω)
  loc _ g z y w w' h := by
    have e : Function.update g z y (w'.1, none) = g (w'.1, none) :=
      Function.update_of_ne (fun e => h (by rw [← e]; exact mem_singleton_self _)) _ _
    simp only [pm, Matrix.of_apply, e]; congr
  nad _ _ := ()
  n _ _ := pm fun w => (w.1, w.2)
  uv _ := pm_uni Function.injective_id
  uo _ g := pm_uni fun ⟨a, x⟩ ⟨b, y⟩ e => by
    obtain rfl : a = b := congrArg Prod.fst e
    simpa using e
  un _ D := qm_uni (fun _ => ()) (σ := fun _ w => (w.1, w.2)) (fun _ => Function.injective_id) (fun _ _ => rfl) D
  i := gr (fun _ => ((√2)⁻¹ : ℝ)) fun _ => 0
  unit := by simp [gr, Fintype.sum_prod_type, apply_ite]
theorem real (H : Unit → Unit) (g : Bool × Option K → Vl K 1 Unit) :
    (T Ω).real H g = gr (fun _ => ((√2)⁻¹ : ℝ)) fun c => (g (c, none)).1 ⬝ᵥ Ω := by
  have b := qm_pm (W := Bool × K) (fun _ => ()) (σ := fun (_ : Option Unit) w => (w.1, w.2)) (fun _ _ => rfl) fun x => some (H x)
  show (pm _).mulVec ((qm (fun _ => ()) _ _).mulVec ((pm _).mulVec ((pm _).mulVec (gr _ _)))) = _
  erw [b, pm_gr, pm_gr, pm_gr, pm_gr]
  simp only [zero_add]
theorem pr (c : Bool) (S : Finset (Vl K 1 Unit)) :
    (T Ω).Pr (fun w g => w.1 = c ∧ w.2 = (g (c, none)).1 ⬝ᵥ Ω ∧ g (c, none) ∈ S) = S.card / Fintype.card (Vl K 1 Unit) / 2 := by
  have k : (∑ g : Bool × Option K → Vl K 1 Unit, if g (c, none) ∈ S then (1 : ℝ) else 0)
      = S.card / Fintype.card (Vl K 1 Unit) * Fintype.card (Bool × Option K → Vl K 1 Unit) := by
    rw [← (Equiv.funSplitAt (c, none) _).symm.sum_comp, Fintype.card_congr (Equiv.funSplitAt (c, none) _), Fintype.sum_prod_type,
      Fintype.card_prod (Vl K 1 Unit)]
    simp only [Equiv.funSplitAt_symm_apply, dif_pos, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_boole,
      filter_univ_mem]
    have : (Fintype.card (Vl K 1 Unit) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    push_cast; field_simp
  rw [Two.Pr, div_eq_iff (by positivity), sum_congr rfl fun H _ => sum_congr rfl
    (g := fun g : Bool × Option K → Vl K 1 Unit => (if g (c, none) ∈ S then (1 : ℝ) else 0) / 2) fun g _ => by
      rw [sum_eq_single (c, (g (c, none)).1 ⬝ᵥ Ω) (fun w _ ne => by
        exact if_neg fun e => ne (Prod.ext e.1 e.2.1)) (by simp)]
      by_cases e : g (c, none) ∈ S <;> simp [real, gr, e]]
  simp only [← sum_div, k, sum_const, card_univ, nsmul_eq_mul]
  ring
/-- Messages (c, 0) and (c, y); injective hashes; one column; a marked statement has no witness and passes only on the coin 0. -/
def M : Data (sig2 (Bool × K) Unit Unit (Bool × Option K) K Unit 1) where
  Lab := Unit
  Msg := Bool × K
  Dg := Bool × K
  Pl := Unit
  Vv := Unit
  Col := Unit
  Wit := Unit
  rd _ := 2
  fst z := (z.1, none)
  lvl z := z.2.elim 0 fun _ => 1
  below z _ _ := (z.1, none)
  ok _ _ := univ
  eps _ _ := (Fintype.card K : ℝ)⁻¹
  shows z a := z = (a.1.1, none) ∨ z = (a.1.1, some a.1.2)
  pt _ i a := (a.1.1, if i = 0 then none else some a.1.2)
  Sel z _ b := z = (b.1.1.1, none) ∧ b.1.1.2 = (b.2 (b.1.1.1, none)).1 ⬝ᵥ Ω ∧ (b.1.1.1 = true → b.2 (b.1.1.1, none) = (0, ()))
  lab _ _ := ()
  msg _ b i := (b.1.1.1, if i = 0 then 0 else b.1.1.2)
  opens _ _ := univ
  val _ _ _ := ()
  h := id
  hd := id
  hw := id
  dig z := (z.1, z.2.getD 0)
  up m := (m.1, 0)
  ch _ _ := ⟨fun _ _ => (false, 0), fun _ => 1, fun _ => (false, 0), fun _ _ _ => (false, 0)⟩
  col _ := ()
  Dn _ _ m ρ := (m 1).2 = (ρ 0).1 ⬝ᵥ Ω ∧ ((m 0).1 = true → ρ 0 = (0, ()))
  B _ i _ m _ := if i = 0 ∧ (m 0).1 = true then {(0, ())} else ∅
  dec _ _ _ _ := ()
  Rel _ m _ := m.1 = false
  sym _ m := m.2
  Om _ _ := Ω
  Oms _ _ := Ω
  y0 _ _ _ := 0
  valid u := if u.2.1.1 = true then ∅ else {Ω}
  Brk _ _ _ := ((false, 0), (false, 0))
theorem card_val : Fintype.card (Vl K 1 Unit) = Fintype.card K := by simp
theorem hyp : (M Ω).Hyp 2 1 1 1 where
  rd_pos _ := two_pos
  rd_le _ := le_rfl
  lvl_fst _ := rfl
  lvl_below := fun ⟨c, z⟩ v j hj => by cases z <;> simp [M] at hj ⊢; omega
  ok_ne _ _ := univ_nonempty
  lab_fst _ _ := rfl
  count b := card_le_one.2 fun x hx y hy => by
    have a : (M Ω).Sel x ((M Ω).lab x b) b := by simpa using hx
    have c : (M Ω).Sel y ((M Ω).lab y b) b := by simpa using hy
    exact a.1.trans c.1.symm
  pt0 z _ _ s := s.1.symm
  shown z _ b s i (hi : i < 2) := by interval_cases i <;> simp [M, s.1]
  only z _ b _ s := by rcases s with rfl | rfl <;> simp [M]
  zero _ _ _ _ _ _ := mem_univ _
  links _ _ _ _ i (hi : i < 2) j hj := by omega
  dg z _ b s i (hi : i < 2) := by interval_cases i <;> rfl
  chain z _ b s i (hi : i + 1 < 2) := by obtain rfl : i = 0 := by omega
                                         rfl
  opens_le _ _ _ _ := le_rfl
  len _ _ _ := le_rfl
  tree _ _ _ _ _ _ l _ := by cases l <;> rfl
  inj _ _ _ _ _ _ _ _ _ _ := rfl
  check _ _ _ _ s _ := s.2
  B_loc _ i _ m m' _ _ e _ := by simp only [M, e 0 i.zero_le]
  B_dens _ i _ m _ := by
    show ((univ ∩ (if i = 0 ∧ (m 0).1 = true then {(0, ())} else ∅ : Finset (Vl K 1 Unit))).card : ℝ)
      ≤ (Fintype.card K : ℝ)⁻¹ * (univ : Finset (Vl K 1 Unit)).card
    rw [card_univ, card_val, inv_mul_cancel₀ (by positivity), univ_inter]
    split_ifs <;> simp
  CK _ _ m ρ g := by
    by_contra c
    have c : (m 0).1 = true := by simpa [M] using c
    exact g.2 0 two_pos (by simp [M, c, g.1.2 c])
def U (ψ : AddChar K ℂ) : Use (T Ω) (fun _ => ()) 0 Toy.β :=
  ⟨(T Ω).plainFl, M Ω, ⟨fun _ _ => .ret (), fun _ _ _ => rfl, fun _ _ _ _ => le_rfl⟩, univ, ψ,
    fun _ _ => (Fintype.card K : ℝ)⁻¹, True⟩
/-- The false statement is selected with chance 1/2|K|, the true one with chance 1/2. -/
theorem weights (ψ : AddChar K ℂ) : (U Ω ψ).inst.p (fun u => (M Ω).valid u = ∅) = (Fintype.card K : ℝ)⁻¹ / 2 ∧
    (U Ω ψ).inst.p (fun u => (M Ω).valid u = {Ω}) = 1 / 2 := by
  have k : ∀ (c : Bool) (S : Finset (Vl K 1 Unit)) (Θ : (M Ω).U → Prop), (∀ u, Θ u ↔ u.2.1.1 = c) →
      (∀ v, v ∈ S ↔ (c = true → v = (0, ()))) → (U Ω ψ).inst.p Θ = S.card / Fintype.card (Vl K 1 Unit) / 2 := fun c S Θ a s =>
    Eq.trans (congrArg (‖· (T Ω).comp.φ‖ ^ 2) (congrArg DFunLike.coe (pj_congr fun b =>
      ⟨fun ⟨u, t, o⟩ => by
        obtain rfl : b.1.1.1 = c := (congrArg Prod.fst o.1.2).trans ((a u).1 t)
        exact ⟨rfl, o.1.1.2.1, (s _).2 o.1.1.2.2⟩,
      fun ⟨e, y, v⟩ => by
        subst e
        exact ⟨((b.1.1.1, none), (b.1.1.1, (0 : K)), ()), (a _).2 rfl, ⟨⟨rfl, y, (s _).1 v⟩, rfl⟩, rfl⟩⟩)))
      (((T Ω).comp_pr _).trans (pr Ω c S))
  have n : (Fintype.card K : ℝ) ≠ 0 := by positivity
  refine ⟨(k true {(0, ())} _ (fun u => by simp [M]) (by simp)).trans (by simp),
    (k false univ _ (fun u => ?_) (by simp)).trans (by rw [card_univ, card_val, div_self n])⟩
  cases e : u.2.1.1 <;> simp [M, e, (singleton_ne_empty Ω).symm]
/-- All hypotheses, with τ = ω₀ = 1/|K| and all advantages 0. -/
theorem works (hK : 16 ≤ Fintype.card K) : ∃ (ν : Num) (V : Unit → Use (T Ω) (fun _ => ()) ν.Γ ν.β), (V ()).o ∧ (V ()).M = M Ω ∧
    Full (𝒯 := fun _ => T Ω) (fun _ => 1) ν V (fun κ u => (V κ).M.valid u = ∅) (fun _ _ => False) ∧ ν.Xb = 0 ∧
    (V ()).inst.p (fun u => (V ()).M.valid u = ∅) = (Fintype.card K : ℝ)⁻¹ / 2 ∧
    (V ()).inst.p (fun u => (V ()).M.valid u = {Ω}) = 1 / 2 ∧ ν.bound 1 ≤ 80 * (Fintype.card K : ℝ)⁻¹ := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  obtain ⟨ψ, -, hψ⟩ := trace_char K
  have k : (16 : ℝ) ≤ Fintype.card K := by exact_mod_cast hK
  have ε0 : 0 < (Fintype.card K : ℝ)⁻¹ := by positivity
  have ε1 : (Fintype.card K : ℝ)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 7) (ζ := 1 / 10) (N := 1) (N' := 1) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl
  obtain ⟨P, hP, pν, p1, p2, pC, -, -, hm, hδ, -⟩ := ep_ex (ν := 7) (e1 := 1 / 2) (e2 := 3 / 5) (c0 := 1 / 10) (n := 1)
    (ω0 := (Fintype.card K : ℝ)⁻¹) (C := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl ε0 ε1 le_rfl
  have c3 : ∀ Z i, (U Ω ψ).std.ops.c Z i ≤ 3 := fun Z i => by
    simp only [Std.ops, Use.std, U, M, div_self ε0.ne']; split_ifs <;> norm_num
  have o : (U Ω ψ).Ok (3 * (Fintype.card K : ℝ)⁻¹) 3 (1 / 5) (fun _ => 3) ⟨7, 1 / 10, 1, 1, _, n, C⟩ 2 1 1 1 :=
    { hyp := hyp Ω
      lab := rfl
      pay := fun _ _ _ => mem_univ _
      bud := (T Ω).plain_bud univ (k := 1) fun _ _ => le_rfl
      shown := fun a => by
        refine le_trans (Nat.cast_le.2 ((card_le_card (t := {(a.1.1, none), (a.1.1, some a.1.2)}) fun z hz => ?_).trans card_le_two))
          (by simp [Toy.β])
        simpa [U, M] using hz
      steps := le_rfl
      zero := ⟨univ, fun _ _ => Subset.rfl, by simp [Toy.β]⟩
      τ0 := fun _ _ => ε0
      ε0 := fun _ _ => ε0.le
      e0 := by positivity
      e := fun Z i => by
        have : dens ((U Ω ψ).M.ok Z) i = 1 := div_self (by exact_mod_cast Fintype.card_ne_zero)
        rw [this, mul_one]; exact mul_le_mul_of_nonneg_right (c3 Z i) ε0.le
      cm0 := fun _ => three_pos
      cm1 := c3
      cb := fun _ => le_rfl
      read := fun _ => ⟨hψ, by omega, fun _ _ _ _ _ => mem_univ _, fun _ _ _ _ g => ⟨rfl, g.1.1.trans (add_zero _).symm⟩, by
        have : 2 / ((Fintype.card K : ℝ) - 2) ≤ 2 / 14 := div_le_div_of_nonneg_left two_pos.le (by norm_num) (by linarith)
        linarith⟩
      none := fun h => absurd trivial h
      η0 := by norm_num
      fit := ⟨fp, by simp [Std.ops, Use.std, U]; norm_num, by simp [U, M], by simp⟩ }
  have st := fun c => (o.inst.starts one_pos two_pos hP pν c).1
  refine ⟨⟨Toy.β, 0, 2, 1, 1, 1, 3 * (Fintype.card K : ℝ)⁻¹, 3, 1 / 5, (Fintype.card K : ℝ)⁻¹, 0, 0, 0, 0, 0, 0, fun _ => 3,
      ⟨7, 1 / 10, 1, 1, _, n, C⟩, P⟩, fun _ => U Ω ψ, trivial, rfl,
    ⟨⟨fun _ u _ _ b w _ (r : u.2.1.1 = false) v => absurd (by simp [Use.inst, U, M, r]) v, by simp [Inst.p, pj_false],
      one_pos, two_pos, hP, pν, by simp only [p2]; norm_num, pC.ge, ε0.le, by simpa using hm,
      by simp only [p2]; exact hδ.le.trans_eq (by ring), ?_,
      o.inst.advIn0 Function.injective_id Function.injective_id, ⟨grid0 (o.inst.after st).1 Function.injective_id _, ?_⟩⟩,
      fun _ => o⟩, rfl, (weights Ω ψ).1, (weights Ω ψ).2, ?_⟩
  · rw [Fintype.sum_unique, one_mul]; exact (o.inst.ops.eT_zero _ fun _ h => h).le
  · rw [Fintype.sum_unique, one_mul]
    exact (sum_eq_zero fun a _ => if_neg fun c => c.elim (fun ⟨_, _, _, _, _, _, c⟩ => c.1 c.2) fun c => c.1 c.2).le
  · have s : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have s2 : (2 + √2) ^ 2 ≤ 12.25 := by nlinarith [Real.sqrt_nonneg 2]
    have s3 := mul_le_mul_of_nonneg_right s2 ε0.le
    simp only [Num.bound, Num.from, Bg.Lam, Bg.res, Toy.β, p1]
    norm_num
    linarith
end
/-- All hypotheses of main_bound at once over the field of 2^112 elements, with reads on. A label with a valid word occurs with
chance 1/2, the event (a label with no valid word) with chance 2^(-113), and main_bound gives at most 2^(-105). -/
theorem main_mixed : ∃ (ν : Num) (V : Unit → Use (T (K := Fixed.K) 1) (fun _ => ()) ν.Γ ν.β), (V ()).o ∧ (V ()).M = M 1 ∧
    Full (𝒯 := fun _ => T 1) (fun _ => 1) ν V (fun κ u => (V κ).M.valid u = ∅) (fun _ _ => False) ∧
    (V ()).inst.p (fun u => (V ()).M.valid u = {1}) = 1 / 2 ∧
    (V ()).inst.p (fun u => (V ()).M.valid u = ∅) = 1 / 2 ^ 113 ∧
    let c := (1 - ν.P.e2 - (ν.η + ν.Φ.ζ)) * (1 - (3 / 4) ^ ν.P.C)
    let B := (EngineResults.GamB ν.β ν.Γ 1 ν.r ν.n ν.e ν.cb ν.Cd ν.Ch ν.cm + ν.eT) / ν.P.e1 + ν.ω0
      + (ν.ω0 + (ν.Φ.J / 2 * (ν.lb * ν.Cf) + ν.Xc) / c)
    (V ()).inst.p (fun u => (V ()).M.valid u = ∅) ≤ B ∧ B ≤ 1 / 2 ^ 105 := by
  obtain ⟨ν, V, o, e, h, x, p, q, b⟩ := works (K := Fixed.K) 1 (by rw [Fixed.card_K]; norm_num)
  have m := EngineResults.main_bound (𝒯 := fun _ => T 1) (fun _ => zero_le_one) (by simp) h.ok h.n0 h.entry _ h.r0
    (fun κ u ne => h.W κ u ne not_false) h.par h.hν h.c0 h.he h.hC h.ω h.hm h.hδ h.run
  rw [Fintype.sum_unique, one_mul, Fintype.card_unit] at m
  rw [Fixed.card_K] at p b
  simp only [Num.bound, Num.from, x, mul_zero, add_zero] at b
  exact ⟨ν, V, o, e, h, q, p.trans (by norm_num), m, b.trans (by norm_num)⟩
end MixedToy
end QueryEngine
