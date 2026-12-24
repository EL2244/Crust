import RegisteredClaims.Extraction
/-! A reachable state that nearly meets Lemma 4, and a format in which one new record enters the set 𝒫. -/
namespace HashProofs.CompressedOracleModel
open Finset Function

section phase
variable {X Y H : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- one query at x₀ that changes the sign when the answer is y₁ -/
noncomputable def phase (x₀ : X) (y₁ : Y) (h : H) : St X Y H :=
  runC (Pi.single x₀ h) [⟨.id, fun _ c => if c = some y₁ then -.id else .id⟩]

/-- some record holds y₁ -/
def Hit (y₁ : Y) (D : X → Option Y) : Prop := ∃ x y, D x = some y ∧ y ∈ ({y₁} : Finset Y)

theorem phase_reach (x₀ : X) (y₁ : Y) (h : H) (h1 : ‖h‖ = 1) : Reach 1 0 (phase x₀ y₁ h) :=
  reach_runC _ (by simp [Pi.single_apply, apply_ite norm, h1]) [_] (by simp)
    (by simp only [List.mem_singleton, forall_eq]; intro x c g; split_ifs <;> simp)

theorem phase_mass (x₀ : X) (y₁ : Y) (h : H) (h1 : ‖h‖ = 1) :
    4 / Fintype.card Y * (1 - 1 / Fintype.card Y) ^ 2 ≤ mass (Hit y₁) (phase x₀ y₁ h) := by
  classical
  have N : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos_iff.2 ⟨y₁⟩
  set r := (√(Fintype.card Y : ℝ))⁻¹ with hr
  have r2 : r * r = 1 / Fintype.card Y := by rw [← mul_inv, Real.mul_self_sqrt N.le, one_div]
  let D : X → Option Y := update (fun _ => none) x₀ (some y₁)
  have e : phase x₀ y₁ h D x₀ = (-(2 * r * (1 - 1 / Fintype.card Y))) • h := by
    have z : (fun c : Option Y => runC (Y := Y) (Pi.single x₀ h) [] (update D x₀ c) x₀) =
        fun c => c.elim h fun _ => 0 := by
      funext c
      cases c with
      | none => simp [runC, D, funext_iff, update_apply]
      | some y =>
        have : update D x₀ (some y) ≠ fun _ => none := fun a => by simpa using congrFun a x₀
        simp [runC, this]
    have u : ∀ y, (if some y = some y₁ then -(r • h) else r • h) = r • h - if y = y₁ then (2 * r) • h else 0 :=
      fun y => by by_cases c : y = y₁ <;> simp [c, two_mul, add_smul]
    rw [phase, runC]
    simp only [lift, query, LinearMap.id_apply, z, Cop_bot]
    simp only [Cop, m, Uop, D, update_self, Fintype.sum_option, Option.elim, map_zero, smul_zero, zero_add, v, ← hr,
      LinearMap.toAddMonoidHom_coe, DFunLike.ite_apply, LinearMap.neg_apply, LinearMap.id_apply, u, ← smul_sum,
      sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      ← sub_smul]
    rw [neg_zero, ite_self, smul_zero, zero_add, smul_smul, ← neg_smul, ← sub_smul]
    congr 1
    rw [← mul_assoc r r, r2]; field_simp; ring
  have m1 : ‖phase x₀ y₁ h D x₀‖ ^ 2 = 4 / Fintype.card Y * (1 - 1 / Fintype.card Y) ^ 2 := by
    rw [e, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs, div_eq_mul_one_div 4, ← r2]; ring
  rw [← m1]
  refine le_trans (single_le_sum (f := fun x => ‖phase x₀ y₁ h D x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x₀)) ?_
  exact single_le_sum (f := fun D => ∑ x, ‖phase x₀ y₁ h D x‖ ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_filter.2 ⟨mem_univ _, x₀, y₁, by simp [D], by simp⟩)

theorem hit_instab (y₁ : Y) (Q : ℕ) : ¬ Hit y₁ (fun _ : X => none) ∧
    Instab (Hit (X := X) y₁) Q (1 / Fintype.card Y) :=
  ⟨by simp [Hit], instab_hit (fun _ => {y₁}) (by simp) Q⟩

/-- The hypotheses of instability_bound hold together for one query and I = 1/N, where the bound is 8/N. The event
has probability at least (4/N)(1 - 1/N)². -/
theorem phase_real (x₀ : X) (y₁ : Y) : ∃ Ψ : St X Y ℝ, Reach 1 0 Ψ ∧ ¬ Hit y₁ (fun _ : X => none) ∧
    Instab (Hit (X := X) y₁) 1 (1 / Fintype.card Y) ∧
    4 / Fintype.card Y * (1 - 1 / Fintype.card Y) ^ 2 ≤ mass (Hit y₁) Ψ :=
  ⟨_, phase_reach x₀ y₁ 1 norm_one, (hit_instab y₁ 1).1, (hit_instab y₁ 1).2, phase_mass x₀ y₁ 1 norm_one⟩

/-- the same for instability_bound_complex -/
theorem phase_complex (x₀ : X) (y₁ : Y) : ∃ Ψ : St X Y ℂ,
    (letI := InnerProductSpace.complexToReal (G := ℂ); Reach 1 0 Ψ) ∧ ¬ Hit y₁ (fun _ : X => none) ∧
    Instab (Hit (X := X) y₁) 1 (1 / Fintype.card Y) ∧
    4 / Fintype.card Y * (1 - 1 / Fintype.card Y) ^ 2 ≤ mass (Hit y₁) Ψ :=
  letI := InnerProductSpace.complexToReal (G := ℂ)
  ⟨_, phase_reach x₀ y₁ 1 norm_one, (hit_instab y₁ 1).1, (hit_instab y₁ 1).2, phase_mass x₀ y₁ 1 norm_one⟩
end phase

section toy
variable {Dig Ch : Type} [Fintype Ch] [DecidableEq Ch]

/-- the format of the points of toy -/
noncomputable def toyFormat (Dig : Type) (c₀ : Ch) :
    Format (Point (toySorts Dig Ch)) (Ty (toySorts Dig Ch)) Dig Ch (1 / Fintype.card Ch) :=
  (toy Dig Ch c₀).format (by positivity)

open Classical in
/-- A database with the record of the false statement is outside 𝒫. The challenge point ξ on it is free and reaches
that record, and the lucky challenge at ξ puts the database in 𝒫. -/
theorem toyFormat_flips (c₀ : Ch) (d : Dig) :
    let D : Point (toySorts Dig Ch) → Option (Dig × Ch) := update (fun _ => none) (.init () false) (some (d, c₀))
    let ξ : Point (toySorts Dig Ch) := .chal () 0 () d d
    D ξ = none ∧ (toyFormat Dig c₀).Walk D ξ (.init () false) (d, c₀) ∧ ¬ (toyFormat Dig c₀).Wrong D ∧
      (toyFormat Dig c₀).Wrong (update D ξ (some (d, c₀))) := by
  intro D ξ
  have one : ∀ x a, D x = some a → x = .init () false := fun x a h => by
    by_contra n; simp [D, n] at h
  refine ⟨by simp [D, ξ], .one (τ := ((), .inl 0)) (List.mem_cons_self ..) rfl (by simp [D]), ?_, ?_⟩
  · rintro (⟨x, x', a, a', -, n, -, -, h, h', -⟩ | ⟨x, a, h, b⟩)
    · exact n ((one _ _ h).trans (one _ _ h').symm)
    · obtain rfl := one _ _ h
      exact notMem_empty _ b
  · by_contra n
    obtain ⟨-, f, l⟩ := toy_lucky c₀ (fun _ => (d, c₀)) d
    obtain ⟨s, hs⟩ := l rfl
    obtain ⟨w, -, hw⟩ := IOP.reading n hs
    exact f w hw

open Classical in
/-- Format.flip at that database and point: some answer changes membership in 𝒫, and the share of such answers is at
most 1/|Ch| + 3/|Dig|. -/
theorem toyFormat_bound [Fintype Dig] (c₀ : Ch) (d : Dig) :
    let D : Point (toySorts Dig Ch) → Option (Dig × Ch) := update (fun _ => none) (.init () false) (some (d, c₀))
    let n := flips fun c => (toyFormat Dig c₀).Wrong (update D (.chal () 0 () d d) c)
    0 < n ∧ (n : ℝ) / Fintype.card (Dig × Ch) ≤ 1 / Fintype.card Ch + 3 / Fintype.card Dig := by
  intro D n
  obtain ⟨h0, -, w0, w1⟩ := toyFormat_flips c₀ d
  have : Nonempty Dig := ⟨d⟩
  have : Nonempty Ch := ⟨c₀⟩
  have s : size D = 1 := card_eq_one.2 ⟨.init () false, by
    ext x; by_cases e : x = .init () false <;> simp [D, e]⟩
  refine ⟨card_pos.2 ⟨(d, c₀), mem_filter.2 ⟨mem_univ _, fun e => w0 ?_⟩⟩, ?_⟩
  · have := e.1 w1
    rwa [← h0, update_eq_self] at this
  · simpa only [s, Nat.cast_one, mul_one] using (toyFormat Dig c₀).flip D _ h0
set_option exponentiation.threshold 400 in
open Classical in
/-- extraction_classical for toy at the profiles P1 (σ = 256, ε = 2⁻¹²⁸, 2¹²⁷ queries) and P2 (σ = 384, ε = 2⁻²⁵⁶, 2¹⁹¹
queries). The share of functions on which extraction fails is at most 7/8 for every algorithm, and is not 0 for the cheater of
toy_lucky. The bound of extraction_quantum is above 1 at these numbers of queries. -/
theorem toy_classical [Fintype Dig] (c₀ : Ch) (σ κ q : ℕ) (hD : Fintype.card Dig = 2 ^ σ) (hC : Fintype.card Ch = 2 ^ κ)
    (h : (σ, κ, q) = (256, 128, 127) ∨ (σ, κ, q) = (384, 256, 191)) :
    let share := fun t : Tree (Point (toySorts Dig Ch)) (Dig × Ch) =>
      (#{g : Point (toySorts Dig Ch) → Dig × Ch | let D := t.log g fun _ => none
        ∃ id x s, (toy Dig Ch c₀).Verifies (graph D) id x s ∧ ¬ (toy Dig Ch c₀).Extracts D id x s} : ℝ) /
        Fintype.card (Point (toySorts Dig Ch) → Dig × Ch)
    (∀ t, t.Le (2 ^ q) → share t ≤ 7 / 8) ∧ (∃ t, t.Le 2 ∧ 0 < share t) ∧
      (1 : ℝ) < 8 * (2 ^ q) ^ 2 * (1 / Fintype.card Ch + 3 * 2 ^ q / Fintype.card Dig) := by
  intro share
  have nD : Nonempty Dig := Fintype.card_pos_iff.1 (by rw [hD]; positivity)
  have nC : Nonempty Ch := ⟨c₀⟩
  obtain ⟨d⟩ := id nD
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have b := (toy Dig Ch c₀).extraction_classical (by positivity) t ht
    refine le_trans (le_of_eq (by simp only [share])) (b.trans ?_)
    change ((2 ^ q : ℕ) : ℝ) * (1 / Fintype.card Ch) + 1.5 * ((2 ^ q : ℕ) : ℝ) ^ 2 / Fintype.card Dig ≤ _
    rw [hD, hC]
    rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> norm_num
  · obtain ⟨le, f, l⟩ := toy_lucky c₀ (fun _ => (d, c₀)) d
    obtain ⟨s, hs⟩ := l rfl
    refine ⟨_, le, div_pos (Nat.cast_pos.2 (card_pos.2 ⟨fun _ => (d, c₀), mem_filter.2 ⟨mem_univ _, (), false, s, hs, ?_⟩⟩))
      (Nat.cast_pos.2 Fintype.card_pos)⟩
    rintro ⟨w, -, hw⟩
    exact f w hw
  · rw [hD, hC]
    rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> norm_num
end toy
end HashProofs.CompressedOracleModel
#print axioms HashProofs.CompressedOracleModel.phase_real
#print axioms HashProofs.CompressedOracleModel.phase_complex
#print axioms HashProofs.CompressedOracleModel.toyFormat_flips
#print axioms HashProofs.CompressedOracleModel.toyFormat_bound
#print axioms HashProofs.CompressedOracleModel.toy_classical
