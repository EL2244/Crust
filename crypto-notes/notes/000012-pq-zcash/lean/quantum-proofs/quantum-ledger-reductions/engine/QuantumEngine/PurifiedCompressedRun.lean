import QuantumEngine.TwoOracleCells
/-! The compressed run is the purified run, conjugated; logged cells hold their values. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
variable {W X Y Pt Val : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val]

abbrev Cx (x : X) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := Cs fun _ => x
theorem Cs_ap (ad : W → X) (x : S2 W X Y Pt Val) (b : B2 W X Y Pt Val) : Cs ad x b
    = ∑ v, sw (b.1.2 (ad b.1.1)) v * x ((b.1.1, Function.update b.1.2 (ad b.1.1) v), b.2) := rfl
theorem Cx_comm (x x' : X) : Commute (Cx x : S2 W X Y Pt Val →ₗ[ℂ] _) (Cx x') := by
  by_cases ne : x = x'
  · rw [ne]
  ext u b
  simp only [Module.End.mul_apply, Cs_ap, Finset.mul_sum, Function.update_of_ne ne, Function.update_of_ne (Ne.symm ne)]
  rw [Finset.sum_comm]
  simp only [Function.update_comm ne, mul_left_comm]
theorem Cx_onW (x : X) {m : DB X Y → (Pt → Val) → Matrix W W ℂ} (h : ∀ D v, m (Function.update D x v) = m D) :
    Commute (Cx x) (onW m) := by
  ext u b
  simp only [Module.End.mul_apply, Cs_ap, onW_ap, Finset.mul_sum, h]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]
/-- The product of the swaps C over a set of name cells. -/
def Call (s : Finset X) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := s.noncommProd Cx fun x _ x' _ _ => Cx_comm x x'
theorem Call_comm {s : Finset X} {T : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val} (h : ∀ x ∈ s, Commute T (Cx x)) :
    Commute T (Call s) := Finset.noncommProd_commute _ _ _ _ h
theorem Call_uni (s : Finset X) : Uni (Call s : S2 W X Y Pt Val →ₗ[ℂ] _) :=
  Finset.noncommProd_induction _ _ _ Uni (fun _ _ => Uni.mul) Uni.one fun _ _ => sw_uni _
theorem Call_erase (x : X) : Call (univ.erase x) * Cx x = (Call univ : S2 W X Y Pt Val →ₗ[ℂ] _) :=
  Finset.noncommProd_erase_mul _ (mem_univ x) _ _
theorem sw_bot (v : Option Y) : sw v none = (plus v : ℂ) := by
  cases v <;> simp [sw, nu, plus]
theorem Call_start (i : W → ℂ) (s : Finset X) :
    Call s (start i fun _ => bot) = (start i fun x => if x ∈ s then plus else bot : S2 W X Y Pt Val) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, if_false]; rfl
  | insert x s hx ih =>
    rw [show (Call (insert x s) : S2 W X Y Pt Val →ₗ[ℂ] _) = Cx x * Call s from
      Finset.noncommProd_insert_of_notMem _ _ _ _ hx, Module.End.mul_apply, ih]
    ext b
    rw [Cs_ap, Fintype.sum_option, Finset.sum_eq_zero fun y _ => by
      simp only [start]
      rw [Finset.prod_eq_zero (mem_univ x) (by simp [hx, bot])]; simp]
    simp only [start, sw_bot]
    rw [← Finset.mul_prod_erase _ _ (mem_univ x), ← Finset.mul_prod_erase _ _ (mem_univ x),
      Finset.prod_congr rfl (s₁ := univ.erase x) (g := fun x' => (if x' ∈ insert x s then plus else bot) (b.1.2 x'))
        fun x' h => by simp [(mem_erase.1 h).1]]
    simp only [if_neg hx, mem_insert_self, if_true, Function.update_self, bot, Option.elim]
    push_cast; ring
theorem run_inter {U O U' O' : ℕ → E →ₗ[ℂ] E} {D : E →ₗ[ℂ] E} (hU : ∀ t, D * U (t + 1) = U' (t + 1) * D)
    (hO : ∀ t, D * O t = O' t * D) (k : ℕ) : ∀ t, D * run U O t k = run U' O' t k * D := by
  induction k with
  | zero => intro t; simp [run]
  | succ k ih => intro t; rw [run, run, ← mul_assoc, ih, mul_assoc, ← mul_assoc D, hU, mul_assoc, hO]; simp only [mul_assoc]
theorem pjW_Cs (p : W → (Pt → Val) → Prop) (ad : W → X) :
    Commute (pj fun b : B2 W X Y Pt Val => p b.1.1 b.2) (Cs ad) := (at' ad).pj_op (fun _ _ => Iff.rfl) _

namespace Two
variable (𝒯 : Two W X Y Pt Val)
theorem pj_N (t : ℕ) (p : X → DB X Y → (Pt → Val) → Prop) :
    Commute (pj fun b : B2 W X Y Pt Val => p (𝒯.nad t b.1.1) b.1.2 b.2) (𝒯.N t) := pj_onW fun D g w w' ne => by
  have : 𝒯.nad t w = 𝒯.nad t w' := by by_contra c; exact ne (if_neg c)
  simp only [this]
theorem Call_N (t : ℕ) : Call univ * (Cs (𝒯.nad t) * 𝒯.N t * Cs (𝒯.nad t)) = 𝒯.N t * Call univ := by
  set I : X → S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := fun x => pj fun b => 𝒯.nad t b.1.1 = x with hI
  have s : ∑ x, I x = 1 := (pj_sum univ fun i _ j _ b h k => h.symm.trans k).trans (pj_true fun b => ⟨_, mem_univ _, rfl⟩)
  rw [← mul_one (_ * _), ← mul_one (𝒯.N t * _), ← s, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have a1 : Cs (𝒯.nad t) * I x = Cx x * I x := by
    ext u b
    simp only [Module.End.mul_apply, Cs_ap, hI, pj_ap]
    split_ifs with c
    · simp only [c]
    · simp
  have a2 : ∀ x', I x * Cx x' = Cx x' * I x := fun x' => pjW_Cs (fun w _ => 𝒯.nad t w = x) _
  have a3 : I x * 𝒯.N t = 𝒯.N t * I x := 𝒯.pj_N t fun a _ _ => a = x
  have a4 : I x * 𝒯.N t = onW fun D _ => Matrix.of fun w w' =>
      if 𝒯.nad t w = x ∧ 𝒯.nad t w' = x then 𝒯.n t (D x) w w' else 0 := by
    ext u b
    simp only [Module.End.mul_apply, N, onW_ap, hI, pj_ap, qm, Matrix.of_apply]
    split_ifs with c
    · simp only [c, true_and, eq_comm (a := x)]
    · simp [c]
  have a5 : Commute (I x * 𝒯.N t) (Call (univ.erase x)) := Call_comm fun x' h => by
    rw [a4]; exact (Cx_onW x' fun D v => by rw [Function.update_of_ne (mem_erase.1 h).1.symm]).symm
  have a6 : Commute (I x) (Call univ) := Call_comm fun x' _ => a2 x'
  have a7 : (Cx x * Cx x : S2 W X Y Pt Val →ₗ[ℂ] _) = 1 := sw_inv _
  calc _ = Call univ * (Cs (𝒯.nad t) * (𝒯.N t * I x) * Cx x) := by simp only [mul_assoc, a1, a2]
    _ = Call (univ.erase x) * (Cx x * Cx x) * (I x * 𝒯.N t) * Cx x := by
        rw [← a3, ← mul_assoc (Cs _), a1, ← Call_erase x]; simp only [mul_assoc]
    _ = _ := by rw [a7, mul_one, ← a5.eq, mul_assoc, Call_erase, a3, mul_assoc, a6.eq, mul_assoc]
/-- Exactness: the two final states differ by ⊗C. -/
theorem exact : Call univ 𝒯.comp.φ = 𝒯.pure.φ := by
  have cV : ∀ t, Commute (𝒯.V t) (Call univ) := fun t => Call_comm fun x _ => (Cx_onW x fun _ _ => rfl).symm
  have cO : ∀ t, Commute (𝒯.O t) (Call univ) := fun t => Call_comm fun x _ => (Cx_onW x fun _ _ => rfl).symm
  have r := run_inter (U := 𝒯.comp.U) (O := 𝒯.comp.O) (U' := 𝒯.pure.U) (O' := 𝒯.pure.O) (D := Call univ)
    (fun t => by rw [comp_U, pure_U, ← mul_assoc, ← (cV _).eq, mul_assoc, Call_N, mul_assoc])
    (fun t => by rw [comp_O, pure_O, (cO t).eq]) 𝒯.q 0
  refine (LinearMap.congr_fun r _).trans (congrArg (run 𝒯.pure.U 𝒯.pure.O 0 𝒯.q) ?_)
  refine (LinearMap.congr_fun (cV 0).eq _).symm.trans (congrArg (𝒯.V 0) ?_)
  refine (Call_start 𝒯.i univ).trans ?_
  simp only [mem_univ, if_true]; rfl
theorem exact_pr (p : W → (Pt → Val) → Prop) :
    ‖pj (fun b => p b.1.1 b.2) 𝒯.comp.φ‖ ^ 2 = ‖pj (fun b => p b.1.1 b.2) 𝒯.pure.φ‖ ^ 2 := by
  rw [← exact, ← (Call_uni univ).norm]
  exact congrArg (‖·‖ ^ 2) (LinearMap.congr_fun (Call_comm fun x _ => pjW_Cs p _).eq _).symm
end Two

theorem rec_cell {B : Type} [Fintype B] (ℓ : Lens B (Option Y)) {tg : B → Option Y} (h : ∀ b v, tg (ℓ.set b v) = tg b)
    {χ : Reg B ℂ} (z : ∀ b, tg b ≠ none → ℓ.get b ≠ tg b → χ b = 0) :
    ‖pj (fun b => tg b ≠ none ∧ ℓ.get b ≠ tg b) (ℓ.op sw χ)‖ ^ 2 ≤ 2 / Fintype.card Y * ‖pj (fun b => tg b ≠ none) χ‖ ^ 2 := by
  rw [pj_norm, pj_norm, Finset.mul_sum]
  refine ℓ.fibre fun b => ?_
  rcases e : tg b with _ | y
  · simp [h, e]
  have z' : ∀ v, v ≠ some y → χ (ℓ.set b v) = 0 := fun v hv => z _ (by simp [h, e]) (by rwa [h, e, ℓ.get_set])
  rw [Finset.sum_eq_single (some y) (s := univ) (f := fun v => 2 / (Fintype.card Y : ℝ) * _)
    (fun v _ hv => by simp [z' v hv]) (by simp), if_pos (by simp [h, e]), div_eq_mul_inv, ← nu_sum (Y := Y), ← nu_some y,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with c
  · rw [h, e, ℓ.get_set] at c
    rw [sw_ap, z' v c.2, Finset.sum_eq_single (some y) (fun v' _ hv => by rw [ℓ.set_set, z' v' hv, mul_zero]) (by simp)]
    simp only [ℓ.get_set, ℓ.set_set, zero_sub, norm_neg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_assoc, le_refl]
  · positivity
theorem pj_union {B ι : Type} [Fintype B] [Fintype ι] {p : B → Prop} {r : ι → B → Prop} (h : ∀ b, p b → ∃ i, r i b)
    (x : Reg B ℂ) : ‖pj p x‖ ^ 2 ≤ ∑ i, ‖pj (r i) x‖ ^ 2 := by
  simp only [pj_norm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  have n : ∀ i ∈ univ, 0 ≤ if r i b then ‖x b‖ ^ 2 else 0 := fun i _ => by split_ifs <;> positivity
  split_ifs with c
  · obtain ⟨i, hi⟩ := h b c
    exact le_trans (by rw [if_pos hi]) (Finset.single_le_sum n (mem_univ i))
  · exact Finset.sum_nonneg n
/-- If the log is true in the purified run, the compressed cells hold it except with chance 2k/|Y|. -/
theorem Two.logged (𝒯 : Two W X Y Pt Val) (log : W → DB X Y) {k : ℝ}
    (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ k)
    (tr : ∀ b, 𝒯.pure.φ b ≠ 0 → ∀ x, log b.1.1 x ≠ none → b.1.2 x = log b.1.1 x) :
    ‖pj (fun b => ∃ x, log b.1.1 x ≠ none ∧ b.1.2 x ≠ log b.1.1 x) 𝒯.comp.φ‖ ^ 2 ≤ 2 * k / Fintype.card Y := by
  refine (pj_union (fun b h => h) _).trans ?_
  have c := pj_count (fun x (b : B2 W X Y Pt Val) => log b.1.1 x ≠ none) (fun b => by convert hk b.1.1) 𝒯.comp.φ
  rw [𝒯.comp.φ_norm, mul_one] at c
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) ((Finset.mul_sum _ _ _).ge.trans
    ((mul_le_mul_of_nonneg_left c (show (0 : ℝ) ≤ 2 / Fintype.card Y by positivity)).trans_eq (by ring)))
  have cm : Commute (pj fun b : B2 W X Y Pt Val => log b.1.1 x ≠ none ∧ b.1.2 x ≠ log b.1.1 x) (Call (univ.erase x)) :=
    Call_comm fun x' h => (at' fun _ => x').pj_op (fun b v => by
      simp only [at', Function.update_of_ne (mem_erase.1 h).1.symm]) _
  have z : pj (fun b : B2 W X Y Pt Val => log b.1.1 x ≠ none ∧ b.1.2 x ≠ log b.1.1 x) (Cx x 𝒯.comp.φ) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← (Call_uni (univ.erase x)).norm, ← Module.End.mul_apply, ← cm.eq,
      Module.End.mul_apply, ← Module.End.mul_apply (Call _), Call_erase, 𝒯.exact,
      pj_supp (q := fun _ => False) fun b hb => ⟨fun h => h.2 (tr b hb x h.1), False.elim⟩, pj_false fun _ => not_false]
    simp
  have r := rec_cell (at' fun _ => x) (tg := fun b : B2 W X Y Pt Val => log b.1.1 x) (fun _ _ => rfl)
    (χ := Cx x 𝒯.comp.φ) fun b h1 h2 => by
      have := congrArg (· b) z
      simp only [pj_ap] at this
      rwa [if_pos ⟨h1, h2⟩] at this
  rw [show (at' fun _ => x).op sw (Cx x 𝒯.comp.φ) = 𝒯.comp.φ from LinearMap.congr_fun (sw_inv _) _,
    show pj (fun b : B2 W X Y Pt Val => log b.1.1 x ≠ none) (Cx x 𝒯.comp.φ) = Cx x (pj _ 𝒯.comp.φ) from
      LinearMap.congr_fun (pjW_Cs (fun w _ => log w x ≠ none) _).eq _, show ‖Cx x _‖ ^ 2 = _ from (sw_uni _).norm _] at r
  exact r

end QueryEngine
