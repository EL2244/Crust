import QuantumEngine.OneRandomFunction
/-! Collisions of a cut random function. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical Matrix
variable {W X Y : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
variable {Dg : Type} [Fintype Dg] (cut : Y → Dg)
/-- Every digest has at most the share p of all values. -/
def Flat (p : ℝ) : Prop := ∀ d, ((univ.filter fun y => cut y = d).card : ℝ) ≤ p * Fintype.card Y
/-- Cell x holds a value with the cut d; two cells share a cut. -/
def Ct (D : DB X Y) (x : X) (d : Dg) : Prop := ∃ y, D x = some y ∧ cut y = d
def Co (D : DB X Y) : Prop := ∃ x x' d, x ≠ x' ∧ Ct cut D x d ∧ Ct cut D x' d
variable {cut} {p : ℝ}
theorem Flat.p0 (h : Flat cut p) : 0 ≤ p :=
  nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (h (cut (Classical.arbitrary Y)))) cardY
theorem Flat.many (h : Flat cut p) {ι : Type} (s : Finset ι) (f : ι → Dg) {q : Y → Prop} {m : ℝ} (hm : (s.card : ℝ) ≤ m)
    (k : ∀ y, q y → ∃ i ∈ s, cut y = f i) : ((univ.filter q).card : ℝ) ≤ m * p * Fintype.card Y := by
  have a : (univ.filter q).card ≤ ∑ i ∈ s, (univ.filter fun y => cut y = f i).card :=
    le_trans (Finset.card_le_card fun y hy => by simpa using k y (mem_filter.1 hy).2) Finset.card_biUnion_le
  refine (Nat.cast_le.2 a).trans ?_
  rw [Nat.cast_sum, mul_assoc]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h (f i)).trans ?_
  rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hm (mul_nonneg h.p0 cardY.le)
theorem Ct_upd {D : DB X Y} {a x : X} (ne : x ≠ a) (v : Option Y) (d : Dg) : Ct cut (Function.update D a v) x d ↔ Ct cut D x d := by
  rw [Ct, Function.update_of_ne ne]; rfl
theorem Ct_none {D : DB X Y} {a x : X} {d : Dg} : Ct cut (Function.update D a none) x d ↔ x ≠ a ∧ Ct cut D x d := by
  by_cases c : x = a
  · simp [Ct, c]
  · simp [Ct_upd c, c]
theorem Ct_some (D : DB X Y) (a : X) (y : Y) (d : Dg) : Ct cut (Function.update D a (some y)) a d ↔ cut y = d := by simp [Ct]
theorem Ct.fn {D : DB X Y} {x : X} {d : Dg} (h : Ct cut D x d) : D x ≠ none ∧ cut (fn D x) = d := by
  obtain ⟨y, e, k⟩ := h; simp [QueryEngine.fn, e, k]
theorem pj_not {B : Type} [Fintype B] (q : B → Prop) : (pj fun b => ¬ q b) = 1 - pj q := by
  ext x b; simp only [pj_ap, LinearMap.sub_apply, PiLp.sub_apply, Module.End.one_apply]
  by_cases q b <;> simp [*]
theorem root_eq (ϱ κ : ℝ) (h : 0 ≤ ϱ) : √(ϱ / 2) * √(4 * κ ^ 2 + 2) = √((2 * κ ^ 2 + 1) * ϱ) := by
  rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
theorem pj_parts {B ι : Type} [Fintype B] [Fintype ι] (sel : B → ι) (x : Reg B ℂ) :
    ∑ j, ‖pj (fun b => sel b = j) x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← (pj_orth (p := fun j b => sel b = j) fun _ _ _ a b => a.symm.trans b).norm_sum,
    pj_sum univ (p := fun j b => sel b = j) fun _ _ _ _ _ a b => a.symm.trans b, pj_true fun b => ⟨_, mem_univ _, rfl⟩]; rfl
theorem call_loc {ι : Type} [Fintype ι] (sel : W → ι) (q : B1 W X Y → Prop) (U : S1 W X Y →ₗ[ℂ] S1 W X Y)
    (h : ∀ j, (∃ b, sel b.1.1 = j ∧ q b) → ∃ U' s, (pj fun b => sel b.1.1 = j) * U = (pj fun b => sel b.1.1 = j) * U' ∧
      Call s * U' = Call univ ∧ ∀ x ∈ s, ∀ b v, sel b.1.1 = j → (q ((at' fun _ => x).set b v) ↔ q b)) (φ : S1 W X Y) :
    ‖pj q (Call univ φ)‖ ^ 2 = ‖pj q (U φ)‖ ^ 2 := by
  rw [← pj_parts (fun b : B1 W X Y => sel b.1.1), ← pj_parts (fun b : B1 W X Y => sel b.1.1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← Module.End.mul_apply (pj _) (pj q), pj_mul]
  by_cases c : ∃ b, sel b.1.1 = j ∧ q b
  · obtain ⟨U', s, a, e, k⟩ := h j c
    have cm : Commute (pj fun b : B1 W X Y => sel b.1.1 = j ∧ q b) (Call s) := Call_comm fun x hx =>
      (at' fun _ => x).pj_op (fun b v => and_congr_right (k x hx b v)) _
    rw [← e, ← Module.End.mul_apply, ← mul_assoc, cm.eq, mul_assoc, Module.End.mul_apply, (Call_uni s).norm,
      ← Module.End.mul_apply _ U, ← pj_mul, pj_comm, mul_assoc, mul_assoc, a]
  · rw [pj_false (not_exists.1 c)]; simp

/-- The chance, over a uniform H, that the registers x, x' of the state o H hold a collision of cut ∘ H. -/
def colPr (o : (X → Y) → W → ℂ) (cut : Y → Dg) (x x' : W → X) : ℝ :=
  (∑ H : X → Y, ∑ w, if x w ≠ x' w ∧ cut (H (x w)) = cut (H (x' w)) then ‖o H w‖ ^ 2 else 0) / Fintype.card (X → Y)
theorem col_core (f : Flat cut p) {φ : S1 W X Y} {o : (X → Y) → W → ℂ} (ho : Call univ φ = lift o) (n : ‖φ‖ ≤ 1) {α : ℝ}
    (hα : ‖pj (fun b => Co cut b.1.2) φ‖ ≤ α) (x x' : W → X) : colPr o cut x x' ≤ (α + 4 * √(p / 2)) ^ 2 := by
  set q : B1 W X Y → Prop := fun b => x b.1.1 ≠ x' b.1.1 ∧ ∃ d, Ct cut b.1.2 (x b.1.1) d ∧ Ct cut b.1.2 (x' b.1.1) d with hq
  have e : colPr o cut x x' = ‖pj q (Call univ φ)‖ ^ 2 := by
    rw [ho, pj_supp (p := q) (x := lift o) (q := fun b => x b.1.1 ≠ x' b.1.1 ∧ cut (fn b.1.2 (x b.1.1)) = cut (fn b.1.2 (x' b.1.1)))
      fun b hb => and_congr_right' ⟨fun ⟨d, a, a'⟩ => a.fn.2.trans a'.fn.2.symm,
        fun k => ⟨_, ⟨_, (lift_supp hb).1 _, k⟩, _, (lift_supp hb).1 _, rfl⟩⟩,
      pj_lift fun H w => x w ≠ x' w ∧ cut (H (x w)) = cut (H (x' w)), lift_norm, colPr]
    congr 1
    exact Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
  have t1 : Bd (Qd (at' x) * pj q) √(p / 2) := Qd_thin _ f.p0 (fun b ⟨_, _, k, _⟩ => (Ct_none.1 k).1 rfl) fun b =>
    (f.many {()} (fun _ => cut (fn b.1.2 (x' b.1.1))) (m := 1) (by simp) fun y ⟨ne, d, k, k'⟩ =>
      ⟨(), by simp, ((Ct_some _ _ _ _).1 k).trans ((Ct_upd (Ne.symm ne) _ _).1 k').fn.2.symm⟩).trans_eq (by rw [one_mul])
  have t2 : Bd (Qd (at' x') * pj q) √(p / 2) := Qd_thin _ f.p0 (fun b ⟨_, _, _, k⟩ => (Ct_none.1 k).1 rfl) fun b =>
    (f.many {()} (fun _ => cut (fn b.1.2 (x b.1.1))) (m := 1) (by simp) fun y ⟨ne, d, k, k'⟩ =>
      ⟨(), by simp, ((Ct_some _ _ _ _).1 k').trans ((Ct_upd ne _ _).1 k).fn.2.symm⟩).trans_eq (by rw [one_mul])
  rw [e, call_loc (fun w => (x w, x' w)) q (Cs x * Cs x') fun j ⟨b, ej, k⟩ =>
    ⟨Cx j.1 * Cx j.2, (univ.erase j.2).erase j.1, ?_, ?_, fun z hz b v e => ?_⟩]
  · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have s0 := Real.sqrt_nonneg (p / 2)
    have a := sw_thin _ s0 t1 (Cs x' φ)
    have a' := sw_thin _ s0 t2 φ
    have n' : ‖Cs x' φ‖ ≤ 1 := (uni_bd (sw_uni _) _).trans (by rwa [one_mul])
    have c : ‖pj q φ‖ ≤ _ := le_trans ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ((pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b ⟨ne, d, k, k'⟩ => ⟨_, _, d, ne, k, k'⟩) _)) hα
    change ‖pj q (Cs x' _)‖ ≤ _ at a'
    refine a.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left n s0, mul_le_mul_of_nonneg_left n' s0]
  · rw [← mul_assoc, Cs_at x j.1 (p := fun w => (x w, x' w) = j) fun w e => congrArg Prod.fst e,
      (pjW_Cs (fun w _ => (x w, x' w) = j) _).eq, mul_assoc,
      Cs_at x' j.2 (p := fun w => (x w, x' w) = j) fun w e => congrArg Prod.snd e, ← mul_assoc, ← mul_assoc,
      (pjW_Cs (fun w _ => (x w, x' w) = j) _).eq]
  · rw [← mul_assoc, ← Call_erase j.2]
    congr 1
    exact Finset.noncommProd_erase_mul _ (mem_erase.2 ⟨ej ▸ k.1, mem_univ _⟩) _ _
  · simp only [mem_erase, ← e] at hz
    simp only [hq, at', Ct_upd (Ne.symm hz.1), Ct_upd (Ne.symm hz.2.1)]

namespace Stage
variable (𝒮 : Stage W X Y) (i : W → ℂ)
/-- The final state of the real run with the function H, from the start i. -/
def out (H : X → Y) : W → ℂ := 𝒮.mat H 𝒮.q *ᵥ i
def ψ (t : ℕ) : S1 W X Y := prd 𝒮.V 𝒮.C t (start i fun _ => bot)
theorem call_ψ : Call univ (𝒮.ψ i 𝒮.q) = lift (𝒮.out i) := 𝒮.exact (start_lift i) _
variable {𝒮 i} {κ : ℝ} (h : 𝒮.Bal κ) (hi : ∑ w, ‖i w‖ ^ 2 = 1) (f : Flat cut p)
include h hi
theorem ψ_le (t : ℕ) : ‖𝒮.ψ i t‖ ≤ 1 :=
  (prd_bd 𝒮.V_bd (fun t => (h.qry t).cq_bd) t (start i fun _ => bot)).trans_eq (by
    rw [start_norm hi fun _ => bot_sum, mul_one])
include f
theorem co_ind (t : ℕ) : pj (fun b => nfill b.1.2 ≤ t) (𝒮.ψ i t) = 𝒮.ψ i t ∧
    ‖pj (fun b => Co cut b.1.2) (𝒮.ψ i t)‖ ≤ ∑ j ∈ range t, √((2 * κ ^ 2 + 1) * (j * p)) := by
  have cV : ∀ t (q : DB X Y → Prop) x, pj (fun b : B1 W X Y => q b.1.2) (𝒮.V t x) = 𝒮.V t (pj (fun b => q b.1.2) x) :=
    fun t q => LinearMap.congr_fun (𝒮.pj_V t q).eq
  induction t with
  | zero =>
    have s : ∀ b, (start i fun _ => bot : S1 W X Y) b ≠ 0 → ∀ x, b.1.2 x = none := fun b hb x => by
      by_contra c
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 c
      refine hb ?_
      simp only [start]
      rw [Finset.prod_eq_zero (mem_univ x) (by simp [e, bot])]; simp
    simp only [ψ, prd]
    constructor
    · rw [cV 0 fun D => nfill D ≤ 0, pj_supp (q := fun _ => True) fun b hb => by simp [nfill, s b hb],
        pj_true fun _ => trivial]; rfl
    · rw [cV 0 (Co cut), pj_supp (q := fun _ => False) fun b hb => by simp [Co, Ct, s b hb],
        pj_false fun _ => not_false]; simp
  | succ t ih =>
    obtain ⟨i2, i3⟩ := ih
    have i1 := ψ_le h hi t
    rw [show 𝒮.ψ i (t + 1) = 𝒮.V (t + 1) (𝒮.C t (𝒮.ψ i t)) from rfl]
    generalize 𝒮.ψ i t = χ at *
    have cC : ∀ (q : DB X Y → Prop) x, pj (fun b : B1 W X Y => q (Function.update b.1.2 (𝒮.ad t b.1.1) none)) (𝒮.C t x)
        = 𝒮.C t (pj (fun b => q (Function.update b.1.2 (𝒮.ad t b.1.1) none)) x) := fun q => LinearMap.congr_fun
      (cq_comm (𝒮.pj_Q t q) (𝒮.pj_O t fun a D => q (Function.update D a none))).eq
    constructor
    · have k1 : pj (fun b : B1 W X Y => nfill (Function.update b.1.2 (𝒮.ad t b.1.1) none) ≤ t) χ = χ := by
        rw [← i2, ← Module.End.mul_apply, pj_mul_of' fun b h => (nfill_le _ _).1.trans h]
      rw [cV _ fun D => nfill D ≤ t + 1, ← k1, ← cC fun D => nfill D ≤ t, ← Module.End.mul_apply (pj _),
        pj_mul_of' fun b h => (nfill_le _ _).2.trans (Nat.succ_le_succ h)]
    have th := 𝒮.thin t (fun a D => Co cut D ∧ ¬ Co cut (Function.update D a none) ∧ nfill (Function.update D a none) ≤ t)
      (ϱ := t * p) (mul_nonneg (Nat.cast_nonneg t) f.p0) (fun a D k e => k.2.1 (by rw [← e, Function.update_eq_self]; exact k.1))
      fun a D => by
        by_cases c : nfill (Function.update D a none) ≤ t
        · refine f.many (univ.filter fun x => Function.update D a none x ≠ none) (fun x => cut (fn D x))
            (by exact_mod_cast c) fun y ⟨⟨x, x', d, ne, k, k'⟩, n, _⟩ => ?_
          rw [Function.update_idem] at n
          have one : ∀ x', x' ≠ a → Ct cut (Function.update D a (some y)) a d → Ct cut (Function.update D a (some y)) x' d →
              ∃ i ∈ univ.filter fun x => Function.update D a none x ≠ none, cut y = cut (fn D i) := fun x' ne k k' => by
            rw [Ct_upd ne] at k'
            exact ⟨x', by simp [ne, k'.fn.1], ((Ct_some _ _ _ _).1 k).trans k'.fn.2.symm⟩
          by_cases e : x = a
          · exact one x' (e ▸ ne.symm) (e ▸ k) k'
          by_cases e' : x' = a
          · exact one x e (e' ▸ k') k
          · exact absurd ⟨x, x', d, ne, Ct_none.2 ⟨e, (Ct_upd e _ _).1 k⟩, Ct_none.2 ⟨e', (Ct_upd e' _ _).1 k'⟩⟩ n
        · exact f.many ∅ (fun x : X => cut (fn D x)) (by simp) fun y k => (c (by simpa using k.2.2)).elim
    set x := pj (fun b : B1 W X Y => ¬ Co cut b.1.2) χ with hx
    have k1 : pj (fun b : B1 W X Y => ¬ Co cut (Function.update b.1.2 (𝒮.ad t b.1.1) none) ∧
        nfill (Function.update b.1.2 (𝒮.ad t b.1.1) none) ≤ t) x = x := by
      rw [hx, ← i2, ← Module.End.mul_apply (pj _) (pj _) χ, pj_mul, ← Module.End.mul_apply, pj_mul_of' fun b k =>
        ⟨fun ⟨x, x', d, ne, a, a'⟩ => k.1 ⟨x, x', d, ne, (Ct_none.1 a).2, (Ct_none.1 a').2⟩, (nfill_le _ _).1.trans k.2⟩]
    have k2 := th.se (h.qry t) x
    rw [mul_sub, th.so.eq, LinearMap.sub_apply, Module.End.mul_apply (𝒮.O t), hx, ← Module.End.mul_apply (pj _) (pj _) χ,
      pj_mul, pj_false (p := fun b : B1 W X Y => (_ ∧ _) ∧ ¬ Co cut b.1.2) fun b k => k.2 k.1.1, LinearMap.zero_apply, map_zero, sub_zero, ← hx, ← pj_mul,
      Module.End.mul_apply, Module.End.mul_apply, root_eq _ _ (mul_nonneg (Nat.cast_nonneg t) f.p0)] at k2
    have k3 := (cC (fun D => ¬ Co cut D ∧ nfill D ≤ t) x).trans (congrArg _ k1)
    have k4 := (proj_bd (pj_proj fun b : B1 W X Y => Co cut b.1.2)).con (h.qry t).cq_bd (pj (fun b => Co cut b.1.2) χ)
    have k5 := mul_le_of_le_one_right (Real.sqrt_nonneg ((2 * κ ^ 2 + 1) * (t * p))) (((pj_proj _).le' χ : ‖x‖ ≤ _).trans i1)
    rw [cV _ (Co cut), Finset.sum_range_succ]
    refine (𝒮.V_bd _ _).trans ?_
    rw [one_mul, show χ = pj (fun b => Co cut b.1.2) χ + x by rw [hx, pj_not]; simp, map_add, map_add]
    rw [C] at k3 ⊢
    rw [k3] at k2
    exact (norm_add_le _ _).trans (add_le_add (k4.trans (by rwa [one_mul])) (k2.trans k5))
theorem co_le : ‖pj (fun b => Co cut b.1.2) (𝒮.ψ i 𝒮.q)‖ ≤ √(4 / 9 * (2 * κ ^ 2 + 1) * 𝒮.q ^ 3 * p) := by
  have p0 := f.p0
  refine (co_ind h hi f _).2.trans (Real.le_sqrt_of_sq_le ?_)
  simp only [mul_left_comm (2 * κ ^ 2 + 1), Real.sqrt_mul (Nat.cast_nonneg _), ← Finset.sum_mul]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (sqrt_sum 𝒮.q) 2) (by positivity)).trans_eq ?_
  rw [mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
theorem col_le (x x' : W → X) :
    colPr (𝒮.out i) cut x x' ≤ (√(4 / 9 * (2 * κ ^ 2 + 1) * 𝒮.q ^ 3 * p) + 4 * √(p / 2)) ^ 2 :=
  col_core f (𝒮.call_ψ i) (ψ_le h hi _) (co_le h hi f) x x'
end Stage

end QueryEngine
