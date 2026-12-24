import TableFilling.Numbers
/-! Provers that test the model: one that reads a list of cells, and one that queries two cells at once. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

variable {F : Fmt} {A : Type} [Fintype A]
theorem uni_of {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {U : E →ₗ[ℂ] E}
    (h : ∀ x, ‖U x‖ ^ 2 = ‖x‖ ^ 2) : Uni U :=
  have l : U† * U = 1 := gram_eq Proj.one h
  ⟨l, mul_eq_one_comm.1 l⟩
theorem ctrl_ap' (W : (F.Y → F.Ans) → Matrix A A ℂ) (x : Sp F A) (a G) : ctrl W x (a, G) = ∑ a', W G a a' * x (a', G) := by
  unfold ctrl; rfl
/-- The matrix of a permutation. -/
def pm (σ : Equiv.Perm A) : Matrix A A ℂ := Matrix.of fun a a' => if a = σ a' then 1 else 0
theorem perm_ap (σ : (F.Y → F.Ans) → Equiv.Perm A) (x : Sp F A) (a G) :
    ctrl (fun G => pm (σ G)) x (a, G) = x ((σ G).symm a, G) := by
  rw [ctrl_ap', sum_eq_single ((σ G).symm a) (fun a' _ ne => by
    rw [pm, Matrix.of_apply, if_neg fun e => ne (by simp [e]), zero_mul]) (by simp)]
  simp [pm]
theorem cells_perm_uni (σ : (F.Y → F.Ans) → Equiv.Perm A) :
    Uni (ctrl (fun G => pm (σ G)) : Sp F A →ₗ[ℂ] Sp F A) := uni_of fun x => by
  simp only [reg_norm, Fintype.sum_prod_type_right, perm_ap]
  exact sum_congr rfl fun G _ => Equiv.sum_comp (σ G).symm fun a => ‖x (a, G)‖ ^ 2
theorem Run.queries_all (u : Run F A) (h : ∀ t a, u.addr t a ≠ none) (T0 : ℕ) (φ : Sp F A) :
    u.queries T0 φ = T0 * ‖φ‖ ^ 2 := by
  simp only [Run.queries, fun t => pj_true (p := fun b : Bas A F.Y F.Ans => u.addr t b.1 ≠ none) fun b => h t b.1,
    Module.End.one_apply, (u.upto_uni _).norm, sum_const, card_range, nsmul_eq_mul]
theorem Run.queries_none (u : Run F A) (h : ∀ t a, u.addr t a = none) (T0 : ℕ) (φ : Sp F A) :
    u.queries T0 φ = 0 ∧ ∀ t z m, cell z m * u.step t = u.step t * cell z m := by
  refine ⟨sum_eq_zero fun t _ => ?_, fun t z m => ?_⟩
  · rw [pj_false fun b c => c (h t b.1)]; simp
  · simp only [Run.step, h, Option.map_none]; exact cell_ctrl z m _

section reader
variable (h : F.Str → F.Dg) (hd : F.Mu → F.Dd) {n : ℕ} (y : Fin n → F.Y)
def blank (F : Fmt) : F.Ans := (fun _ => false, Classical.arbitrary _)
def write (n t : ℕ) (v : Option F.Ans) : Equiv.Perm (Fin n → F.Ans) :=
  Equiv.piCongrRight fun i => if i.1 = t then Equiv.swap (blank F) (v.getD (blank F)) else Equiv.refl _
/-- Step t reads the cell of y t into slot t. -/
def reader : Run F (Fin n → F.Ans) where
  h := h
  hd := hd
  addr t _ := if c : t < n then some (y ⟨t, c⟩) else none
  o t v := pm (write n t v)
  uni t := by
    simp only [if_true]
    exact cells_perm_uni (F := F) fun G => write n t ((if c : t < n then some (y ⟨t, c⟩) else none).map G)
def blanks (F : Fmt) (n : ℕ) : Reg (Fin n → F.Ans) ℂ := WithLp.toLp 2 fun a => if a = fun _ => blank F then 1 else 0
theorem blanks_norm : ‖blanks F n‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, reg_norm, sum_eq_single (fun _ => blank F) (fun a _ ne => by simp [blanks, ne])
    (by simp)]
  simp [blanks]
theorem reader_upto : ∀ t ≤ n, ∀ a G, (reader h hd y).upto t (start F (blanks F n)) (a, G)
    = if a = fun i => if i.1 < t then G (y i) else blank F then (((√(Fintype.card (F.Y → F.Ans)))⁻¹ : ℝ) : ℂ) else 0
  | 0, _, a, G => by simp [Run.upto, start, blanks]
  | t + 1, ht, a, G => by
    have s := perm_ap (F := F) (fun G => write n t (some (G (y ⟨t, ht⟩)))) ((reader h hd y).upto t (start F (blanks F n))) a G
    rw [reader_upto t (by omega)] at s
    have e : (reader h hd y).step t = ctrl fun G => pm (write n t (some (G (y ⟨t, ht⟩)))) := by
      simp only [Run.step, reader, dif_pos (show t < n from ht), if_true, Option.map_some]; rfl
    rw [Run.upto, Module.End.mul_apply, e]
    refine s.trans (if_congr ?_ rfl rfl)
    rw [Equiv.symm_apply_eq]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    simp only [write, Equiv.piCongrRight_apply, Pi.map_apply]
    by_cases c : i.1 = t
    · simp [c, show (⟨t, ht⟩ : Fin n) = i from Fin.ext c.symm]
    · simp [c, show i.1 < t + 1 ↔ i.1 < t by omega]
theorem reader_prob (p : Bas (Fin n → F.Ans) F.Y F.Ans → Prop) :
    ‖pj p ((reader h hd y).upto n (start F (blanks F n)))‖ ^ 2
      = #{G : F.Y → F.Ans | p (fun t => G (y t), G)} / Fintype.card (F.Y → F.Ans) := by
  rw [pj_norm, Fintype.sum_prod_type_right, card_filter, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun G _ => ?_
  simp only [reader_upto h hd y n le_rfl, Fin.is_lt, if_true]
  rw [sum_eq_single (fun t => G (y t)) (fun a _ ne => by simp [ne]) (by simp), if_pos rfl, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, inv_sqrt_sq]
  split_ifs <;> simp
theorem reader_queries : (reader h hd y).queries n (start F (blanks F n)) = n := by
  rw [Run.queries, sum_congr rfl (g := fun _ => 1) fun t ht => by
    rw [pj_true fun b => by simp [reader, mem_range.1 ht], Module.End.one_apply, (Run.upto_uni _ _).norm, start_norm,
      blanks_norm, one_pow]]
  simp
theorem hit_count {Y R : Type} [Fintype Y] [Fintype R] [Nonempty R] {y : Fin n → Y} (hy : Function.Injective y) (S : Finset R) :
    (#{G : Y → R | ∃ t, G (y t) ∈ S} : ℝ) / Fintype.card (Y → R) = 1 - (1 - #S / Fintype.card R) ^ n := by
  have c : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have c' : (Fintype.card (Y → R) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have a : ({G : Y → R | ∃ t, G (y t) ∈ S} : Finset _)
      = (Fintype.piFinset fun z => if z ∈ univ.image y then Sᶜ else univ)ᶜ := by
    ext G
    simp only [mem_filter, mem_univ, true_and, mem_compl, Fintype.mem_piFinset, not_forall]
    constructor
    · rintro ⟨t, m⟩; exact ⟨y t, by simpa using m⟩
    · rintro ⟨z, m⟩
      split_ifs at m with k
      · obtain ⟨t, -, rfl⟩ := mem_image.1 k; exact ⟨t, by simpa using m⟩
      · simp at m
  rw [a, card_compl, Nat.cast_sub (card_le_univ _), sub_div, div_self c', Fintype.card_piFinset, Fintype.card_fun]
  congr 1
  push_cast
  rw [← card_univ (α := Y), ← prod_const, ← prod_div_distrib, prod_congr rfl
    (g := fun z => if z ∈ univ.image y then 1 - (#S : ℝ) / Fintype.card R else 1) fun z _ => by
      split_ifs
      · rw [card_compl, Nat.cast_sub (card_le_univ _), sub_div, div_self c]
      · rw [card_univ, div_self c], prod_ite_mem, univ_inter, prod_const, card_image_of_injective _ hy, card_fin]
/-- The probability that the reader ends with the registers and cells in p. -/
def readProb (out : (Fin n → F.Ans) → F.Prf) (p : F.Tr → Prop) : ℝ :=
  ‖on out p ((reader h hd y).upto n (start F (blanks F n)))‖ ^ 2
/-- The density of a set of answers. -/
def share (S : Finset F.Ans) : ℝ := #S / Fintype.card F.Ans
theorem reader_all (out : (Fin n → F.Ans) → F.Prf) (p : F.Tr → Prop) (e : ∀ G, p (tr out (fun t => G (y t), G))) :
    readProb h hd y out p = 1 := by
  rw [readProb, on, reader_prob, filter_true_of_mem fun G _ => e G, card_univ,
    div_self (by exact_mod_cast Fintype.card_ne_zero)]
/-- The valid answers with a challenge in D, and all answers with a challenge in D. -/
def hits (F : Fmt) (D : Finset F.Ch) : Finset F.Ans := F.valid.filter (·.2 ∈ D)
def shows (F : Fmt) (D : Finset F.Ch) : Finset F.Ans := univ.filter (·.2 ∈ D)
theorem share_valid (D : Finset F.Ch) : share (hits F D) = 1 / 2 ^ F.g * (#D / Fintype.card F.Ch) := by
  have c : (Fintype.card F.Ch : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [share, show hits F D = {fun _ => false} ×ˢ D by
    ext v; simp only [hits, Fmt.valid, mem_filter, mem_product, mem_singleton, mem_univ, true_and]]
  simp; field_simp
theorem share_any (D : Finset F.Ch) : share (shows F D) = #D / Fintype.card F.Ch := by
  rw [share, show shows F D = univ ×ˢ D by
    ext v; simp only [shows, mem_filter, mem_product, mem_univ, true_and]]
  simp; field_simp
theorem reader_hit (hy : Function.Injective y) (S : Finset F.Ans) (out : (Fin n → F.Ans) → F.Prf) (p : F.Tr → Prop)
    (e : ∀ G, p (tr out (fun t => G (y t), G)) ↔ ∃ t, G (y t) ∈ S) :
    readProb h hd y out p = 1 - (1 - share S) ^ n := by
  rw [readProb, share, on, reader_prob, ← hit_count hy S]
  congr 3; ext G; simp only [mem_filter, mem_univ, true_and]; exact e G
/-- The experiment with one setup value and the reader. -/
def readExp {e : Fin F.r → ℝ} {V : Iop F} (hV : V.Hyp e) (out : (Fin n → F.Ans) → F.Prf) : Exp F (Fin n → F.Ans) Unit e :=
  { w := fun _ => 1, w0 := fun _ => zero_le_one, w1 := by simp, V := fun _ => V, hV := fun _ => hV,
    u := fun _ => reader h hd y, out := out, ψ := blanks F n, unit := blanks_norm }
variable {e : Fin F.r → ℝ} {V : Iop F} (hV : V.Hyp e) (out : (Fin n → F.Ans) → F.Prf) {P : Par} (hP : P.T0 = n)
include hP
theorem readExp_queries : (readExp h hd y hV out).queries P = n := by
  simp only [Exp.queries, readExp, univ_unique, sum_singleton, one_mul, hP, reader_queries]
theorem readExp_accept : (readExp h hd y hV out).accept P
    = readProb h hd y out ((reader h hd y).acc V) := by
  simp only [readProb, Exp.accept, readExp, univ_unique, sum_singleton, one_mul, hP, Run.begin, comp_apply]
end reader

section parity
variable (h : F.Str → F.Dg) (hd : F.Mu → F.Dd) (y : Bool → F.Y) (β : F.Ans → Bool)
/-- One query at the point that a bit names, with the phase of β, and then a Hadamard gate. -/
def parity : Run F Bool where
  h := h
  hd := hd
  addr t a := if t = 0 then some (y a) else none
  o t v := Matrix.of fun a a' => if t = 0 then (if a = a' then (if v.map β = some true then -1 else 1) else 0)
    else if a && a' then -(((√2)⁻¹ : ℝ) : ℂ) else ((√2)⁻¹ : ℝ)
  uni t := uni_of fun x => by
    simp only [reg_norm, Fintype.sum_prod_type_right, ctrl_ap', Fintype.sum_bool, Matrix.of_apply]
    refine sum_congr rfl fun G _ => ?_
    by_cases c : t = 0
    · simp only [c, if_true, Option.map_some, Bool.true_eq_false, Bool.false_eq_true, if_false, ite_self, zero_mul, add_zero,
        zero_add, norm_mul]
      split_ifs <;> simp
    · have s : ‖(((√2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt two_pos.le, one_div]
      simp only [c, if_false, if_true, Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, neg_mul,
        neg_add_eq_sub, ← mul_sub, ← mul_add, norm_mul, mul_pow, s]
      have := parallelogram_law_with_norm ℂ (x (false, G)) (x (true, G))
      rw [add_comm (x (true, G))]; linarith
def plus2 : Reg Bool ℂ := WithLp.toLp 2 fun _ => ((√2)⁻¹ : ℝ)
theorem plus2_norm : ‖plus2‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, reg_norm]
  simp only [plus2, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt two_pos.le]; norm_num
theorem parity_spec : (parity h hd y β).queries 2 (start F plus2) = 1 ∧
    pj (fun b => b.1 = xor (β (b.2 (y false))) (β (b.2 (y true)))) ((parity h hd y β).upto 2 (start F plus2))
      = (parity h hd y β).upto 2 (start F plus2) := by
  constructor
  · rw [Run.queries, sum_range_succ, sum_range_one, pj_true fun b => by simp [parity], pj_false fun b => by simp [parity]]
    simp [Run.upto, start_norm, plus2_norm]
  · refine pj_fix_iff.2 fun ⟨a, G⟩ ne => ?_
    by_contra c
    refine ne ?_
    simp only [Run.upto, mul_one, Module.End.mul_apply, Run.step, ctrl_ap', Fintype.sum_bool, parity, Matrix.of_apply, start, plus2]
    cases a <;> cases b0 : β (G (y false)) <;> cases b1 : β (G (y true)) <;> simp [b0, b1] at c ⊢
end parity

end TableFilling
