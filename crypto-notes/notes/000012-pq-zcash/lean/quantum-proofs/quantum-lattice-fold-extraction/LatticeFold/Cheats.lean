import LatticeFold.Extraction
import QuantumRewinding.ModelTests
/-! Two broken protocols with provers that cheat, and a prover that queries in superposition. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets Run

variable (F : Type) [Field F] [Fintype F]
/-- Four rounds and one column, with messages, digests and seeds in a field. -/
abbrev cheatSets : Sets :=
  { r := 3, k := 1, St := Unit, Dg := F, Msg := F, Rg := F, Zm := F, Cm := F, Ym := F, Ω := F, Cl := F, O := Unit,
    Z := Unit, o0 := () }
variable {F}
/-- The seed in a cell. -/
def seed (v : (cheatSets F).Val) : F := v.2.2 (0 : Fin 1)
theorem seed_inj : Function.Injective (seed (F := F)) := fun _ _ e =>
  Prod.ext rfl (Prod.ext rfl (funext fun i => by rw [Subsingleton.elim i (0 : Fin 1)]; exact e))
theorem card_val : Fintype.card (cheatSets F).Val = Fintype.card F :=
  Fintype.card_of_bijective ⟨seed_inj, fun a => ⟨((), (), fun _ => a), rfl⟩⟩
/-- Nothing is a witness, and the verifier checks that the column equals the first challenge, which a column fixed in
advance seldom does. With dig = false a digest is its message, but the commitment is the zero map and the column is
claimed in the last message. With dig = true the commitment is the identity, but every message is valid for every digest. -/
def cheatProto (dig : Bool) : Proto (cheatSets F) (1 / Fintype.card F) fun _ => 1 / Fintype.card F where
  valid _ d m := dig = true ∨ d = m
  ok _ := True
  ch ω := ω
  cls ω := ω
  small n := by simpa using card_le_one.2 fun a p b q => (mem_filter.1 p).2.trans (mem_filter.1 q).2.symm
  Com := if dig then LinearMap.id else 0
  U m _ := if dig then m else 0
  U0 _ := 0
  Y m _ := if dig then 0 else m
  Y0 _ := 0
  Ev _ _ _ := if dig then 0 else LinearMap.id
  Vis _ M ρ := M (if dig then 0 else Fin.last _) = seed (ρ (0 : Fin 3))
  Vl _ _ := True
  Op o := IsUnit o.2
  unit _ h := h
  forks _ _ ω j ω' _ _ h _ _ := isUnit_iff_ne_zero.2 (sub_ne_zero.2 h)
  Wit _ _ _ := False
  Bad _ _ _ _ W := univ.filter fun v => seed v = W (0 : Fin 1)
  past _ _ _ _ _ _ _ _ _ := rfl
  sparse _ _ _ _ _ _ := by
    rw [card_val, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    rw [Nat.cast_le_one, card_le_one]
    exact fun a p b q => seed_inj ((mem_filter.1 p).2.trans (mem_filter.1 q).2.symm)
  lucky _ _ _ W _ v k := by
    refine ⟨(0 : Fin 3), mem_filter.2 ⟨mem_univ _, v.symm.trans ?_⟩⟩
    cases dig
    · exact (k (0 : Fin 1)).2.symm
    · exact (k (0 : Fin 1)).1.symm
/-- The messages and digests that the cheating prover sends, once it has seen the first challenge ρ. -/
def cheatMsgs (dig : Bool) (ρ : F) : (cheatSets F).Msgs := fun i => if dig = true ∨ i = Fin.last _ then ρ else 0
def cheatHead (dig : Bool) (ρ : F) : (cheatSets F).Head := ((), fun i => if dig then 0 else cheatMsgs dig ρ i)
theorem cheat_pt (dig : Bool) (ρ : F) : pt 0 (cheatHead dig ρ) = pt 0 (cheatHead dig (0 : F)) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  show (if i ≤ 0 then some _ else none) = if i ≤ 0 then some _ else none
  split_ifs with h
  · rw [le_antisymm h (Fin.zero_le _)]; cases dig <;> rfl
  · rfl
/-- Two queries: the first point, then the last. -/
def cheatQuery (dig : Bool) : Strategy (cheatSets F).Pt (cheatSets F).Val :=
  ⟨2, ((), (), 0), fun t a => if t = 0 then pt 0 (cheatHead dig 0) else pt (Fin.last _) (cheatHead dig (seed (a 0))),
    fun t a a' h => by split_ifs with e; exacts [rfl, by rw [h 0 (Nat.pos_of_ne_zero e)]]⟩
def cheatRun (dig : Bool) (τ0 β0 τ1 β1 : ℝ) :
    Run (cheatSets F) (1 / Fintype.card F) (fun _ => 1 / Fintype.card F) (Fin 2 → (cheatSets F).Val) :=
  ⟨cheatProto dig, (cheatQuery dig).adv,
    fun a => (cheatHead dig (seed (a 0)), cheatMsgs dig (seed (a 0)), seed (a 1) * seed (a 0)), fun _ => True, τ0, β0, τ1, β1⟩
theorem cheat_fail (dig : Bool) (τ0 β0 τ1 β1 : ℝ) : (cheatRun (F := F) dig τ0 β0 τ1 β1).fail = 1 := by
  have no : ∀ x m W, ¬ (cheatRun (F := F) dig τ0 β0 τ1 β1).P.Wit x m W := fun _ _ _ h => h
  rw [Run.fail, sum_eq_zero fun a _ => sum_eq_zero fun W _ => if_neg (no _ _ _), sub_zero]
  refine (congrArg (‖·‖ ^ 2) (pj_fix_iff.2 fun b ne => ?_)).trans (QuantumRewinding.Adv.φ_norm _)
  have e0 : b.1 0 = b.2 (pt 0 (cheatHead dig 0)) := Strategy.answers (cheatQuery (F := F) dig) ne (i := 0) two_pos
  have e1 : b.1 1 = b.2 (pt (Fin.last _) (cheatHead dig (seed (b.1 0)))) :=
    Strategy.answers (cheatQuery (F := F) dig) ne (i := 1) one_lt_two
  refine ⟨⟨fun j => ?_, rfl, fun _ => trivial, ?_, trivial, ?_, ?_⟩, trivial⟩
  · cases dig; exacts [.inr rfl, .inl rfl]
  · show cheatMsgs dig (seed (b.1 0)) (if dig then 0 else Fin.last _) = seed (b.2 (pt 0 (cheatHead dig (seed (b.1 0)))))
    rw [cheat_pt, ← e0]; cases dig <;> simp [cheatMsgs]
  · show (if dig then LinearMap.id else 0 : F →ₗ[F] F) (seed (b.1 1) * seed (b.1 0)) = 0 + ∑ i : Fin 1,
      (b.2 (pt (Fin.last _) (cheatHead dig (seed (b.1 0))))).2.2 i • if dig then cheatMsgs dig (seed (b.1 0)) 0 else 0
    rw [← e1]; cases dig <;> simp [cheatMsgs, seed]
  · show (if dig then 0 else LinearMap.id : F →ₗ[F] F) (seed (b.1 1) * seed (b.1 0)) = 0 + ∑ i : Fin 1,
      (b.2 (pt (Fin.last _) (cheatHead dig (seed (b.1 0))))).2.2 i •
        if dig then 0 else cheatMsgs dig (seed (b.1 0)) (Fin.last _)
    rw [← e1]; cases dig <;> simp [cheatMsgs, seed]
theorem cheat_stat (hF : 2 ^ 40 ≤ Fintype.card F) :
    (1 / Fintype.card F : ℝ) / Fintype.card Unit ≤ 1 / (2560 * (1 : ℕ) * 72) ∧
      16 * (16 * Real.log (2 * √(768 / 1)) * √(72 / 1) + 2) ^ 2 * ∑ _ : Fin 3, (1 / Fintype.card F : ℝ) ≤ 1 := by
  have b : (2 : ℝ) ^ 40 ≤ Fintype.card F := by exact_mod_cast hF
  have c : (1 / Fintype.card F : ℝ) ≤ 1 / 2 ^ 40 := one_div_le_one_div_of_le (by positivity) b
  refine ⟨by simp only [Fintype.card_unit, Nat.cast_one, div_one]; exact c.trans (by norm_num), ?_⟩
  have s : √(768 / 1) ≤ 28 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have s' : 1 ≤ √(768 / 1) := Real.one_le_sqrt.2 (by norm_num)
  have l : Real.log (2 * √(768 / 1)) ≤ 56 := (Real.log_le_self (by positivity)).trans (by linarith)
  have l0 : 0 ≤ Real.log (2 * √(768 / 1)) := Real.log_nonneg (by linarith)
  have t : √(72 / 1) ≤ 9 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  calc _ ≤ 16 * (16 * 56 * 9 + 2) ^ 2 * ∑ _ : Fin 3, (1 / 2 ^ 40 : ℝ) := by gcongr
    _ ≤ 1 := by norm_num

/-! Deutsch's algorithm on two points of a protocol. -/
section deutsch
variable {Pt Val : Type} [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val]
/-- One query in superposition over the points y false and y true, which returns the sign of a bit of the cell. -/
def twoPoints (y : Bool → Pt) (inj : Function.Injective y) (bit : Val → Bool) : QuantumRewinding.Adv Bool Pt Val where
  q := 1
  u t := if t = 0 then 1 else Matrix.of fun a a' => (((√2)⁻¹ : ℝ) : ℂ) * sg (a && a')
  addr _ a := y a
  o _ v := Matrix.of fun _ _ => sg (bit v)
  uniU t := by
    have h : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by rw [← Complex.ofReal_mul, ← sq, half_sq]; norm_num
    split_ifs
    · rw [show (ctrl fun _ : Pt → Val => (1 : Matrix Bool Bool ℂ)) = 1 by ext x b; simp [Matrix.one_apply]]
      exact Uni.one
    · set H := ctrl fun _ : Pt → Val => Matrix.of fun a a' : Bool => (((√2)⁻¹ : ℝ) : ℂ) * sg (a && a')
      have sy : H.IsSymmetric := fun x y => by
        simp only [H, PiLp.inner_apply, ctrl_ap, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.of_apply, ← sum_add_distrib]
        exact sum_congr rfl fun g _ => by simp [sg]; ring
      have sq : H * H = 1 := by
        ext x ⟨a, g⟩
        simp only [H, Module.End.mul_apply, ctrl_ap, Fintype.sum_bool, Matrix.of_apply, Module.End.one_apply]
        cases a <;> simp only [sg, Bool.and_true, Bool.and_false, if_true, Bool.false_eq_true, if_false]
        · linear_combination 2 * x (false, g) * h
        · linear_combination 2 * x (true, g) * h
      exact ⟨by rw [sym_adj sy, sq], by rw [sym_adj sy, sq]⟩
  uniO _ := by
    set H := ctrl fun g : Pt → Val => Matrix.of fun a a' : Bool =>
      if y a = y a' then (Matrix.of fun _ _ : Bool => sg (bit (g (y a)))) a a' else 0
    have ap : ∀ x b, H x b = sg (bit (b.2 (y b.1))) * x b := fun x b => by simp [H, inj.eq_iff]
    have sy : H.IsSymmetric := fun x z => by
      simp only [PiLp.inner_apply, ap]
      exact sum_congr rfl fun b _ => by cases bit (b.2 (y b.1)) <;> simp [sg]
    have sq : H * H = 1 := by
      ext x b; simp only [Module.End.mul_apply, ap, Module.End.one_apply]; cases bit (b.2 (y b.1)) <;> simp [sg]
    exact ⟨by rw [sym_adj sy, sq], by rw [sym_adj sy, sq]⟩
  init := WithLp.toLp 2 fun _ => (((√(Fintype.card (Bas Bool Pt Val)))⁻¹ : ℝ) : ℂ)
  unit := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, reg_norm]
    have : (Fintype.card (Bas Bool Pt Val) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), sum_const, card_univ,
      nsmul_eq_mul, mul_inv_cancel₀ this]
  unif _ _ _ := rfl
theorem twoPoints_wins (y : Bool → Pt) (inj : Function.Injective y) (bit : Val → Bool) :
    ‖pj (fun b : Bas Bool Pt Val => b.1 = xor (bit (b.2 (y false))) (bit (b.2 (y true)))) (twoPoints y inj bit).φ‖ ^ 2 = 1 := by
  refine (congrArg (‖·‖ ^ 2) (pj_fix_iff.2 fun ⟨a, g⟩ ne => ?_)).trans (twoPoints y inj bit).φ_norm
  by_contra c
  refine ne ?_
  simp only [QuantumRewinding.Adv.φ, At, twoPoints, run, QuantumRewinding.Adv.U, QuantumRewinding.Adv.O, one_mul,
    Module.End.mul_apply, ctrl_ap, Fintype.sum_bool, inj.eq_iff]
  cases a <;> cases e : bit (g (y false)) <;> cases e' : bit (g (y true)) <;> simp_all [sg]
end deutsch
end LatticeFold
