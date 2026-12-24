import Adaptive.Tables.Proof.CellNamed
/-! # The named form over cells: the claims -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} [Fintype K] [Nonempty K] {C : M.Cells} {E : Env G RG} {A : M.Player RG α}
  {a : G → Bool} {q d n : ℕ} {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} {w : ℝ} {cl : Bool}
  (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (h0 : 0 ≤ w) (h1 : w ≤ 1)
def readC (C : M.Cells) (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (A : M.Player RG α) (γ : C.Γ) (b : Bool)
    (N : ℕ) (w : ℝ) (s : M.State) (c : ℝ≥0∞) : Term RG fun _ : (Fin M.ν → M.E ⊕ K) × M.X => M.Y :=
  ⟨(picksC C (plain (fun s => pt (C.whole s)) RG) A γ b N w s).shadow A.start, fun r => (if s.Tangled then 0 else c) * spotsC C γ r⟩
omit [Fintype K] [Nonempty K] in
theorem val_readC (γ b N s c) : (readC C pt A γ b N w s c).val E (fun _ => unif M.Y) = c * if s.Tangled then 0 else
    Term.val E (fun _ => unif M.Y) ⟨(picksC C (plain (fun s => pt (C.whole s)) RG) A γ b N w s).shadow A.start, spotsC C γ⟩ := by
  rw [readC, val_smul]; split_ifs <;> simp
include hA h0 h1
omit [Fintype K] [Nonempty K] in
theorem at_readC (hs : Still a E.answer) (γ b s) (c : ℝ≥0∞) (g x) :
    (readC C pt A γ b (Tables.many b q n) w s (c * Tables.many b q n)).at E g x =
    c * seenC (A := A) (tab E g) (sure E g) x pt γ b w s := by
  rw [readC, at_smul, seenC]
  split_ifs; · simp
  rw [mul_assoc, at_picksC C hA hs (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) h0 h1,
    draw_sum _ fun i => fm (tab E g) (sure E g) (pick (plain (fun s => pt (C.whole s)) RG) b strings C.covered (stopC C γ) w
      (A.tree s.pub) s i) (spotsC C γ) A.start x, ← pick_sum _ _ _ nameC_string (hA.2 _) _ le_rfl]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  generalize pick (plain (fun s => pt (C.whole s)) RG) b strings C.covered (stopC C γ) w (A.tree s.pub) s i = T
  have (S : Finset (Fin M.ν)) : fm (tab E g) (sure E g) T (fun r => ∑ j ∈ S, met (C.Names γ j) r) A.start x =
      ∑ j ∈ S, fm (tab E g) (sure E g) T (met (nameC C γ j)) A.start x := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact fm_none _ _ T _ _
    | insert j S hj ih => simp only [Finset.sum_insert hj]; rw [fm_add, ih]
  exact this _
variable (hE : Tabled E a) (hpt : pt ∈ [symbols, State.entry]) {B : ℕ} (hB : M.Few B)
include hE hpt hB
theorem creads_true (b : Bool) :
    Tables.many b q n * (M.ν * ∑ γ, C.reads pt E A γ b (Tables.many b q n) w true) ≤ B * M.ν * Tables.many b q n := by
  have p (γ) : 0 ≤ C.reads pt E A γ b (Tables.many b q n) w true := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun e _ => p e, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ← Nat.cast_mul, ← Nat.cast_mul,
    ENNReal.ofReal_natCast, Finset.mul_sum, Finset.sum_congr rfl fun γ _ => creads_eq C hA hE (regular_of hpt) h0 h1 γ _ true,
    ← wsum_fin, ← wsum_mul, ← psum_const (unif M.Coins) ((B * M.ν * Tables.many b q n : ℕ) : ℝ≥0∞)]
  refine wsum_le fun z _ => ?_
  have own (γ) : withKeys C (start z) γ (fun i => (start z).key i) = start z := by simp [withKeys, patch_self]
  simp only [if_true, own, psum_const]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun e _ => (val_readC e b _ _ _).symm]
  set T := fun γ => readC C pt A γ b (Tables.many b q n) w (start z) (Tables.many b q n)
  refine (mix₂ (fun _ => unif M.Y) hE T T 0 _ fun E' hs g x => ?_).trans_eq (by rw [zero_mul, zero_add])
  have := fun γ : C.Γ => at_readC (pt := pt) hA h0 h1 hs γ b (start z) 1 g x
  simp only [one_mul] at this
  simp only [T, this, zero_mul, zero_add, seenC]
  by_cases tg : (start z).Tangled
  · simp [tg]
  simp only [tg, if_false]
  refine (tal_sum _ _ _ (I := fun s : M.State => Distinct s.pub) (B := B * M.ν) b
    (fun s c i => leaves_mono (host_keeps _ _ _ c s) fun r v => v.1 ▸ i) (fun s c i => amongC_sum (hB _ i) c)
    (fun _ => amongC_zero) h0 h1 (hA.2 _) _ _ _ (not_not.1 fun u => tg (.inr u))).trans_eq ?_
  rw [Textbook.M, hA.1, ENNReal.ofReal_one, mul_one, Nat.cast_mul (B * M.ν)]
/-- On fixed tables the reduction's wins are at most ca times the weight and cb times the calls of the comparison run. -/
def UnderC (C : M.Cells) (A : M.Player RG α) (pt pt₀ : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (γ : C.Γ)
    (cl : Bool) (w ca cb : ℝ) : Prop := ∀ (E' : Env G RG) g x₀ (z : M.Coins) u, InvC C γ u (withKeys C (start z) γ u) →
  fm (tab E' g) (sure E' g) (Weak.wreport (plain (fun s => pt (C.whole s)) RG) cl C.covered (C.exposes γ) w (A.tree (start z).pub)
    (withKeys C (start z) γ u)) (Textbook.ind (C.wins γ)) A.start x₀ ≤
  .ofReal ca * Weak.wt2 (tab E' g) (sure E' g) (plain pt₀ RG) (holdsC C γ u) (otherC C γ) (haltC C γ) w (A.tree (start z).pub)
    A.start (start z) x₀ +
  .ofReal cb * Weak.cnt2 (tab E' g) (sure E' g) (plain pt₀ RG) (holdsC C γ u) (otherC C γ) (haltC C γ) w (A.tree (start z).pub)
    A.start (start z) x₀
abbrev Frames (C : M.Cells) (RG : G → Type) (pt pt₀ : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (γ : C.Γ) : Prop :=
  ∀ k, Frame (plain (fun s => pt (C.whole s)) RG) (plain pt₀ RG) (InvC C γ k) C.covered (C.exposes γ) (holdsC C γ k)
    (otherC C γ) (withKeys C · γ k) (C.wins γ)
theorem oneC {pt₀} {γ : C.Γ} (F : Frames C RG pt pt₀ γ) {ca cb : ℝ} (ca0 : 0 ≤ ca) (cb0 : 0 ≤ cb) (hb : UnderC C A pt pt₀ γ cl w ca cb)
    (ρ : B / (Fintype.card K : ℝ) * (8 * d * (M.ν * q) + M.ν * n) < 1) :
    let m : ℝ := B / Fintype.card K; let g := m * (ca * (M.ν * q) + cb * (M.ν * n)) / (1 - m * (8 * d * (M.ν * q) + M.ν * n))
    C.accepts pt E A γ cl w false ≤ kappaC C γ + ((2 * m * ca + 16 * m * d * g) * (q * (M.ν * C.reads pt E A γ true q w false)) +
      (2 * m * cb + 2 * m * g) * (n * (M.ν * C.reads pt E A γ false n w false)) + g * kappaC C γ) := by
  intro m g
  have κ0 : 0 ≤ kappaC C γ := kappaC_nonneg
  have γ0 : 0 ≤ g := div_nonneg (by positivity) (by linarith)
  have p (b N) : 0 ≤ C.reads pt E A γ b N w false := ENNReal.toReal_nonneg
  set co : Bool → ℝ := fun b => if b then 2 * m * ca + 16 * m * d * g else 2 * m * cb + 2 * m * g
  have co0 (b) : 0 ≤ co b := by cases b <;> simp only [co, if_true, Bool.false_eq_true, if_false] <;> positivity
  have fam (b) : ENNReal.ofReal (co b * (Tables.many b q n * (M.ν * C.reads pt E A γ b (Tables.many b q n) w false))) =
      ∑' z, unif M.Coins z * ∑ u, (readC C pt A γ b (Tables.many b q n) w (withKeys C (start z) γ u)
        (funs (C.In γ) K u * .ofReal (co b) * Tables.many b q n)).val E fun _ => unif M.Y := by
    rw [ENNReal.ofReal_mul (co0 b), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, creads_eq C hA hE (regular_of hpt) h0 h1, ← mul_assoc, ← wsum_mul]
    refine tsum_congr fun z => congrArg _ ?_
    rw [tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [val_readC]; simp only [Bool.false_eq_true, if_false]; ring
  change _ ≤ kappaC C γ + (co true * (Tables.many true q n * (M.ν * C.reads pt E A γ true (Tables.many true q n) w false)) +
    co false * (Tables.many false q n * (M.ν * C.reads pt E A γ false (Tables.many false q n) w false)) + g * kappaC C γ)
  have pos (b) : 0 ≤ co b * (Tables.many b q n * (M.ν * C.reads pt E A γ b (Tables.many b q n) w false)) :=
    mul_nonneg (co0 b) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (p _ _)))
  rw [← ENNReal.ofReal_le_ofReal_iff (by have := pos true; have := pos false; positivity), caccepts_eq C hA hE (regular_of hpt) h0 h1,
    ENNReal.ofReal_add κ0 (by have := pos true; have := pos false; positivity),
    ENNReal.ofReal_add (add_nonneg (pos _) (pos _)) (by positivity), ENNReal.ofReal_add (pos _) (pos _), fam, fam,
    ← psum_const (unif M.Coins) (.ofReal (kappaC C γ)), ← psum_const (unif M.Coins) (.ofReal (g * kappaC C γ)), ← wsum_add, ← wsum_add,
    ← wsum_add]
  refine wsum_le fun z _ => ?_
  let P (u : C.In γ → K) := (Weak.wreport (plain (fun s => pt (C.whole s)) RG) cl C.covered (C.exposes γ) w (A.tree (start z).pub)
    (withKeys C (start z) γ u)).shadow A.start
  let c (u : C.In γ → K) : ℝ≥0∞ := if C.Clashes γ (withKeys C (start z) γ u) then 0 else funs (C.In γ) K u
  let T₀ (y : Bool × (C.In γ → K)) : Term RG (fun _ : (Fin M.ν → M.E ⊕ K) × M.X => M.Y) :=
    ⟨P y.2, fun r => (if y.1 then c y.2 else 0) * Textbook.ind (C.wins γ) r⟩
  let T (y : Bool × (C.In γ → K)) := readC C pt A γ y.1 (Tables.many y.1 q n) w (withKeys C (start z) γ y.2)
    (funs (C.In γ) K y.2 * .ofReal (co y.1) * Tables.many y.1 q n)
  have key := mix₂ (fun _ => unif M.Y) hE T₀ T 1 (.ofReal (g * kappaC C γ)) fun E' hs g' x => by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, T₀, T, at_smul, at_readC hA h0 h1 hs, if_true, Bool.false_eq_true, if_false,
      zero_mul, Finset.sum_const_zero, add_zero, one_mul]
    have wb := weightsC hB hA h0 h1 F (tab E' g') (sure E' g') z x ca0 cb0 ρ
    dsimp only at wb
    rw [← wsum_mul, ← wsum_mul, ← wsum_add, ← wsum_mul, ← wsum_mul, tsum_fintype, tsum_fintype, tsum_fintype] at wb
    rw [ENNReal.ofReal_mul γ0]
    simp only [mul_assoc (funs (C.In γ) K _)]
    refine le_trans (Finset.sum_le_sum fun u _ => ?_) wb
    simp only [c]; split_ifs with v; · simp
    exact mul_le_mul_right ((at_wreport hA hs (host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) _ _ h0 h1
      _ _ _ g' x).trans_le (hb E' g' x z u (invC_start u z v))) _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, T₀, T, val_smul, if_true, Bool.false_eq_true, if_false, zero_mul,
    Finset.sum_const_zero, add_zero, one_mul] at key
  refine le_trans ?_ (add_le_add (clashC_le (start z)) key)
  rw [tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  simp only [Bool.false_eq_true, if_false, Textbook.ind, c]
  split_ifs
  · simp
  · rw [mul_zero, zero_add]; rfl
  · simp
theorem sumC {B' : ℝ} (hR : C.Reads pt E A q n w B') {ca cb : ℝ} (ca0 : 0 ≤ ca) (cb0 : 0 ≤ cb)
    (hu : ∀ γ, ∃ pt₀, Frames C RG pt pt₀ γ ∧ UnderC C A pt pt₀ γ cl w ca cb) (ρ : (8 * d * q + n) * (B * M.ν / Fintype.card K : ℝ) < 1) :
    let κ : ℝ := Fintype.card M.E * (Fintype.card M.E - 1) / Fintype.card K
    ∑ γ, C.accepts pt E A γ cl w false ≤ κ + (ca * q + cb * n) * rate q d n (B * M.ν / Fintype.card K) (2 * (B + B') + κ) := by
  intro κ
  have ρ' : B / (Fintype.card K : ℝ) * (8 * d * (M.ν * q) + M.ν * n) < 1 := lt_of_eq_of_lt (by ring) ρ
  set m : ℝ := B / Fintype.card K with hm
  set g := m * (ca * (M.ν * q) + cb * (M.ν * n)) / (1 - m * (8 * d * (M.ν * q) + M.ν * n)) with hγ
  have m0 : 0 ≤ m := by positivity
  have γ0 : 0 ≤ g := div_nonneg (by positivity) (by linarith)
  have each (γ : C.Γ) : C.accepts pt E A γ cl w false ≤ kappaC C γ +
      ((2 * m * ca + 16 * m * d * g) * (q * (M.ν * C.reads pt E A γ true q w false)) +
      (2 * m * cb + 2 * m * g) * (n * (M.ν * C.reads pt E A γ false n w false)) + g * kappaC C γ) :=
    (hu γ).elim fun _ u => oneC hA h0 h1 hE hpt hB u.1 ca0 cb0 u.2 ρ'
  have fam (c : Bool) (u : ∑ γ, |C.reads pt E A γ c (Tables.many c q n) w true - C.reads pt E A γ c (Tables.many c q n) w false| ≤ B') :
      Tables.many c q n * (M.ν * ∑ γ, C.reads pt E A γ c (Tables.many c q n) w false) ≤ Tables.many c q n * (M.ν * (B + B')) := by
    have t := creads_true (C := C) hA h0 h1 hE hpt hB c
    have s : ∑ γ, C.reads pt E A γ c (Tables.many c q n) w false ≤ ∑ γ, C.reads pt E A γ c (Tables.many c q n) w true + B' := by
      refine le_trans ?_ (add_le_add le_rfl u)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun γ _ => by
        linarith [neg_abs_le (C.reads pt E A γ c (Tables.many c q n) w true - C.reads pt E A γ c (Tables.many c q n) w false)]
    have := mul_le_mul_of_nonneg_left s (show (0 : ℝ) ≤ Tables.many c q n * M.ν by positivity)
    nlinarith
  have fT := mul_le_mul_of_nonneg_left (fam true hR.1) (show 0 ≤ 2 * m * ca + 16 * m * d * g by positivity)
  have fF := mul_le_mul_of_nonneg_left (fam false hR.2) (show 0 ≤ 2 * m * cb + 2 * m * g by positivity)
  refine (Finset.sum_le_sum fun γ _ => each γ).trans ?_
  have e3 : ∑ γ, kappaC C γ = κ := by simp only [kappaC, κ]; rw [← Finset.sum_mul, card_cells]; ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, e3]
  simp only [Tables.many, if_true, Bool.false_eq_true, if_false] at fT fF
  have p : 1 - m * (8 * d * (M.ν * q) + M.ν * n) ≠ 0 := by linarith
  have e1 : (ca * q + cb * n) * rate q d n (B * M.ν / Fintype.card K) (2 * (B + B') + κ) = g * (2 * (B + B') + κ) := by
    rw [rate, hγ, show (8 * d * q + n) * (B * M.ν / Fintype.card K : ℝ) = m * (8 * d * (M.ν * q) + M.ν * n) by rw [hm]; ring, hm]; ring
  have e2 : g * (1 - m * (8 * d * (M.ν * q) + M.ν * n)) = m * (ca * (M.ν * q) + cb * (M.ν * n)) := div_mul_cancel₀ _ p
  have e4 : (2 * m * ca + 16 * m * d * g) * (q * (M.ν * (B + B'))) + (2 * m * cb + 2 * m * g) * (n * (M.ν * (B + B'))) =
      g * (2 * (B + B')) := by linear_combination (-2 * (B + B')) * e2
  rw [e1]; linarith
omit h0 h1
variable {B' : ℝ} (ρ : (8 * d * q + n) * (B * M.ν / Fintype.card K : ℝ) < 1)
include ρ
theorem walkC {s : ℝ} (hs : 0 < s) {J : ℕ} {D : ℝ} (hD : C.Walks pt E A s J D) (hR : Passes s J fun y => C.Reads pt E A q n (Real.tanh y) B') :
    let κ : ℝ := Fintype.card M.E * (Fintype.card M.E - 1) / Fintype.card K
    Passes s J fun y => gfound (fun s => pt (C.whole s)) C.covered E A (Real.tanh y) ≤
      D + κ + 4 * Real.exp (2 * y) * (q * rate q d n (B * M.ν / Fintype.card K) (2 * (B + B') + κ)) := by
  intro κ
  refine Passes.imp hs (φ := fun y => ∑ γ, C.advantage pt E A γ false (Real.tanh y) ≤ D ∧ C.Reads pt E A q n (Real.tanh y) B')
    ⟨fun j hj => ⟨hD.1 j hj, hR.1 j hj⟩, hD.2, hR.2⟩ fun y hy u => ?_
  have w0 := Weak.tanh_nonneg' hy
  have w1 := Weak.tanh_lt_one' y
  have f := cfinds_adv C hA hE hpt false w0 w1.le
  have c0 : 0 ≤ M.clashes := Textbook.pr_nonneg _ _
  have := sumC hA w0 w1.le hE hpt hB u.2 (cl := false) (div_nonneg (by linarith) (by linarith)) le_rfl (fun γ =>
    (butC (RG := RG) C hpt γ).imp fun _ F => ⟨F, fun E' g x₀ z u hs => (F u).lay (tab E' g) (sure E' g) (hA.2 _) A.start x₀ hs w0 w1⟩) ρ
  rw [mul_div_assoc 4, Weak.ratio_tanh] at this
  rw [if_neg Bool.false_ne_true] at f
  change _ ≤ κ + _ * rate q d n (B * M.ν / Fintype.card K) (2 * (B + B') + κ) at this
  linarith [u.1]
omit hpt hA hE hB in
theorem rateC_nonneg {w pt} (hR : C.Reads pt E A q n w B') : 0 ≤ rate q d n (B * M.ν / Fintype.card K)
    (2 * (B + B') + Fintype.card M.E * (Fintype.card M.E - 1) / Fintype.card K) := by
  have B0 : 0 ≤ B' := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hR.1
  have : (0 : ℝ) ≤ Fintype.card M.E * (Fintype.card M.E - 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card M.E) with u | u
    · simp [u]
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast u))
  exact div_nonneg (by positivity) (by linarith)
omit hpt
theorem callsC (hR : C.Reads symbols E A q n 1 B') :
    let κ : ℝ := Fintype.card M.E * (Fintype.card M.E - 1) / Fintype.card K
    let r := rate q d n (B * M.ν / Fintype.card K) (2 * (B + B') + κ)
    ∑ γ, C.accepts symbols E A γ true 1 false ≤ κ + (√(n * r) + 2 * √(d * q * r)) ^ 2 := by
  intro κ r
  have r0 : 0 ≤ r := rateC_nonneg ρ hR
  set Z := ∑ γ, C.accepts symbols E A γ true 1 false - κ
  have lin (τ : ℝ) (hτ : 0 < τ) : Z ≤ (1 + τ) * (n * r) + (1 + 1 / τ) * (4 * (d * q * r)) := by
    have := Textbook.limit (x := Z) (y := (1 + τ) * (n * r)) (z := (1 + 1 / τ) * (4 * (q * r))) (d := d) (by positivity) fun x hx => by
      have := sumC hA zero_le_one le_rfl hE (by simp) hB hR (cl := true) (by positivity) (by positivity) (fun γ =>
        (butC (RG := RG) C (pt := symbols) (by simp) γ).imp fun _ F =>
          ⟨F, fun E' g x₀ z u hs => (F u).calls (tab E' g) (sure E' g) (hA.2 _) A.start x₀ hs hτ hx⟩) ρ
      change _ ≤ κ + ((1 + 1 / τ) * (4 * (x + d)) * q + (1 + τ) * n) * r at this
      simp only [Z]; linarith
    linarith
  have rt := sqrt_le_of_linear (x := Z) (by positivity) (by positivity) lin
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp] at rt
  have : Z ≤ (√(n * r) + 2 * √(d * q * r)) ^ 2 := by
    by_cases z0 : 0 ≤ Z
    · rw [← Real.sq_sqrt z0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) rt 2
    · exact (not_le.1 z0).le.trans (by positivity)
  simp only [Z] at this; linarith
theorem guessC (hR : C.Reads State.entry E A q n 1 B') :
    let κ : ℝ := Fintype.card M.E * (Fintype.card M.E - 1) / Fintype.card K
    ∑ γ, C.accepts State.entry E A γ true 1 false ≤ κ + n * rate q d n (B * M.ν / Fintype.card K) (2 * (B + B') + κ) := by
  have := sumC hA zero_le_one le_rfl hE (by simp) hB hR (cl := true) le_rfl zero_le_one (fun γ => ⟨entryC C γ,
    fun u => frameC u (entryC_keys · u) fun s c i _ => entryC_agrees i c, fun E' g x₀ z u hs =>
      (frameC u (entryC_keys · u) fun s c i _ => entryC_agrees i c).guess (tab E' g) (sure E' g) (hA.2 _) A.start x₀ hs
        fun s c i => entryC_agrees i c⟩) ρ
  exact this.trans_eq (by ring)
omit hA hE hB ρ
theorem cnone : CNOne := by
  intro K G α RG _ _ M E A a q d h hA hE C b s J B B' P hs hb hB hB' hR hR' n μ κ r ρ p₀
  have := gcore_one hA hE (whole_agrees C) (point_whole C E A) hs (mul_nonneg (Nat.cast_nonneg q) (rateC_nonneg ρ hR'))
    (walkC hA hE (by simp) hb ρ hs hB hR) (ccalls C hA hE (by simp) hB' (callsC hA hE hb ρ hR')) P
  exact this.trans_eq (by simp only [p₀, r, κ, μ, n]; ring)
theorem cnboth : CNBoth := by
  intro K G α RG _ _ M E A a q d h hA hE C b s J B B' P hs hb hB hB' hB'' hR hR' n μ κ r ρ
  exact gcore_both hA hE (whole_agrees C) (point_whole C E A) hs (mul_nonneg (Nat.cast_nonneg q) (rateC_nonneg ρ hR'))
    (walkC hA hE (by simp) hb ρ hs hB (hR.imp hs fun _ _ u => u.1)) (walkC hA hE (by simp) hb ρ hs hB' (hR.imp hs fun _ _ u => u.2))
    (Λ := B + κ + h * r) ((ccalls C hA hE (by simp) hB'' (guessC hA hE hb ρ hR')).trans_eq (add_assoc _ _ _).symm) P
theorem cncounts : CNCounts := by
  intro K G α RG _ _ M E A a q d h hA _ C pt γ b N w h0 h1
  refine ⟨⟨hA.1, fun i z _ => ?_⟩, fun m hN i z _ => ?_⟩
  · dsimp only; split_ifs
    · trivial
    exact fun _ _ => caps_pick _ h0 h1 (hA.2 _) (fun f s u =>
      plain_served (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) u s) _ _
  · dsimp only; split_ifs
    · trivial
    refine fun _ _ => calls_pick _ (fun a _ => .ret a) _ _ _ (Law.calls_map.2 (serve_calls (fun c s => ?_) (hN _) _))
    cases c with
    | hash p x => simp only [host]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    | «open» b c =>
      simp only [host]
      cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = c with
      | none => refine Law.calls_map.2 ?_; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      | some e => trivial
    | other y => exact ⟨le_rfl, fun _ => trivial⟩
    | _ => trivial
end Adaptive.Tables
