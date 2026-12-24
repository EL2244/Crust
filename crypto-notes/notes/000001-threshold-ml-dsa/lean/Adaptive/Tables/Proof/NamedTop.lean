import Adaptive.Tables.Proof.NamedBlind
import Adaptive.Tables.Proof.WeakTop
/-! # The named form of Theorem K1 -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} [Fintype K] [Nonempty K] {E : Env G RG} {A : M.Player RG α} {a : G → Bool}
  {q d n : ℕ} {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} {w : ℝ} {cl : Bool}
  (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (h0 : 0 ≤ w) (h1 : w ≤ 1)
theorem fm_none {G β ε : Type} {RG : G → Type} {S : Regs} (E : (y : G) → ε → PMF (RG y × ε)) (val) (T : Tree S G RG β) (ψ e) :
    fm E val T (fun _ => 0) ψ e = 0 := by
  induction T generalizing ψ e <;> simp_all [fm, Tree.form]
/-- The value of the run that reads one query, from the state s. -/
def readAt (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (A : M.Player RG α) (e : M.E) (b : Bool) (N : ℕ)
    (w : ℝ) (s : M.State) (c : ℝ≥0∞) : Term RG fun _ : (Fin M.ν → M.E ⊕ K) × M.X => M.Y :=
  ⟨(picks (plain pt RG) A e b N w s).shadow A.start, fun r => (if s.Tangled then 0 else c) * spots e r⟩
theorem val_readAt (e b N s c) : (readAt pt A e b N w s c).val E (fun _ => unif M.Y) = c * if s.Tangled then 0 else
    Term.val E (fun _ => unif M.Y) ⟨(picks (plain pt RG) A e b N w s).shadow A.start, spots e⟩ := by
  rw [readAt, val_smul]; split_ifs <;> simp
include hA h0 h1
theorem at_readAt (hs : Still a E.answer) (e b s) (c : ℝ≥0∞) (g x) : (readAt pt A e b (many b q n) w s (c * many b q n)).at E g x =
    c * seenAt (A := A) (tab E g) (sure E g) x pt e b w s := by
  rw [readAt, at_smul, seenAt]
  split_ifs; · simp
  rw [mul_assoc, at_picks hA hs (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) h0 h1,
    draw_sum _ fun i => fm (tab E g) (sure E g) (pick (plain pt RG) b strings hiddenCall (stopV e) w (A.tree s.pub) s i) (spots e) A.start x,
    ← pick_sum _ _ _ (names_string e) (hA.2 _) _ le_rfl]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  generalize pick (plain pt RG) b strings hiddenCall (stopV e) w (A.tree s.pub) s i = T
  have (S : Finset (Fin M.ν)) : fm (tab E g) (sure E g) T (fun r => ∑ j ∈ S, met (State.Names e j) r) A.start x =
      ∑ j ∈ S, fm (tab E g) (sure E g) T (met (nameAt e j)) A.start x := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact fm_none _ _ T _ _
    | insert j S hj ih => simp only [Finset.sum_insert hj]; rw [fm_add, ih]
  exact this _

variable (hE : Tabled E a) (hpt : pt ∈ [symbols, State.entry])
include hE hpt
/-- With the true keys the places that name some e number at most b ν for each query. -/
theorem reads_true {B : ℕ} (hB : M.Few B) (b : Bool) :
    many b q n * (M.ν * ∑ e, naccepts pt E A e b (many b q n) w true) ≤ B * M.ν * many b q n := by
  have p (e) : 0 ≤ naccepts pt E A e b (many b q n) w true := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun e _ => p e, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ← Nat.cast_mul, ← Nat.cast_mul,
    ENNReal.ofReal_natCast, Finset.mul_sum, Finset.sum_congr rfl fun e _ => naccepts_eq hA hE (regular_of hpt) h0 h1 e _ true,
    ← wsum_fin, ← wsum_mul, ← psum_const (unif M.Coins) ((B * M.ν * many b q n : ℕ) : ℝ≥0∞)]
  refine wsum_le fun z _ => ?_
  have own (e) : withKey (start z) e ((start z).key e) = start z := by simp [withKey]
  simp only [if_true, own, psum_const]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun e _ => (val_readAt e b _ _ _).symm]
  set T := fun e => readAt pt A e b (many b q n) w (start z) (many b q n)
  refine (mix₂ (fun _ => unif M.Y) hE T T 0 _ fun E' hs g x => ?_).trans_eq (by rw [zero_mul, zero_add])
  have := fun e => at_readAt (pt := pt) hA h0 h1 hs e b (start z) 1 g x
  simp only [one_mul] at this
  simp only [T, this, zero_mul, zero_add, seenAt]
  by_cases tg : (start z).Tangled
  · simp [tg]
  simp only [tg, if_false]
  refine (tal_sum _ _ _ (I := fun s : M.State => Distinct s.pub) (B := B * M.ν) b
    (fun s c i => leaves_mono (host_keeps _ _ _ c s) fun r v => v.1 ▸ i)
    (fun s c i => by simpa only [among_places] using places_sum (hB _ i) c) (fun e s c u => (among_places e s c).trans (places_zero e s c u))
    h0 h1 (hA.2 _) _ _ _ (not_not.1 fun u => tg (.inr u))).trans_eq ?_
  rw [Textbook.M, hA.1, ENNReal.ofReal_one, mul_one, Nat.cast_mul (B * M.ν)]

theorem one_blind {pt₀ : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} {e : M.E}
    (hpt0 : ∀ s k, pt₀ (withKey s e k) = pt₀ s) (ag : ∀ u s c, Inv e u s → ¬ holdsK e u s c → plain pt RG c s = plain pt₀ RG c s)
    {ca cb : ℝ} (ca0 : 0 ≤ ca) (cb0 : 0 ≤ cb) (hb : Under A pt pt₀ e cl w ca cb)
    (ρ : 1 / (Fintype.card K : ℝ) * (8 * d * (M.ν * q) + M.ν * n) < 1) :
    let m : ℝ := 1 / Fintype.card K; let γ := m * (ca * (M.ν * q) + cb * (M.ν * n)) / (1 - m * (8 * d * (M.ν * q) + M.ν * n))
    let κ : ℝ := (Fintype.card M.E - 1) / Fintype.card K
    waccepts pt E A e cl w false ≤ κ + ((2 * m * ca + 16 * m * d * γ) * (q * (M.ν * naccepts pt E A e true q w false)) +
      (2 * m * cb + 2 * m * γ) * (n * (M.ν * naccepts pt E A e false n w false)) + γ * κ) := by
  intro m γ κ
  have n1 : (1 : ℝ) ≤ Fintype.card M.E := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨e⟩ : 0 < Fintype.card M.E)
  have κ0 : 0 ≤ κ := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have γ0 : 0 ≤ γ := div_nonneg (by positivity) (by linarith)
  have p (b N) : 0 ≤ naccepts pt E A e b N w false := ENNReal.toReal_nonneg
  set co : Bool → ℝ := fun b => if b then 2 * m * ca + 16 * m * d * γ else 2 * m * cb + 2 * m * γ
  have co0 (b) : 0 ≤ co b := by cases b <;> simp only [co, if_true, Bool.false_eq_true, if_false] <;> positivity
  have fam (b) : ENNReal.ofReal (co b * (many b q n * (M.ν * naccepts pt E A e b (many b q n) w false))) = ∑' z, unif M.Coins z * ∑ u,
      (readAt pt A e b (many b q n) w (withKey (start z) e u) (unif K u * .ofReal (co b) * many b q n)).val E fun _ => unif M.Y := by
    rw [ENNReal.ofReal_mul (co0 b), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, naccepts_eq hA hE (regular_of hpt) h0 h1, ← mul_assoc, ← wsum_mul]
    refine tsum_congr fun z => congrArg _ ?_
    rw [tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [val_readAt]; simp only [Bool.false_eq_true, if_false]; ring
  change _ ≤ κ + (co true * (many true q n * (M.ν * naccepts pt E A e true (many true q n) w false)) +
    co false * (many false q n * (M.ν * naccepts pt E A e false (many false q n) w false)) + γ * κ)
  have pos (b) : 0 ≤ co b * (many b q n * (M.ν * naccepts pt E A e b (many b q n) w false)) :=
    mul_nonneg (co0 b) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (p _ _)))
  rw [← ENNReal.ofReal_le_ofReal_iff (by have := pos true; have := pos false; positivity), waccepts_eq hA hE (regular_of hpt) h0 h1,
    ENNReal.ofReal_add κ0 (by have := pos true; have := pos false; positivity),
    ENNReal.ofReal_add (add_nonneg (pos _) (pos _)) (by positivity), ENNReal.ofReal_add (pos _) (pos _), fam, fam,
    ← psum_const (unif M.Coins) (.ofReal κ), ← psum_const (unif M.Coins) (.ofReal (γ * κ)), ← wsum_add, ← wsum_add, ← wsum_add]
  refine wsum_le fun z _ => ?_
  let P (u : K) := (Weak.wreport (plain pt RG) cl hiddenCall (exposes e) w (A.tree (start z).pub) (withKey (start z) e u)).shadow A.start
  let c (u : K) : ℝ≥0∞ := if ∃ e' ≠ e, (start z).key e' = u then 0 else unif K u
  let T₀ (y : Bool × K) : Term RG (fun _ : (Fin M.ν → M.E ⊕ K) × M.X => M.Y) :=
    ⟨P y.2, fun r => (if y.1 then c y.2 else 0) * Textbook.ind (wins e) r⟩
  let T (y : Bool × K) := readAt pt A e y.1 (many y.1 q n) w (withKey (start z) e y.2) (unif K y.2 * .ofReal (co y.1) * many y.1 q n)
  have key := mix₂ (fun _ => unif M.Y) hE T₀ T 1 (.ofReal (γ * κ)) fun E' hs g x => by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, T₀, T, at_smul, at_readAt hA h0 h1 hs, if_true, Bool.false_eq_true, if_false,
      zero_mul, Finset.sum_const_zero, add_zero, one_mul]
    have wb := weights_blind hA h0 h1 hpt0 ag (tab E' g) (sure E' g) z x ca0 cb0 ρ
    dsimp only at wb
    rw [← wsum_mul, ← wsum_mul, ← wsum_add, ← wsum_mul, ← wsum_mul, tsum_fintype, tsum_fintype, tsum_fintype] at wb
    rw [ENNReal.ofReal_mul γ0]
    simp only [mul_assoc (unif K _)]
    refine le_trans (Finset.sum_le_sum fun u _ => ?_) wb
    simp only [c]; split_ifs with v; · simp
    exact mul_le_mul_right ((at_wreport hA hs (host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) _ _ h0 h1
      _ _ _ g x).trans_le (hb E' g x z u (inv_start e u z v))) _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, T₀, T, val_smul, if_true, Bool.false_eq_true, if_false, zero_mul,
    Finset.sum_const_zero, add_zero, one_mul] at key
  refine le_trans ?_ (add_le_add (clash_share e z) key)
  rw [tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  simp only [Bool.false_eq_true, if_false, Textbook.ind, c, P]
  split_ifs <;> simp

/-- The sum over e, from the advantages of the reductions that read one query. -/
theorem sum_blind {b : ℕ} (hb : M.Few b) {B : ℝ} (hB : Reads pt E A q n w B) {ca cb : ℝ} (ca0 : 0 ≤ ca) (cb0 : 0 ≤ cb)
    (hu : ∀ e pt₀, (∀ s k, pt₀ (withKey s e k) = pt₀ s) → (∀ u s c, Inv e u s → ¬ holdsK e u s c → plain pt RG c s = plain pt₀ RG c s) →
      (pt = State.entry → pt₀ = entryBut e) → Under A pt pt₀ e cl w ca cb)
    (ρ : (8 * d * q + n) * (M.ν / Fintype.card K : ℝ) < 1) :
    let κ : ℝ := Fintype.card M.E * (Fintype.card M.E - 1) / Fintype.card K
    ∑ e, waccepts pt E A e cl w false ≤ κ + (ca * q + cb * n) * rate q d n (M.ν / Fintype.card K) (2 * (b + B) + κ) := by
  intro κ
  have ρ' : 1 / (Fintype.card K : ℝ) * (8 * d * (M.ν * q) + M.ν * n) < 1 := lt_of_eq_of_lt (by ring) ρ
  set m : ℝ := 1 / Fintype.card K with hm
  set γ := m * (ca * (M.ν * q) + cb * (M.ν * n)) / (1 - m * (8 * d * (M.ν * q) + M.ν * n)) with hγ
  have m0 : 0 ≤ m := by positivity
  have γ0 : 0 ≤ γ := div_nonneg (by positivity) (by linarith)
  have each (e : M.E) : waccepts pt E A e cl w false ≤ (Fintype.card M.E - 1) / Fintype.card K +
      ((2 * m * ca + 16 * m * d * γ) * (q * (M.ν * naccepts pt E A e true q w false)) +
      (2 * m * cb + 2 * m * γ) * (n * (M.ν * naccepts pt E A e false n w false)) + γ * ((Fintype.card M.E - 1) / Fintype.card K)) := by
    by_cases v : pt = State.entry
    · have ag := fun u s c (hs : Inv e u s) (_ : ¬ holdsK e u s c) => (v ▸ entry_agrees hs.2.2 _ _ c : plain pt RG c s = plain (entryBut e) RG c s)
      exact one_blind hA h0 h1 hE hpt (fun s k => entryBut_withKey s e k) ag ca0 cb0 (hu e _ (fun s k => entryBut_withKey s e k) ag fun _ => rfl) ρ'
    · obtain ⟨pt₀, hpt0, ag⟩ := but_of (RG := RG) hpt e
      exact one_blind hA h0 h1 hE hpt hpt0 ag ca0 cb0 (hu e _ hpt0 ag fun u => (v u).elim) ρ'
  have fam (c : Bool) (u : ∑ e, |nadvantage pt E A e c (many c q n) w| ≤ B) :
      many c q n * (M.ν * ∑ e, naccepts pt E A e c (many c q n) w false) ≤ many c q n * (M.ν * (b + B)) := by
    have t := reads_true hA h0 h1 hE hpt hb c
    have s : ∑ e, naccepts pt E A e c (many c q n) w false ≤ ∑ e, naccepts pt E A e c (many c q n) w true + B := by
      refine le_trans ?_ (add_le_add le_rfl u)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun e _ => by have := neg_abs_le (nadvantage pt E A e c (many c q n) w); rw [nadvantage_eq] at this ⊢; linarith
    have := mul_le_mul_of_nonneg_left s (show (0 : ℝ) ≤ many c q n * M.ν by positivity)
    nlinarith
  have fT := mul_le_mul_of_nonneg_left (fam true hB.1) (show 0 ≤ 2 * m * ca + 16 * m * d * γ by positivity)
  have fF := mul_le_mul_of_nonneg_left (fam false hB.2) (show 0 ≤ 2 * m * cb + 2 * m * γ by positivity)
  refine (Finset.sum_le_sum fun e _ => each e).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [many, if_true, Bool.false_eq_true, if_false] at fT fF
  have p : 1 - m * (8 * d * (M.ν * q) + M.ν * n) ≠ 0 := by linarith
  have e1 : (ca * q + cb * n) * rate q d n (M.ν / Fintype.card K) (2 * (b + B) + κ) = γ * (2 * (b + B) + κ) := by
    rw [rate, hγ, show (8 * d * q + n) * (M.ν / Fintype.card K : ℝ) = m * (8 * d * (M.ν * q) + M.ν * n) by rw [hm]; ring, hm]; ring
  have e2 : γ * (1 - m * (8 * d * (M.ν * q) + M.ν * n)) = m * (ca * (M.ν * q) + cb * (M.ν * n)) := div_mul_cancel₀ _ p
  have e3 : (Fintype.card M.E : ℝ) * ((Fintype.card M.E - 1) / Fintype.card K) = κ := by simp only [κ]; ring
  rw [e1, e3]
  have e4 : (2 * m * ca + 16 * m * d * γ) * (q * (M.ν * (b + B))) + (2 * m * cb + 2 * m * γ) * (n * (M.ν * (b + B))) = γ * (2 * (b + B)) := by
    linear_combination (-2 * (b + B)) * e2
  linarith
omit h0 h1
variable {b : ℕ} (hb : M.Few b) {B : ℝ} (ρ : (8 * d * q + n) * (M.ν / Fintype.card K : ℝ) < 1)
include hb ρ
theorem walk_named {y : ℝ} (hy : 0 ≤ y) (hB : Reads pt E A q n (Real.tanh y) B) :
    let κ : ℝ := Fintype.card M.E * (Fintype.card M.E - 1) / Fintype.card K
    ∑ e, waccepts pt E A e false (Real.tanh y) false ≤
      κ + 4 * Real.exp (2 * y) * (q * rate q d n (M.ν / Fintype.card K) (2 * (b + B) + κ)) := by
  have w0 := Weak.tanh_nonneg' hy
  have w1 := Weak.tanh_lt_one' y
  have := sum_blind hA w0 w1.le hE hpt hb hB (div_nonneg (by linarith) (by linarith)) le_rfl (fun e pt₀ hpt0 ag _ E' g x₀ z u hs =>
    fm_lay (tab E' g) (sure E' g) hpt0 (ag u) (hA.2 _) A.start (start z) x₀ hs w0 w1) ρ
  rw [mul_div_assoc 4, Weak.ratio_tanh] at this
  exact this.trans_eq (by ring)
omit hpt hA hE hb in
theorem rate_nonneg {w pt} (hB : Reads pt E A q n w B) : 0 ≤ rate q d n (M.ν / Fintype.card K)
    (2 * (b + B) + Fintype.card M.E * (Fintype.card M.E - 1) / Fintype.card K) := by
  have B0 : 0 ≤ B := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hB.1
  have : (0 : ℝ) ≤ Fintype.card M.E * (Fintype.card M.E - 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card M.E) with u | u
    · simp [u]
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast u))
  exact div_nonneg (by positivity) (by linarith)
omit hpt
theorem calls_named (hB : Reads symbols E A q n 1 B) :
    let κ : ℝ := Fintype.card M.E * (Fintype.card M.E - 1) / Fintype.card K
    let r := rate q d n (M.ν / Fintype.card K) (2 * (b + B) + κ)
    ∑ e, waccepts symbols E A e true 1 false ≤ κ + (√(n * r) + 2 * √(d * q * r)) ^ 2 := by
  intro κ r
  have r0 : 0 ≤ r := rate_nonneg ρ hB
  set Z := ∑ e, waccepts symbols E A e true 1 false - κ
  have lin (τ : ℝ) (hτ : 0 < τ) : Z ≤ (1 + τ) * (n * r) + (1 + 1 / τ) * (4 * (d * q * r)) := by
    have := Textbook.limit (x := Z) (y := (1 + τ) * (n * r)) (z := (1 + 1 / τ) * (4 * (q * r))) (d := d) (by positivity) fun x hx => by
      have := sum_blind hA zero_le_one le_rfl hE (by simp) hb hB (by positivity) (by positivity) (fun e pt₀ hpt0 ag _ E' g x₀ z u hs =>
        fm_cl (tab E' g) (sure E' g) hpt0 (ag u) (hA.2 _) A.start (start z) x₀ hs hτ hx) ρ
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
theorem guess_named (hB : Reads State.entry E A q n 1 B) :
    let κ : ℝ := Fintype.card M.E * (Fintype.card M.E - 1) / Fintype.card K
    ∑ e, waccepts State.entry E A e true 1 false ≤ κ + n * rate q d n (M.ν / Fintype.card K) (2 * (b + B) + κ) := by
  have := sum_blind hA zero_le_one le_rfl hE (by simp) hb hB le_rfl zero_le_one (fun e pt₀ hpt0 ag v E' g x₀ z u hs =>
    fm_guess (tab E' g) (sure E' g) hpt0 (ag u) (hA.2 _) A.start (start z) x₀ hs fun s c hs => v rfl ▸ entry_agrees hs.2.2 _ _ c) ρ
  exact this.trans_eq (by ring)
omit hA hE hb ρ

theorem Box.Passes.imp {s : ℝ} (hs : 0 < s) {J : ℕ} {φ φ' : ℝ → Prop} (h : Passes s J φ) (u : ∀ y, 0 ≤ y → φ y → φ' y) : Passes s J φ' :=
  ⟨fun j hj => u _ (by positivity) (h.1 j hj), u _ (by positivity) h.2⟩
theorem nsingle : NOne := by
  intro K G α RG _ _ M E A a q d h hA hE b s J B B' P hs hb hB hB' hR hR' n μ κ r ρ p₀
  have := blind_one hA hE hs (mul_nonneg (Nat.cast_nonneg q) (rate_nonneg ρ hR')) hB hB'
    (hR.imp hs fun y hy u => walk_named hA hE (by simp) hb ρ hy u) (calls_named hA hE hb ρ hR') P
  exact this.trans_eq (by simp only [p₀, r, κ, μ, n]; ring)
theorem nboth : NBoth := by
  intro K G α RG _ _ M E A a q d h hA hE b s J B B' P hs hb hB hB' hB'' hR hR' n μ κ r ρ
  exact blind_both hA hE hs (mul_nonneg (Nat.cast_nonneg q) (rate_nonneg ρ hR')) hB hB' hB''
    (hR.imp hs fun y hy u => walk_named hA hE (by simp) hb ρ hy u.1)
    (hR.imp hs fun y hy u => walk_named hA hE (by simp) hb ρ hy u.2) (guess_named hA hE hb ρ hR') P
theorem ncounts : NCounts := by
  intro K G α RG _ _ M E A a q d h hA _ pt e b N w h0 h1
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
theorem beside_one : Beside := fun _ _ _ h pub d x j =>
  (Set.ncard_le_one (Set.toFinite _)).2 fun e he e' he' => d e e' ((h pub x j e he).trans (h pub x j e' he').symm)
theorem nwhole : NWhole := by
  intro B W W0 W1
  have e4 : Real.exp (Real.log 4) = 4 := Real.exp_log (by norm_num)
  have eJ : Real.exp ((16 : ℕ) * Real.log 4) = 2 ^ 32 := by rw [Real.exp_nat_mul, e4]; norm_num
  have sd : √((2 ^ 64 : ℕ) : ℝ) = 2 ^ 32 := by
    rw [show ((2 ^ 64 : ℕ) : ℝ) = (2 ^ 32) ^ 2 by norm_num]; exact Real.sqrt_sq (by positivity)
  have sg : Weak.sigma (Real.log 4) ≤ 1.287 := by
    rw [Weak.sigma, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, e4, div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    have : (1.457 : ℝ) ≤ √((4 + 4⁻¹) / 2) := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have sw : √W ≤ 1.418 / 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, W1.trans (by norm_num)⟩
  rw [reach, Real.exp_neg, eJ, sd]
  have := mul_le_mul_of_nonneg_right sg (Real.sqrt_nonneg B)
  have b0 := Real.sqrt_nonneg B
  norm_num at sw this ⊢
  nlinarith [Real.sqrt_nonneg W]
theorem nsizes : NSizes := by
  intro B κ B0 B1 κ0 κ1 r
  have : r ≤ 2.01 / 2 ^ 256 := by
    simp only [r, rate]
    rw [div_le_iff₀ (by norm_num)]
    norm_num at B1 κ1 ⊢; linarith
  refine ⟨by norm_num, this, ?_⟩
  norm_num at this ⊢; linarith
end Adaptive.Tables
