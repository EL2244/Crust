import Quantum.Lift.Statement.Lattices
import Quantum.Lift.Proof.Recipe
import Quantum.Lift.Proof.Ladder
import Common.Ladder.Main
import Quantum.Lift.Proof.Further
/-! # The recipe, ending in lattice problems: proof -/
noncomputable section
namespace Quantum.Lifting
open Classical Common Common.Ladder Common.KeyOnly Function
variable {σ : Type}

/-- A simulator that reads the hash through a table, with a first step that draws the key from the challenge. -/
theorem solvers_from {F : Signer} {A : Attacker Unit (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) (Bytes × Sig)} {enc q d h N j}
    {K J β : Type} (host : Public → (x : Bytes ⊕ F.Call) → σ → P (Two (fun _ => Out) F.Reply x × σ)) (s₀ : σ) (T : σ → Table)
    (Φ : σ → ℕ) (h₀ : Φ s₀ = 0) (reads : ∀ k x s, host k (.inl x) s = (·, s) <$> read (T s) x)
    (hw : ∀ k x s n, Law.Spends (fun _ => true) (host k (.inr x) s) (j + Φ s + n) fun r m => Φ r.2 + n ≤ m)
    (sends : Sends Sum.isLeft A.shadow N) (c : A.Usual Sum.isLeft enc q d h)
    (first : J → P K) (pub : K → Public) (hf : ∀ i, Law.Calls (fun _ => true) (first i) 0)
    (last : Bytes × Sig → K → P β) (n : ℕ) (hl : ∀ r k, Law.Calls (fun _ => true) (last r k) n) {G : _ → J → P β}
    (e : ∀ p i, G p i = first i >>= fun k => (p ()).serve (host (pub k)) s₀ >>= fun r => last r.1 k) :
    Lifts G A (fun _ => true) (Known (fun _ => true) fun x => enc (.inl x)) q d (j * N + h + n) :=
  lifts_served ⟨c.1, fun i => (c.2 i).mono (fun _ => .inl) le_rfl le_rfl le_rfl⟩ first (fun _ => ()) (fun k => host (pub k)) s₀
    (fun r v => last r v.1) hf (by
      rintro k (x | x) s hx
      · cases e : T s x with
        | none => exact .inr ⟨x, id, rfl, by simp only [reads, KeyOnly.read, e]; rfl, fun _ => rfl⟩
        | some y => exact .inl ⟨y, by simp only [reads, KeyOnly.read, e]; rfl⟩
      · simp at hx) (fun k => by
      have := own_of_spends (a := fun _ => true) (Φ := fun s : K × σ => Φ s.2) (j := j)
        (host := fun x s => (fun r : _ × σ => (r.1, s.1, r.2)) <$> host (pub s.1) x s.2) (by
          rintro (x | x) s n hx
          · simp at hx
          · exact Law.spends_map.2 (hw ..)) (sends ()) (k, s₀)
      rwa [h₀] at this) (fun r v => hl r v.1) e
theorem latticesQuantum : LatticesQuantum := by
  intro F C χ good stages κ y e A enc q d h N w light sends c B
  have hk (y) : (World.rom.hash y).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
  refine ⟨(recipeQuantum F C χ good [] 0 1 A enc q d h N w light sends c).1, fun ν => ?_, fun ok close hκ ratio hε hy he le => ?_⟩
  · refine solvers_from (simHost F) (F.simStart, [], fun _ => none) (·.2.2) (·.2.1.length) rfl (fun _ _ _ => rfl) (spends_simHost light.sim) sends c
      (fun i : (Rho × Mat) × Vec 6 Fq => (fun s => (i.1, i.2 + image i.1.2 s)) <$> sample ν)
      (fun k => (k.1, shown true k.2)) (fun _ => Law.calls_map.2 fun _ _ => trivial)
      (fun r k => accepts World.rom.hash 55 (.of k.1 k.2) r.1 r.2) 4
      (fun _ _ => law_calls (calls_accepts (c := 1) _ _ _ hk _)) fun p i => ?_
    simp only [uncurry, widenM, widen, toMlwe, toNma, bind_map_left, Law.bind_assoc]
    refine congrArg (sample ν).bind (funext fun s => ?_)
    exact Law.map_bind Prod.fst _ _
  · exact toLattices F C χ good stages κ y e (A.shadow ()) (sharp q d h) N w ok close hκ ratio hε light sends
      (sharp_bounds (usualCaps _ _ _ _ A _ enc q d h c)) hy he le
set_option exponentiation.threshold 1000 in
theorem stock_size (p : ℝ) (hp : 0 ≤ p) :
    stockBound (sharp (2 ^ 100) (2 ^ 100) (2003 * 2 ^ 64)) 1000 (2 ^ 64) p ≤ (1 + 1 / 2 ^ 100) * p + 1 / 2 ^ 208 := by
  have mono : stockBound (sharp (2 ^ 100) (2 ^ 100) (2003 * 2 ^ 64)) 1000 (2 ^ 64) p ≤
      stockBound (.quantum (2 ^ 100) (2 ^ 100) (2003 * 2 ^ 64)) 1000 (2 ^ 64) p := by
    have gm {x e a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a + e) (hab : a ≤ b) : grow x e a ≤ grow x e b := by
      unfold grow; gcongr
    have c0 : 0 ≤ (sharp (2 ^ 100) (2 ^ 100) (2003 * 2 ^ 64)).collide 1 ((2 * 1000 + 3) * 2 ^ 64 + 7) (1 / 2 ^ 512) := by
      simp only [sharp, Hybrid.factor, collisionBound]; positivity
    have cl : (sharp (2 ^ 100) (2 ^ 100) (2003 * 2 ^ 64)).collide 1 ((2 * 1000 + 3) * 2 ^ 64 + 7) (1 / 2 ^ 512) ≤
        (Gains.quantum (2 ^ 100) (2 ^ 100) (2003 * 2 ^ 64)).collide 1 ((2 * 1000 + 3) * 2 ^ 64 + 7) (1 / 2 ^ 512) :=
      (min_le_left _ _).trans (min_le_left _ _)
    unfold stockBound
    refine gm (by simp only [sharp, Gains.quantum]; positivity) (by unfold grow; simp only [sharp, Gains.quantum]; positivity) ?_
    refine gm (by simp only [sharp, Gains.quantum]; positivity) (by simp only [sharp, Gains.quantum]; positivity) ?_
    show p + _ + _ ≤ p + _ + _
    linarith
  refine mono.trans ?_
  have h : (1 : ℝ) / 2 ^ 6142 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ 6142 := by positivity
  unfold stockBound
  generalize (1 : ℝ) / 2 ^ 6142 = ε at h h0
  simp only [Gains.quantum]
  push_cast
  refine grow_twice hp (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_
  · rw [max_eq_left (by norm_num)]
    generalize hs : √_ = s
    have s1 : s ≤ 14143 / 10000 * (2 ^ 100 + 2003 * 2 ^ 64) := hs ▸ Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have s0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
    refine (add_le_add_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_left s1 zero_le_two) _) 2) (by positivity)) _).trans (by norm_num)
  · rw [Real.sq_sqrt (by positivity)]; norm_num at h ⊢; linarith
  · norm_num at h ⊢; linarith
  · rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num at h ⊢; linarith
  · norm_num at h ⊢; linarith
set_option exponentiation.threshold 1000 in
theorem manySize : ManySize := by
  refine ⟨fun Z V _ ν G => ?_, ?_⟩
  · intro W Γ o A enc b u s B p loss
    have hn : (2 * 1000 + 2) * 2 ^ 64 + 2 ^ 64 = 2003 * 2 ^ 64 := by norm_num
    have hp (g) : 0 ≤ p g := le_trans ENNReal.toReal_nonneg
      ((keyOnlyForgery W true Stock.key 55 (toKeyOnly ν 1000 (B g).shadow)).1 (worlds.2.1 Z V ν).1)
    have one (x : ℝ) (hx : 0 ≤ x) := hn ▸ stock_size x hx
    obtain ⟨-, a, c⟩ := manyStockQuantum Z V ν 1000 G _ _ _ _ A enc b u s
    exact ⟨a.trans (Finset.sum_le_sum fun g _ => add_le_add_left (one _ (hp g)) _),
      c.trans (Finset.sum_le_sum fun g _ => add_le_add_left (one _ (add_nonneg (hp g) ENNReal.toReal_nonneg)) _)⟩
  · intro term
    have up {c δ n γ b : ℝ} (hb : 0 ≤ b) (h : 2 * δ * c ≤ b ^ 2) (hγ : 0 ≤ (c + n) * γ) (hn : 0 ≤ n) :
        collisionBound c δ n γ ≤ (2 * b + n) ^ 2 * ((c + n) * γ) := by
      unfold collisionBound; gcongr; exact Real.sqrt_le_iff.2 ⟨hb, h⟩
    have sq {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) : 4 * a ≤ (2 * √a + y) ^ 2 := by
      nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a]
    have low {c δ n γ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hn : 0 ≤ n) (hγ : 0 ≤ γ) (h : 1 ≤ 4 * (2 * δ * c) * ((c + n) * γ)) :
        1 ≤ collisionBound c δ n γ ∧ 1 ≤ Hybrid.factor c δ n * γ :=
      ⟨h.trans (mul_le_mul_of_nonneg_right (sq (by positivity) hn) (by positivity)),
        (h.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
          (sq (a := 2 * δ * c * (c + n)) (by positivity) (Real.sqrt_nonneg _)) hγ)⟩
    refine ⟨((min_le_left ..).trans (min_le_left ..)).trans ((up (b := 3 * 2 ^ 127) ?_ ?_ ?_ ?_).trans ?_),
      le_min (le_min (low ?_ ?_ ?_ ?_ ?_).1 (low ?_ ?_ ?_ ?_ ?_).1) (low ?_ ?_ ?_ ?_ ?_).2⟩ <;> norm_num
theorem gaussianSizes : GaussianSizes := by
  refine ⟨(congrArg Real.exp (by ring)).trans_le keySizes.1, ?_⟩
  have p : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have e4 : Real.exp 4 ≤ 55 := by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4).trans (by norm_num)
  have r : 1 / 55 ≤ Real.exp (-2 * Real.pi ^ 2 * 4 ^ 2 / 81) :=
    (one_div_le_one_div_of_le (Real.exp_pos 4) e4).trans (by rw [one_div, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith))
  rw [show (2 : ℝ) ^ 128 = Real.exp ((128 : ℕ) * Real.log 2) by rw [Real.exp_nat_mul, Real.exp_log two_pos]]
  refine Real.exp_le_exp.2 ?_
  unfold slack
  generalize Real.exp (-2 * Real.pi ^ 2 * 4 ^ 2 / 81) = x at r
  have : 0 ≤ x ^ 4 := by positivity
  push_cast; linarith [Real.log_two_lt_d9]
theorem releasedLatticesQuantum : ReleasedLatticesQuantum := by
  intro F C X excused χ good fine stages κ y e A enc q d h N w step step' fix sends c j v
  have hk (y) : (World.rom.hash y).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
  refine ⟨(releasedQuantum F C X excused χ good fine [] 0 1 A enc q d h N w step step' fix sends c).1, fun ν => ?_,
    fun ok close hκ ratio hε fit hy he => ?_⟩
  · refine solvers_from (sparseHost C X) (X.start, [], [], fun _ => none) (·.2.2.2) (·.2.1.length) rfl (fun _ _ _ => rfl)
      (spends_freeHost C X step' fix) sends c
      (fun i : (Rho × Mat) × Vec 6 Fq => (fun s => (i.1, i.2 + image i.1.2 s)) <$> sample ν)
      (fun k => (k.1, shown true k.2)) (fun _ => Law.calls_map.2 fun _ _ => trivial)
      (fun r k => accepts World.rom.hash 55 (.of k.1 k.2) r.1 r.2) 4
      (fun _ _ => law_calls (calls_accepts (c := 1) _ _ _ hk _)) fun p i => ?_
    simp only [uncurry, widenM, widen, toMlwe, toNmaStrict, bind_map_left, Law.bind_assoc]
    refine congrArg (sample ν).bind (funext fun s => ?_)
    exact Law.map_bind Prod.fst _ _
  · intro n n' le
    refine released_to_key_only F C X excused χ good fine stages κ y (A.shadow ()) v N w ok close hκ ratio hε step step' fix fit
      sends (sharp_bounds (usualCaps _ _ _ _ A _ enc q d h c)) hy (le_trans ?_ le)
    have : 0 ≤ v.freshX 1 n' C.Q C.ε := Real.sqrt_nonneg _
    gcongr
    exact he.bounds
theorem stockHiddenQuantum : StockHiddenQuantum := by
  intro Z V _ ν L q d h qs A enc u s B Lifted F W p
  have e := Ladder.hiddenLow Z V ν Stock.key L 55 A.shadow
  have hB : B.Usual Sum.isLeft enc q d h := ⟨u.1, fun k => u.2 _⟩
  have sB : Sends Sum.isLeft B.shadow qs := fun k => s _
  have st := stockQuantum Z V ν L q d h qs B enc hB sB
  exact ⟨hB, sB, st.1, e.1.trans_le st.2.1, e.2.trans_le st.2.2⟩
end Quantum.Lifting
