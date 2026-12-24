import Glaze.Samples.Witness.Lost

/-! # Lost marks: the charge of the stop, controls, and ten lost marks -/

noncomputable section

namespace Glaze.Samples.Witness

open Finset
open Glaze.Lasting (chance chance_mono)
open scoped Classical

theorem later_sets (F : ℕ) (plan : List Bool → Message Unit) (Δ : Column → Digit) (s : Lossy) (k : ℕ) (c : Column) :
    ((Lossy.step F plan Δ)^[k] s).G c ⊆ s.G c := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (lossy_shrinks F plan Δ _ c).trans ih

theorem stop_claim (F : ℕ) (plan : List Bool → Message Unit) (Δ : Column → Digit) (s : Lossy) (h : ¬ s.stop)
    (h' : (Lossy.step F plan Δ s).stop) : ∃ C ∈ (plan s.verdicts).claims,
      2 ^ 120 < (Fintype.piFinset (fun c => s.G c ∩ (plan s.verdicts).column c) ∩ C).card ∧
      ¬ Fintype.piFinset (fun c => s.G c ∩ (plan s.verdicts).column c) ⊆ C := by
  unfold Lossy.step at h'
  dsimp only at h'
  split_ifs at h' with h1 h2 h3
  · exact absurd h' h
  · exact h2.2
  · exact h'.elim
  · exact h'.elim

/-- The charge of the stop to the column test, for one draw of weights and linear claims, where the test lies in this message
or in an earlier one that passed. -/
theorem stop_charged [Fact Q.Prime] (F V n : ℕ) (a : Fin V ⊕ Fin n → Place Q) (θ : Fin V ⊕ Fin n → Column → ℝ) (Δ : Column → Digit)
    (plan : (Fin n → Fin V → ZMod Q) → List Bool → Message Unit) :
    chance (fun χ : Fin n → Fin V → ZMod Q => ∃ (t k : ℕ) (u : Fin n → ZMod Q) (y : Column → Fin n → ZMod Q),
      let r := (Lossy.step F (plan χ) Δ)^[t] Lossy.start
      let s := (Lossy.step F (plan χ) Δ)^[k + t] Lossy.start
      let m := plan χ s.verdicts
      let G := fun c => s.G c ∩ m.column c
      (k = 0 ∨ (Lossy.step F (plan χ) Δ r).verdicts = true :: r.verdicts) ∧
      (∀ c, ∀ δ ∈ (plan χ r.verdicts).column c, δ ∈ r.G c → ∀ l, ∑ v, χ l v * (a (.inl v)).key (θ (.inl v) c) δ +
        (a (.inr l)).key (θ (.inr l) c) δ - dig δ * u l = y c l) ∧
      (∀ C ∈ m.claims, ∃ γ ρ z, Fintype.piFinset G ∩ C = linearPass (fun v => a (.inl v)) (fun v => θ (.inl v)) G γ ρ z) ∧
      ¬ s.stop ∧ (Lossy.step F (plan χ) Δ s).stop) ≤ (2 : ℝ) ^ (19.4 : ℝ) / ((Q : ℕ) : ℝ) ^ n := by
  refine (chance_mono ?_).trans (columnClaim Q V n (by norm_num [Q]) a θ Δ)
  rintro χ ⟨t, k, u, y, hk, sums, sets, ns, st⟩
  obtain ⟨mem, stop, -⟩ := lossyPassedClaim F (plan χ) Δ (k + t)
  obtain ⟨fit, big⟩ := stop ns st
  obtain ⟨C, hC, mid⟩ := stop_claim F (plan χ) Δ _ ns st
  refine ⟨u, y, _, fun c => mem_inter.2 ⟨(mem c).1, fit c⟩, fun c δ hδ => ?_, big, fun ⟨w, hw, _⟩ => ?_⟩
  · obtain ⟨g, col⟩ := mem_inter.1 hδ
    rw [Function.iterate_add_apply] at g
    refine sums c δ ?_ (later_sets F _ Δ _ k c g)
    cases k with
    | zero => simpa using col
    | succ k =>
      rw [Function.iterate_succ_apply] at g
      exact (lossy_after_pass F _ Δ _ (hk.resolve_left (Nat.succ_ne_zero k))).1 c (later_sets F _ Δ _ k c g)
  · obtain ⟨γ, ρ, z, e⟩ := sets C hC
    exact straight_never_stops _ C (.inl ⟨V, _, _, γ, ρ, z, fun v => ⟨_, hw (.inl v)⟩, e⟩) mid

/-- A linear claim on straight places that passes with no abort is true, in the game with lost marks. -/
theorem lossy_linear (F : ℕ) (plan : List Bool → Message Unit) (Δ : Column → Digit) (t V : ℕ) (a : Fin V → Place Q)
    (θ : Fin V → Column → ℝ) (w γ : Fin V → ZMod Q) (ρ y : ZMod Q) :
    let s := (Lossy.step F plan Δ)^[t] Lossy.start
    let s' := Lossy.step F plan Δ s
    s'.verdicts = true :: s.verdicts → ¬ s'.abort → (∀ v, (a v).Straight (θ v) s.G (w v)) →
    linearPass a θ s.G γ ρ y ∈ (plan s.verdicts).claims → ∑ v, γ v * w v = ρ := by
  intro s s' hv na hs hC
  by_contra ne
  obtain ⟨big, all⟩ := ((lossyPassedClaim F plan Δ t).2.2 hv).2 na
  rw [← Fintype.card_piFinset] at big
  have := big.trans_le ((card_le_card (all _ hC)).trans (linearClaim V a θ _ w γ ρ y hs ne))
  norm_num at this

/-- Control: on a small `G` a false polynomial claim on straight places passes at every vector under all weights. -/
theorem small_all (χ : Fin 1 → K) :
    let a : Fin 1 → Place P := fun _ => ⟨2, 0⟩
    let f : Fin 1 → MvPolynomial (Fin 1) (ZMod P) := fun _ => MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0
    let G : Column → Finset Digit := fun _ => {0}
    (∀ v, (a v).Straight (fun _ => 0) G 2) ∧ MvPolynomial.eval (fun _ => 2) (f 0) ≠ 0 ∧
    ∃ U : Fin 2 → K, checkPass 2 a f χ (fun _ _ => 0) (fun _ _ => ⟨0, 0⟩) (fun _ _ _ => 0) G U = Fintype.piFinset G := by
  intro a f G
  refine ⟨fun _ => plain_straight _ _, by simp only [f, map_sub, map_pow, MvPolynomial.eval_X]; decide,
    ![side 2 f χ (joinK fun _ => dig 0) (fun v => joinK fun _ => (a v).key 0 0)
      (fun _ _ => joinK fun _ => (⟨0, 0⟩ : Place P).key 0 0), 0], filter_true_of_mem fun Δ h => ?_⟩
  have : Δ = fun _ => 0 := funext fun c => mem_singleton.1 (Fintype.mem_piFinset.1 h c)
  subst this
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, pow_zero, mul_one, zero_mul, add_zero]

set_option linter.constructorNameAsVariable false in
/-- Control: a pass that could have failed and takes no digit out of `G`. It aborts, and its claim does not hold on all of `G`. -/
theorem pass_keeps_digits (F : ℕ) (x y : Column → Digit) (h : y ≠ x) :
    let plan : List Bool → Message Unit := fun _ => ⟨(), fun _ => univ, [{x}]⟩
    (Lossy.step F plan x Lossy.start).verdicts = [true] ∧ (Lossy.step F plan x Lossy.start).G = Lossy.start.G ∧
    (Lossy.step F plan y Lossy.start).verdicts = [false] ∧ (Lossy.step F plan x Lossy.start).abort ∧
    ¬ Fintype.piFinset (Lossy.step F plan x Lossy.start).G ⊆ {x} := by
  intro plan
  have fr : ¬ (Lossy.start.stop ∨ F < Lossy.start.verdicts.count false) := by simp [Lossy.start]
  have small : ∀ G : Column → Finset Digit, (Fintype.piFinset G ∩ {x}).card ≤ 2 ^ 120 := fun G =>
    (card_le_card inter_subset_right).trans (by rw [card_singleton]; exact Nat.one_le_two_pow)
  have nostop : ∀ Δ : Column → Digit, ¬ ((∀ c, Δ c ∈ (plan Lossy.start.verdicts).column c) ∧ ∃ C ∈ (plan Lossy.start.verdicts).claims,
      2 ^ 120 < (Fintype.piFinset (fun c => Lossy.start.G c ∩ (plan Lossy.start.verdicts).column c) ∩ C).card ∧
      ¬ Fintype.piFinset (fun c => Lossy.start.G c ∩ (plan Lossy.start.verdicts).column c) ⊆ C) := fun Δ ⟨_, C, hC, big, _⟩ => by
    rw [List.mem_singleton.1 hC] at big
    exact absurd big (not_lt.2 (small _))
  have ex : Lossy.step F plan x Lossy.start = ⟨[true], fun c => Lossy.start.G c ∩ univ, Lossy.start.abort ∨
      ∏ c, (Lossy.start.G c ∩ univ).card ≤ 2 ^ 120 ∨ ∃ C ∈ [({x} : Finset (Column → Digit))],
      (Fintype.piFinset (fun c => Lossy.start.G c ∩ univ) ∩ C).card ≤ 2 ^ 120, False⟩ := by
    rw [Lossy.step, if_neg fr, if_neg (nostop x), if_pos ⟨fun _ => mem_univ _, fun C hC => by
      rw [List.mem_singleton.1 hC]; exact mem_singleton_self x⟩]
    rfl
  have ey : (Lossy.step F plan y Lossy.start).verdicts = [false] := by
    rw [Lossy.step, if_neg fr, if_neg (nostop y), if_neg fun p => h (mem_singleton.1 (p.2 _ (List.mem_singleton_self _)))]
    rfl
  have g : (Lossy.step F plan x Lossy.start).G = Lossy.start.G := by rw [ex]; funext c; exact inter_univ _
  refine ⟨by rw [ex], g, ey, by rw [ex]; exact .inr (.inr ⟨_, List.mem_singleton_self _, small _⟩), fun sub => h ?_⟩
  rw [g] at sub
  have hy : y ∈ Fintype.piFinset Lossy.start.G := by simp only [Fintype.mem_piFinset, Lossy.start, mem_univ, implies_true]
  generalize Fintype.piFinset Lossy.start.G = W at sub hy
  exact mem_singleton.1 (sub hy)

/-- Control: with no stop a claim passes with no abort, and not at every vector of `G`. -/
theorem third_needs_stop : ∃ (C : Finset (Column → Digit)) (Δ x : Column → Digit),
    let s' := noStop 1 (fun _ => ⟨(), fun _ => univ, [C]⟩) Δ Lossy.start
    s'.verdicts = [true] ∧ ¬ s'.abort ∧ (∀ c, x c ∈ s'.G c) ∧ x ∉ C := by
  obtain ⟨ρ, y, big, x, hx⟩ := neither (fun _ => univ) fun _ _ => by simp only [mem_univ]
  generalize linearPass (fun _ : Fin 1 => (⟨0, 1 / 2⟩ : Place Q)) (fun _ _ => 0) (fun _ => univ) (fun _ => 1) ρ y = C at *
  obtain ⟨Δ, hΔ⟩ : C.Nonempty := card_pos.1 (by omega)
  have sub : C ⊆ Fintype.piFinset fun _ : Column => (univ : Finset Digit) ∩ univ := fun z _ => by
    simp only [Fintype.mem_piFinset, mem_inter, mem_univ, and_self, implies_true]
  refine ⟨C, Δ, x, ?_⟩
  intro s'
  have e : s' = ⟨[true], fun _ => univ ∩ univ, False ∨ ∏ _c : Column, ((univ : Finset Digit) ∩ univ).card ≤ 2 ^ 120 ∨
      ∃ C' ∈ [C], (Fintype.piFinset (fun _ : Column => (univ : Finset Digit) ∩ univ) ∩ C').card ≤ 2 ^ 120, False⟩ := by
    show noStop _ _ _ _ = _
    rw [noStop, if_neg (by simp [Lossy.start]), if_pos ⟨fun _ => mem_univ _, fun C' h => by rw [List.mem_singleton.1 h]; exact hΔ⟩]
    rfl
  rw [e]
  refine ⟨rfl, ?_, fun c => by simp only [mem_inter, mem_univ, and_self], hx⟩
  rintro (h | h | ⟨C', h', h⟩)
  · exact h
  · simp only [inter_self, prod_const, card_univ, Fintype.card_fin] at h
    norm_num at h
  · rw [List.mem_singleton.1 h', inter_eq_right.2 sub] at h
    omega

/-- Control: if six polynomial claims may follow the weights, a false one passes the check at every vector under all weights,
on a straight place. -/
theorem late_claims (χ : Fin 6 → Fin 5 → ZMod P) (G : Column → Finset Digit) :
    ∃ f : Fin 6 → MvPolynomial (Fin 1) (ZMod P), (∀ l, (f l).totalDegree ≤ 2) ∧ (∃ l, MvPolynomial.eval (fun _ => 2) (f l) ≠ 0) ∧
    ∃ U : Fin 2 → K, checkPass 2 (fun _ => ⟨2, 0⟩) f (fun l => pack (χ l)) (fun _ _ => 0) (fun _ _ => ⟨0, 0⟩) (fun _ _ _ => 0) G U =
      Fintype.piFinset G := by
  have : Fact P.Prime := ⟨prime_P⟩
  have dep : ¬ LinearIndependent (ZMod P) χ := fun h => by
    have := h.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, l, hl⟩ := Fintype.not_linearIndependent_iff.1 dep
  have hf : ∀ l, (MvPolynomial.C (g l) : MvPolynomial (Fin 1) (ZMod P)).totalDegree ≤ 2 := fun l => by
    rw [MvPolynomial.totalDegree_C]; omega
  refine ⟨fun l => MvPolynomial.C (g l), hf, ⟨l, by rwa [MvPolynomial.eval_C]⟩, check_true hf _ (w := fun _ => 2)
    (fun _ => plain_straight _ _) (fun _ _ => ⟨0, plain_straight _ _⟩) ?_⟩
  have z : ∀ i, ∑ l, g l * χ l i = 0 := fun i => by simpa using congrFun hg i
  simp only [MvPolynomial.eval_C, pack, mul_comm _ (algebraMap (ZMod P) K _), ← Algebra.smul_def, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, z, zero_smul, sum_const_zero]

/-- The column in turn and the digits barred or found so far. -/
def walk : List Bool → ℕ × (ℕ → ℕ)
  | [] => (0, fun _ => 0)
  | true :: v => ((walk v).1, Function.update (walk v).2 (walk v).1 ((walk v).2 (walk v).1 + 1))
  | false :: v => ((walk v).1 + 1, (walk v).2)

/-- Scan ten columns in turn, and then name the ten digits. -/
def ten (v : List Bool) : Message Unit :=
  ⟨(), fun c => univ.filter fun δ => if c.val < (walk v).1 then δ.val = (walk v).2 c.val
    else c.val = (walk v).1 → (walk v).1 < 10 → δ.val ≠ (walk v).2 c.val, []⟩

/-- After `k` failures the scan knows `k` digits, and it has barred `d` digits of the next column. -/
def Inv (Δ : Column → Digit) (s : Lossy) (k d : ℕ) : Prop :=
  ¬ s.stop ∧ s.verdicts.count false = k ∧ (walk s.verdicts).1 = k ∧ (walk s.verdicts).2 k = d ∧
  (∀ j, k < j → (walk s.verdicts).2 j = 0) ∧ ∀ c : Column, c.val < k → (Δ c).val = (walk s.verdicts).2 c.val

theorem inv_pass (Δ : Column → Digit) (s : Lossy) (c : Column) (d : ℕ) (hc : c.val < 10) (h : Inv Δ s c.val d)
    (ne : (Δ c).val ≠ d) : Inv Δ (Lossy.step 10 ten Δ s) c.val (d + 1) := by
  obtain ⟨ns, cnt, w1, w2, w3, w4⟩ := h
  obtain ⟨e, ns', -⟩ := lossy_pass (F := 10) (plan := ten) (Δ := Δ) ns (by omega) rfl fun c' => by
    simp only [ten, mem_filter, mem_univ, true_and, w1]
    split_ifs with h
    · exact w4 c' h
    · intro e _
      rw [show c' = c from Fin.ext e, w2]; exact ne
  refine ⟨ns', by rw [e]; simpa using cnt, by rw [e]; exact w1, ?_, fun j hj => ?_, fun c' h => ?_⟩ <;> rw [e] <;>
    simp only [walk, w1]
  · rw [Function.update_self, w2]
  · rw [Function.update_of_ne (by omega)]; exact w3 j hj
  · rw [Function.update_of_ne (by omega)]; exact w4 c' h

theorem inv_fail (Δ : Column → Digit) (s : Lossy) (c : Column) (hc : c.val < 10) (h : Inv Δ s c.val (Δ c).val) :
    Inv Δ (Lossy.step 10 ten Δ s) (c.val + 1) 0 := by
  obtain ⟨ns, cnt, w1, w2, w3, w4⟩ := h
  obtain ⟨e, ns'⟩ := lossy_fail (F := 10) (plan := ten) (Δ := Δ) ns (by omega) fun fit => by
    have := fit c
    simp only [ten, mem_filter, mem_univ, true_and, w1, lt_irrefl, if_false, w2] at this
    exact this trivial hc rfl
  refine ⟨ns', by rw [e]; simpa using cnt, by rw [e]; simp only [walk, w1], ?_, fun j hj => ?_, fun c' h => ?_⟩ <;> rw [e] <;>
    simp only [walk]
  · exact w3 _ (by omega)
  · exact w3 _ (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact w4 c' h
    · rw [show c' = c from Fin.ext h, w2]

theorem reach (Δ : Column → Digit) (k : ℕ) (hk : k ≤ 10) : ∃ t, Inv Δ ((Lossy.step 10 ten Δ)^[t] Lossy.start) k 0 := by
  induction k with
  | zero => exact ⟨0, id, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih (by omega)
    let c : Column := ⟨k, by omega⟩
    have up : ∀ d ≤ (Δ c).val, Inv Δ ((Lossy.step 10 ten Δ)^[d + t] Lossy.start) c.val d := fun d hd => by
      induction d with
      | zero => rw [Nat.zero_add]; exact ht
      | succ d ih' =>
        rw [Nat.succ_add, Function.iterate_succ_apply']
        exact inv_pass Δ _ c d (by simp only [c]; omega) (ih' (by omega)) (by omega)
    refine ⟨(Δ c).val + t + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact inv_fail Δ _ c (by simp only [c]; omega) (up _ le_rfl)

/-- Control: with ten lost marks a scan aborts at all digits. -/
theorem ten_lost (Δ : Column → Digit) : ∃ t, ((Lossy.step 10 ten Δ)^[t] Lossy.start).abort := by
  obtain ⟨t, ns, cnt, w1, -, -, w4⟩ := reach Δ 10 le_rfl
  refine ⟨t + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  refine (lossy_pass (F := 10) (plan := ten) (Δ := Δ) ns cnt.le rfl fun c => ?_).2.2 ?_
  · simp only [ten, mem_filter, mem_univ, true_and, w1]
    split_ifs with h
    · exact w4 c h
    · exact fun _ h => absurd h (lt_irrefl _)
  · refine (prod_le_prod' (g := fun c : Column => if c.val < 10 then 1 else 2048) fun c _ => ?_).trans (by decide +kernel)
    split_ifs with h
    · refine card_le_one.2 fun a ha b hb => ?_
      simp only [ten, mem_filter, mem_univ, true_and, w1, h, if_true] at ha hb
      exact Fin.ext (ha.trans hb.symm)
    · exact (card_le_univ _).trans (Fintype.card_fin _).le

end Glaze.Samples.Witness

end
