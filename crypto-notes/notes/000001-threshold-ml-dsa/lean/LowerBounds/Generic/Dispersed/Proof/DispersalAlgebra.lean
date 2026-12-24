import LowerBounds.Generic.Dispersed.Proof.DispersalTools
/-! # The algebra of G2: true values against simulated ones, and the secrecy of `f` shares -/
noncomputable section
namespace LowerBounds.Generic.Dispersed.Dispersal
open Classical Finset Function Common LowerBounds.Exact Polynomial
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ρ : Params S F) (E : ρ.Enc)

omit [Fintype F] in
/-- The fill after the output is zero. -/
theorem bit_fill (h0 : ρ.byte 0 = 0) (o : ρ.Output) {u : ℕ} (hu : ρ.bits ≤ u) : ρ.bit o u = false := by
  have l : (List.ofFn o.1 ++ (List.ofFn fun e => List.ofFn (o.2 e)).flatten).length = 3309 + 32 * ρ.extra := by
    rw [List.length_append, List.length_ofFn, List.length_flatten, List.map_ofFn, List.sum_ofFn]
    simp [mul_comm]
  unfold Wrap.bits at hu
  rw [Params.bit, List.getD_eq_default _ _ (by rw [l]; omega), h0]
  simp

theorem dot_sum {ι : Type} (s : Finset ι) (v : ι → Fin E.n → ZMod E.P) (k : Fin E.n → ZMod E.P) :
    E.dot (∑ t ∈ s, v t) k = ∑ t ∈ s, E.dot (v t) k := by
  simp only [FHE.dot, Finset.sum_apply, sum_mul]; exact sum_comm

variable {ρ E}
/-- A packed vector decrypts to the sum of the scales of the set bits, up to `κ B'`. -/
theorem dot_packed [Fact E.P.Prime] (h0 : ρ.byte 0 = 0) {B' : ℕ} {d : ρ.Public E} {dk : Fin E.n → ZMod E.P}
    {x : S.Γ.SK × Key F} (hg : ρ.Good E B' d.pk d.pub dk x d.ct) {msg : Bytes} {A : Finset (Fin ρ.N)} (hm : ρ.formed msg)
    (hA : ρ.Names A) (φ : Format) (ν j : ℕ) : ∃ e : ℤ, e.natAbs ≤ φ.κ * B' ∧
      E.dot (Params.packed φ d (S.rep d.pk msg) A ν j) dk = ρ.carried E φ (ρ.circuit x d.eta (S.rep d.pk msg) A) ν j + e := by
  have one : ∀ t, ∃ e : ℤ, e.natAbs ≤ B' ∧ E.dot (if h : φ.spot ν j t < ρ.bits then
      E.eval (d.pk, d.eta, A, Params.scale (E := E) φ t) (S.rep d.pk msg) d.pub d.ct ⟨_, h⟩ else 0) dk =
      (if ρ.bit (ρ.circuit x d.eta (S.rep d.pk msg) A) (φ.spot ν j t) then (Params.scale (E := E) φ t : ZMod E.P) else 0) + e := by
    intro t
    split_ifs with h h' h'
    · obtain ⟨e, he, eq⟩ := hg d.eta msg A (Params.scale (E := E) φ t) ⟨_, h⟩ hm hA
      exact ⟨e, by rw [← Int.natCast_natAbs] at he; exact_mod_cast he, by rw [eq, if_pos h']⟩
    · obtain ⟨e, he, eq⟩ := hg d.eta msg A (Params.scale (E := E) φ t) ⟨_, h⟩ hm hA
      exact ⟨e, by rw [← Int.natCast_natAbs] at he; exact_mod_cast he, by rw [eq, if_neg h']⟩
    · rw [bit_fill ρ h0 _ (not_lt.1 h)] at h'; exact absurd h' (by simp)
    · exact ⟨0, by simp, by simp [FHE.dot]⟩
  choose e he eq using one
  refine ⟨∑ t ∈ range φ.κ, e t, (Int.natAbs_sum_le _ _).trans ((sum_le_card_nsmul _ _ B' fun t _ => he t).trans (by simp)), ?_⟩
  rw [Params.packed, dot_sum, Params.carried, Int.cast_sum, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => eq t

theorem alpha_injective [Fact E.P.Prime] (hN : ρ.N ≤ E.P) : Injective (ρ.alpha E) := by
  intro i k h
  simp only [Params.alpha, node, Int.cast_sub, sub_left_inj, Int.cast_natCast] at h
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact Fin.ext this

variable (ρ E) in
/-- The low part of the sharings. -/
def low (R : Fin ρ.gmax → Fin ρ.f → Fin E.n → ZMod E.P) : Fin ρ.N → ρ.Shares E := fun i j l => ∑ d, R j d l * ρ.alpha E i ^ d.val
variable (ρ E) in
/-- The dealt shares, from their coefficients. -/
def dealt (dk : Fin E.n → ZMod E.P) (R : Fin ρ.gmax → Fin ρ.f → Fin E.n → ZMod E.P) : Fin ρ.N → ρ.Shares E :=
  fun i j l => dk l * ρ.alpha E i ^ (ρ.f + j.val) + low ρ E R i j l
omit [Field F] [Fintype F] in
theorem deal_eq (dk : Fin E.n → ZMod E.P) : ρ.deal E dk = (unif _).map (dealt ρ E dk) := rfl

omit [Field F] [Fintype F] in
theorem sum_under {M : Type} [AddCommMonoid M] {g : ℕ} (hg : g ≤ ρ.gmax) (u : ℕ → M) :
    ∑ j : Fin ρ.gmax with j.val < g, u j = ∑ j ∈ range g, u j := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun j => if j < g then u j else 0), ← sum_filter]
  exact sum_congr (by ext j; simp only [mem_filter, mem_range]; omega) fun _ _ => rfl

/-- The true value passes the simulated one by the errors times the integers of Lemma 1(3). -/
theorem value_eq [Fact E.P.Prime] (hS : Shifts) (h0 : ρ.byte 0 = 0) (hN : ρ.N ≤ E.P) {B' : ℕ} {d : ρ.Public E}
    {dk : Fin E.n → ZMod E.P} {x : S.Γ.SK × Key F} (hg : ρ.Good E B' d.pk d.pub dk x d.ct) {msg : Bytes}
    {A : Finset (Fin ρ.N)} (hm : ρ.formed msg) (hA : ρ.Names A) {φ : Format} (hφ : φ.g ≤ ρ.gmax) {D : Finset (Fin ρ.N)}
    (hD : #D = ρ.f) (R : Fin ρ.gmax → Fin ρ.f → Fin E.n → ZMod E.P) (i : Fin ρ.N) (ν : ℕ) :
    ∃ a : ℤ, a.natAbs ≤ spread ρ.N ρ.f φ.g * φ.κ * B' ∧ Params.value φ d (S.rep d.pk msg) A (dealt ρ E dk R i) ν =
      ρ.simulated E φ D d (S.rep d.pk msg) A (dealt ρ E dk R) (ρ.circuit x d.eta (S.rep d.pk msg) A) i ν + a := by
  have inj := alpha_injective (ρ := ρ) (E := E) hN
  by_cases hi : i ∈ D
  · refine ⟨0, by simp, ?_⟩
    simp only [Params.simulated]
    rw [Lagrange.eval_interpolate_at_node _ inj.injOn hi]
    simp
  choose e he eq using fun j => dot_packed h0 hg hm hA φ ν j
  set mu := S.rep d.pk msg
  set o := ρ.circuit x d.eta mu A
  let L : (ZMod E.P)[X] := ∑ c : Fin ρ.f, C (∑ j : Fin ρ.gmax with j.val < φ.g,
    E.dot (Params.packed φ d mu A ν j) (R j c)) * X ^ c.val
  have deg : L.degree < #D := by rw [hD]; exact degree_sum_fin_lt _
  have val : ∀ k, Params.value φ d mu A (dealt ρ E dk R k) ν =
      ∑ j ∈ range φ.g, ρ.carried E φ o ν j * ρ.alpha E k ^ (ρ.f + j) +
        (∑ j ∈ range φ.g, (e j : ZMod E.P) * ρ.alpha E k ^ (ρ.f + j) + L.eval (ρ.alpha E k)) := fun k => by
    have : ∀ j : Fin ρ.gmax, E.dot (Params.packed φ d mu A ν j) (dealt ρ E dk R k j) =
        E.dot (Params.packed φ d mu A ν j) dk * ρ.alpha E k ^ (ρ.f + j.val) +
          ∑ c, E.dot (Params.packed φ d mu A ν j) (R j c) * ρ.alpha E k ^ c.val := fun j => by
      simp only [FHE.dot, dealt, low, mul_add, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    simp only [Params.value, this, sum_add_distrib, eq, add_mul]
    rw [sum_under hφ fun j => ρ.carried E φ o ν j * ρ.alpha E k ^ (ρ.f + j),
      sum_under hφ fun j => (e j : ZMod E.P) * ρ.alpha E k ^ (ρ.f + j), add_assoc, sum_comm]
    simp only [L, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sum_mul]
  obtain ⟨s1, s2⟩ := hS ρ.N ρ.f D i hD hi
  refine ⟨∑ j ∈ range φ.g, e j * shift D i j, ?_, ?_⟩
  · refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ j ∈ range φ.g, (e j * shift D i j).natAbs ≤ ∑ j ∈ range φ.g, (shift D i j).natAbs * (φ.κ * B') :=
          sum_le_sum fun j _ => by rw [Int.natAbs_mul, mul_comm]; exact Nat.mul_le_mul_left _ (he j)
      _ ≤ _ := by rw [← sum_mul, mul_assoc]; exact Nat.mul_le_mul_right _ (s2 φ.g)
  · have split : (fun k => Params.value φ d mu A (dealt ρ E dk R k) ν -
        ∑ j ∈ range φ.g, ρ.carried E φ o ν j * ρ.alpha E k ^ (ρ.f + j)) =
        ∑ j ∈ range φ.g, (e j : ZMod E.P) • (fun k => ρ.alpha E k ^ (ρ.f + j)) + fun k => L.eval (ρ.alpha E k) := by
      funext k; rw [val, add_sub_cancel_left]; simp [Finset.sum_apply]
    simp only [Params.simulated]
    rw [split, map_add, map_sum, ← Lagrange.eq_interpolate inj.injOn deg, val, eval_add]
    generalize L.eval (ρ.alpha E i) = z
    have s3 : ∀ j, ((shift D i j : ℤ) : ZMod E.P) = ρ.alpha E i ^ (ρ.f + j) -
        (Lagrange.interpolate D (ρ.alpha E) fun k => ρ.alpha E k ^ (ρ.f + j)).eval (ρ.alpha E i) :=
      fun j => (s1 (ZMod E.P) inj j).symm
    simp only [map_smul, eval_finsetSum, eval_smul, smul_eq_mul, Int.cast_sum, Int.cast_mul, s3, mul_sub, sum_sub_distrib]
    abel

/-- **Secrecy of the shares.** A test that reads the shares of `f` parties has one mean on dealt and on uniform shares. -/
theorem secrecy [Fact E.P.Prime] (hN : ρ.N ≤ E.P) {D : Finset (Fin ρ.N)} (hD : #D = ρ.f) (dk : Fin E.n → ZMod E.P)
    (G : (Fin ρ.N → ρ.Shares E) → ℝ≥0∞) (hG : ∀ sh sh', (∀ k ∈ D, sh k = sh' k) → G sh = G sh') :
    mean (ρ.deal E dk) G = mean (unif _) G := by
  have inj := alpha_injective (ρ := ρ) (E := E) hN
  have reach : ∀ s : Fin ρ.N → ρ.Shares E, ∃ R₀, ∀ k ∈ D, low ρ E R₀ k = s k := fun s => by
    refine ⟨fun j c l => (Lagrange.interpolate D (ρ.alpha E) fun k => s k j l).coeff c, fun k hk => ?_⟩
    funext j l
    have deg := Lagrange.degree_interpolate_lt (fun k => s k j l) (s := D) inj.injOn
    rw [hD] at deg
    rw [← Lagrange.eval_interpolate_at_node (fun k => s k j l) inj.injOn hk, low,
      Fin.sum_univ_eq_sum_range (fun c => (Lagrange.interpolate D (ρ.alpha E) fun k => s k j l).coeff c * ρ.alpha E k ^ c)]
    by_cases h0 : (Lagrange.interpolate D (ρ.alpha E) fun k => s k j l) = 0
    · simp [h0]
    · rw [eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).2 deg)]
  have moved : ∀ s, mean (unif _) (fun R => G (dealt ρ E dk R)) = mean (unif _) fun R => G (dealt ρ E dk R + s) := fun s => by
    obtain ⟨R₀, h₀⟩ := reach s
    rw [← mean_unif_equiv (Equiv.addRight R₀)]
    refine congrArg _ (funext fun R => hG _ _ fun k hk => ?_)
    funext j l
    simp only [Equiv.coe_addRight, Pi.add_apply, ← h₀ k hk, dealt, low, add_mul, sum_add_distrib, add_assoc]
  rw [deal_eq, mean_map, ← mean_const (unif (Fin ρ.N → ρ.Shares E)) (mean _ _)]
  rw [show (fun _ : Fin ρ.N → ρ.Shares E => mean (unif _) fun R => G (dealt ρ E dk R)) =
    fun s => mean (unif _) fun R => G (dealt ρ E dk R + s) from funext moved, mean_comm]
  rw [show (fun R => mean (unif _) fun s => G (dealt ρ E dk R + s)) = fun _ => mean (unif _) G from
    funext fun R => mean_unif_equiv (Equiv.addLeft (dealt ρ E dk R)) G, mean_const]

end LowerBounds.Generic.Dispersed.Dispersal
