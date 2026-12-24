import ValueMap
import EdgeSumCorrectness
/-! Theorem 2(a), given the openings of the early commitments, at the sets of D.5. -/
open Finset Counting Ring256 ShortVectorCount
namespace OneMessageBalance
variable (P : Params) (M : Mat P.q₁ P.μ₁ P.l₁) (M' : Mat P.q₂ P.μ₂ P.l₂)

/-- what the early proof shows for the commitment C and the value v -/
def Opens (C : Fin P.μ₁ → Rq P.q₁) (v : ℤ) : Prop :=
  |v| ≤ 2 ^ 51 ∧ ∃ f r e, P.φ f = v ∧ len ![f] ≤ P.βf ∧ rms r ≤ 2 ∧ rms e ≤ 158 ∧ com M f r e = C

/-- the algebraic part of an input of H_c, for a party with n + 1 partners -/
structure Input (n : ℕ) where
  (C W : Fin P.μ₁ → Rq P.q₁) (c Wj : Fin (n + 1) → Fin P.μ₂ → Rq P.q₂)

/-- Some response to the challenge c passes (V1) and (V2). The noise terms ze and zε are any short lifts of the
residues that Ver computes, and the response for the last share is fixed by the sum. -/
def Answerable {n : ℕ} (I : Input P n) (c : R) : Prop :=
  ∃ (zf zκ : R) (zr : Fin P.l₁ → R) (ze : Fin P.μ₁ → R) (zx : Fin (n + 1) → R)
    (zρ : Fin (n + 1) → Fin P.l₂ → R) (zε : Fin (n + 1) → Fin P.μ₂ → R),
    com M zf zr ze = I.W + red P.q₁ c • I.C ∧ ∑ j, zx j = zf + P.g * zκ ∧
    rms ![zf] ≤ 1.2 * P.γf * P.σ ∧ rms zr ≤ 1.05 * P.σ ∧ rms ze ≤ 1.05 * P.σe ∧ rms ![zκ] ≤ 1.2 * P.γκ * P.σ ∧
    ∀ j, com M' (zx j) (zρ j) (zε j) = I.Wj j + red P.q₂ c • I.c j ∧
      rms ![zx j] ≤ (if j = Fin.last n then 1.2 * P.wx else 1.2 * P.γx * P.σ) ∧
      rms (zρ j) ≤ 1.11 * P.σo ∧ rms (zε j) ≤ 1.10 * P.σε

/-- X passes (V3) for the sum c of two fresh commitments -/
def Tested (c : Fin P.μ₂ → Rq P.q₂) (X : R) : Prop :=
  ∃ S Y, com M' X S Y = c ∧ rms ![X] ≤ 1.32 * √2 * P.τx ∧ rms S ≤ 1.11 * √2 * P.τ' ∧ rms Y ≤ 1.10 * P.σY

/-- the place of j among the partners of i -/
def pos {n : ℕ} (i j : Fin (n + 2)) : Fin (n + 1) := if h : j ≠ i then (finSuccAboveEquiv i).symm ⟨j, h⟩ else 0

/-- a close among k = n + 2 parties, with the values v that the early proofs yield -/
structure Close where
  (n : ℕ) (I : Fin (n + 2) → Input P n) (X : Fin (n + 2) → Fin (n + 2) → R) (V : ℤ) (v : Fin (n + 2) → ℤ)

/-- Ver accepts, when party i has the challenge c i -/
structure Accepts (s : Close P) (c : Fin (s.n + 2) → R) : Prop where
  size : s.n + 2 ≤ P.K
  early : ∀ i, Opens P M (s.I i).C (s.v i)
  late : ∀ i, Answerable P M M' (s.I i) (c i)
  pairs : ∀ i j, i < j → Tested P M' ((s.I i).c (pos i j) + (s.I j).c (pos j i)) (s.X i j)
  range : |s.V| < 2 ^ 64
  total : ∑ i, ∑ j with i < j, P.φ (s.X i j) = s.V

/-- The adversary's output is a close with the inputs y that Ver will query, where dec reads the algebraic part of an
input. It wins if Ver accepts a total other than Σ v_i. -/
def Wins {𝓒 : Finset R} {Q : Type} (dec : Q → Σ n, Input P n) (H : Q → 𝓒) : (Σ s : Close P, Fin (s.n + 2) → Q) → Prop
  | ⟨s, y⟩ => (∀ i, dec (y i) = ⟨s.n, s.I i⟩) ∧ Accepts P M M' s (fun i => H (y i)) ∧ s.V ≠ ∑ i, s.v i

/-! ## The proof -/
theorem com_sub {q μ l} (M : Mat q μ l) (u u' s s' e e') :
    com M (u - u') (s - s') (e - e') = com M u s e - com M u' s' e' := by
  funext i; simp [com, mul_sub, sum_sub_distrib]; ring
theorem com_smul {q μ l} (M : Mat q μ l) (c u s e) : com M (c * u) (c • s) (c • e) = red q c • com M u s e := by
  funext i; simp [com, mul_add, mul_sum, mul_left_comm]
theorem one_sub {u w : R} {a b : ℝ} (hu : rms ![u] ≤ a) (hw : rms ![w] ≤ b) : rms ![u - w] ≤ a + b := by
  simpa using rms_sub hu hw
theorem one_mul' {c u : R} {Γ a : ℝ} (h : Spec c Γ) (hu : rms ![u] ≤ a) : rms ![c * u] ≤ Γ * a := by
  simpa using rms_smul h hu

theorem sum_pos {A : Type} [AddCommMonoid A] {n : ℕ} (i : Fin (n + 2)) (f : Fin (n + 1) → A) :
    ∑ j ∈ univ.erase i, f (pos i j) = ∑ p, f p := by
  refine (sum_bij (fun p _ => i.succAbove p) (by simp) (by simp) (fun j hj => ?_) fun p _ => ?_).symm
  · simpa using Fin.exists_succAbove_eq (mem_erase.1 hj).1
  · rw [pos, dif_pos (Fin.succAbove_ne i p)]; exact congrArg f ((finSuccAboveEquiv i).symm_apply_apply p).symm

variable {P M M'}
/-- responses to two challenges give the shares of an opened commitment, multiplied by the difference d -/
theorem two_answers (hP : P ∈ sets) (hM : Binds M P.u₁ P.s₁ P.e₁) {n} {I : Input P n} {v : ℤ} (ho : Opens P M I.C v)
    {c c' : R} (hc : P.Chal c) (hc' : P.Chal c') (a : Answerable P M M' I c) (a' : Answerable P M M' I c') :
    ∃ (x : Fin (n + 1) → R) (ρ : Fin (n + 1) → Fin P.l₂ → R) (ε : Fin (n + 1) → Fin P.μ₂ → R), P.φ (∑ j, x j) = P.φ (c - c') * v ∧
      ∀ j, com M' (x j) (ρ j) (ε j) = red P.q₂ (c - c') • I.c j ∧
        rms ![x j] ≤ 2.4 * P.wx ∧ rms (ρ j) ≤ 2.22 * P.σo ∧ rms (ε j) ≤ 2.2 * P.σε := by
  obtain ⟨-, f, r, e, hf, f1, r1, e1, hC⟩ := ho
  obtain ⟨zf, zκ, zr, ze, zx, zρ, zε, h1, h2, b1, b2, b3, -, h3⟩ := a
  obtain ⟨zf', zκ', zr', ze', zx', zρ', zε', h1', h2', b1', b2', b3', -, h3'⟩ := a'
  have G : Spec (c - c') P.G := hc.spec.sub hc'.spec
  have f2 : rms ![f] ≤ P.βf / 16 := by rw [rms_single]; gcongr
  have k := hM ((c - c') * f - (zf - zf')) ((c - c') • r - (zr - zr')) ((c - c') • e - (ze - ze'))
    ((one_sub (one_mul' G f2) (one_sub b1 b1')).trans (le_of_eq (by rw [Params.u₁]; ring)))
    ((rms_sub (rms_smul G r1) (rms_sub b2 b2')).trans (le_of_eq (by rw [Params.s₁]; ring)))
    ((rms_sub (rms_smul G e1) (rms_sub b3 b3')).trans (le_of_eq (by rw [Params.e₁]; ring)))
    (by rw [com_sub, com_smul, com_sub, h1, h1', hC, map_sub, sub_smul]; abel)
  have hw := (radii (sets_check P hP)).2.2
  refine ⟨zx - zx', zρ - zρ', zε - zε', ?_, fun j => ⟨?_, ?_, ?_, ?_⟩⟩
  · have g0 : P.φ P.g = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have : ∑ j, (zx - zx') j = (c - c') * f + P.g * (zκ - zκ') := by
      simp only [Pi.sub_apply, sum_sub_distrib, h2, h2']; linear_combination -k
    rw [this, map_add, map_mul, map_mul, g0, hf]; ring
  · simp only [Pi.sub_apply]; rw [com_sub, (h3 j).1, (h3' j).1, map_sub, sub_smul]; abel
  · refine (one_sub (h3 j).2.1 (h3' j).2.1).trans ?_
    split_ifs <;> linarith
  · exact (rms_sub (h3 j).2.2.1 (h3' j).2.2.1).trans (le_of_eq (by ring))
  · exact (rms_sub (h3 j).2.2.2 (h3' j).2.2.2).trans (le_of_eq (by ring))

/-- Theorem 2(a), the deterministic part. If both matrices bind and Ver accepts a wrong total, then some party's
input has no second answerable challenge. -/
theorem balance_core (hP : P ∈ sets) (hM : Binds M P.u₁ P.s₁ P.e₁) (hM' : Binds M' P.u₂ P.s₂ P.e₂)
    {s : Close P} {c : Fin (s.n + 2) → R} (hc : ∀ i, P.Chal (c i)) (h : Accepts P M M' s c) (hne : s.V ≠ ∑ i, s.v i) :
    ∃ i, ∀ c', P.Chal c' → Answerable P M M' (s.I i) c' → c' = c i := by
  by_contra hn
  push Not at hn
  choose c' hc' a' ne using hn
  choose x ρ ε hs hx using fun i => two_answers hP hM (h.early i) (hc i) (hc' i) (h.late i) (a' i)
  obtain ⟨hN, hcard, -, hbig⟩ := N_prime P hP
  have : Finite (R ⧸ Ideal.span {P.g}) := Nat.finite_of_card_ne_zero (hcard ▸ hN.ne_zero)
  have := Fintype.ofFinite (R ⧸ Ideal.span {P.g})
  have := Fact.mk hN
  let e := (ZMod.ringEquivOfPrime (R ⧸ Ideal.span {P.g}) hN (by rw [← Nat.card_eq_fintype_card, hcard])).symm
  let ψ : R →+* ZMod P.N := e.toRingHom.comp P.φ
  have d0 : ∀ i, ψ (c i - c' i) ≠ 0 := fun i =>
    (map_ne_zero_iff e e.injective).2 (diff_invertible hP (hc i) (hc' i) (ne i).symm).1
  have G : ∀ i, Spec (c i - c' i) P.G := fun i => (hc i).spec.sub (hc' i).spec
  have e2 : ∀ i j, i < j → ψ (s.X i j) = ψ (x i (pos i j)) / ψ (c i - c' i) + ψ (x j (pos j i)) / ψ (c j - c' j) := by
    intro i j hij
    obtain ⟨S, Y, t, t1, t2, t3⟩ := h.pairs i j hij
    obtain ⟨u, u1, u2, u3⟩ := hx i (pos i j)
    obtain ⟨w, w1, w2, w3⟩ := hx j (pos j i)
    have k := hM' _ _ _
      ((one_sub (one_sub (one_mul' (G i) (one_mul' (G j) t1)) (one_mul' (G j) u1)) (one_mul' (G i) w1)).trans
        (le_of_eq (by rw [Params.u₂]; ring)))
      ((rms_sub (rms_sub (rms_smul (G i) (rms_smul (G j) t2)) (rms_smul (G j) u2)) (rms_smul (G i) w2)).trans
        (le_of_eq (by rw [Params.s₂]; ring)))
      ((rms_sub (rms_sub (rms_smul (G i) (rms_smul (G j) t3)) (rms_smul (G j) u3)) (rms_smul (G i) w3)).trans
        (le_of_eq (by rw [Params.e₂]; ring)))
      (by simp only [com_sub, com_smul, t, u, w]; module)
    have h4 := congrArg ψ k
    have := d0 i; have := d0 j
    generalize c i - c' i = di at *
    generalize c j - c' j = dj at *
    simp only [map_sub, map_mul, map_zero] at h4
    field_simp; linear_combination h4
  have tot : (s.V : ZMod P.N) = ∑ i, (s.v i : ZMod P.N) := by
    have := congrArg e h.total
    simp only [map_sum, map_intCast] at this
    rw [← this]
    refine (sum_congr rfl fun i _ => sum_congr rfl fun j hj => e2 i j (mem_filter.1 hj).2).trans ?_
    rw [EdgesGiveSums.pair_sum univ fun i j => ψ (x i (pos i j)) / ψ (c i - c' i)]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_div, sum_pos i fun p => ψ (x i p), ← map_sum, div_eq_iff (d0 i), mul_comm]
    simpa [ψ] using congrArg e (hs i)
  have h1 : (P.N : ℤ) ∣ s.V - ∑ i, s.v i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [tot, sub_self]
  have h2 : |∑ i, s.v i| ≤ (s.n + 2 : ℕ) * 2 ^ 51 :=
    (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_card_nsmul univ _ _ fun i _ => (h.early i).1)
  have h3 : ((s.n + 2 : ℕ) : ℤ) ≤ 16 := by exact_mod_cast h.size.trans (sets_check P hP).1.2.2.2.2.2.2.2.2.2.2
  have h4 : (2 : ℤ) ^ 65 < P.N := by exact_mod_cast lt_trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)) hbig
  refine hne (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h1 ?_))
  have h5 := abs_sub s.V (∑ i, s.v i)
  have h6 := h.range
  omega

/-- Theorem 2(a) against classical queries. 𝓒 is any set of challenges, and H_c is a uniform function from a set Q
of inputs to 𝓒. The adversary sees both matrices and makes q queries. -/
theorem balance (hP : P ∈ sets) (𝓒 : Finset R) [Nonempty 𝓒] (h𝓒 : ∀ c ∈ 𝓒, P.Chal c) {Q : Type} [Finite Q]
    (dec : Q → Σ n, Input P n) {q : ℕ}
    (A : Mat P.q₁ P.μ₁ P.l₁ → Mat P.q₂ P.μ₂ P.l₂ → Alg Q 𝓒 (Σ s : Close P, Fin (s.n + 2) → Q) q) :
    prob (fun w : (Mat P.q₁ P.μ₁ P.l₁ × Mat P.q₂ P.μ₂ P.l₂) × (Q → 𝓒) =>
      Wins P w.1.1 w.1.2 dec w.2 ((A w.1.1 w.1.2).run w.2))
    ≤ 2 / 2 ^ 149 + (q + P.K) / #𝓒 := by
  classical
  have := Fintype.ofFinite Q
  have fin : ∀ q : ℕ, q.Prime → Finite (Rq q) := fun q hq =>
    Nat.finite_of_card_ne_zero (by rw [card_Rq hq.ne_zero]; have := hq.pos; positivity)
  have := fin _ (q_prime P hP).1
  have := fin _ (q_prime P hP).2
  let mark := fun M M' (y : Q) (c : 𝓒) =>
    Answerable P M M' (dec y).2 c ∧ ∀ c' : 𝓒, Answerable P M M' (dec y).2 c' → c' = c
  let ins := fun o : Σ s : Close P, Fin (s.n + 2) → Q => if o.1.n + 2 ≤ P.K then univ.image o.2 else ∅
  obtain ⟨b1, b2⟩ := binds_sets hP
  refine (prob_mono (Q := fun w => (¬ Binds w.1.1 P.u₁ P.s₁ P.e₁ ∨ ¬ Binds w.1.2 P.u₂ P.s₂ P.e₂) ∨
    ∃ y ∈ ins ((A w.1.1 w.1.2).run w.2), mark w.1.1 w.1.2 y (w.2 y)) ?_).trans ((prob_or _ _).trans (add_le_add ?_ ?_))
  · rintro ⟨⟨M, M'⟩, H⟩ ⟨hd, ha, hne⟩
    by_cases h1 : Binds M P.u₁ P.s₁ P.e₁; swap; exact .inl (.inl h1)
    by_cases h2 : Binds M' P.u₂ P.s₂ P.e₂; swap; exact .inl (.inr h2)
    obtain ⟨i, hi⟩ := balance_core hP h1 h2 (fun i => h𝓒 _ (H _).2) ha hne
    refine .inr ⟨_, by simp only [ins, if_pos ha.size]; exact mem_image_of_mem _ (mem_univ i), ?_⟩
    simp only [mark]; rw [hd i]
    exact ⟨ha.late i, fun c' h => Subtype.ext (hi c' (h𝓒 _ c'.2) h)⟩
  · refine prob_fst (by positivity) fun _ => (prob_or _ _).trans ?_
    have e1 := prob_fst (P := fun w : Mat P.q₁ P.μ₁ P.l₁ × Mat P.q₂ P.μ₂ P.l₂ => ¬ Binds w.1 P.u₁ P.s₁ P.e₁)
      (by positivity) fun _ => b1
    have e2 := prob_snd (P := fun w : Mat P.q₁ P.μ₁ P.l₁ × Mat P.q₂ P.μ₂ P.l₂ => ¬ Binds w.2 P.u₂ P.s₂ P.e₂)
      (by positivity) fun _ => b2
    linarith
  · refine prob_snd (by positivity) fun w => ?_
    rw [← Fintype.card_coe]
    refine search (mark w.1 w.2) ins (fun y c c' h h' => (h.2 c' h'.1).symm) (K := P.K) (fun o => ?_) (A w.1 w.2)
    simp only [ins]; split_ifs with h
    · exact card_image_le.trans (by simpa using h)
    · simp
end OneMessageBalance
#print axioms OneMessageBalance.balance_core
#print axioms OneMessageBalance.balance
