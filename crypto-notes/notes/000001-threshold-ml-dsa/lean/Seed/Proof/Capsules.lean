import Seed.Proof.CapsulesRandom
import Seed.Proof.CapsulesUnique
/-! # Tested seeds and tails stay hidden with real capsules -/
noncomputable section
namespace Seed.Setup
open Classical Finset Common Hide Caps
open scoped ENNReal
variable {F S U V P K Y Sd Cn EK DK C : Type} [Field F] {p : Setup F S U V P} (kem : Kem Sd Cn EK DK C K)
variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y]
  [Nonempty Y] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]

/-- Secrecy with real capsules. It needs no bound on mac. -/
theorem rHidden_of {N : ℕ} {ε : ℝ} (h : ∀ s, 0 ∉ p.committee s ∧ (p.committee s).card ≤ N) :
    p.RHidden K Y kem N ε := by
  intro _ 𝒜 n m hn hm
  have h0 := fun s => (h s).1
  have e : ∀ real, rPlay (kem := kem) Safe real 𝒜 (fun b _ _ => b = true) =
      (Tree.prob (rrep kem real) 𝒜 fun b _ _ => b = true).toReal := fun real =>
    (Tree.chance_eq (rStep Safe) ({}, fun _ => none) (fun r σ x => rReply (kem := kem) real r σ x) 𝒜 _).trans
      (congrArg ENNReal.toReal (Tree.prob_comp apart
        (fun r xs x => rReply (kem := kem) real r (rafter (x :: xs)) x) 𝒜 fun b _ _ => b = true).symm)
  rw [e, e]
  refine (Tree.close_of_maps (follows_R kem h0 true) (follows_R kem h0 false) 𝒜 fun b _ => b = true).trans ?_
  let E (c : S × F × F) (zt : Om p K Y Sd Cn) (xs : List (p.RCall K C)) : Prop :=
    (NoFail p kem zt.2 ∧ First kem c zt xs) ∨ dec kem zt.2 (p.party c.1 c.2.1) (cap p kem zt.2 c.1 c.2.1 c.2.2).1 ≠
      (cap p kem zt.2 c.1 c.2.1 c.2.2).2
  have b := (Tree.prob_mono (idealR kem) 𝒜 (E := fun _ zt xs => ¬ GoodR kem true zt xs)
    (E' := fun _ zt xs => ((∃ x ys, x :: ys <:+ xs ∧ GuessR kem zt ys x) ∨
      ¬ NoHead (lift kem zt.2 zt.1) (trs kem zt.2 xs)) ∨ ∃ c ∈ insides p, E c zt xs) fun _ zt xs hz => by
      by_cases hf : NoFail p kem zt.2
      · by_cases he : NoEarlyB (lift kem zt.2 zt.1) (trs kem zt.2 xs)
        · exact .inl (.inr fun a => hz ⟨hf, he, fun _ => a⟩)
        · rcases early_split kem h0 zt xs he with a | ⟨c, hc, a⟩
          · exact .inl (.inl a)
          · exact .inr ⟨c, mem_filter.2 ⟨mem_univ _, hc⟩, .inl ⟨hf, a⟩⟩
      · simp only [NoFail, not_forall] at hf
        obtain ⟨s, j, k, hi, a⟩ := hf
        exact .inr ⟨(s, j, k), mem_filter.2 ⟨mem_univ _, hi⟩, .inr a⟩).trans
    ((Tree.prob_or_le _ 𝒜 _ _).trans (add_le_add ((Tree.prob_or_le _ 𝒜 _ _).trans
      (add_le_add (guess_le kem 𝒜 n hn) (head_leR kem h0 𝒜 m hm)))
      ((Tree.prob_exists_le _ 𝒜 (insides p) fun c _ zt xs => E c zt xs).trans (sum_le_sum fun c hc =>
        (Tree.prob_or_le _ 𝒜 _ _).trans (add_le_add (first_le kem h0 (mem_filter.1 hc).2 𝒜)
          (fail_le kem _ 𝒜 c).le)))))
  have k0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have k1 : (Fintype.card p.Head : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have t0 : (n : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ ≠ ⊤ := by finiteness
  have t1 : (m : ℝ≥0∞) * (Fintype.card p.Head : ℝ≥0∞)⁻¹ ≠ ⊤ := by finiteness
  have t2 : ∀ c, raised kem c true 𝒜 + ENNReal.ofReal kem.fails ≠ ⊤ := fun c =>
    ENNReal.add_ne_top.2 ⟨Tree.prob_ne_top _ _ _, ENNReal.ofReal_ne_top⟩
  have t3 := ENNReal.sum_ne_top.2 fun c (_ : c ∈ insides p) => t2 c
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨t0, t1⟩, t3⟩) b).trans ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨t0, t1⟩) t3, ENNReal.toReal_add t0 t1,
    ENNReal.toReal_sum fun c _ => t2 c]
  refine add_le_add (le_of_eq (by simp [div_eq_mul_inv])) (sum_le_sum fun c hc => ?_)
  have t4 : ((n : ℝ≥0∞) + 2 * Fintype.card S * N ^ 2) * (Fintype.card K : ℝ≥0∞)⁻¹ ≠ ⊤ := by finiteness
  have r := ENNReal.toReal_mono t4 (random_le kem c h0 (fun s => (h s).2) (mem_filter.1 hc).2 𝒜 n hn)
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)] at r
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.1 (t2 c)).1 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by unfold Kem.fails share; positivity), cca_eq, cca_eq]
  have a := le_abs_self ((raised kem c true 𝒜).toReal - (raised kem c false 𝒜).toReal)
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ← div_eq_mul_inv] at r
  linarith

theorem rHidden (N : ℕ) (ε : ℝ) : p.RHidden K Y kem N ε := fun h =>
  rHidden_of kem (fun s => ⟨(h.2.1 s).1, (h.2.1 s).2.1⟩) h
theorem rClaim : p.RClaim K Y kem := ⟨fun N ε => ⟨rUnique kem N ε, rHidden kem N ε⟩, rComplete kem⟩
end Seed.Setup
