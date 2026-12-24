import ExactSeeds.Prep.Proof.GatesRound
/-! # Gates for the rounding, with the digits of the high bits as gates -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Gates
open Classical Finset Lines
open ExactSeeds.Prep.Gates
open scoped BigOperators

export ExactSeeds.Prep.Gates (World Gate Known Flat Skew Good Closed Builds Makes)

variable {W : World} {S T : Finset (Gate W)} {τ τ' : ℕ} {a b c : W.Ω → Bit}
/-- The signal is that of one gate of round `τ` or earlier. -/
def Single (S : Finset (Gate W)) (τ : ℕ) (a : W.Ω → Bit) : Prop := ∃ p ∈ S, p.round ≤ τ ∧ p.val = a
theorem Single.known (h : Single S τ a) : Known S τ a := let ⟨p, m, r, e⟩ := h; e ▸ .gate p m r
theorem Single.up (h : Single S τ a) (sub : S ⊆ T) (le : τ ≤ τ') : Single T τ' a := let ⟨p, m, r, e⟩ := h; ⟨p, sub m, r.trans le, e⟩
/-- One gate for a product and a summand. -/
theorem keep {d : W.Ω → Bit} (ha : Known S τ a) (hb : Known S τ b) (hc : Known S τ c) (e : ∀ ω, d ω = a ω * b ω + c ω) :
    Builds S (1, 2) (Single · (τ + 1) d) := by
  let p : Gate W := ⟨d, τ + 1, 2⟩
  refine ⟨insert p S, subset_insert .., ?_, fun k q hq => ?_, fun T s => ⟨p, s (mem_insert_self ..), le_rfl, rfl⟩⟩
  · by_cases h : p ∈ S
    · rw [insert_eq_of_mem h]
      exact le_add_of_nonneg_right zero_le
    · rw [cost, sum_insert h, add_comm]
      exact le_rfl
  · rcases mem_insert.1 hq with rfl | hq
    · refine ⟨τ, rfl, [(a, b), (c, fun _ => 1)], le_rfl, fun t ht => ?_, fun ω => by simpa using e ω⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      exacts [⟨ha.up (subset_insert ..), hb.up (subset_insert ..)⟩, ⟨hc.up (subset_insert ..), .one⟩]
    · exact (k q hq).lift fun _ h _ => mem_insert_of_mem h
theorem borrow_succ (x : Mid) (z : Bit) (i : ℕ) : x.borrow z (i + 1) = x.w1 z i * (1 + x.l i) := by
  have (a b : Bit) : a * (1 + b) = (b + a) * (1 + b) := by revert a b; decide
  exact this ..

/-- Steps 3 and 4. -/
theorem lastSteps {x : W.Ω → Mid} (h : Halfway S τ x) : Builds S (8, 13) fun T => Known T (τ + 2) (fun ω => (x ω).flag) ∧
    (∀ i < 4, Single T (τ + 7) fun ω => (x ω).w1 (x ω).z i) ∧ Flat T (τ + 7) fun ω => (x ω).pay (x ω).z := by
  have j : Makes S (τ + 1) (1, 1) fun ω => (x ω).j := h.σ.mul (h.H0.add h.β)
  have g : Makes S (τ + 1) (1, 2) fun ω => (x ω).H0 * (x ω).β + (x ω).t0 * (1 + (x ω).H0 + (x ω).β) :=
    (dot (univ : Finset Bool) (f := fun ω b => if b then (x ω).H0 else (x ω).t0)
      (g := fun ω b => if b then (x ω).β else 1 + (x ω).H0 + (x ω).β)
      (fun b _ => .cond (fun _ => h.H0) fun _ => h.t0) fun b _ => .cond (fun _ => h.β) fun _ => h.H0.one_add.add h.β).congr
      fun ω => by simp
  refine ((j.and g).bind fun T s ⟨j, g⟩ => ?_ :
    Builds S ((1, 1) + (1, 2) + ((1, 1) + ((1, 2) + ((1, 2) + ((1, 2) + ((1, 2) + (1, 1))))))) _)
  have g' : Known T (τ + 1) fun ω => (x ω).g := ((((h.H0.up s).mono (Nat.le_succ τ)).one_add.add g).add j).congr fun ω => by
    simp only [Mid.g, Mid.j]; ring
  refine (((h.eq.up s).mono (Nat.le_succ τ)).mul g').bind fun T₁ s₁ flag => ?_
  have l {U ρ} (sub : T₁ ⊆ U) (le : τ ≤ ρ) (i) (hi : i < 13) : Known U ρ fun ω => (x ω).l i :=
    ((h.l i hi).up (s.trans (s₁.trans sub))).mono le
  have next {U} (sub : T₁ ⊆ U) (i) (hi : i < 3) (w : Single U (τ + 3 + i) fun ω => (x ω).w1 (x ω).z i) :
      Builds U (1, 2) (Single · (τ + 3 + i + 1) fun ω => (x ω).w1 (x ω).z (i + 1)) :=
    keep w.known (l sub (by omega) i (by omega)).one_add (l sub (by omega) (i + 1) (by omega)) fun ω => by
      rw [← borrow_succ]; exact add_comm ..
  refine (keep (d := fun ω => (x ω).w1 (x ω).z 0) flag ((j.up s₁).mono (Nat.le_succ _)) (l Subset.rfl (by omega) 0 (by omega))
    fun ω => add_comm ..).bind fun T₂ s₂ w₀ => ?_
  refine (next s₂ 0 (by omega) w₀).bind fun T₃ s₃ w₁ => ?_
  refine (next (s₂.trans s₃) 1 (by omega) w₁).bind fun T₄ s₄ w₂ => ?_
  refine (next (s₂.trans (s₃.trans s₄)) 2 (by omega) w₂).bind fun T₅ s₅ w₃ => ?_
  have all : T₁ ⊆ T₅ := s₂.trans (s₃.trans (s₄.trans s₅))
  refine (w₃.known.mul (l all (by omega) 3 (by omega)).one_add).imp fun U t b => ?_
  refine ⟨flag.up (all.trans t), fun i hi => ?_,
    fun i => .cond (fun hi => l (all.trans t) (by omega) (4 + i) (by omega)) fun _ =>
      .cond (fun _ => b.congr fun ω => borrow_succ ..) fun _ => .cond (fun _ => ?_) fun _ => .zero⟩
  · interval_cases i
    exacts [w₀.up (s₃.trans (s₄.trans (s₅.trans t))) (by omega), w₁.up (s₄.trans (s₅.trans t)) (by omega),
      w₂.up (s₅.trans t) (by omega), w₃.up t (by omega)]
  · exact ((h.σ.up (s.trans (s₁.trans (all.trans t)))).mono (by omega)).add ((j.up (s₁.trans (all.trans t))).mono (by omega))

/-- The four steps of the rounding. -/
theorem rounding {k : ℕ} (h2 : 2 ≤ k) (h6 : k ≤ 6) {t : W.Ω → ℕ → Bit} (ht : Skew S τ t) : Builds S (40, 46) fun T =>
    Known T (τ + 39 + k) (fun ω => (firstSteps k (t ω)).flag) ∧
    (∀ i < 4, Single T (τ + 44 + k) fun ω => (firstSteps k (t ω)).w1 (firstSteps k (t ω)).z i) ∧
    Flat T (τ + 44 + k) fun ω => (firstSteps k (t ω)).pay (firstSteps k (t ω)).z :=
  ((firstTwo h2 h6 ht).bind fun _ _ h => lastSteps h).imp fun _ _ ⟨a, b, c⟩ =>
    ⟨a.mono (by omega), fun i hi => (b i hi).up Subset.rfl (by omega), c.mono (by omega)⟩
end ExactSeeds.SlotBatch.Prep.Gates
