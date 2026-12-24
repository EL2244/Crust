import LowerBounds.Seeds.Main
/-! # The price of the set-up: a scheme that meets the bound, and a control

Four parties, quorums of three, any number `m` of rounds, any finite field `K` in which 2 and 3 are not zero. Each
party draws a pad for each round. The set-up publishes the sum of the four pads, one value a round. The last party
subtracts it from its pad, so the shares sum to zero, and the seed is `x₁ + 2 x₂ + 3 x₃`. -/
noncomputable section
namespace LowerBounds.Seeds.Witness
open Finset LowerBounds.Entropy
open scoped Classical
set_option linter.unusedSectionVars false

/-- If shifts keep the distribution and `Y`, and move `σ` through all its values, then `σ` is uniform given `Y`. -/
theorem mass_of_shift {Ω T β : Type} [Fintype Ω] [Fintype T] {w : Ω → ℝ} (σ : Ω → T) (Y : Ω → β) (φ : T → Ω ≃ Ω)
    (hw : ∀ t ω, w (φ t ω) = w ω) (hY : ∀ t ω, Y (φ t ω) = Y ω) (hσ : ∀ ω, Function.Bijective fun t => σ (φ t ω))
    (a : T) (y : β) : Fintype.card T * mass w (fun ω => (σ ω, Y ω)) (a, y) = mass w Y y := by
  have h1 : ∀ t, mass w (fun ω => (σ ω, Y ω)) (a, y) = ∑ ω, if σ (φ t ω) = a ∧ Y ω = y then w ω else 0 := fun t => by
    rw [mass, sum_filter, ← Equiv.sum_comp (φ t)]
    simp only [Prod.mk.injEq, hw, hY]
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const, sum_congr rfl fun t _ => h1 t, sum_comm, mass, sum_filter]
  refine sum_congr rfl fun ω _ => ?_
  obtain ⟨t, ht⟩ := (hσ ω).2 a
  rw [sum_eq_single t (fun s _ hs => if_neg fun h => hs ((hσ ω).1 (h.1.trans ht.symm))) (by simp)]
  simp only at ht
  simp [ht]

theorem Hc_of_shift {Ω T β : Type} [Fintype Ω] [Fintype T] [Nonempty T] {w : Ω → ℝ} (hp : IsProb w) (σ : Ω → T)
    (Y : Ω → β) (φ : T → Ω ≃ Ω) (hw : ∀ t ω, w (φ t ω) = w ω) (hY : ∀ t ω, Y (φ t ω) = Y ω)
    (hσ : ∀ ω, Function.Bijective fun t => σ (φ t ω)) : Hc w σ Y = Real.log (Fintype.card T) := by
  rw [Hc, H, H, ← sum_sub_distrib, ← one_mul (Real.log _), ← hp.sum_one, sum_mul]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hp.nonneg ω).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have h := mass_of_shift σ Y φ hw hY hσ (σ ω) (Y ω)
    have p := pa_pos hp (fun ω => (σ ω, Y ω)) h0
    rw [show pa w Y ω = Fintype.card T * pa w (fun ω => (σ ω, Y ω)) ω from h.symm,
      Real.log_mul (by simp) p.ne']
    ring

variable (K : Type) [Field K] [Fintype K] (m : ℕ)

/-- The pads of the four parties, uniform. -/
abbrev Pads := Fin 4 → Fin m → K
variable {K m}
/-- The share of party `i` in round `v`. -/
def padShare (v : ℕ) (i : Fin 4) (ω : Pads K m) : K :=
  if h : v < m then ω i ⟨v, h⟩ - if i = 3 then ∑ j, ω j ⟨v, h⟩ else 0 else 0

/-- The scheme, with own randomness `own` and public data `pub`. Nothing is sent to single parties. -/
def padded {Own Pub : Type} (own : Fin 4 → Pads K m → Own) (pub : Pads K m → Pub) :
    Dealt (Pads K m) 4 Own Pub Unit K K where
  w _ := 1 / Fintype.card (Pads K m)
  hw := ⟨fun _ => by positivity, by simp⟩
  own := own
  pub := pub
  sent _ _ := ()
  share := padShare
  seed v ω := ∑ i : Fin 4, ((i : ℕ) : K) * padShare v i ω

theorem padShare_sum (v : ℕ) (ω : Pads K m) : ∑ i, padShare v i ω = 0 := by
  unfold padShare
  by_cases h : v < m <;> simp [h, Fin.sum_univ_four]

theorem padded_opens {Own Pub : Type} (own) (pub : Pads K m → Pub) : (padded (Own := Own) own pub).Opens m 3 := by
  intro v _ S hS ω ω' e
  have h : ∀ i ∈ S, padShare v i ω = padShare v i ω' := fun i hi => by
    simpa [only, hi, padded] using congrFun (Prod.mk.inj e).2 i
  obtain ⟨k, hk⟩ := card_eq_one.1 (show Sᶜ.card = 1 by rw [card_compl, hS]; rfl)
  have hS' : S = univ.erase k := by rw [← compl_compl S, hk]; simp [compl_singleton]
  have hk' : padShare v k ω = padShare v k ω' := by
    have a := add_sum_erase univ (fun i => padShare v i ω) (mem_univ k)
    have b := add_sum_erase univ (fun i => padShare v i ω') (mem_univ k)
    rw [padShare_sum, ← hS'] at a b
    rw [sum_congr rfl h] at a
    exact add_right_cancel (a.trans b.symm)
  change ∑ i : Fin 4, ((i : ℕ) : K) * padShare v i ω = ∑ i : Fin 4, ((i : ℕ) : K) * padShare v i ω'
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = k
  · rw [hi, hk']
  · rw [h i (by simp [hS', hi])]

theorem padded_hides (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {Own Pub : Type} (own) (g : (Fin m → K) → Pub) :
    (padded (Own := Own) own fun ω => g (∑ j, ω j)).Hides m 3 (Real.logb 2 (Fintype.card K)) := by
  intro v hv S hS
  obtain ⟨k, l, hkl, hc⟩ := card_eq_two.1 (show Sᶜ.card = 2 by rw [card_compl, hS]; rfl)
  have hk : k ∉ S := mem_compl.1 (by simp [hc])
  have hl : l ∉ S := mem_compl.1 (by simp [hc])
  let d : K → Pads K m := fun t => Pi.single k (Pi.single ⟨v, hv⟩ t) - Pi.single l (Pi.single ⟨v, hv⟩ t)
  have hsum : ∀ t (ω : Pads K m), ∑ j, (ω + d t) j = ∑ j, ω j := fun t ω => by simp [d, sum_add_distrib]
  have hsh : ∀ t ω u i, padShare u i (ω + d t) = padShare u i ω + if h : u < m then d t i ⟨u, h⟩ else 0 := by
    intro t ω u i
    unfold padShare
    split_ifs with h h'
    · rw [← Finset.sum_apply, hsum, Finset.sum_apply, Pi.add_apply, Pi.add_apply]; ring
    · simp
    · simp
  refine le_of_eq (congrArg (· / Real.log 2) (Hc_of_shift (padded own _).hw _ _ (fun t => Equiv.addRight (d t))
    (fun _ _ => rfl) (fun t ω => ?_) fun ω => ?_).symm)
  · simp only [Dealt.before, padded, Equiv.coe_addRight, hsum, Prod.mk.injEq, true_and]
    refine ⟨funext fun u => funext fun i => ?_, funext fun i => ?_⟩
    · have : (u : ℕ) ≠ v := u.2.ne
      rw [hsh]; split_ifs <;> simp [d, Pi.single_apply, ite_apply, this]
    · simp only [only]
      split_ifs with hi
      · have h1 : i ≠ k := fun e => hk (e ▸ hi)
        have h2 : i ≠ l := fun e => hl (e ▸ hi)
        simp [hsh, d, h1, h2]
      · rfl
  · have e : ∀ t, ∑ i : Fin 4, ((i : ℕ) : K) * padShare v i (ω + d t) =
        ∑ i : Fin 4, ((i : ℕ) : K) * padShare v i ω + (((k : ℕ) : K) - (l : ℕ)) * t := fun t => by
      simp only [hsh, dif_pos hv, mul_add, sum_add_distrib, d, Pi.sub_apply, mul_sub, sum_sub_distrib]
      simp [Pi.single_apply, ite_apply, sub_mul]
    have hne : ((k : ℕ) : K) - (l : ℕ) ≠ 0 := by
      fin_cases k <;> fin_cases l <;> simp at hkl <;> norm_num <;> assumption
    refine Finite.injective_iff_bijective.1 fun t t' h => mul_left_cancel₀ hne (add_left_cancel (a :=
      ∑ i : Fin 4, ((i : ℕ) : K) * padShare v i ω) ?_)
    rw [← e, ← e]; exact h

/-- **Witness, with equality.** With independent pads and their public sum all premises hold at
`lam = log₂ |K|`, and the set-up costs exactly `m (N - q) lam` bits. -/
theorem setup_witness (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    let X := padded (K := K) (m := m) (fun i ω => ω i) fun ω => ∑ j, ω j
    Independent X.w X.own ∧ X.Local m ∧ X.Opens m 3 ∧ X.Hides m 3 (Real.logb 2 (Fintype.card K)) ∧
    X.cost = m * Real.logb 2 (Fintype.card K) := by
  intro X
  have hI : Independent X.w X.own := by
    intro u
    have hc : (Fintype.card (Fin m → K) : ℝ) ≠ 0 := by simp
    have h : ∀ i, mass X.w (X.own i) (u i) = 1 / Fintype.card (Fin m → K) := fun i => by
      have := mass_of_shift (w := X.w) (X.own i) (fun _ => ()) (fun t => Equiv.addRight (Pi.single i t))
        (fun _ _ => rfl) (fun _ _ => rfl) (fun ω => by simpa [X, padded] using (Equiv.addLeft (ω i)).bijective) (u i) ()
      rw [eq_div_iff hc, mul_comm]
      refine Eq.trans ?_ (this.trans (by simp [mass, X.hw.sum_one]))
      unfold mass
      congr 2
      ext ω; simp
    rw [prod_congr rfl fun i _ => h i]
    simp [mass, X, padded, filter_eq']
  have hL : X.Local m := by
    intro v hv i ω ω' e
    simp only [X, padded, Dealt.before, Prod.mk.injEq] at e
    simp only [X, padded, padShare, dif_pos hv, ← Finset.sum_apply, e.1.1, e.2.1]
  have hH := padded_hides h2 h3 (fun i (ω : Pads K m) => ω i) id
  refine ⟨hI, hL, padded_opens _ _, hH, le_antisymm ?_ (by
    simpa using setup_price _ 4 _ _ _ _ _ X m 3 _ (by norm_num) (by norm_num) hI hL (padded_opens _ _) hH)⟩
  have := H_le_log_fintype X.hw X.pub
  have h0 : ∀ i, H X.w (X.sent i) = 0 := fun i => H_const X.hw ()
  rw [Dealt.cost, div_le_iff₀ (Real.log_pos one_lt_two), Real.logb, mul_assoc, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  simpa [h0] using this

/-- **Control.** If the parties' own randomness is correlated, as when each starts with its shares, the set-up
costs nothing. -/
theorem setup_control (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    let X := padded (K := K) (m := m) (fun i ω v => padShare v i ω) fun _ => ()
    X.Local m ∧ X.Opens m 3 ∧ X.Hides m 3 (Real.logb 2 (Fintype.card K)) ∧ X.cost = 0 := by
  intro X
  refine ⟨fun v _ i ω ω' e => congrFun (Prod.mk.inj (Prod.mk.inj e).1).1 v, padded_opens _ _,
    padded_hides h2 h3 _ fun _ => (), ?_⟩
  have h0 : ∀ i, H X.w (X.sent i) = 0 := fun i => H_const X.hw ()
  rw [Dealt.cost, show H X.w X.pub = 0 from H_const X.hw ()]
  simp [h0]

end LowerBounds.Seeds.Witness
