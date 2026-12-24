import LowerBounds.Rounds.Proof.OneOracleCoupleA
import LowerBounds.Rounds.Proof.OneOracleSigns
/-! # The bad events of the birthday coupling

The coupling of `Proof/OneOracleCoupleA` asks that the drawn messages be distinct, that no run read the digest input of
a drawn message other than its own, that no session was held on a target message, and that each target's stream
suffice. Each fails with small chance: the first by the collisions of uniform messages, the next two because a run that
does not depend on a uniform message names it with chance at most its calls over $2^{512}$, and the last because on a
fit table a fresh hash value runs out of its stream with chance at most $2^{-220}$. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl) (D : ℕ)

/-- The messages that the set-up's digest inputs name. -/
def setupReads (Bk : Input ℓ → Answer nb) (ω : Ω) (H : Str 64 → W1 → Str 48) : List (Str 64) :=
  ((S.setup ω).tr (merge Bk H)).map fun e => tailMsg e.1.1

/-- The messages that the digest inputs read by the list and the session of a request on `M` at `μ` name. -/
def reqReads (F : Finset (Fin n)) (Bk : Input ℓ → Answer nb) (ω : Ω) (H : Str 64 → W1 → Str 48) (M μ : Str 64) :
    List (Str 64) :=
  let s := (S.setup ω).run (merge Bk H)
  let O := merge (plant Bk s.1.1 (fun _ : Unit => M) (fun _ => μ)) H
  ((S.rawList T D F (S.view F s.1) M μ).tr O).map (fun e => tailMsg e.1.1) ++
    ((S.session M (fun _ _ => True) s.1.2 D).tr O).map fun e => tailMsg e.1.1

/-- The event on the drawn messages alone. -/
def BadMs (F : Finset (Fin n)) (Bk : Input ℓ → Answer nb) (ω : Ω) (H : Str 64 → W1 → Str 48) {m m' : ℕ}
    (ν Ms : Fin m ⊕ Fin m' → Str 64) : Prop :=
  ¬Injective Ms ∨ (∃ k, Ms k ∈ S.setupReads Bk ω H) ∨
    (∃ i k, k ≠ .inl i ∧ Ms k ∈ S.reqReads T D F Bk ω H (Ms (.inl i)) (ν (.inl i))) ∨
    ∃ u, Ms (.inr u) ∈ ((S.setup ω).run (merge Bk H)).2

/-- The events of the family that only the drawn messages can spoil. -/
def BadFam (F : Finset (Fin n)) (r : Fam ℓ nb) (ω : Ω) (H : Str 64 → W1 → Str 48) {m m' : ℕ}
    (ν : Fin m ⊕ Fin m' → Str 64) : Prop :=
  ¬(Injective (r.2 ∘ ν) ∧ S.setupClear r ω H (r.2 ∘ ν) ∧ S.runsClear T D F r ω H ν ∧
    ∀ u, r.2 (ν (.inr u)) ∉ (S.famSetup r ω H).2)

variable {X₀ T D}

theorem setupReads_length {f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (Bk : Input ℓ → Answer nb) (ω : Ω)
    (H : Str 64 → W1 → Str 48) : ((S.setupReads Bk ω H).length : ℝ) ≤ Q := by
  rw [setupReads, List.length_map]; exact_mod_cast (hB.1 ω _).1

theorem held_length {f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (Bk : Input ℓ → Answer nb) (ω : Ω)
    (H : Str 64 → W1 → Str 48) : (((S.setup ω).run (merge Bk H)).2.length : ℝ) ≤ Q := by
  exact_mod_cast (hB.1 ω _).2

theorem reqReads_length {f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (F : Finset (Fin n)) (hF : F ∈ S.sets f)
    (Bk : Input ℓ → Answer nb) (ω : Ω) (H : Str 64 → W1 → Str 48) (M μ : Str 64) :
    ((S.reqReads T D F Bk ω H M μ).length : ℝ) ≤ q + Q := by
  simp only [reqReads, List.length_append, List.length_map]
  push_cast
  refine add_le_add ?_ ?_
  · rw [rawList_tr, List.length_map]
    exact Nat.cast_le.2 ((hB.2 _ M _).2 F hF).1
  · exact_mod_cast (hB.2 _ M _).1

theorem ind_exists_fin {ι : Type} [Fintype ι] (P : ι → Prop) : ind (∃ i, P i) ≤ ∑ i, ind (P i) := by
  have := ind_exists_le (Finset.univ : Finset ι) P
  simpa using this

theorem ind_or4 {A B C E : Prop} : ind (A ∨ B ∨ C ∨ E) ≤ ind A + ind B + ind C + ind E := by
  by_cases hA : A
  · rw [ind_pos (Or.inl hA), ind_pos hA]; linarith [ind_nonneg (p := B), ind_nonneg (p := C), ind_nonneg (p := E)]
  by_cases hB : B
  · rw [ind_pos (Or.inr (Or.inl hB)), ind_pos hB]; linarith [ind_nonneg (p := A), ind_nonneg (p := C), ind_nonneg (p := E)]
  by_cases hC : C
  · rw [ind_pos (Or.inr (Or.inr (Or.inl hC))), ind_pos hC]
    linarith [ind_nonneg (p := A), ind_nonneg (p := B), ind_nonneg (p := E)]
  by_cases hE : E
  · rw [ind_pos (Or.inr (Or.inr (Or.inr hE))), ind_pos hE]
    linarith [ind_nonneg (p := A), ind_nonneg (p := B), ind_nonneg (p := C)]
  rw [ind_neg (by tauto)]
  linarith [ind_nonneg (p := A), ind_nonneg (p := B), ind_nonneg (p := C), ind_nonneg (p := E)]

theorem card_msgs : (Fintype.card (Str 64) : ℝ) = 2 ^ 512 := by
  rw [card_str64, Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]

/-- **Uniform messages.** -/
theorem badMs_le {f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (F : Finset (Fin n)) (hF : F ∈ S.sets f)
    (Bk : Input ℓ → Answer nb) (ω : Ω)
    (H : Str 64 → W1 → Str 48) {m m' : ℕ} (ν : Fin m ⊕ Fin m' → Str 64) :
    avg (fun Ms : Fin m ⊕ Fin m' → Str 64 => ind (S.BadMs T D F Bk ω H ν Ms)) ≤
      ((m + m') ^ 2 + (m + m') * Q + m * (m + m') * (q + Q) + m' * Q) / 2 ^ 512 := by
  have hN := card_msgs
  have c1 : avg (fun Ms : Fin m ⊕ Fin m' → Str 64 => ind (¬Injective Ms)) ≤ ((m : ℝ) + m') ^ 2 / 2 ^ 512 := by
    have := collide_le (M := Str 64) (ι := Fin m ⊕ Fin m')
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, hN] at this
    rw [sq]; exact this
  have c2 : ∀ k, avg (fun Ms : Fin m ⊕ Fin m' → Str 64 => ind (Ms k ∈ S.setupReads Bk ω H)) ≤ Q / 2 ^ 512 := fun k => by
    rw [← hN]
    exact drawn_mem_le k (fun _ => S.setupReads Bk ω H) (fun _ => S.setupReads_length hB Bk ω H) fun _ _ => rfl
  have c3 : ∀ i k, avg (fun Ms : Fin m ⊕ Fin m' → Str 64 =>
      ind (k ≠ .inl i ∧ Ms k ∈ S.reqReads T D F Bk ω H (Ms (.inl i)) (ν (.inl i)))) ≤ (q + Q) / 2 ^ 512 := by
    intro i k
    by_cases hk : k = .inl i
    · calc avg (fun Ms : Fin m ⊕ Fin m' → Str 64 =>
            ind (k ≠ .inl i ∧ Ms k ∈ S.reqReads T D F Bk ω H (Ms (.inl i)) (ν (.inl i))))
          = avg (fun _ : Fin m ⊕ Fin m' → Str 64 => (0 : ℝ)) := congrArg avg (funext fun Ms => ind_neg fun h => h.1 hk)
        _ = 0 := avg_const _
        _ ≤ _ := div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
    · simp only [ne_eq, hk, not_false_eq_true, true_and]
      rw [← hN]
      refine drawn_mem_le k (fun Ms => S.reqReads T D F Bk ω H (Ms (.inl i)) (ν (.inl i)))
        (fun _ => S.reqReads_length hB F hF Bk ω H _ _) fun Ms a => ?_
      simp only [update_of_ne (Ne.symm hk)]
  have c4 : ∀ u, avg (fun Ms : Fin m ⊕ Fin m' → Str 64 => ind (Ms (.inr u) ∈ ((S.setup ω).run (merge Bk H)).2)) ≤
      Q / 2 ^ 512 := fun u => by
    rw [← hN]
    exact drawn_mem_le (Sum.inr u : Fin m ⊕ Fin m') (fun _ => ((S.setup ω).run (merge Bk H)).2)
      (fun _ => S.held_length hB Bk ω H) fun _ _ => rfl
  calc avg (fun Ms : Fin m ⊕ Fin m' → Str 64 => ind (S.BadMs T D F Bk ω H ν Ms))
      ≤ avg fun Ms : Fin m ⊕ Fin m' → Str 64 => ind (¬Injective Ms) + ∑ k, ind (Ms k ∈ S.setupReads Bk ω H) +
          ∑ i, ∑ k, ind (k ≠ .inl i ∧ Ms k ∈ S.reqReads T D F Bk ω H (Ms (.inl i)) (ν (.inl i))) +
          ∑ u, ind (Ms (.inr u) ∈ ((S.setup ω).run (merge Bk H)).2) := by
        refine avg_mono fun Ms => ind_or4.trans ?_
        refine add_le_add (add_le_add (add_le_add le_rfl (ind_exists_fin _)) ?_) (ind_exists_fin _)
        refine (ind_exists_fin _).trans (sum_le_sum fun i _ => ?_)
        simpa only [exists_and_left] using ind_exists_fin fun k => k ≠ .inl i ∧ Ms k ∈ S.reqReads T D F Bk ω H (Ms (.inl i)) (ν (.inl i))
    _ = avg (fun Ms : Fin m ⊕ Fin m' → Str 64 => ind (¬Injective Ms)) +
          ∑ k, avg (fun Ms : Fin m ⊕ Fin m' → Str 64 => ind (Ms k ∈ S.setupReads Bk ω H)) +
          ∑ i, ∑ k, avg (fun Ms : Fin m ⊕ Fin m' → Str 64 =>
            ind (k ≠ .inl i ∧ Ms k ∈ S.reqReads T D F Bk ω H (Ms (.inl i)) (ν (.inl i)))) +
          ∑ u, avg (fun Ms : Fin m ⊕ Fin m' → Str 64 => ind (Ms (.inr u) ∈ ((S.setup ω).run (merge Bk H)).2)) := by
        simp only [avg_add, avg_sum]
    _ ≤ ((m : ℝ) + m') ^ 2 / 2 ^ 512 + ∑ _k : Fin m ⊕ Fin m', (Q : ℝ) / 2 ^ 512 +
          ∑ _i : Fin m, ∑ _k : Fin m ⊕ Fin m', ((q : ℝ) + Q) / 2 ^ 512 + ∑ _u : Fin m', (Q : ℝ) / 2 ^ 512 := by
        exact add_le_add (add_le_add (add_le_add c1 (sum_le_sum fun k _ => c2 k))
          (sum_le_sum fun i _ => sum_le_sum fun k _ => c3 i k)) (sum_le_sum fun u _ => c4 u)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring


theorem badMs_of_badFam (F : Finset (Fin n)) (r : Fam ℓ nb) (ω : Ω) (H : Str 64 → W1 → Str 48) {m m' : ℕ}
    (ν : Fin m ⊕ Fin m' → Str 64) (h : S.BadFam T D F r ω H ν) : S.BadMs T D F r.1 ω H ν (r.2 ∘ ν) := by
  unfold BadFam at h
  unfold BadMs
  by_contra hn
  simp only [not_or, not_exists, not_and, not_not] at hn
  obtain ⟨h1, h2, h3, h4⟩ := hn
  refine h ⟨h1, ?_, ?_, fun u => h4 u⟩
  · intro x hx k hk
    refine h2 k ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    refine List.mem_map.2 ⟨e, he, ?_⟩
    rw [hk, tailMsg_dInB]
  · intro i k hk
    refine ⟨fun e he hek => h3 i k hk ?_, fun e he hek => h3 i k hk ?_⟩
    · exact List.mem_append_left _ (List.mem_map.2 ⟨e, he, by rw [hek, tailMsg_dInB]; rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨e, he, by rw [hek, tailMsg_dInB]; rfl⟩)

/-- **Drawn digests and messages.** -/
theorem badFam_le {f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (F : Finset (Fin n)) (hF : F ∈ S.sets f)
    (Bk : Input ℓ → Answer nb)
    (ω : Ω) (H : Str 64 → W1 → Str 48) (m m' : ℕ) :
    avg (fun ν : Fin m ⊕ Fin m' → Str 64 => avg fun Fm : Str 64 → Str 64 => ind (S.BadFam T D F (Bk, Fm) ω H ν)) ≤
      (2 * (m + m') ^ 2 + (m + m') * Q + m * (m + m') * (q + Q) + m' * Q) / 2 ^ 512 := by
  have hb := S.badMs_le hB F hF Bk ω H (m := m) (m' := m')
  set c : ℝ := ((m + m') ^ 2 + (m + m') * Q + m * (m + m') * (q + Q) + m' * Q) / 2 ^ 512 with hc
  have c0 : 0 ≤ c := by positivity
  have each : ∀ ν : Fin m ⊕ Fin m' → Str 64,
      avg (fun Fm : Str 64 → Str 64 => ind (S.BadFam T D F (Bk, Fm) ω H ν)) ≤ ind (¬Injective ν) + c := by
    intro ν
    have le1 : avg (fun Fm : Str 64 → Str 64 => ind (S.BadFam T D F (Bk, Fm) ω H ν)) ≤
        avg fun Fm : Str 64 → Str 64 => ind (S.BadMs T D F Bk ω H ν (Fm ∘ ν)) :=
      avg_mono fun Fm => ind_mono (S.badMs_of_badFam F (Bk, Fm) ω H ν)
    by_cases hν : Injective ν
    · rw [ind_neg (not_not.2 hν), zero_add]
      refine le1.trans (le_of_eq_of_le (avg_named ν hν fun Ms => ind (S.BadMs T D F Bk ω H ν Ms)) (hb ν))
    · rw [ind_pos hν]
      have : avg (fun Fm : Str 64 → Str 64 => ind (S.BadFam T D F (Bk, Fm) ω H ν)) ≤ 1 :=
        avg_le fun _ => ind_le_one
      linarith
  have hcol : avg (fun ν : Fin m ⊕ Fin m' → Str 64 => ind (¬Injective ν)) ≤ ((m : ℝ) + m') ^ 2 / 2 ^ 512 := by
    have := collide_le (M := Str 64) (ι := Fin m ⊕ Fin m')
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, card_msgs] at this
    rw [sq]; exact this
  calc _ ≤ avg (fun ν : Fin m ⊕ Fin m' → Str 64 => ind (¬Injective ν) + c) := avg_mono each
    _ = avg (fun ν : Fin m ⊕ Fin m' → Str 64 => ind (¬Injective ν)) + c := by rw [avg_add, avg_const]
    _ ≤ ((m : ℝ) + m') ^ 2 / 2 ^ 512 + c := by linarith
    _ = _ := by rw [hc]; ring

end Signer
end LowerBounds.Rounds
