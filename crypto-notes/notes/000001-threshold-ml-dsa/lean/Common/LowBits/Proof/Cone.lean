import Common.LowBits.Proof.Chance
import Common.LowBits.Proof.ConeRay
/-! # Few independent samples leave no direction

A direction that survives all samples can be replaced by one that at most 255 rows determine. The other samples are
independent of these rows, and each of them cuts that direction with chance `p`. -/
noncomputable section
namespace Common.LowBits
open Classical Finset
open scoped BigOperators Matrix
variable {Ω Δ : Type}

/-- A parameter reads the samples in `I`, and each other sample must meet an unlikely event that the parameter names. -/
theorem chance_each_avoid (P : PMF Ω) (bad : Δ → Ω → Prop) {r : ℝ} (hr : 0 ≤ r) (h : ∀ δ, chance P (bad δ) ≤ r)
    (N : ℕ) (I : Finset (Fin N)) (F : (Fin N → Ω) → Δ) (hF : ∀ ω ω', (∀ i ∈ I, ω i = ω' i) → F ω = F ω') :
    chance (each N fun _ => P) (fun ω => ∀ i ∉ I, bad (F ω) (ω i)) ≤ r ^ (N - #I) := by
  induction N with
  | zero => simpa using chance_le_one _ _
  | succ N ih =>
    set J : Finset (Fin N) := {i | i.succ ∈ I} with hJ
    have hJN : #J ≤ N := by simpa using card_le_univ J
    have card : #I = #J + if 0 ∈ I then 1 else 0 := by
      have := Fin.card_filter_univ_succ' (fun i => i ∈ I)
      rw [filter_mem_eq_inter, univ_inter] at this
      rw [this, add_comm]
    have tail (a : Ω) : chance (each N fun _ => P) (fun w => ∀ i ∉ J, bad (F (Fin.cons a w)) (w i)) ≤ r ^ (N - #J) :=
      ih J (fun w => F (Fin.cons a w)) fun w w' e => hF _ _ fun i hi => by
        refine Fin.cases (fun _ => rfl) (fun i hi => ?_) i hi
        exact e i (by simpa [hJ] using hi)
    rw [each_succ]
    by_cases h0 : 0 ∈ I
    · rw [card, if_pos h0, Nat.add_sub_add_right]
      refine chance_bind_le fun a _ => ?_
      rw [chance_map]
      refine le_trans (chance_mono fun w _ hw => ?_) (tail a)
      exact fun i hi => hw (Fin.succ i) (by simpa [hJ] using hi)
    · obtain ⟨a₀, -⟩ := P.support_nonempty
      have same (a : Ω) (w : Fin N → Ω) : F (Fin.cons a w) = F (Fin.cons a₀ w) := hF _ _ fun i hi => by
        refine Fin.cases (fun hi => absurd hi h0) (fun _ _ => rfl) i hi
      rw [card, if_neg h0, add_zero, Nat.succ_sub hJN, pow_succ']
      have swap : (P.bind fun a => (each N fun _ => P).map (Fin.cons a : _ → Fin (N + 1) → Ω)) =
          (each N fun _ => P).bind fun w => P.map fun a => Fin.cons a w := PMF.bind_comm _ _ _
      rw [swap]
      have := chance_bind_affine (p := each N fun _ => P) (f := fun w => P.map fun a => (Fin.cons a w : Fin (N + 1) → Ω))
        (g := PMF.pure) (G := fun ω => ∀ i ∉ I, bad (F ω) (ω i))
        (G' := fun w => ∀ i ∉ J, bad (F (Fin.cons a₀ w)) (w i)) (c := r) (d := 0) fun w _ => by
        rw [chance_map, chance_pure, add_zero]
        split_ifs with hw
        · rw [mul_one]
          exact (chance_mono fun a _ ha => same a w ▸ ha 0 h0).trans (h (F (Fin.cons a₀ w)))
        · rw [mul_zero]
          exact (chance_eq_zero fun a _ ha => hw fun i hi => same a w ▸ ha i.succ (by simpa [hJ] using hi)).le
      rw [PMF.bind_pure, add_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_left (tail a₀) hr)

theorem coneBound : ConeBound := by
  intro Ω P N row up down p hp h
  have big : (1 : ℝ) ≤ (256 * N + 1) ^ 255 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  rcases lt_or_ge p 0 with p0 | p0
  · have : (1 : ℝ) ≤ (1 - p) ^ (N - 255) := one_le_pow₀ (by linarith)
    exact (chance_le_one _ _).trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_two big) this)
  let bad (δ : Fin 256 → ℝ) (ω : Ω) : Prop :=
    δ ≠ 0 ∧ ¬ ∃ j, (up ω j ∧ row ω j ⬝ᵥ δ < 0) ∨ (down ω j ∧ 0 < row ω j ⬝ᵥ δ)
  have hbad (δ : Fin 256 → ℝ) : chance P (bad δ) ≤ 1 - p := by
    by_cases z : δ = 0
    · exact (chance_eq_zero fun ω _ hω => hω.1 z).trans_le (by linarith)
    · refine (chance_mono fun ω _ hω => hω.2).trans ?_
      rw [chance_not]
      linarith [h δ z]
  let dir (x : Bool × (Fin 255 → Option (Fin N × Fin 256))) (ω : Fin N → Ω) : Fin 256 → ℝ :=
    (if x.1 then (1 : ℝ) else -1) • normalTo ((fun k => row (ω k.1) k.2) '' {k | ∃ i, x.2 i = some k})
  let read (x : Bool × (Fin 255 → Option (Fin N × Fin 256))) : Finset (Fin N) :=
    univ.biUnion fun i => (x.2 i).toFinset.image Prod.fst
  have one (x : Bool × (Fin 255 → Option (Fin N × Fin 256))) :
      chance (each N fun _ => P) (fun ω => ∀ n ∉ read x, bad (dir x ω) (ω n)) ≤ (1 - p) ^ (N - 255) := by
    have hc : #(read x) ≤ 255 := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 1 fun i _ => card_image_le.trans ?_).trans (by simp))
      cases x.2 i <;> simp
    refine (chance_each_avoid P bad (by linarith) hbad N (read x) (dir x) fun ω ω' e => ?_).trans
      (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega))
    refine congrArg (_ • normalTo ·) (Set.image_congr ?_)
    rintro k ⟨i, hi⟩
    rw [e k.1 (mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨k, by simp [hi], rfl⟩⟩)]
  refine (chance_mono (F := fun ω => ∃ x, ∀ n ∉ read x, bad (dir x ω) (ω n)) ?_).trans
    ((chance_exists_le _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ => one x).trans (le_of_eq ?_)))
  · rintro ω - ⟨δ, hδ, hω⟩
    obtain ⟨S, hS, hν, hc⟩ := exists_ray (fun k : Fin N × Fin 256 => row (ω k.1) k.2) (fun k => up (ω k.1) k.2)
      (fun k => down (ω k.1) k.2) ⟨δ, hδ, fun k hk => hω k.1 ⟨k.2, hk⟩⟩
    obtain ⟨f, hf⟩ := exists_table S hS
    have e : (S : Set (Fin N × Fin 256)) = {k | ∃ i, f i = some k} := Set.ext hf
    rw [e] at hν hc
    rcases hc with hc | hc
    · exact ⟨(true, f), fun n _ => ⟨by simpa [dir] using hν, fun ⟨j, hj⟩ => hc (n, j) (by simpa [dir] using hj)⟩⟩
    · exact ⟨(false, f), fun n _ => ⟨by simpa [dir] using hν, fun ⟨j, hj⟩ => hc (n, j) (by simpa [dir] using hj)⟩⟩
  · rw [card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_option,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat,
      mul_comm (N : ℝ)]
end Common.LowBits
