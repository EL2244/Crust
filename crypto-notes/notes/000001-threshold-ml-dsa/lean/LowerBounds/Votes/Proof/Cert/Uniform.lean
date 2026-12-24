import LowerBounds.Votes.Proof.Cert.Light
/-! The verifier on a uniform string. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

variable {Ω Party S X Pub O Y : Type} [Fintype Ω] [Fintype X] [Fintype O] [Fintype Y] {m : ℕ}
variable (W : World Ω Party S X Pub m)

omit [Fintype X] in
theorem hit_fibre {θ : ℝ} {K : Finset Ω} {a : Fin m} {v : X} {ms : List (Fin m × X)} {ω : Ω}
    (hω : ω ∈ (W.cellM K ms).filter fun ω => W.x a ω = v) :
    ((W.cellM K ms).filter fun ω => W.x a ω = v).filter
        (fun ω' => W.clo θ (W.addSt K (W.own a) ω') ω' = W.clo θ (W.addSt K (W.own a) ω) ω) =
      W.cellM (W.clo θ (W.addSt K (W.own a) ω) ω) ms := by
  simp only [World.cellM, mem_filter] at hω
  ext ω'
  simp only [World.cellM, mem_filter]
  constructor
  · rintro ⟨⟨⟨hK', hms'⟩, -⟩, heq⟩
    refine ⟨?_, hms'⟩
    rw [← heq]
    exact W.mem_clo (by simp [World.addSt, hK'])
  · rintro ⟨hin, hms'⟩
    have hsub : W.clo θ (W.addSt K (W.own a) ω) ω ⊆ W.addSt K (W.own a) ω := W.clo_subset _ _
    have hin' := hsub hin
    have hin2 := hin'
    simp only [World.addSt, mem_filter] at hin'
    refine ⟨⟨⟨hin'.1, hms'⟩, ?_⟩, ?_⟩
    · rw [W.own_det a ω' ω hin'.2]; exact hω.2
    · rw [W.addSt_cell hin2]; exact W.clo_cell hin

theorem partB {θ : ℝ} (hθ : 0 ≤ θ) {Q : ℕ} (hQ : Q * θ < 1) (p : Fin m → Y) (F : Pt m X O → Y) {β : Type} :
    ∀ (A : Alg (Pt m X O) Y β) (d : ℕ), A.Bound d →
    ∀ (K : Finset Ω) (ms : List (Fin m × X)) (r : ℕ), W.Closed θ K → ms.length + d ≤ Q →
    ∑ ω ∈ W.cellM K ms, W.w ω * (if r ≤ W.lc θ ω (A.asked (gOf W ω p F)) K then 1 else 0) ≤
      (d.choose r : ℝ) * (θ / (1 - Q * θ)) ^ r * W.mass (W.cellM K ms) := by
  have hpos : 0 < 1 - (Q:ℝ) * θ := by linarith
  have hθ' : 0 ≤ θ / (1 - Q * θ) := div_nonneg hθ hpos.le
  intro A
  induction A with
  | ret b =>
    intro d _ K ms r _ _
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [World.mass]
    · have h0 : ∀ ω, ¬ r ≤ W.lc θ ω ((Alg.ret b : Alg (Pt m X O) Y β).asked (gOf W ω p F)) K := by
        intro ω; simp [World.lc]; omega
      simp only [h0, if_false, mul_zero, sum_const_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hθ' _)) (W.mass_nonneg _)
  | ask pt k ih =>
    intro d hd K ms r hK hlen
    obtain ⟨d', rfl, hk⟩ := Alg.bound_ask.1 hd
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [World.mass]
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hmono : ∀ t : ℕ, (d'.choose t : ℝ) ≤ ((d' + 1).choose t : ℝ) := fun t => by
      exact_mod_cast Nat.choose_le_choose t (Nat.le_succ d')
    rcases pt with ⟨a, v⟩ | o
    · by_cases hdet : W.Det K a
      · rcases (W.cellM K ms).eq_empty_or_nonempty with hce | ⟨ω0, hω0⟩
        · rw [hce]; simp [World.mass]
        have hω0K : ω0 ∈ K := (W.mem_cellM.1 hω0).1
        have hans : ∀ ω ∈ W.cellM K ms, gOf W ω p F (.inl (a, v)) = gOf W ω0 p F (.inl (a, v)) := by
          intro ω hω
          simp only [gOf, hdet ω (W.mem_cellM.1 hω).1 ω0 hω0K]
        have hsum : ∑ ω ∈ W.cellM K ms, W.w ω *
              (if r' + 1 ≤ W.lc θ ω ((Alg.ask (.inl (a, v)) k).asked (gOf W ω p F)) K then 1 else 0) =
            ∑ ω ∈ W.cellM K ms, W.w ω *
              (if r' + 1 ≤ W.lc θ ω ((k (gOf W ω0 p F (.inl (a, v)))).asked (gOf W ω p F)) K then 1 else 0) := by
          apply sum_congr rfl
          intro ω hω
          simp only [Alg.asked_ask, World.lc, if_pos hdet, hans ω hω]
        rw [hsum]
        refine (ih _ d' (hk _) K ms (r' + 1) hK (by omega)).trans ?_
        have := W.mass_nonneg (W.cellM K ms)
        gcongr; omega
      ·
        rw [← sum_filter_add_sum_filter_not (W.cellM K ms) (fun ω => W.x a ω = v)]
        have hmissset : (W.cellM K ms).filter (fun ω => ¬ W.x a ω = v) = W.cellM K ((a, v) :: ms) := by
          ext ω; simp only [World.cellM, mem_filter, List.mem_cons, forall_eq_or_imp]; tauto
        have hmiss : ∑ ω ∈ (W.cellM K ms).filter (fun ω => ¬ W.x a ω = v), W.w ω *
              (if r' + 1 ≤ W.lc θ ω ((Alg.ask (.inl (a, v)) k).asked (gOf W ω p F)) K then 1 else 0) ≤
            (d'.choose (r' + 1) : ℝ) * (θ / (1 - Q * θ)) ^ (r' + 1) * W.mass (W.cellM K ms) := by
          rw [hmissset]
          have hs : ∑ ω ∈ W.cellM K ((a, v) :: ms), W.w ω *
                (if r' + 1 ≤ W.lc θ ω ((Alg.ask (.inl (a, v)) k).asked (gOf W ω p F)) K then 1 else 0) =
              ∑ ω ∈ W.cellM K ((a, v) :: ms), W.w ω *
                (if r' + 1 ≤ W.lc θ ω ((k (F (.inl (a, v)))).asked (gOf W ω p F)) K then 1 else 0) := by
            apply sum_congr rfl
            intro ω hω
            have hxv : W.x a ω ≠ v := by
              exact (W.mem_cellM.1 hω).2 (a, v) (List.mem_cons_self ..)
            simp only [Alg.asked_ask, World.lc, if_neg hdet, gOf, if_neg hxv]
          rw [hs]
          refine (ih _ d' (hk _) K ((a, v) :: ms) (r' + 1) hK (by simp; omega)).trans ?_
          have := W.mass_nonneg (W.cellM K ms)
          gcongr
          exact W.mass_mono (fun ω hω => by
            rw [W.mem_cellM] at hω ⊢
            exact ⟨hω.1, fun q hq => hω.2 q (List.mem_cons_of_mem _ hq)⟩)
        have hhit : ∑ ω ∈ (W.cellM K ms).filter (fun ω => W.x a ω = v), W.w ω *
              (if r' + 1 ≤ W.lc θ ω ((Alg.ask (.inl (a, v)) k).asked (gOf W ω p F)) K then 1 else 0) ≤
            (d'.choose r' : ℝ) * (θ / (1 - Q * θ)) ^ r' *
              W.mass ((W.cellM K ms).filter (fun ω => W.x a ω = v)) := by
          unfold World.mass; rw [mul_sum]
          apply sum_le_of_fibres _ (fun ω => W.clo θ (W.addSt K (W.own a) ω) ω)
          intro ω hω
          rw [hit_fibre W hω]
          have hcl : W.Closed θ (W.clo θ (W.addSt K (W.own a) ω) ω) := W.clo_closed _ _
          have hs : ∑ ω' ∈ W.cellM (W.clo θ (W.addSt K (W.own a) ω) ω) ms, W.w ω' *
                (if r' + 1 ≤ W.lc θ ω' ((Alg.ask (.inl (a, v)) k).asked (gOf W ω' p F)) K then 1 else 0) =
              ∑ ω' ∈ W.cellM (W.clo θ (W.addSt K (W.own a) ω) ω) ms, W.w ω' *
                (if r' ≤ W.lc θ ω' ((k (p a)).asked (gOf W ω' p F)) (W.clo θ (W.addSt K (W.own a) ω) ω)
                  then 1 else 0) := by
            apply sum_congr rfl
            intro ω' hω'
            have hmem := hω'
            rw [← hit_fibre W hω] at hmem
            simp only [mem_filter] at hmem
            simp only [Alg.asked_ask, World.lc, if_neg hdet, gOf, if_pos hmem.1.2, hmem.2,
              Nat.add_le_add_iff_right]
          rw [hs]
          refine (ih _ d' (hk _) _ ms r' hcl (by omega)).trans (le_of_eq ?_)
          unfold World.mass; rw [mul_sum]
        have hstep := W.light_step hθ hQ hK hdet v ms (by omega)
        have hm := W.mass_nonneg (W.cellM K ms)
        have hc : ((d' + 1).choose (r' + 1) : ℝ) = d'.choose r' + d'.choose (r' + 1) := by
          rw [Nat.choose_succ_succ]; push_cast; ring
        rw [hc]
        calc _ ≤ (d'.choose r' : ℝ) * (θ / (1 - Q * θ)) ^ r' *
                W.mass ((W.cellM K ms).filter (fun ω => W.x a ω = v)) +
              (d'.choose (r' + 1) : ℝ) * (θ / (1 - Q * θ)) ^ (r' + 1) * W.mass (W.cellM K ms) :=
              add_le_add hhit hmiss
          _ ≤ (d'.choose r' : ℝ) * (θ / (1 - Q * θ)) ^ r' * (θ / (1 - Q * θ) * W.mass (W.cellM K ms)) +
              (d'.choose (r' + 1) : ℝ) * (θ / (1 - Q * θ)) ^ (r' + 1) * W.mass (W.cellM K ms) := by
              gcongr
          _ = _ := by ring
    · have hs : ∑ ω ∈ W.cellM K ms, W.w ω *
            (if r' + 1 ≤ W.lc θ ω ((Alg.ask (.inr o) k).asked (gOf W ω p F)) K then 1 else 0) =
          ∑ ω ∈ W.cellM K ms, W.w ω *
            (if r' + 1 ≤ W.lc θ ω ((k (F (.inr o))).asked (gOf W ω p F)) K then 1 else 0) := by
        apply sum_congr rfl; intro ω _; simp only [Alg.asked_ask, World.lc, gOf]
      rw [hs]
      refine (ih _ d' (hk _) K ms (r' + 1) hK (by omega)).trans ?_
      have := W.mass_nonneg (W.cellM K ms)
      gcongr; omega

end
end LowerBounds.Votes.Cert
