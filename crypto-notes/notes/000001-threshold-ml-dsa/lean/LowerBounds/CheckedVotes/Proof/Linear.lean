import LowerBounds.CheckedVotes.Proof.Chance
/-! # Proof of Lemma 2

The two hashed values differ by λ_i (c - c'), which is not zero because λ_i is a unit. So either the two openings
differ or the hash collides on two different inputs. -/
noncomputable section
namespace LowerBounds.CheckedVotes
open Classical Finset Common

variable {N : ℕ} {Pub X V Sd Rg M : Type} [Ring Rg] [AddCommGroup M] [Module Rg M]

/-- Two vote vectors that differ only at party i give hashed values that differ by λ_i times the difference of the
contributions. -/
theorem input_sub (L : Linear N Pub X V Sd Rg M) (pb : Pub) (x : X) (Q : Finset (Fin N)) (i : Fin N)
    (v v' : Fin N → V) (hi : i ∈ Q) (h : ∀ j, j ≠ i → v j = v' j) :
    L.input pb x Q v - L.input pb x Q v' = L.weight pb x Q i • (L.cont pb i x (v i) - L.cont pb i x (v' i)) := by
  unfold Linear.input
  rw [add_sub_add_right_eq_sub, ← sum_sub_distrib,
    sum_eq_single i (fun j _ hj => by rw [h j hj, sub_self]) (fun h' => absurd hi h'), smul_sub]

/-- Lemma 2. -/
theorem linear : ClaimLinear := by
  intro N Pub X V Sd Rg M _ _ _ L pb x Q i v v' hi h hu hc
  have hne : L.input pb x Q v ≠ L.input pb x Q v' := by
    intro heq
    have hd := input_sub L pb x Q i v v' hi h
    rw [heq, sub_self] at hd
    obtain ⟨u, hu'⟩ := hu
    have h0 := congrArg (fun z => ((u⁻¹ : Rgˣ) : Rg) • z) hd
    simp only [smul_zero, ← hu', smul_smul, Units.inv_mul, one_smul] at h0
    exact hc (sub_eq_zero.1 h0.symm)
  by_cases ho : L.opening pb x Q v = L.opening pb x Q v'
  · exact Or.inr ⟨hne, ho⟩
  · exact Or.inl ho

/-- Lemma 2, as chances. -/
theorem linear_chance : ClaimLinearChance := by
  intro N T Pub X V Sd Rg M _ _ _ L i D hD
  refine prob_le_add D _ _ _ fun e he hb => ?_
  obtain ⟨pb, x, Q, v, v'⟩ := e
  obtain ⟨hi, -, h, hchk, hu⟩ := hD _ he
  obtain ⟨h1, h2, hc⟩ := hb
  rcases linear N Pub X V Sd Rg M L pb x Q i v v' hi h hu hc with ho | hcol
  · left
    refine ⟨fun j hj => ?_, fun j hj => ?_, ho⟩
    · by_cases hji : j = i
      · subst hji; exact h1
      · exact hchk j hj hji
    · by_cases hji : j = i
      · subst hji; exact h2
      · rw [← h j hji]; exact hchk j hj hji
  · exact Or.inr hcol

theorem linear_factors : ClaimLinearFactors := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

omit [Ring Rg] [AddCommGroup M] [Module Rg M]
theorem run_bind {Q R α β : Type} (g : Q → R) (p : Prog Q (fun _ => R) α) (f : α → Prog Q (fun _ => R) β) :
    (runLog g (p.bind f)).map Prod.fst = ((runLog g p).map Prod.fst).bind fun a => (runLog g (f a)).map Prod.fst := by
  induction p with
  | ret a => simp [Prog.bind, runLog, PMF.pure_map]
  | draw q k ih => simp only [Prog.bind, runLog, PMF.map_bind, ih, PMF.bind_bind]
  | ask x k ih =>
    simp only [Prog.bind, runLog, PMF.map_comp]
    exact ih (g x)
theorem run_askAll (g : Fin N × X → V) (x : X) (l : List (Fin N)) (w : Fin N → V) :
    (runLog g (askAll x l w)).map Prod.fst = PMF.pure fun j => if j ∈ l then g (j, x) else w j := by
  induction l generalizing w with
  | nil => simp [askAll, runLog, PMF.pure_map]
  | cons a l ih =>
    simp only [askAll, runLog, PMF.map_comp]
    refine (ih _).trans ?_
    congr 1; funext j
    by_cases h1 : j ∈ l
    · simp [h1]
    · by_cases h2 : j = a
      · subst h2; simp [h1]
      · simp [h1, h2]
theorem calls_askAll {β : Type} (x : X) (l : List (Fin N)) (w : Fin N → V) (f : (Fin N → V) → β) (m : ℕ) (h : l.length ≤ m) :
    ((askAll x l w).bind fun w => .ret (f w)).Calls (fun _ => true) m := by
  induction l generalizing w m with
  | nil => trivial
  | cons a l ih =>
    simp only [List.length_cons] at h
    refine ⟨by simp; omega, fun v => ih _ _ (by simp; omega)⟩
theorem calls_bind {Q R α β : Type} (p : Prog Q (fun _ => R) α) (f : α → Prog Q (fun _ => R) β) (n k : ℕ)
    (hp : p.Calls (fun _ => true) n) (hf : ∀ a m, k ≤ m → (f a).Calls (fun _ => true) m) :
    (p.bind f).Calls (fun _ => true) (n + k) := by
  induction p generalizing n with
  | ret a => exact hf a _ (by omega)
  | draw q c ih => exact fun b => ih b n (hp b)
  | ask x c ih =>
    obtain ⟨h1, h2⟩ := hp
    simp at h1
    refine ⟨by simp; omega, fun r => ?_⟩
    have := ih r _ (h2 r)
    simp only [Bool.toNat_true] at this ⊢
    rwa [show n + k - 1 = n - 1 + k by omega]

/-- Lemma 2 against a breaker. -/
theorem join : ClaimJoin := by
  intro N T Ω Pub X V Sd Rg M _ _ _ L μ pub vote i Q B hP hi hQ hu S D
  have run : ∀ ω, (runLog (S.honest ω) (joinProg i Q B (pub ω))).map Prod.fst =
      (runLog (S.honest ω) (B (pub ω))).map fun r =>
        let w := fun j => if j ∈ (Q.erase i).toList then S.honest ω (j, r.1.1) else r.1.2.1
        (pub ω, r.1.1, Q, Function.update w i r.1.2.1, Function.update w i r.1.2.2) := fun ω => by
    rw [joinProg, run_bind, PMF.bind_map, PMF.map]
    congr 1; funext r
    simp only [Function.comp_apply]
    rw [run_bind, run_askAll, PMF.pure_bind]
    simp only [runLog, PMF.pure_map]
  refine ⟨le_of_eq_of_le (congrArg prob ?_) (linear_chance N T Pub X V Sd Rg M L i D fun e he => ?_), fun pb n h =>
    calls_bind _ _ n _ h fun r m hm => calls_askAll _ _ _ _ m ?_, fun pb x v => ?_⟩
  · simp only [D, run, PMF.map_bind, PMF.map_comp]
    congr 1; funext ω; congr 1; funext r
    simp [Linear.PinBreak, Pins.Break, Linear.pins, Linear.scheme]
  · obtain ⟨ω, -, he⟩ := (PMF.mem_support_bind_iff _ _ _).1 he
    rw [run] at he
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 he
    refine ⟨hi, hQ, fun j hj => by simp [hj], fun j hjQ hj => ?_, hu _ _⟩
    rw [Function.update_of_ne hj]
    simp only [Finset.mem_toList, mem_erase, ne_eq, hj, not_false_eq_true, hjQ, and_self, if_true]
    exact hP ω j _
  · rwa [Finset.length_toList, card_erase_of_mem hi, hQ]
  · simp only [S, Linear.scheme, Linear.opening, Linear.input]
    rw [Finset.sum_coe_sort Q fun j => L.weight pb x Q j • L.cont pb j x (v j)]

end LowerBounds.CheckedVotes
