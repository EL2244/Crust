import ExactSeeds.Proof.RunsClaimsLoop
/-! # What follows from the outcome of a run -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common Completes Loop
open LowerBounds.Exact (law fixedHash)

namespace Loop
theorem expected_eq (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (msg : Bytes) (p : Bytes → Closed (Option Sig)) :
    expected H a s msg p = (law (p (muOf H (.of a (image a.2 s)) msg))).map
      fun o => (o, {y | ∃ σ ∈ o, y = (msg, σ)}, {msg}) := by
  rw [expected, digest_fixedHash, pure_bind, law_map]
theorem mem_expected {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {msg : Bytes} {p : Bytes → Closed (Option Sig)} {o : Outcome}
    (h : o ∈ (expected H a s msg p).support) : o.1 ∈ (law (p (muOf H (.of a (image a.2 s)) msg))).support := by
  rw [expected_eq] at h
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact hx
/-- A gate lies in its range. -/
theorem gate_range {Γ : Profile} {named : Vec 6 ℤ} (h : ∀ p, 0 ≤ named p ∧ named p ≤ Γ.f * 1023) (m : Gate) (p) :
    0 ≤ ((m p).val : ℤ) + named p ∧ ((m p).val : ℤ) + named p ≤ (Γ.setting.B : ℕ) := by
  have := h p
  have := (m p).2
  simp only [Profile.setting, Online.Setting.B]
  push_cast
  omega
theorem join_range {k : Vec 3 ℤ} {f : Vec 2 ℤ} (hk : k ∈ (nonce 3).support) (hf : f ∈ (nonce 2).support) :
    ∀ i, -524287 ≤ join k f i ∧ join k f i ≤ 524288 :=
  (forall_parts (join k f) fun x => -524287 ≤ x ∧ x ≤ 524288).2
    ⟨by rw [keptOf_join]; exact nonce_range hk, by rw [freshOf_join]; exact nonce_range hf⟩
theorem joins_range {n : ℕ} {k : ℕ → Vec 3 ℤ} {f : ℕ → Vec 2 ℤ} (hk : k ∈ (many n (nonce 3) 0).support)
    (hf : f ∈ (many n (nonce 2) 0).support) :
    ∀ y ∈ (List.range n).map fun i => join (k i) (f i), ∀ i, -524287 ≤ y i ∧ y i ≤ 524288 := fun y hy => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  exact join_range (mem_many hk i (List.mem_range.1 hi)) (mem_many hf i (List.mem_range.1 hi))
theorem gates_range {Γ : Profile} {named : ℕ → Vec 6 ℤ} (h : ∀ g p, 0 ≤ named g p ∧ named g p ≤ Γ.f * 1023) (n : ℕ)
    (m : ℕ → Gate) : ∀ x ∈ (List.range n).map fun i p => ((m i p).val : ℤ) + named i p,
      ∀ p, 0 ≤ x p ∧ x p ≤ (Γ.setting.B : ℕ) := fun x hx => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact gate_range (h i) (m i)
theorem zero_mem_nonce (n : ℕ) : (0 : Vec n ℤ) ∈ (nonce n).support := by
  rw [PMF.mem_support_iff, nonce_apply, if_pos fun _ => by simp]
  simp
theorem join_zero : join 0 0 = 0 := join_parts 0
/-- The three draws of a batch, and then a program. -/
theorem law_draws {α : Type} (k g : ℕ) (p : (ℕ → Vec 3 ℤ) → (ℕ → Vec 2 ℤ) → (ℕ → Gate) → Closed α) :
    law (do let x ← several k (nonce 3) 0; let y ← several k (nonce 2) 0; let m ← several g (unif Gate) 0; p x y m) =
      (many k (nonce 3) 0).bind fun x => (many k (nonce 2) 0).bind fun y => (many g (unif Gate) 0).bind fun m =>
        law (p x y m) := by
  simp only [law_bind, many]
theorem carried_eq (H : Bytes → Out) (σ : Slots) (B : ℤ) (A : Mat) (s : Pair) (mu : Bytes) (named : Vec 6 ℤ) :
    law (carried (fixedHash H) σ B A s mu named) = (nonce 3).bind fun k => (nonce 2).bind fun f => (unif Gate).bind fun m =>
      (nonce 2).bind fun f' => law (honest (fixedHash H) σ B A s mu
        (join k (if LowClear H σ A s mu (join k f) then f else f')) fun p => (m p).val + named p) := by
  simp only [carried, law_sample_seq, challengeOf_fixed, pure_bind]
end Loop

theorem oneAttempt_of (h : Signs) : OneAttempt := fun H Γ ρ C cap a s x F hc => by
  rw [h H Γ ρ C cap a s x 1 1 F one_pos one_pos hc, expected_eq, expected_eq, law_draws]
  refine congrArg _ (ext_mean fun g => ?_)
  simp only [many_succ, many_zero, mean_bind, mean_map, mean_pure, List.range_one, List.map_singleton, Loop.cons, inTurn_one,
    law_sample_seq, mean_nonce_join]

theorem stockLoop_of (h : Signs) : StockLoop := fun H Γ ρ C cap a s x k g F hk hg hc => by
  rw [h H Γ ρ C cap a s x k g F hk (hk.trans_le hg) hc, expected_eq, expected_eq, law_draws, cappedPass_eq]
  refine congrArg _ (ext_mean fun φ => ?_)
  rw [← ahead_eq_loop, mean_bind]
  refine mean_congr _ fun kept hkept => ?_
  rw [mean_bind]
  refine mean_congr _ fun fresh hfresh => ?_
  rw [mean_bind, ← mean_const (many g (unif Gate) 0) (φ _)]
  refine mean_congr _ fun m _ => ?_
  rw [inTurn_first F.short.1 F.short.2 _ _ (joins_range hkept hfresh) (gates_range F.named g m) (by simpa using hg),
    law_pure, mean_pure]

theorem accepted_of (h : Signs) (h' : Carried) : Accepted := fun H Γ ρ C cap a s x k g o σ F e ho => by
  rcases ho with ⟨hk, hg, hc, ho⟩ | ⟨hk, hc, ho⟩
  · rw [h H Γ ρ C cap a s x k g F hk hg hc] at ho
    have ho := mem_expected ho
    simp only [law_draws, PMF.mem_support_bind_iff] at ho
    obtain ⟨kept, hkept, fresh, hfresh, m, -, ho⟩ := ho
    obtain ⟨o', a1, a2⟩ := inTurn_pass (H := H) (σ := Γ.σ) (A := a.2) (mu := muOf H (.of a (image a.2 s)) x.msg)
      F.short.1 F.short.2 _ _ (joins_range hkept hfresh) (gates_range F.named g m)
    rw [a1, law_pure, PMF.mem_support_pure_iff, e] at ho
    obtain ⟨y, -, hy⟩ := a2 σ ho.symm
    exact pass_accepted H a F.short.2 _ hy
  · rw [h' H Γ ρ C cap a s x F hk hc] at ho
    have ho := mem_expected ho
    simp only [carried_eq, PMF.mem_support_bind_iff] at ho
    obtain ⟨k, hk, f, hf, m, -, f', hf', ho⟩ := ho
    rw [honest_capped F.short.1 F.short.2 (join_range hk (by split_ifs; exacts [hf, hf'])) (gate_range (F.named 0) m),
      law_pure, PMF.mem_support_pure_iff, e] at ho
    exact pass_accepted H a F.short.2 _ (pass_of_capped ho.symm)

theorem canSign_of (h : Signs) : CanSign := fun H Γ ρ C cap a s x k g F hσ hk hg hc => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hg.ne'
  rw [h H Γ ρ C cap a s x _ _ F hk hg hc, expected_eq, law_draws, hσ, pos_iff_ne_zero, Ne,
    PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
  obtain ⟨kept, hkept⟩ := exists_many (zero_mem_nonce 3) k 0
  obtain ⟨fresh, hfresh⟩ := exists_many (zero_mem_nonce 2) k 0
  obtain ⟨m, hm⟩ := (many (g + 1) (unif Gate) 0).support_nonempty
  obtain ⟨σ, e⟩ := zero_signs_honest H a.2 F.short.1 F.short.2 (muOf H (.of a (image a.2 s)) x.msg) (gate_range (F.named 0) (m 0))
  refine ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨some σ, ?_, rfl⟩, Option.some_ne_none σ⟩
  simp only [PMF.mem_support_bind_iff]
  refine ⟨_, hkept, _, hfresh, m, hm, ?_⟩
  simp only [map_range_succ, Loop.cons, join_zero]
  rw [inTurn_head e, law_pure]
  exact (PMF.mem_support_pure_iff _ _).2 rfl
end ExactSeeds.Proof
