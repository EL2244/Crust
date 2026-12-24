import ExactSeeds.Proof.LinesFillNonce
import ExactSeeds.Proof.LinesFillKey
/-! # Witnesses and controls for the distributions of nonces, digits and keys -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset ExactSeeds.Lines ExactSeeds.Proof
open Common hiding shown
open scoped BigOperators ENNReal

theorem mem_interval (lo : ℤ) (w : ℕ) (v : Fin (w + 1)) : lo + v.val ∈ (interval lo w).support :=
  (PMF.mem_support_map_iff _ _ _).2 ⟨v, by simp, rfl⟩

theorem passes_of_mem {α β : Type} [Fintype α] [Nonempty α] {test : α → Prop} {val : α → β} {y : β} (a₀ : α) (h₀ : test a₀)
    (h : y ∈ ((given (unif α) test).map val).support) : ∃ a, test a ∧ val a = y := by
  obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨a, given_passes (event_ne_zero_iff.2 ⟨a₀, h₀, by simp⟩) ha, e⟩

/-- At the constant of the fold, a place of the nonce is kept with a chance between 0.8758 and 0.8759. -/
theorem nonce_kept_chance : (0.8758 : ℝ) < ((unif Fq).toOuterMeasure {s | window 8191 s ≠ 0}).toReal ∧
    ((unif Fq).toOuterMeasure {s | window 8191 s ≠ 0}).toReal < 0.8759 := by
  rw [(nonceLaw 8191 le_rfl (by norm_num)).1]
  norm_num [ENNReal.toReal_div, q]

/-- Control: places whose top is zero must be dropped. Given a top of zero the coefficient is not uniform on the range of the
nonce. -/
theorem window_zero_not_whole :
    (given (unif Fq) (window 8191 · = 0)).map (nonceOf 8191) ≠ interval (-524287) 1048575 := fun h => by
  obtain ⟨s, hs, e⟩ := passes_of_mem (0 : Fq) (by simp [window]) (h ▸ mem_interval (-524287) 1048575 0)
  have := ZMod.val_lt s
  have hq : q = 8380417 := rfl
  simp only [window, nonceOf, Fin.val_zero] at hs e
  omega

/-- Control: if all places are kept, the coefficient is not independent of the top that opens. -/
theorem all_kept_not_independent : (unif Fq).map (fun s => (window 8191 s, nonceOf 8191 s)) ≠ (do
    let s ← unif Fq
    let y ← interval (-524287) 1048575
    pure (window 8191 s, y)) := fun h => by
  have m : ((0 : ℕ), (-524287 : ℤ)) ∈ ((unif Fq).map fun s => (window 8191 s, nonceOf 8191 s)).support := by
    rw [h]
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨0, by simp, (PMF.mem_support_bind_iff _ _ _).2
      ⟨_, mem_interval (-524287) 1048575 0, (PMF.mem_support_pure_iff _ _).2 ?_⟩⟩
    simp [window]
  obtain ⟨s, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  have := ZMod.val_lt s
  have hq : q = 8380417 := rfl
  simp only [window, nonceOf, Prod.mk.injEq] at e
  omega

/-- Control: with a constant under 8191 the last window is not whole. -/
theorem small_constant_not_whole :
    (given (unif Fq) (window 8190 · = 7)).map (nonceOf 8190) ≠ interval (-524287) 1048575 := fun h => by
  obtain ⟨s, hs, e⟩ := passes_of_mem ((7340032 : ℕ) : Fq) (by unfold window; rw [ZMod.val_cast_of_lt (by norm_num [q])]; norm_num)
    (h ▸ mem_interval (-524287) 1048575 ⟨1048575, by norm_num⟩)
  have := ZMod.val_lt s
  have hq : q = 8380417 := rfl
  simp only [window, nonceOf] at hs e
  omega

/-- Control: lines whose top four digits are zero must be dropped. Given such a top, six low digits are not uniform. -/
theorem dropped_digit_not_uniform : (given (unif Fp) fun s => shown 6 (s.val + 3) = none).map
    (fun s => (s.val + 3) % 2 ^ 6) ≠ (unif (Fin (2 ^ 6))).map Fin.val := fun h => by
  have m : 0 ∈ ((unif (Fin (2 ^ 6))).map Fin.val).support := (PMF.mem_support_map_iff _ _ _).2 ⟨0, by simp, rfl⟩
  obtain ⟨s, hs, e⟩ := passes_of_mem (0 : Fp) (by simp [shown]) (h ▸ m)
  unfold shown at hs
  split_ifs at hs with h0
  omega

theorem mem_boxInt (n : ℕ) (lo : ℤ) (w : ℕ) (v : Fin (w + 1)) : (fun _ => lo + v.val) ∈ (boxInt n lo w).support :=
  (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => v, by simp, rfl⟩

theorem mem_key (v : Fin (8 + 1)) : ((fun _ => -4 + v.val, fun _ => -4 + v.val) : Pair) ∈ Stock.key.support :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨_, mem_boxInt 5 _ _ v, (PMF.mem_support_bind_iff _ _ _).2
    ⟨_, mem_boxInt 6 _ _ v, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩

theorem length_marked {β : Type} {n : ℕ} (K : Fin n → Prop) (v : Fin n → β) : (marked K v).length = #{i | K i} := by
  induction n with
  | zero => simp [marked]
  | succ n ih => rw [marked_succ, card_succ]; split_ifs <;> simp [ih]

theorem first_of_keyOf (K : Fin (2815 + 1) → Prop) (v : Fin (2815 + 1) → ℤ) {key : Pair} (h : keyOf (marked K v) = some key) :
    key.1 0 = v 0 := by
  unfold keyOf at h
  split_ifs at h with l
  obtain rfl := Option.some.inj h
  rw [marked_succ] at l ⊢
  split_ifs at l ⊢ with k
  · rfl
  · rw [length_marked] at l
    have := (card_filter_le _ _).trans' l
    simp at this

/-- Control: if one coefficient opens modulo `q` with no hidden line, the key is not independent of what opens, under any
distribution `ρ` of the opened values. -/
theorem unmasked_key_not_independent (ρ : PMF (Fq × (Fin (2815 + 1) → Option ℕ))) :
    (do let τ ← unif (Fin (2815 + 1) → Fin 3 × Fin 3)
        let ξ' ← unif (Fin (2815 + 1) → Fp)
        let r (i : Fin (2815 + 1)) := shown 0 (((coefficient (τ i) : Fp) + 4 - ξ' i).val + 3)
        pure ((coefficient (τ 0) : Fq), r, keyOf (keptList (r · ≠ none) (fun i => coefficient (τ i)) id))) ≠ (do
      let x ← ρ
      let key ← Stock.key
      pure (x.1, x.2, if 2816 ≤ #{i | x.2 i ≠ none} then some key else none)) := fun h => by
  have m := (congrArg PMF.support h).subset ((PMF.mem_support_bind_iff _ _ _).2 ⟨fun _ => 0, by simp,
    (PMF.mem_support_bind_iff _ _ _).2 ⟨fun _ => -100, by simp, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩)
  obtain ⟨x, hx, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨key, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  have e := congrArg (·.2.1) ((PMF.mem_support_pure_iff _ _).1 m)
  have full : 2816 ≤ #{i | x.2 i ≠ none} := by
    have e' : ∀ i ∈ univ, x.2 i ≠ none := fun i _ => by
      have := congrFun e i
      dsimp only at this
      rw [← this]
      decide
    rw [filter_true_of_mem e']
    simp
  have first : ∀ v : Fin (8 + 1), x.1 = ((-4 + v.val : ℤ) : Fq) := fun v => by
    have m := (congrArg PMF.support h).symm.subset ((PMF.mem_support_bind_iff _ _ _).2 ⟨x, hx,
      (PMF.mem_support_bind_iff _ _ _).2 ⟨_, mem_key v, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩)
    obtain ⟨τ, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    obtain ⟨ξ', -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    have e := (PMF.mem_support_pure_iff _ _).1 m
    simp only [if_pos full, keptList_eq, id, Prod.mk.injEq] at e
    rw [e.1, ← first_of_keyOf _ _ e.2.2.symm]
  exact absurd ((first 0).symm.trans (first 1)) (by decide)
end ExactSeeds.Witness
