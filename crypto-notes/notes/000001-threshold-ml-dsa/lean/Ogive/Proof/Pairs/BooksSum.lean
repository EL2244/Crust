import Ogive.Proof.Pairs.BooksSumPeak
/-! # Books for two pairs: the total of the tariff -/
noncomputable section
namespace Ogive.Pairs.Sym.Ledger
open Classical Finset Function Common
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {A : Mat} {s : Pair} {g : Table slots Γ} {ℓ : Trace slots Γ} {h h' : Hd slots Γ}

/-- The place and whether the key is the true one. -/
def cls : Hd slots Γ → Fin 4 × Bool | .under _ _ l δ _ => (l, decide (δ = 0)) | _ => (0, false)
theorem at_inj {k k' : Key} {x x' : Under} (e : x.at (slots := slots) (Γ := Γ) k = x'.at k') : x = x' := by
  cases x <;> cases x' <;> cases e <;> rfl
theorem under_eq (c : Sound ℓ) {pid pid' S S' l l' δ δ' x} (p : Proper ℓ g (.under pid S l δ x)) (p' : Proper ℓ g (.under pid' S' l' δ' x))
    (e : cls (.under pid S l δ x : Hd slots Γ) = cls (.under pid' S' l' δ' x)) : Hd.under pid S l δ x = .under pid' S' l' δ' x := by
  obtain ⟨rfl, rfl⟩ := home_eq c p.2.1 p'.2.1
  obtain ⟨rfl, e'⟩ : l = l' ∧ decide (δ = 0) = decide (δ' = 0) := Prod.mk.inj e
  have e : δ = 0 ↔ δ' = 0 := decide_eq_decide.1 e'
  obtain rfl : δ = δ' := by
    by_cases z : δ = 0
    · rw [z, e.1 z]
    · exact took_eq c (p.2.2.resolve_left z) (p'.2.2.resolve_left fun k => z (e.2 k))
  rfl
theorem near_eq (c : Sound ℓ) {z : Ora slots Γ} (p : Proper ℓ g h) (p' : Proper ℓ g h') (n : Near z h) (n' : Near z h') (e : cls h = cls h') : h = h' := by
  rcases h with _ | _ | _ | _ | _ | ⟨pid, S, x⟩ | ⟨pid, S, l, δ, x⟩ | _ | ⟨pid, S, d, κ, k⟩ | ⟨pid, S, d, _ | ⟨x, k⟩ | _⟩ | ⟨pid, S, d, x | _, k⟩ | _ |
    ⟨pid, S, d, x | _, k, q, y⟩ <;> first | exact n.elim | skip
  all_goals
    rcases h' with _ | _ | _ | _ | _ | ⟨pid', S', x'⟩ | ⟨pid', S', l', δ', x'⟩ | _ | ⟨pid', S', d', κ', k'⟩ | ⟨pid', S', d', _ | ⟨x', k'⟩ | _⟩ |
      ⟨pid', S', d', x' | _, k'⟩ | _ | ⟨pid', S', d', x' | _, k', q', y'⟩ <;> first | exact n'.elim | skip
  all_goals
    first | obtain ⟨_, rfl⟩ := n | obtain ⟨_, _, _, rfl⟩ := n
    obtain ⟨_, n'⟩ := n'
    first | replace n' := Sum.inl.inj (Sum.inr.inj n') | (obtain ⟨_, _, n'⟩ := n'; replace n' := Sum.inl.inj (Sum.inr.inj n'))
  all_goals first
    | (obtain rfl := at_inj n'; exact under_eq c p p' e)
    | (exfalso; cases x; all_goals (cases n'; done))
    | (exfalso; cases x'; all_goals (cases n'; done))
    | (exfalso; cases n'; done)
    | skip
  · injection n' with _ e₁ _ e₂; subst e₁ e₂; obtain rfl := seat_eq c p p'; rfl
  · injection n' with _ e₁ e₂; subst e₁ e₂; obtain ⟨rfl, rfl⟩ := home_eq c p.1 p'.1; obtain rfl := known_eq c p.2 p'.2; rfl
  · injection n' with e₁; subst e₁; obtain ⟨rfl, rfl⟩ := home_eq c p.1 p'.1; rfl
  · injection n' with e₁; subst e₁; obtain ⟨rfl, rfl⟩ := link_eq c p.2.1 p'.2.1; obtain ⟨rfl, rfl⟩ := home_eq c p.1 p'.1; rfl
  · injection n' with e₁; subst e₁; obtain ⟨rfl, rfl⟩ := link_eq c p.2.1 p'.2.1; obtain ⟨rfl, rfl⟩ := home_eq c p.1 p'.1; rfl
  · injection n' with e₁ _ e₂ e₃; subst e₁ e₃; obtain ⟨rfl, rfl⟩ := link_eq c p.2.1 p'.2.1; obtain ⟨rfl, rfl⟩ := home_eq c p.1 p'.1
    obtain rfl := seated_inj (seated c (home_seat c p.1)) e₂; rfl
theorem salted_eq (c : Sound ℓ) {z : Ora slots Γ} (p : Proper ℓ g h) (p' : Proper ℓ g h') (n : Salted z h) (n' : Salted z h') : h = h' := by
  cases h <;> first | exact n.elim | skip
  cases h' <;> first | exact n'.elim | skip
  obtain ⟨_, rfl⟩ := n; obtain ⟨_, n'⟩ := n'
  replace n' := Sum.inl.inj (Sum.inr.inj n')
  injection n' with e₁ e₂ e₃ e₄; subst e₁ e₂ e₃
  obtain rfl := seat_eq c p.2.1 p'.2.1
  obtain rfl := seated_inj (seated c p.2.1) e₄; rfl
theorem twin_eq (c : Sound ℓ) {d : Hd slots Γ} (p : Proper ℓ g h) (p' : Proper ℓ g h') (n : Twin d h) (n' : Twin d h') (e : cls h = cls h') : h = h' := by
  cases d <;> first | exact n.elim | skip
  cases h <;> first | exact n.elim | skip
  cases h' <;> first | exact n'.elim | skip
  cases n; cases n'; exact under_eq c p p' e
theorem sum_ite_le {l : List (Hd slots Γ)} (n : l.Nodup) (P : Hd slots Γ → Prop) {K : Type} [Fintype K] (κ : Hd slots Γ → K)
    (k : ∀ b ∈ l, ∀ b' ∈ l, P b → P b' → κ b = κ b' → b = b') (p : ℝ≥0∞) : (l.map fun b => if P b then p else 0).sum ≤ Fintype.card K * p := by
  simpa using Terms.sum_le_inj (ε := 0) (f := fun b => if P b then p else 0) n P κ k (fun _ _ m => (if_pos m).le) fun _ _ m => (if_neg m).le
theorem eight : (Fintype.card (Fin 4 × Bool) : ℝ≥0∞) = 8 := by simp
theorem sum_ask (c : Sound ℓ) {l : List (Hd slots Γ)} (n : l.Nodup) (p : ∀ h ∈ l, Proper ℓ g h) (z : Ora slots Γ) :
    (l.map ((tariff A s).ask z)).sum ≤ 8 * (1 / 2 ^ 256) + 1 / 2 ^ 384 + l.length * (1 / 2 ^ 512) := by
  show (l.map fun h => _ + _ + _).sum ≤ _
  rw [List.sum_map_add, List.sum_map_add]
  refine add_le_add (add_le_add ?_ ?_) (Terms.sum_le_length fun _ _ => le_rfl)
  · exact (sum_ite_le n (Near z) cls (fun b m b' m' x y => near_eq c (p b m) (p b' m') x y) (1 / 2 ^ 256)).trans_eq (by rw [eight])
  · exact (sum_ite_le n (Salted z) (fun _ => ()) (fun b m b' m' x y _ => salted_eq c (p b m) (p b' m') x y) (1 / 2 ^ 384)).trans_eq
      (by rw [Fintype.card_unit, Nat.cast_one, one_mul])
theorem sum_pair (c : Sound ℓ) {l : List (Hd slots Γ)} (n : l.Nodup) (p : ∀ h ∈ l, Proper ℓ g h) (d : Hd slots Γ) :
    (l.map ((tariff A s).pair d)).sum ≤ 8 * (1 / 2 ^ 256) + l.length * (1 / 2 ^ 512) := by
  show (l.map fun h => _ + _).sum ≤ _
  rw [List.sum_map_add]
  refine add_le_add ?_ (Terms.sum_le_length fun _ _ => le_rfl)
  exact (sum_ite_le n (Twin d) cls (fun b m b' m' x y => twin_eq c (p b m) (p b' m') x y) (1 / 2 ^ 256)).trans_eq (by rw [eight])
theorem sums_le (a b t n : ℕ) (κ σ ε : ℝ≥0∞) :
    a * (8 * κ + σ + b * (2 * ε)) + b * (8 * κ + b * (2 * ε)) + t * κ + 2 * ε * (((a + b + n : ℕ) : ℝ≥0∞) ^ 2 / 2) ≤
      7 * ((a + b + n + t : ℕ) : ℝ≥0∞) ^ 2 * ε + (a + b + n + t : ℕ) * σ + 8 * (a + b + n + t : ℕ) * κ := by
  have e (x : ℝ≥0∞) : 2 * ε * (x / 2) = x * ε := by
    rw [mul_comm 2 ε, mul_assoc, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_comm]
  have h₁ : ((2 * a * b + 2 * b * b + (a + b + n) ^ 2 : ℕ) : ℝ≥0∞) ≤ (7 * (a + b + n + t) ^ 2 : ℕ) := Nat.cast_le.2 (by nlinarith [Nat.zero_le (a * b), Nat.zero_le (a * n), Nat.zero_le (a * t), Nat.zero_le (b * n), Nat.zero_le (b * t), Nat.zero_le (n * t), Nat.zero_le (a * a), Nat.zero_le (n * n), Nat.zero_le (t * t)])
  have h₂ : ((8 * a + 8 * b + t : ℕ) : ℝ≥0∞) ≤ (8 * (a + b + n + t) : ℕ) := Nat.cast_le.2 (by omega)
  have h₃ : (a : ℝ≥0∞) ≤ (a + b + n + t : ℕ) := Nat.cast_le.2 (by omega)
  rw [e]
  calc _ = ((2 * a * b + 2 * b * b + (a + b + n) ^ 2 : ℕ) : ℝ≥0∞) * ε + a * σ + ((8 * a + 8 * b + t : ℕ) : ℝ≥0∞) * κ := by push_cast; ring
    _ ≤ ((7 * (a + b + n + t) ^ 2 : ℕ) : ℝ≥0∞) * ε + (a + b + n + t : ℕ) * σ + ((8 * (a + b + n + t) : ℕ) : ℝ≥0∞) * κ := by gcongr
    _ = _ := by push_cast; ring
theorem totals : Totals slots Γ A s := by
  intro g ℓ τ c t p
  have two : (1 / 2 ^ 512 : ℝ≥0∞) = 2 * (1 / 2 ^ 513) := by
    rw [pow_succ 2 512, one_div, one_div, ENNReal.mul_inv (.inr ENNReal.ofNat_ne_top) (.inr two_ne_zero), mul_left_comm,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  refine ((tariff A s).total_le t (c₃ := 1 / 2 ^ 256) (fun z _ => sum_ask c t.nodup p z)
    (c₂ := 8 * (1 / 2 ^ 256) + τ.made.length * (1 / 2 ^ 512)) (fun d _ l n _ sub => (sum_pair c n (fun h m => p h (sub h m)) d).trans ?_)
    (fun _ _ => le_rfl) le_rfl le_rfl le_rfl le_rfl).trans ?_
  · gcongr; exact (List.subperm_of_subset n sub).length_le
  · have := sums_le τ.asked.length τ.made.length τ.tried.length τ.noted.length (1 / 2 ^ 256) (1 / 2 ^ 384) (1 / 2 ^ 513)
    rw [← two] at this
    refine this.trans_eq ?_
    simp only [owed, Terms.State.count, mul_one_div]
end Ogive.Pairs.Sym.Ledger
