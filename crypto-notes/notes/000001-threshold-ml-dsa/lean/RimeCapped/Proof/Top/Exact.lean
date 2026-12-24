import RimeCapped.Statement.Core
import RimeCapped.Proof.Top.Charge
/-! # The core under two families of laws

A run draws at most Qa nonces, and refines each of them at most once. So the moment of the two runs is at most the product of Qa moments of each kind. -/
noncomputable section
namespace RimeCapped.Outer
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {τ : Type}

/-- Each attempt has a number under the count, and a nonce that the sampler can give. -/
def Sane (S : Set Pair) (s : Core.State ρ) : Prop := ∀ j u, s.attempts j = some u → j < s.books.att ∧ u.y ∈ S
/-- The attempts that may still be refined. -/
def waiting (s : Core.State ρ) : Finset ℕ := {j ∈ range s.books.att | ∃ u, s.attempts j = some u ∧ u.stage = .drawn}
/-- The charge that is left, at the moment n for a nonce and f for a refinement. -/
def left (n f : ℝ≥0∞) (s : Core.State ρ) : ℝ≥0∞ := n ^ (ρ.Qa - s.books.att) * f ^ (ρ.Qa - s.books.att + #(waiting s))
variable {S : Set Pair} {n f : ℝ≥0∞} {s s' : Core.State ρ} {j : ℕ} {u : Core.Attempt ρ} {g : Core.Stage ρ}

theorem still (hs : Sane S s) (e : s'.books.att = s.books.att) (e' : s'.attempts = s.attempts) :
    Sane S s' ∧ left n f s' ≤ left n f s := by
  unfold Sane left waiting at *; rw [e, e']; exact ⟨hs, le_rfl⟩
theorem staged (hs : Sane S s) (hu : s.attempts j = some u) (hg : g ≠ .drawn) (e : s'.books.att = s.books.att)
    (e' : s'.attempts = update s.attempts j (some { u with stage := g })) : Sane S s' ∧ waiting s' = (waiting s).erase j := by
  constructor
  · intro i v hv
    rw [e'] at hv; rw [e]
    by_cases h : i = j
    · subst h; rw [update_self] at hv; cases hv; exact hs i u hu
    · rw [update_of_ne h] at hv; exact hs i v hv
  · ext i
    simp only [waiting, e, e', mem_filter, mem_erase]
    by_cases h : i = j
    · subst h; simp [hg]
    · simp [h]
theorem staged_le (hf : 1 ≤ f) (hs : Sane S s) (hu : s.attempts j = some u) (hg : g ≠ .drawn) (e : s'.books.att = s.books.att)
    (e' : s'.attempts = update s.attempts j (some { u with stage := g })) : Sane S s' ∧ left n f s' ≤ left n f s := by
  obtain ⟨h1, h2⟩ := staged hs hu hg e e'
  refine ⟨h1, ?_⟩
  unfold left; rw [e, h2]
  exact mul_le_mul_right (pow_le_pow_right₀ hf (Nat.add_le_add_left (card_erase_le) _)) _
theorem refined_eq (hs : Sane S s) (hu : s.attempts j = some u) (hd : u.stage = .drawn) :
    left n f s = f * (n ^ (ρ.Qa - s.books.att) * f ^ (ρ.Qa - s.books.att + #((waiting s).erase j))) := by
  have : j ∈ waiting s := mem_filter.2 ⟨mem_range.2 (hs j u hu).1, u, hu, hd⟩
  unfold left; rw [← card_erase_add_one this]; ring
theorem drawn_le (hf : 1 ≤ f) (hs : Sane S s) (hq : s.books.att < ρ.Qa) (hy : u.y ∈ S) (e : s'.books.att = s.books.att + 1)
    (e' : s'.attempts = update s.attempts s.books.att (some u)) :
    Sane S s' ∧ left n f s' ≤ n ^ (ρ.Qa - s.books.att - 1) * f ^ (ρ.Qa - s.books.att + #(waiting s)) := by
  constructor
  · intro i v hv
    rw [e'] at hv; rw [e]
    by_cases h : i = s.books.att
    · subst h; rw [update_self] at hv; cases hv; exact ⟨Nat.lt_succ_self _, hy⟩
    · rw [update_of_ne h] at hv; exact ⟨(hs i v hv).1.trans (Nat.lt_succ_self _), (hs i v hv).2⟩
  · have : waiting s' ⊆ insert s.books.att (waiting s) := fun i hi => by
      by_cases h : i = s.books.att
      · exact mem_insert.2 (.inl h)
      · simp only [waiting, e, e', mem_filter, mem_range, update_of_ne h] at hi
        exact mem_insert_of_mem (mem_filter.2 ⟨mem_range.2 (by omega), hi.2⟩)
    have := (card_le_card this).trans (card_insert_le ..)
    unfold left; rw [e]
    exact mul_le_mul_right (pow_le_pow_right₀ hf (by omega)) _

variable {G : (y : Bytes) → τ → PMF (Out × τ)} {a : ℝ} {Λ Λ' : Laws ρ} {A : Mat} (x : Pair)
theorem answer_priced (ha : 1 < a) (hf : 1 ≤ f) (hn : renyi a (Λ.nonce A) (Λ'.nonce A) ≤ n)
    (hr : ∀ y ∈ (Λ.nonce A).support, ∀ I, renyi a (Λ.finer A y I) (Λ'.finer A y I) ≤ f) (hc : Λ'.accept = Λ.accept)
    (c : Core.Call ρ) (s : Core.State ρ) (hs : Sane (Λ.nonce A).support s) :
    Priced G a (Sane (Λ.nonce A).support) (left n f) (left n f s) (Core.answer Λ A x c s) (Core.answer Λ' A x c s) := by
  have same : Sane (Λ.nonce A).support s ∧ left n f s ≤ left n f s := ⟨hs, le_rfl⟩
  cases c with
  | hash y => exact .same ha fun _ => same
  | deal rest =>
    refine .same ha ?_
    show Sane _ (Prod.snd (ite ..)) ∧ left n f (Prod.snd (ite ..)) ≤ _
    split_ifs
    exacts [same, still hs rfl rfl]
  | books => exact .same ha same
  | slot =>
    refine .same ha ?_
    show Sane _ (ite ..) ∧ left n f (ite ..) ≤ _
    split_ifs
    exacts [still hs rfl rfl, same]
  | close ℓ => exact .same ha (still hs rfl rfl)
  | draw ℓ base =>
    simp only [Core.answer]
    split_ifs with h
    · have e : left n f s = n * (n ^ (ρ.Qa - s.books.att - 1) * f ^ (ρ.Qa - s.books.att + #(waiting s))) := by
        have := h.2.1
        unfold left; rw [← mul_assoc, ← pow_succ']; congr 2; omega
      rw [e]
      exact .swap ha hn fun y hy keys => drawn_le hf hs h.2.1 hy rfl rfl
    · exact .same ha same
  | refine j e =>
    rcases hu : s.attempts j with _ | ⟨ℓ, _ | base, keys, y, st⟩ <;> simp only [Core.answer, hu]
    · exact .same ha same
    · exact .same ha same
    cases st
    case drawn =>
      dsimp only
      cases places A (low (index (image A y)) + base) keys e with
      | none => exact .same ha (staged_le hf hs hu (by simp) rfl rfl)
      | some I =>
        rw [refined_eq hs hu rfl]
        refine .swap ha (hr y (hs j _ hu).2 I) fun r _ => ?_
        obtain ⟨h1, h2⟩ := staged (g := r.elim .dropped (.kept e I)) (s' := s.stage j _ _) hs hu (by cases r <;> simp) rfl rfl
        exact ⟨h1, by unfold left; rw [h2]; rfl⟩
    all_goals exact .same ha same
  | reveal j aim =>
    refine .same ha ?_
    rcases hu : s.attempts j with _ | ⟨ℓ, base, keys, y, st⟩ <;> simp only [Core.answer, hu]
    · exact same
    cases st
    case drawn | dropped => exact staged_le hf hs hu (by simp) rfl rfl
    case kept e I r =>
      dsimp only
      cases aim.filter (·.mu.length = 64) with
      | none => exact staged_le hf hs hu (by simp) rfl rfl
      | some aim => exact fun _ _ => staged_le hf hs hu (by simp) rfl rfl
    all_goals exact same
  | flag j =>
    rcases hu : s.attempts j with _ | ⟨ℓ, base, keys, y, st⟩ <;> simp only [Core.answer, hu, hc]
    · exact .same ha same
    cases st
    case aimed v =>
      refine .same ha fun b => ?_
      cases b <;> exact staged_le hf hs hu (by simp) rfl rfl
    all_goals exact .same ha same
  | release j =>
    refine .same ha ?_
    rcases hu : s.attempts j with _ | ⟨ℓ, base, keys, y, st⟩ <;> simp only [Core.answer, hu]
    · exact same
    cases st
    case flagged v =>
      show Sane _ (Prod.snd (ite ..)) ∧ left n f (Prod.snd (ite ..)) ≤ _
      split_ifs
      exacts [staged_le hf hs hu (by simp) rfl rfl, same]
    all_goals exact same

theorem run_renyi (ha : 1 < a) (h1 : 1 ≤ n) (hf : 1 ≤ f) {b : Rho × Mat} (hn : renyi a (Λ.nonce b.2) (Λ'.nonce b.2) ≤ n)
    (hr : ∀ y ∈ (Λ.nonce b.2).support, ∀ I, renyi a (Λ.finer b.2 y I) (Λ'.finer b.2 y I) ≤ f) (hc : Λ'.accept = Λ.accept)
    (w : Win) (B : Core.Player ρ) (T : τ) :
    renyi a (lawWith G (Core.run Λ w b x B) T) (lawWith G (Core.run Λ' w b x B) T) ≤ (n * f) ^ ρ.Qa := by
  have := (Priced.serve ha (answer_priced (G := G) x ha hf hn hr hc) B ⟨none, .empty, fun _ => none, [], []⟩
    fun _ _ h => nomatch h).renyi_le ha (fun s => one_le_mul (one_le_pow₀ h1) (one_le_pow₀ hf))
    (fun r => r.2.key.elim (pure False) fun t => forged call (.of b t) r.1 (Core.New w r.2.aimed r.2.flagged)) T
  refine this.trans (le_of_eq ?_)
  simp [left, waiting, Books.empty, mul_pow]
end RimeCapped.Outer
