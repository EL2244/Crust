import RimeCapped.Levers.Statement.Core
import RimeCapped.Proof.Top.Charge
import RimeCapped.Proof.End.Swap
/-! # The core under two families of laws

A run draws at most Qa nonces, refines each of them at most once and draws one rank for each. So the moment of the two runs is at most the product of Qa
moments of each kind. -/
noncomputable section
namespace RimeCapped.Levers.Outer
open Classical Finset Function Common Levers.Row RimeCapped.Outer
open scoped ENNReal
variable {ρ : Row} {τ : Type}

/-- Each attempt has a number under the count, and a nonce that the sampler can give. -/
def Sane (S : Set Pair) (s : Core.State ρ) : Prop := ∀ j u, s.attempts j = some u → j < s.books.att ∧ u.y ∈ S
/-- The stages before Refine, and those before Reveal. -/
def Raw : Core.Stage ρ → Prop | .drawn => True | _ => False
def Unshown : Core.Stage ρ → Prop | .drawn | .dropped | .kept .. => True | _ => False
/-- The attempts at a stage that meets P. -/
def waiting (P : Core.Stage ρ → Prop) (s : Core.State ρ) : Finset ℕ := {j ∈ range s.books.att | ∃ u, s.attempts j = some u ∧ P u.stage}
/-- The charge that is left, at the moment n for a nonce, f for a refinement and p for a rank. -/
def left (n f p : ℝ≥0∞) (s : Core.State ρ) : ℝ≥0∞ :=
  n ^ (ρ.Qa - s.books.att) * f ^ (ρ.Qa - s.books.att + #(waiting Raw s)) * p ^ (ρ.Qa - s.books.att + #(waiting Unshown s))
variable {S : Set Pair} {n f p : ℝ≥0∞} {s s' : Core.State ρ} {j : ℕ} {u : Core.Attempt ρ} {g : Core.Stage ρ} {P : Core.Stage ρ → Prop}

theorem still (hs : Sane S s) (e : s'.books.att = s.books.att) (e' : s'.attempts = s.attempts) :
    Sane S s' ∧ left n f p s' ≤ left n f p s := by
  unfold Sane left waiting at *; rw [e, e']; exact ⟨hs, le_rfl⟩
theorem staged_sane (hs : Sane S s) (hu : s.attempts j = some u) (e : s'.books.att = s.books.att)
    (e' : s'.attempts = update s.attempts j (some { u with stage := g })) : Sane S s' := by
  intro i v hv
  rw [e'] at hv; rw [e]
  by_cases h : i = j
  · subst h; rw [update_self] at hv; cases hv; exact hs i u hu
  · rw [update_of_ne h] at hv; exact hs i v hv
theorem card_keep (hu : s.attempts j = some u) (hg : P g → P u.stage) (e : s'.books.att = s.books.att)
    (e' : s'.attempts = update s.attempts j (some { u with stage := g })) : #(waiting P s') ≤ #(waiting P s) := card_le_card fun i hi => by
  simp only [waiting, e, e', mem_filter] at hi ⊢
  by_cases h : i = j
  · subst h; rw [update_self] at hi; obtain ⟨a, v, b, c⟩ := hi; cases b; exact ⟨a, u, hu, hg c⟩
  · rwa [update_of_ne h] at hi
theorem card_leave (hs : Sane S s) (hu : s.attempts j = some u) (hd : P u.stage) (hg : ¬ P g) (e : s'.books.att = s.books.att)
    (e' : s'.attempts = update s.attempts j (some { u with stage := g })) : #(waiting P s') ≤ #(waiting P s) - 1 := by
  rw [← card_erase_of_mem (show j ∈ waiting P s from mem_filter.2 ⟨mem_range.2 (hs j u hu).1, u, hu, hd⟩)]
  refine card_le_card fun i hi => ?_
  simp only [waiting, e, e', mem_filter, mem_erase] at hi ⊢
  by_cases h : i = j
  · subst h; rw [update_self] at hi; obtain ⟨-, v, b, c⟩ := hi; cases b; exact (hg c).elim
  · rw [update_of_ne h] at hi; exact ⟨h, hi⟩
theorem one_le_waiting (hs : Sane S s) (hu : s.attempts j = some u) (hd : P u.stage) : 1 ≤ #(waiting P s) :=
  card_pos.2 ⟨j, mem_filter.2 ⟨mem_range.2 (hs j u hu).1, u, hu, hd⟩⟩
theorem card_drawn (e : s'.books.att = s.books.att + 1) (e' : s'.attempts = update s.attempts s.books.att (some u)) :
    #(waiting P s') ≤ #(waiting P s) + 1 := by
  refine (card_le_card (t := insert s.books.att (waiting P s)) fun i hi => ?_).trans (card_insert_le ..)
  by_cases h : i = s.books.att
  · exact mem_insert.2 (.inl h)
  · simp only [waiting, e, e', mem_filter, mem_range, update_of_ne h] at hi
    exact mem_insert_of_mem (mem_filter.2 ⟨mem_range.2 (by omega), hi.2⟩)
variable (hf : 1 ≤ f) (hp : 1 ≤ p)
include hf hp
/-- The charge after a change of stage, from bounds on both counts. -/
theorem staged_le (hs : Sane S s) (hu : s.attempts j = some u) (e : s'.books.att = s.books.att)
    (e' : s'.attempts = update s.attempts j (some { u with stage := g })) {a b : ℕ} (ha : #(waiting Raw s') ≤ a) (hb : #(waiting Unshown s') ≤ b) :
    Sane S s' ∧ left n f p s' ≤ n ^ (ρ.Qa - s.books.att) * f ^ (ρ.Qa - s.books.att + a) * p ^ (ρ.Qa - s.books.att + b) := by
  refine ⟨staged_sane hs hu e e', ?_⟩
  unfold left; rw [e]
  exact mul_le_mul' (mul_le_mul_right (pow_le_pow_right₀ hf (by omega)) _) (pow_le_pow_right₀ hp (by omega))
theorem staged_keep (hs : Sane S s) (hu : s.attempts j = some u) (h1 : Raw g → Raw u.stage) (h2 : Unshown g → Unshown u.stage)
    (e : s'.books.att = s.books.att) (e' : s'.attempts = update s.attempts j (some { u with stage := g })) :
    Sane S s' ∧ left n f p s' ≤ left n f p s := staged_le hf hp hs hu e e' (card_keep hu h1 e e') (card_keep hu h2 e e')
theorem drawn_le (hs : Sane S s) (hq : s.books.att < ρ.Qa) (hy : u.y ∈ S) (e : s'.books.att = s.books.att + 1)
    (e' : s'.attempts = update s.attempts s.books.att (some u)) : Sane S s' ∧ left n f p s' ≤
      n ^ (ρ.Qa - s.books.att - 1) * f ^ (ρ.Qa - s.books.att + #(waiting Raw s)) * p ^ (ρ.Qa - s.books.att + #(waiting Unshown s)) := by
  constructor
  · intro i v hv
    rw [e'] at hv; rw [e]
    by_cases h : i = s.books.att
    · subst h; rw [update_self] at hv; cases hv; exact ⟨Nat.lt_succ_self _, hy⟩
    · rw [update_of_ne h] at hv; exact ⟨(hs i v hv).1.trans (Nat.lt_succ_self _), (hs i v hv).2⟩
  · have := card_drawn (P := Raw) e e'; have := card_drawn (P := Unshown) e e'
    unfold left; rw [e]
    exact mul_le_mul' (mul_le_mul_right (pow_le_pow_right₀ hf (by omega)) _) (pow_le_pow_right₀ hp (by omega))
omit hf hp
theorem refined_eq (h : 1 ≤ #(waiting Raw s)) : left n f p s =
    f * (n ^ (ρ.Qa - s.books.att) * f ^ (ρ.Qa - s.books.att + (#(waiting Raw s) - 1)) * p ^ (ρ.Qa - s.books.att + #(waiting Unshown s))) := by
  unfold left; conv_lhs => rw [← Nat.sub_add_cancel h]
  ring
theorem shown_eq (h : 1 ≤ #(waiting Unshown s)) : left n f p s =
    p * (n ^ (ρ.Qa - s.books.att) * f ^ (ρ.Qa - s.books.att + #(waiting Raw s)) * p ^ (ρ.Qa - s.books.att + (#(waiting Unshown s) - 1))) := by
  unfold left; conv_lhs => rw [← Nat.sub_add_cancel h]
  ring

variable {G : (y : Bytes) → τ → PMF (Out × τ)} {a : ℝ} {Λ Λ' : Laws ρ} {A : Mat} (x : Pair)
theorem answer_priced (ha : 1 < a) (hf : 1 ≤ f) (hp : 1 ≤ p) (hn : renyi a (Λ.nonce A) (Λ'.nonce A) ≤ n)
    (hr : ∀ y ∈ (Λ.nonce A).support, ∀ I, renyi a (Λ.finer A y I) (Λ'.finer A y I) ≤ f) (hk : renyi a Λ.rank Λ'.rank ≤ p) (hc : Λ'.accept = Λ.accept)
    (c : Core.Call ρ) (s : Core.State ρ) (hs : Sane (Λ.nonce A).support s) :
    Priced G a (Sane (Λ.nonce A).support) (left n f p) (left n f p s) (Core.answer Λ A x c s) (Core.answer Λ' A x c s) := by
  have same : Sane (Λ.nonce A).support s ∧ left n f p s ≤ left n f p s := ⟨hs, le_rfl⟩
  cases c with
  | hash y => exact .same ha fun _ => same
  | deal rest =>
    refine .same ha ?_
    show Sane _ (Prod.snd (ite ..)) ∧ left n f p (Prod.snd (ite ..)) ≤ _
    split_ifs
    exacts [same, still hs rfl rfl]
  | books => exact .same ha same
  | slot =>
    refine .same ha ?_
    show Sane _ (ite ..) ∧ left n f p (ite ..) ≤ _
    split_ifs
    exacts [still hs rfl rfl, same]
  | close ℓ => exact .same ha (still hs rfl rfl)
  | draw ℓ base =>
    simp only [Core.answer]
    split_ifs with h
    · have e : left n f p s = n * (n ^ (ρ.Qa - s.books.att - 1) * f ^ (ρ.Qa - s.books.att + #(waiting Raw s)) *
          p ^ (ρ.Qa - s.books.att + #(waiting Unshown s))) := by
        have := h.2.1
        unfold left; rw [← mul_assoc, ← mul_assoc, ← pow_succ']; congr 3; omega
      rw [e]
      exact .swap ha hn fun y hy keys => drawn_le hf hp hs h.2.1 hy rfl rfl
    · exact .same ha same
  | refine j e =>
    rcases hu : s.attempts j with _ | ⟨ℓ, _ | base, keys, y, st⟩ <;> simp only [Core.answer, hu]
    · exact .same ha same
    · exact .same ha same
    cases st
    case drawn =>
      dsimp only
      cases offer base.offsets (low (index (image A y)) + base.low) keys e with
      | none => exact .same ha (staged_keep hf hp hs hu (fun _ => trivial) (fun _ => trivial) rfl rfl)
      | some v =>
        rw [refined_eq (one_le_waiting hs hu trivial)]
        refine .swap ha (hr y (hs j _ hu).2 v.2) fun r _ => ?_
        exact staged_le (g := r.elim .dropped (.kept v.1 v.2)) (s' := s.stage j _ _) hf hp hs hu rfl rfl
          (card_leave hs hu trivial (by cases r <;> exact id) rfl rfl) (card_keep hu (fun _ => trivial) rfl rfl)
    all_goals exact .same ha same
  | reveal j aim =>
    rcases hu : s.attempts j with _ | ⟨ℓ, base, keys, y, st⟩ <;> simp only [Core.answer, hu]
    · exact .same ha same
    have out {g : Core.Stage ρ} {s' : Core.State ρ} (hd : Unshown st) (hg : ¬ Unshown g) (e : s'.books.att = s.books.att)
        (e' : s'.attempts = update s.attempts j (some ⟨ℓ, base, keys, y, g⟩)) := staged_le (n := n) hf hp hs hu e e'
      (card_keep hu (fun h => (hg (by cases g <;> trivial)).elim) e e') (card_leave hs hu hd hg e e')
    cases st
    case drawn | dropped =>
      rw [shown_eq (one_le_waiting hs hu trivial)]
      exact .swap ha hk fun _ _ => out trivial id rfl rfl
    case kept o I r =>
      rw [shown_eq (one_le_waiting hs hu trivial)]
      refine .swap ha hk fun m _ => ?_
      cases aim.filter (·.mu.length = 64) with
      | none => exact out trivial id rfl rfl
      | some aim =>
        refine leaves_any _ fun cs => out trivial ?_ rfl rfl
        cases picked aim.rate aim.mu I _ cs m <;> exact id
    all_goals exact .same ha same
  | flag j =>
    rcases hu : s.attempts j with _ | ⟨ℓ, base, keys, y, st⟩ <;> simp only [Core.answer, hu, hc]
    · exact .same ha same
    cases st
    case aimed v =>
      refine .same ha fun b => ?_
      cases b
      exacts [staged_keep (g := .done) hf hp hs hu False.elim False.elim rfl rfl, staged_keep (g := .flagged v) hf hp hs hu False.elim False.elim rfl rfl]
    all_goals exact .same ha same
  | release j =>
    refine .same ha ?_
    rcases hu : s.attempts j with _ | ⟨ℓ, base, keys, y, st⟩ <;> simp only [Core.answer, hu]
    · exact same
    cases st
    case flagged v =>
      show Sane _ (Prod.snd (ite ..)) ∧ left n f p (Prod.snd (ite ..)) ≤ _
      split_ifs
      exacts [staged_keep (g := .done) hf hp hs hu False.elim False.elim rfl rfl, same]
    all_goals exact same

theorem run_renyi (ha : 1 < a) (h1 : 1 ≤ n) (hf : 1 ≤ f) (hp : 1 ≤ p) {b : Rho × Mat} (hn : renyi a (Λ.nonce b.2) (Λ'.nonce b.2) ≤ n)
    (hr : ∀ y ∈ (Λ.nonce b.2).support, ∀ I, renyi a (Λ.finer b.2 y I) (Λ'.finer b.2 y I) ≤ f) (hk : renyi a Λ.rank Λ'.rank ≤ p)
    (hc : Λ'.accept = Λ.accept) (w : Win) (B : Core.Player ρ) (T : τ) :
    renyi a (lawWith G (Core.run Λ w b x B) T) (lawWith G (Core.run Λ' w b x B) T) ≤ (n * f * p) ^ ρ.Qa := by
  have := (Priced.serve ha (answer_priced (G := G) x ha hf hp hn hr hk hc) B ⟨none, .empty, fun _ => none, [], []⟩
    fun _ _ h => nomatch h).renyi_le ha (fun s => one_le_mul (one_le_mul (one_le_pow₀ h1) (one_le_pow₀ hf)) (one_le_pow₀ hp))
    (fun r => r.2.key.elim (pure False) fun t => forged call (.of b t) r.1 (RimeCapped.Core.New w r.2.aimed r.2.flagged)) T
  refine this.trans (le_of_eq ?_)
  simp [left, waiting, Books.empty, mul_pow]
end RimeCapped.Levers.Outer
