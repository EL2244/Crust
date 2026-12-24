import LargeTables.Proof.Engine.Tests.KeptProof
import LargeTables.Proof.Engine.Tests.Lists

/-! # The order of the peeks in a log -/
noncomputable section
namespace LargeTables.Engine.Move
open Finset Function Classical Common LargeTables.Setting Tests
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {η : ℝ}

/-- A test is peeked at its stage only. -/
theorem due_of_test (reach : Reach C C' X z τ) : ∀ j p S e b, ⟨.test j p S e, b⟩ ∈ τ → Due p.L j e := by
  refine Reach.steps (I := fun _ τ => ∀ j p S e b, ⟨.test j p S e, b⟩ ∈ τ → Due p.L j e) (by simp) (fun s τ c r s' τ' _ ih st j p S e b h => ?_) reach
  cases st <;> (try simp only [List.mem_append, List.mem_singleton, Sigma.mk.injEq, Peek.test.injEq, reduceCtorEq, false_and, or_false] at h) <;>
    first | exact ih _ _ _ _ _ h | (rcases h with h | ⟨⟨rfl, rfl, -, rfl⟩, -⟩; exacts [ih _ _ _ _ _ h, by assumption])
/-- Each message of a run in the snapshot of e stands in σ. -/
def Said (σ : Log G) (S : Snap G) : Prop := ∀ l q, S.runs l = some q → ∀ k ≤ q.L.taken, k < q.L.levels + 4 →
  ∃ q' S' m, ⟨.send l q' S', m⟩ ∈ σ ∧ q'.L.rid = q.L.rid ∧ q'.L.taken = k
theorem Said.mono {σ σ' : Log G} {S : Snap G} (h : Said σ S) (le : ∀ e ∈ σ, e ∈ σ') : Said σ' S := fun l q a k b c =>
  let ⟨q', S', m, d, e⟩ := h l q a k b c; ⟨q', S', m, le _ d, e⟩
def Prior (τ : Log G) : Prop := ∀ τ₁ e τ₂, τ = τ₁ ++ e :: τ₂ → Said (τ₁ ++ [e]) (snapOf e.1)
theorem Prior.snoc (h : Prior τ) {e} (he : Said (τ ++ [e]) (snapOf e.1)) : Prior (τ ++ [e]) := fun τ₁ e' τ₂ eq => by
  rcases List.eq_nil_or_concat τ₂ with rfl | ⟨τ₃, x, rfl⟩
  · obtain ⟨rfl, a⟩ := List.append_inj' eq rfl
    cases a; exact he
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at eq
    exact h τ₁ e' τ₃ (List.append_inj' eq rfl).1
theorem Prior.append (h : Prior τ) {t : Log G} (ht : ∀ e ∈ t, Said τ (snapOf e.1)) : Prior (τ ++ t) := by
  induction t using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton t e ih =>
    rw [← List.append_assoc]
    exact (ih fun e he => ht e (by simp [he])).snoc ((ht e (by simp)).mono fun x hx => by simp [hx])
theorem said_of (F : Facts C X z τ) {S : Snap G} {rid} (e : S.runs = z.past rid) : Said τ S := fun l q hq k a b => by
  obtain ⟨n, st, -, h, ok, -⟩ := past_ok F (e ▸ hq)
  obtain ⟨m, hm⟩ : ∃ m, (z.said l n)[k]? = some m := ⟨_, List.getElem?_eq_getElem (by rw [ok.said]; omega)⟩
  obtain ⟨S', h'⟩ := F.sends l n q st k m h hm
  exact ⟨_, S', m, h', rfl, rfl⟩
theorem prior (hF : StepFacts) (g : Given G C C' X η) (reach : Reach C C' X z τ) (good : z.Good) : Prior τ := by
  induction reach with
  | start => intro τ₁ e τ₂ h; simp at h
  | @step s τ c r τ' w path ih =>
    have st := step_of_path path
    have g₀ := st.grows.good good
    have F := hF G C C' X η g _ _ w g₀.1
    have F' := hF G C C' X η g _ _ (.step c w path) good.1
    have h := move w F F' good st
    generalize r.2 = s' at *
    cases h with
    | still t _ _ a => exact (ih g₀).append fun e he => let ⟨_, x⟩ := a e he; said_of F x
    | born i p S m _ _ _ _ a => exact (ih g₀).snoc (said_of F' a)
    | next i p p' e b t own _ _ _ le tk a _ sn snd =>
      have one : Prior (τ ++ [⟨.test i p (s.snap p) e, b⟩]) := (ih g₀).snoc ((said_of F rfl).mono fun x hx => by simp [hx])
      by_cases c : p'.L.taken = p'.L.levels + 4
      · refine one.append fun x hx l q hq k h1 h2 => ?_
        rw [sn x hx, a] at hq
        have old := said_of (S := s.snap p) F rfl
        split_ifs at hq with y
        · cases hq
          obtain ⟨q', S', m, d, e₁, e₂⟩ := old i p own k (by omega) (by have := le.levels; omega)
          obtain ⟨rfl, -⟩ := y
          exact ⟨q', S', m, by simp [d], e₁.trans le.rid, e₂⟩
        · obtain ⟨q', S', m, d, e₁⟩ := old l q hq k h1 h2
          exact ⟨q', S', m, by simp [d], e₁⟩
      · obtain ⟨m, rfl⟩ := snd c
        exact one.snoc (said_of F' (sn _ (by simp)))
/-- If the log ends with a message, no earlier snapshot holds its sender at this stage. -/
theorem before_last {e} (F : Facts C X z (τ ++ [e])) (P : Prior (τ ++ [e])) {j p S} (he : e.1 = .send j p S) (lt : p.L.taken < p.L.levels + 4) {x} (hx : x ∈ τ) {q}
    (hq : (snapOf x.1).runs j = some q) (r : q.L.rid = p.L.rid) (lv : q.L.levels = p.L.levels) : q.L.taken < p.L.taken := by
  by_contra c
  obtain ⟨τ₁, τ₂, rfl⟩ := List.append_of_mem hx
  obtain ⟨q', S', m, d, e₁, e₂⟩ := P τ₁ x (τ₂ ++ [e]) (by simp) j q hq p.L.taken (by omega) (by omega)
  obtain ⟨i, hi, e₃⟩ := List.getElem_of_mem d
  simp only [List.length_append, List.length_singleton] at hi
  have := F.once ⟨i, by simp; omega⟩ ⟨(τ₁ ++ x :: τ₂).length, by simp⟩ j q' S' p S (e₁.trans r) e₂ (.inl ⟨?_, by simp [he]⟩)
  · simp at this; omega
  · have a : (τ₁ ++ x :: τ₂ ++ [e])[i]? = (τ₁ ++ [x])[i]? := by
      rw [show τ₁ ++ x :: τ₂ ++ [e] = (τ₁ ++ [x]) ++ (τ₂ ++ [e]) by simp, List.getElem?_append_left (by simpa using hi)]
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simpa using hi), Option.some.injEq, e₃] at a
    simp only [Fin.getElem_fin, a]
/-- One party completes Blind on a name. -/
theorem completes_once (F : Facts C X z τ) (P : Prior τ) {j p S m l q S' m'} (h : ⟨.send j p S, m⟩ ∈ τ) (h' : ⟨.send l q S', m'⟩ ∈ τ)
    (r : p.L.rid = q.L.rid) (c : S.Completes C j p) (c' : S'.Completes C l q) : j = l := by
  by_contra ne
  have key {j p S m l q S' m'} (τ₁ τ₂) (e : τ = τ₁ ++ ⟨.send j p S, m⟩ :: τ₂) (h' : ⟨.send l q S', m'⟩ ∈ τ₂) (r : p.L.rid = q.L.rid)
      (c : S.Completes C j p) (c' : S'.Completes C l q) (ne : j ≠ l) : False := by
    have m₁ : (⟨.send j p S, m⟩ : (q : Peek G) × q.Ans) ∈ τ := by simp [e]
    have m₂ : (⟨.send l q S', m'⟩ : (q : Peek G) × q.Ans) ∈ τ := by simp [e, h']
    obtain ⟨own, B, -⟩ := F.peeks _ m₁ j p S rfl
    obtain ⟨own', B', -⟩ := F.peeks _ m₂ l q S' rfl
    obtain ⟨p₁, a₁, -, e₁, -⟩ := B j p own
    obtain ⟨q₁, a₂, -, e₂, -⟩ := B' l q own'
    obtain ⟨_, _, -, -, ok, -⟩ := past_ok F a₂
    obtain ⟨q₀, b₀, le, -⟩ := c.2 l ok.honest (Ne.symm ne)
    obtain ⟨q₂, a₃, -, e₃, -⟩ := B l q₀ b₀
    rw [r] at a₃ a₁
    cases (Option.mem_def.1 a₂).symm.trans a₃
    have one := F.one _ j l p₁ q₁ a₁ a₂
    have l₁ : p.L.levels = q.L.levels := by rw [e₁, e₂]; simp only [Live.levels, upto_prog, one]
    have l₂ : q₀.L.levels = q.L.levels := by rw [e₃, e₂]; rfl
    have r₂ : q₀.L.rid = q.L.rid := by rw [e₃, e₂]; rfl
    obtain ⟨q', S₀, m₀, d, d₁, d₂⟩ := P τ₁ _ τ₂ e l q₀ b₀ q.L.taken (by have := c'.1; omega) (by have := c'.1; omega)
    obtain ⟨i, hi, x⟩ := List.getElem_of_mem d
    obtain ⟨i', hi', x'⟩ := List.getElem_of_mem h'
    simp only [List.length_append, List.length_singleton] at hi
    subst e
    have := F.once ⟨i, by simp; omega⟩ ⟨τ₁.length + 1 + i', by simp; omega⟩ l q' S₀ q S' (d₁.trans r₂) d₂ (.inl ⟨?_, ?_⟩)
    · simp at this; omega
    · have a : (τ₁ ++ ⟨.send j p S, m⟩ :: τ₂)[i]? = (τ₁ ++ [⟨.send j p S, m⟩])[i]? := by
        rw [show τ₁ ++ ⟨.send j p S, m⟩ :: τ₂ = (τ₁ ++ [⟨.send j p S, m⟩]) ++ τ₂ by simp, List.getElem?_append_left (by simpa using hi)]
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simpa using hi), Option.some.injEq, x] at a
      simp only [Fin.getElem_fin, a]
    · have a : (τ₁ ++ ⟨.send j p S, m⟩ :: τ₂)[τ₁.length + 1 + i']? = τ₂[i']? := by
        rw [List.getElem?_append_right (by omega), show τ₁.length + 1 + i' - τ₁.length = i' + 1 by omega, List.getElem?_cons_succ]
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hi', Option.some.injEq, x'] at a
      simp only [Fin.getElem_fin, a]
  obtain ⟨τ₁, τ₂, e⟩ := List.append_of_mem h
  rw [e, List.mem_append, List.mem_cons] at h'
  rcases h' with h' | h' | h'
  · obtain ⟨σ₁, σ₂, e'⟩ := List.append_of_mem h'
    exact key (m := m') (m' := m) σ₁ (σ₂ ++ ⟨.send j p S, m⟩ :: τ₂) (by rw [e, e']; simp) (by simp) r.symm c' c (Ne.symm ne)
  · simp only [Sigma.mk.injEq, Peek.send.injEq] at h'; exact ne h'.1.1.symm
  · exact key τ₁ τ₂ e h' r c c' ne

end LargeTables.Engine.Move
