import Freshet.Proof.Views.Abs
/-! # Two locks: moves that do not touch the target's lots

A move that neither fixes the target key, nor shows its table, nor finalizes in one of its views, runs the same on the
game's state and on the reduction's copy with the target's secrets hidden (`step_erase`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- A move that does not touch the target key's lots. -/
def Plain (κ : ℕ) : Move St → Prop
  | .key κ' .. => κ' ≠ κ
  | .table κ' _ => κ' ≠ κ
  | .finalize _ v .. => v / St.L ≠ κ
  | _ => True

theorem eraseK_keys (κ : ℕ) (s : State St) (κ' : ℕ) (h : κ' ≠ κ) : (eraseK κ s).keys κ' = s.keys κ' := by
  simp [eraseK, update_of_ne h]
theorem eraseK_nonces (κ : ℕ) (s : State St) (κ' : ℕ) (h : κ' ≠ κ) : (eraseK κ s).nonces κ' = s.nonces κ' := by
  simp [eraseK, update_of_ne h]
@[simp] theorem eraseK_tabs (κ : ℕ) (s : State St) : (eraseK κ s).tabs = s.tabs := rfl
@[simp] theorem eraseK_locks (κ : ℕ) (s : State St) : (eraseK κ s).locks = s.locks := rfl
@[simp] theorem eraseK_v1 (κ : ℕ) (s : State St) : (eraseK κ s).v1 = s.v1 := rfl
@[simp] theorem eraseK_v3 (κ : ℕ) (s : State St) : (eraseK κ s).v3 = s.v3 := rfl
theorem eraseK_nonces_isSome (κ : ℕ) (s : State St) (κ' n : ℕ) :
    ((eraseK κ s).nonces κ' n).isSome = (s.nonces κ' n).isSome := by
  by_cases h : κ' = κ
  · subst h; simp [eraseK]
  · rw [eraseK_nonces κ s κ' h]

theorem step_erase (a : Rho × Mat) (κ : ℕ) (x : Move St) (hx : Plain κ x) (s : State St) :
    step St a x (eraseK κ s) = (fun r => (r.1, eraseK κ r.2)) <$> step St a x s := by
  cases x with
  | hash x => rfl
  | oracle z => rfl
  | key κ' r o =>
    have hk := eraseK_keys κ s κ' hx
    simp only [step, hk]
    split_ifs
    · simp only [← bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Function.comp_def]
      refine congrArg _ (funext fun sh => congrArg _ (funext fun coins => ?_))
      congr 2
      simp only [eraseK]; congr 1
      · funext y; simp only [update_apply]; split_ifs <;> simp_all [Plain]
    · simp
  | table κ' g =>
    have hk := eraseK_keys κ s κ' hx
    have hn := eraseK_nonces κ s κ' hx
    simp only [step, hk, hn]
    split
    · simp only [← bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Function.comp_def]
      refine congrArg _ (funext fun ys => congrArg _ (funext fun coins => ?_))
      congr 2
      simp only [eraseK]; congr 1
      funext y; simp only [update_apply]; split_ifs <;> simp_all [Plain]
    · simp
  | entry i κ' e w =>
    simp only [step]
    rw [show (eraseK κ s).tabs = s.tabs from rfl, show ((eraseK κ s).nonces κ' 0).isSome = (s.nonces κ' 0).isSome from
      eraseK_nonces_isSome κ s κ' 0]
    split
    · simp only [← bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Function.comp_def]; rfl
    · simp
  | deal v ψ =>
    simp only [step]
    rw [show (eraseK κ s).locks = s.locks from rfl]
    split
    · simp only [← bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Function.comp_def]; rfl
    · simp
  | notarize i v M =>
    simp only [step]
    rw [show (eraseK κ s).locks = s.locks from rfl, show (eraseK κ s).tabs = s.tabs from rfl,
      show (eraseK κ s).v1 = s.v1 from rfl]
    split
    · split
      · simp only [← bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Function.comp_def]; rfl
      · simp
    · simp
  | finalize i v M φ listed chks =>
    have hk := eraseK_keys κ s (v / St.L) hx
    have hn := eraseK_nonces κ s (v / St.L) hx
    have hp : passes (eraseK κ s) = passes s := by funext v M dig φ listed chks; simp [passes]
    simp only [step, hk, hn, hp]
    rw [show (eraseK κ s).locks = s.locks from rfl, show (eraseK κ s).tabs = s.tabs from rfl,
      show (eraseK κ s).v3 = s.v3 from rfl]
    split
    · split
      · split
        · split
          · simp only [← bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Function.comp_def]
            refine congrArg _ (funext fun dig => congrArg _ (funext fun ok => ?_))
            split
            · simp only [← bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Function.comp_def]; rfl
            · simp
          · simp
        · simp
      · simp
    · simp
end Freshet.Views
