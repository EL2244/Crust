import MoulinCores.Proof.Plan
import Common.KeyOnly.Proof.Shared
import Common.Tools.Same

/-! # The game beside a vault is a caller of the vault -/
noncomputable section
namespace MoulinCores.Hash
open Common Common.KeyOnly Function Classical
open scoped ENNReal
variable {p : Profile} {τ α : Type}

/-- The host that passes calls of the hash on and answers the others by `h`. -/
def besideHost (h : (x : Ask p) → τ → PMF (x.Reply × τ)) :
    (x : Bytes ⊕ Ask p) → τ → P (Two (fun _ => Out) Ask.Reply x × τ)
  | .inl x, s => (·, s) <$> call x
  | .inr x, s => sample (h x s)
/-- The adversary with the signers and the last test, as code that calls the hash and the vault. -/
def judged (N : Counts) (C : Finset p.Party) (A : Adversary p (Bytes × Sig)) (pk : PK) : Code p Prop := do
  let r ← around C N A
  pure ((← accepts hash 55 pk r.1.1 r.1.2) ∧ r.2.key ≠ none ∧ r.1.1 ∉ r.2.signed)

theorem serve_onHash (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (c : P α) (s : τ) :
    (c.via hash).serve (besideHost h) s = (·, s) <$> c := by
  induction c using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, _root_.map_bind, bind_map_left, ih]
  | hc x k ih => simp only [via_bind, via_call, serve_seq, hash, serve_call, besideHost, _root_.map_bind, bind_map_left, ih]
theorem accepts_hash (pk : PK) (msg : Bytes) (σ : Sig) :
    accepts (hash (p := p)) 55 pk msg σ = (accepts (call : Bytes → P Out) 55 pk msg σ).via hash := by
  rw [via_accepts']; simp only [via_call]
theorem beside_host (N : Counts) (C : Finset p.Party) (A : Adversary p (Bytes × Sig)) (pk : PK)
    (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (s : τ) : beside N C A pk h s = (around C N A).serve (besideHost h) s >>= fun r =>
      (fun b => b ∧ r.1.2.key ≠ none ∧ r.1.1.1 ∉ r.1.2.signed) <$> accepts call 55 pk r.1.1.1 r.1.1.2 := by
  rw [beside]
  refine congrArg₂ _ (congrArg (fun g => Prog.serve g (around C N A) s) (funext₂ ?_)) (funext fun r => ?_)
  · rintro (x | x) s <;> rfl
  · rw [← bind_pure_comp]
theorem beside_eq (N : Counts) (C : Finset p.Party) (A : Adversary p (Bytes × Sig)) (pk : PK)
    (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (s : τ) :
    beside N C A pk h s = Prod.fst <$> (judged N C A pk).serve (besideHost h) s := by
  rw [beside_host]
  simp only [judged, serve_seq, accepts_hash, serve_onHash, serve_pure, serve_map, _root_.map_bind, bind_map_left, map_pure, bind_pure_comp,
    Functor.map_map]

theorem law_veiled (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (c : Code p α) (s : τ) (T : Table) :
    law (Prod.fst <$> c.serve (besideHost h) s) T = (lawWith h (veiled c T) s).map Prod.fst := by
  induction c generalizing s T with
  | ret a => exact (PMF.pure_map _ _).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b s T)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rcases x with x | x
    · show law (.ask x fun v => Prod.fst <$> (k v).serve (besideHost h) s) T = _
      rw [veiled, law]
      cases T x with
      | some v => exact ih v s T
      | none => exact (congrArg _ (funext fun v => (ih v s _).trans (by congr!))).trans (PMF.map_bind ..).symm
    · show (h x s).bind (fun r => law (Prod.fst <$> (k r.1).serve (besideHost h) r.2) T) = _
      exact (congrArg _ (funext fun r : x.Reply × τ => ih r.1 r.2 T)).trans (PMF.map_bind ..).symm

theorem pr_beside (N : Counts) (C : Finset p.Party) (A : Adversary p (Bytes × Sig)) (pk : PK)
    (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (s : τ) :
    Pr (beside N C A pk h s) = (runOf h s).odds (veiled (judged N C A pk) fun _ => none) := by
  rw [Pr, beside_eq, law_veiled, ← mean_ind_true, mean_map, mean_ind]; rfl

theorem _root_.MoulinCores.stepBeside : StepBeside := fun _ N C A pk _ _ h h' s s' _ b => by
  rw [pr_beside, pr_beside]; exact b _

end MoulinCores.Hash
