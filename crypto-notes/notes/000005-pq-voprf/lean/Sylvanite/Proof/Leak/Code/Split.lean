import Meta.Num
import Sylvanite.Spec.Leak.Protocol
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.Oracle.Split
import Sylvanite.Spec.Val
/-! The words of loading a key can be told from the words before and after them. -/
namespace Sylvanite.LeakCode
open Leak Seeding Words _root_.Sylvanite.Comp

/-- The form of the words of `loadSk`. -/
def LoadForm (l : Words) : Prop := ∃ (d : List ℕ) (s : Words) (b u v : List ℕ), l = [1] :: d :: (s ++ [b, u, v, [0], [0]]) ∧
  d.length = num(digestWords) ∧ (∀ x ∈ s, x.length = 1) ∧ ∀ x ∈ [b, u, v], x.length ≠ num(digestWords) ∧ x.length ≠ 1

theorem run_bind {α β} (p : Sampler α) (f : α → Sampler β) (s : ℕ → Word) :
    (p.bind f).run s = (f (p.run s).1).run (p.run s).2 := by
  induction p generalizing s with
  | pure a => rfl
  | word k ih => exact ih _ _

theorem single_tries {α} (f : Word → Option α) (t s) :
    ∀ x ∈ ((Sampler.triesL f t).run s).1.1, x.length = 1 := by
  induction t generalizing s with
  | zero => nofun
  | succ t ih =>
    rw [Sampler.triesL, Sampler.run]
    cases f (s 0) with
    | some a => simp [Sampler.run]
    | none => dsimp only; rw [run_bind]; simpa [Sampler.run] using ih _

theorem single_rejects (q bits n s) : ∀ x ∈ Sampler.rejects q bits n s, x.length = 1 := by
  unfold Sampler.rejects
  induction n generalizing s with
  | zero => nofun
  | succ n ih =>
    have h := single_tries (fun w => if Sampler.low bits w < q then some (Sampler.low bits w) else none) Sampler.cap s
    rw [Sampler.manyL, run_bind]
    unfold Sampler.uniformL at *
    rcases e : (Sampler.run _ s).1 with ⟨l, _ | a⟩ <;> rw [e] at h
    · exact h
    · dsimp only; rw [run_bind]
      exact fun x hx => (List.mem_append.1 hx).elim (h x) (ih _ x)

theorem mem_upTo {α} {f : α → Words} {bad} {l : List α} {x} (h : x ∈ upTo f bad l) : ∃ a, x ∈ f a := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_append.1 h with h | h
    · exact ⟨a, h⟩
    · split at h
      · cases h
      · exact ih h

theorem flat3_length {α a b c} (f : Fin a → Fin b → Fin c → α) : (flat3 f).length = a * b * c := by
  simp [flat3, List.length_flatMap, Nat.mul_assoc]

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

theorem loadSk_form (hN : num(digestWords) < P.N) (k : (C.suite N).ServerKey) {H l}
    (h : ((C.seeding N).lift (loadSk k)).val H = some l) : LoadForm l := by
  have key : ∀ raw, LoadForm ([[1]] ++ seedShown C k.pk.seed raw ++ bodyShown C k.pk.mat ++ [[0], [0]]) := fun raw => by
    refine ⟨_, _, _, _, _, by simp only [seedShown, bodyShown, values, digest, List.append_assoc]; rfl, by simp,
      fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨_, hx⟩ := mem_upTo hx
      exact single_rejects _ _ _ _ x hx
    · have : ∃ a, x.length = a * P.N := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact ⟨_, flat3_length _⟩
      obtain ⟨_ | a, e⟩ := this <;> rw [e]
      · simp
      · rw [Nat.succ_mul]; omega
  obtain ⟨raw, -, rfl⟩ := Option.map_eq_some_iff.1
    ((val_map H _ _).symm.trans ((congrArg (val H) (subst_map ..)).symm.trans h))
  exact key raw

end Sylvanite.LeakCode
