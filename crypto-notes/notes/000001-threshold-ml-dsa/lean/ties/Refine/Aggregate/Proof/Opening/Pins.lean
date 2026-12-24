import Refine.Aggregate.Proof.Opening.MathRows
import Refine.Aggregate.Proof.Rounds.WordsBase
import Refine.Aggregate.Proof.Rounds.WordsWords
open Aggregate.Iop.Keccak Aggregate.Reader

namespace Refine.Aggregate.Opening
open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Refine.Aggregate.Math.Rows

def LvRange (cols i before : ℕ) (lv : Lv) : Prop :=
  1 ≤ lv.k ∧ lv.k ≤ 8 ∧ lv.k + 3 ≤ before ∧ before - lv.k + lv.rate ≤ 27 ∧ 1 ≤ lv.t ∧ lv.t ≤ 36 ∧
    1 ≤ lv.gq % 64 ∧ lv.gq % 64 ≤ 56 ∧ lv.gq < 512 ∧ 1 ≤ cols ∧ cols ≤ 64 ∧ i ≤ 3

instance (cols i before : ℕ) (lv : Lv) : Decidable (LvRange cols i before lv) := by
  unfold LvRange; infer_instance

def levelsRange (cols : ℕ) : ℕ → ℕ → List Lv → Bool
  | _, _, [] => true
  | i, before, lv :: lvs => decide (LvRange cols i before lv) && levelsRange cols (i + 1) (before - lv.k) lvs

def ClassRange (p : Pin) (kd : Kind) : Prop :=
  levelsRange p.cols 0 kd.mu kd.levels = true ∧ 2 ≤ kd.levels.length ∧ p.ly.mu = kd.mu ∧ p.ly.sl = kd.sl ∧
    p.MU ≤ 30 ∧ p.M ≤ 35 ∧ p.lty ≤ 32 ∧ p.ly.m ≤ 35 ∧ p.ly.sl ≤ 12 ∧ 1 ≤ kd.gm % 64 ∧ kd.gm < 512 ∧
    nonceBits p.ly kd ≤ 2 ^ 14 ∧ Fits p.ly

instance (p : Pin) (kd : Kind) : Decidable (ClassRange p kd) := by
  unfold ClassRange Fits; infer_instance

section
variable {α ε σ A B : Type} {Rep : σ → Tx → Prop} {R : α → A → Prop} {s : σ} {o : Option (A × Tx)}

theorem meets_ok {x : α} : Meets (ε := ε) Rep R (.Ok x) s o ↔ ∃ y t, o = some (y, t) ∧ R x y ∧ Rep s t := by
  rcases o with _ | ⟨y, t⟩ <;> simp [Meets, and_assoc]

theorem meets_err {e : ε} : Meets Rep R (.Err e) s o ↔ o = none := by
  rcases o with _ | ⟨y, t⟩ <;> simp [Meets]

theorem on_bind_some {a : Act A} {g t t'} {x : A} (h : a.on g t = some (x, t')) (k : A → Act B) :
    (a >>= k).on g t = (k x).on g t' := by rw [Act.on_bind, h]; rfl

theorem on_bind_none {a : Act A} {g t} (h : a.on g t = none) (k : A → Act B) : (a >>= k).on g t = none := by
  rw [Act.on_bind, h]; rfl

end

theorem mapM_nextRow (cols i k : ℕ) : ∀ xs : List ℕ, xs.mapM (Ref.nextRow cols i k) =
    hint (xs.length * if i = 0 then cols else 2 * 2 ^ k) >>= fun l =>
      pure (blocks (if i = 0 then cols else 2 * 2 ^ k) xs l)
  | [] => by
    funext t
    simp only [List.mapM_nil, List.length_nil, Nat.zero_mul, blocks]
    rfl
  | x :: xs => by
    rw [List.mapM_cons, mapM_nextRow cols i k xs, Ref.nextRow]
    generalize (if i = 0 then cols else 2 * 2 ^ k) = w
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, hint_add]
    simp only [bind_assoc, pure_bind]
    funext t
    by_cases h : w ≤ t.rest.length
    · have e : hint w t = .ret (some (t.rest.take w, { t with rest := t.rest.drop w })) := by simp [hint, h]
      rw [bind_of_ret e, bind_of_ret e]
      have hl : (t.rest.take w).length = w := by simp [h]
      refine congrFun (congrArg _ (funext fun y => ?_)) _
      rw [blocks, List.take_left' hl, List.drop_left' hl]
    · have e : hint w t = .ret none := by simp [hint, h]
      rw [bind_of_none e, bind_of_none e]

end Refine.Aggregate.Opening
