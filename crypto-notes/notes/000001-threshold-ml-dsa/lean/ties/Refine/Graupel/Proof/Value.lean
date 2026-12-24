import Refine.Graupel.Proof.Lists
import Common.Laws
/-! # The value of the model's programs -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset

section
variable {Q α β : Type} {R : Q → Type} (g : (x : Q) → R x) (s : Seed)
@[simp] theorem value_pure (a : α) : value g s (pure a : Prog Q R α) = a := rfl
@[simp] theorem value_call (x : Q) : value g s (call x : Prog Q R (R x)) = g x := rfl
@[simp] theorem value_bind (p : Prog Q R α) (f : α → Prog Q R β) : value g s (p >>= f) = value g s (f (value g s p)) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask x k ih => exact ih _
@[simp] theorem value_map (f : α → β) (p : Prog Q R α) : value g s (f <$> p) = f (value g s p) := value_bind g s p _
@[simp] theorem value_seed : value g s (sample (unif Seed) : Prog Q R Seed) = s := by simp [sample, value]
@[simp] theorem value_ite (c : Prop) [Decidable c] (p q : Prog Q R α) :
    value g s (if c then p else q) = if c then value g s p else value g s q := by split <;> rfl
@[simp] theorem value_each : ∀ (n : ℕ) (f : Fin n → Prog Q R α), value g s (each n f) = fun i => value g s (f i)
  | 0, _ => funext (·.elim0)
  | n + 1, f => by
    simp only [each, value_bind, value_pure, value_each n]
    exact funext (Fin.cases rfl fun _ => rfl)
@[simp] theorem value_mapM (f : α → Prog Q R β) (l : List α) : value g s (l.mapM f) = l.map fun a => value g s (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]
end

variable {E : Evaluator} {β γ : Type} {n : ℕ} (O : (z : Oracle) → z.Ans) (F : Primitives E) (K : Party → Key) (s : Seed)
@[simp] theorem value_oracle (z : Oracle) : value (answers O F K) s (oracle z) = O z := rfl
@[simp] theorem value_hash (x : HashInput E) : value (answers O F K) s (_root_.Graupel.hash x) = F.hash x := rfl
@[simp] theorem value_shake (x : Bytes) : value (answers O F K) s (shake x) = O (.H x) := rfl
@[simp] theorem answers_prf (j : Party) (x : PrfInput) : answers O F K (.prf j x) = F.prf (K j) x := rfl
@[simp] theorem value_coins (p : Secrets) (string : Seed) (u : Use) (x : Context) :
    value (answers O F K) s (coins p string u x) = F.prf (K p.id) (.coins p.id string u x) := rfl
@[simp] theorem value_forEach (L : Fin n → Option β) (f : Fin n → β → Code E γ) :
    value (answers O F K) s (forEach L f) = fun k => (L k).map fun v => value (answers O F K) s (f k v) := by
  funext k; simp only [forEach, value_each]; cases L k <;> simp
theorem value_pad (p : Secrets) (S : Finset Party) (m : Masked) (x : Context) :
    value (answers O F K) s (pad p S m x) = ∑ j ∈ S.erase p.id, if p.id < j then F.prf (K j) (.pad p.id j m x)
      else -F.prf (K j) (.pad j p.id m x) := by
  simp only [_root_.Graupel.pad, value_map, value_each, value_ite, value_call, value_pure, answers_prf]
  rw [← Finset.sum_subset (Finset.subset_univ (S.erase p.id)) fun j _ hj => by simp only [if_neg hj]; simp]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [if_pos hj]
  rcases lt_trichotomy p.id j with h | h | h
  · rw [if_pos h, if_pos h, min_eq_left h.le, max_eq_right h.le]
  · exact absurd h.symm (Finset.ne_of_mem_erase hj)
  · rw [if_neg h.not_gt, if_neg h.not_gt, min_eq_right h.le, max_eq_left h.le]
theorem value_pad_seed (p : Secrets) (S : Finset Party) (m : Masked) (x : Context) :
    value (answers O F K) s (pad p S m x) = value (answers O F K) 0 (pad p S m x) := by simp only [value_pad]
theorem value_openAll (S : Finset Party) (commit : Party → Opener → Code E (Digest × β)) (L : ByParty Digest)
    (r : ByParty Opener) (_hL : On (· ∈ S) L) (hr : On (· ∈ S) r) : value (answers O F K) s (openAll S commit L r) =
      if ∀ j, ∀ v ∈ r j, L j = some (value (answers O F K) s (commit j v)).1 then
        some fun j => (r j).map fun v => (value (answers O F K) s (commit j v)).2 else none := by
  simp only [openAll, value_map, value_each, value_ite, value_pure]
  have hr' j (hj : j ∈ S) : ∃ v, r j = some v := Option.isSome_iff_exists.1 ((hr j).2 hj)
  have hn j (hj : j ∉ S) : r j = none := Option.not_isSome_iff_eq_none.1 ((hr j).not.2 hj)
  congr 1
  · refine propext ⟨fun h j v hv => ?_, fun h j hj => ?_⟩
    · have hj : j ∈ S := (hr j).1 (by rw [hv]; rfl)
      rw [← h j hj, if_pos hj, hv]; rfl
    · obtain ⟨v, hv⟩ := hr' j hj
      rw [h j v hv, if_pos hj, hv]; rfl
  · congr 1; funext j
    by_cases hj : j ∈ S
    · obtain ⟨v, hv⟩ := hr' j hj
      rw [if_pos hj, hv]; rfl
    · rw [if_neg hj, hn j hj]; rfl
theorem value_pickChallenge (A : Mat) (μ : Bytes) (w : Rounded) : value (answers O F K) s (pickChallenge A μ w) =
    (chosen O A μ w).map fun j => (fix 48 (take 48 (O (.H (rankedPoints A μ w j)))),
      sampleInBall (O (.H (take 48 (O (.H (rankedPoints A μ w j))))))) := by
  simp only [pickChallenge, value_bind, value_map, value_each, value_pure, value_shake, chosen]
  congr 1; funext j; congr 1; funext i
  have := i.2
  simp only [fix, take, List.getD_eq_getElem?_getD, List.getElem?_take, this, if_true, List.getElem?_ofFn]
  rw [dif_pos (by omega)]; rfl
theorem value_digest (k : PK) (msg : Bytes) : value (answers O F K) s (digest shake k msg) =
    take 64 (O (.H (take 64 (O (.H k.encode)) ++ msg))) := by simp [digest]
end Refine.Graupel
