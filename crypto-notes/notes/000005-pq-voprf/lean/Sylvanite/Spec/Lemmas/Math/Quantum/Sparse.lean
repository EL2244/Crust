import Sylvanite.Spec.Lemmas.Math.Quantum.SparseDb
import Sylvanite.Spec.Math.Quantum.AlgCost
/-!
Defines `Raw k` (support on databases with at most k entries), the reflection `gswap` and read operators `takeO`;
shows they, `ctrl` and `onW` keep `Raw T`, and gives norm-square identities.
-/
open ENNReal Function
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}
  {T : ℕ}
/-- Every basis state has at most `k` entries. -/
def Raw (k : ℕ) (ψ : Vec (Bas R M)) : Prop := ∀ b, ψ b ≠ 0 → raw b.2 ≤ k

theorem Raw.mono {k k'} {ψ : Vec (Bas R M)} (h : Raw k ψ) (e : k ≤ k') : Raw k' ψ :=
  fun b hb => (h b hb).trans e

theorem Raw.zero {k} {ψ : Vec (Bas R M)} (h : Raw k ψ) {b} (e : k < raw b.2) : ψ b = 0 :=
  by_contra fun hb => absurd (h b hb) e.not_ge

variable (T) in
/-- The reflection on the full database, where fewer than `T` other entries are present. -/
noncomputable def gswap (tg : M.W → Option M.D) (ψ : Vec (Bas R M)) : Vec (Bas R M) := fun b =>
  (tg b.1).elim (ψ b) fun x => if raw (update b.2 x none) < T then swap x ψ b else ψ b

theorem Raw.gswap {ψ : Vec (Bas R M)} (h : Raw T ψ) (tg) : Raw T (gswap T tg ψ) := fun b hb => by
  unfold Quantum.gswap at hb
  cases e : tg b.1 with
  | none => exact h b (by simpa [e] using hb)
  | some x =>
    simp only [e, Option.elim_some] at hb
    split_ifs at hb with r
    · have := raw_update_le b.2 x (b.2 x)
      rw [update_eq_self] at this; omega
    · exact h b hb

theorem nsq_gswap (tg) (ψ : Vec (Bas R M)) : nsq (gswap T tg ψ) = nsq ψ := by
  have split : ∀ φ : Vec (Bas R M), nsq φ = ∑ w, wsq (fun b => if b.1 = w then 1 else 0) φ :=
    fun φ => by
      simp only [wsq]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by simp [ite_mul]
  rw [split, split ψ]
  refine Finset.sum_congr rfl fun w _ => ?_
  cases e : tg w with
  | none => exact Finset.sum_congr rfl fun b _ => by by_cases h : b.1 = w <;> simp [gswap, h, e]
  | some x =>
    have := wsq_swap x (m := fun b => if b.1 = w ∧ raw (update b.2 x none) < T then 1 else 0)
      (fun b o => by simp [put]) ψ
    have h₁ : ∀ φ : Vec (Bas R M), wsq (fun b => if b.1 = w then 1 else 0) φ =
        wsq (fun b => if b.1 = w ∧ raw (update b.2 x none) < T then 1 else 0) φ +
        wsq (fun b => if b.1 = w ∧ ¬ raw (update b.2 x none) < T then 1 else 0) φ := fun φ => by
      simp only [wsq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by
        by_cases h : b.1 = w <;> by_cases r : raw (update b.2 x none) < T <;> simp [h, r]
    rw [h₁, h₁ ψ, ← this]
    congr 1 <;> exact Finset.sum_congr rfl fun b _ => by
      by_cases h : b.1 = w <;> by_cases r : raw (update b.2 x none) < T <;> simp [gswap, h, r, e]

/-- The operators of a read after the reflection. -/
noncomputable def takeO (x : M.D) : Option (R x) → Lin (Bas R M)
  | none => proj fun b => b.2 x = none
  | some r => take x r

theorem takeO_apply (x : M.D) (o) (ψ : Vec (Bas R M)) (b) :
    takeO x o ψ b = if (b.2 x).isNone then ψ (put b x o) else 0 := by
  cases o with
  | some r => rfl
  | none => cases e : b.2 x <;> simp [takeO, proj, e, put_of_eq]

theorem Raw.takeO {k} {ψ : Vec (Bas R M)} (h : Raw k ψ) (x o) : Raw k (takeO x o ψ) :=
  fun b hb => by
    rw [takeO_apply] at hb
    split_ifs at hb with e
    · have := (raw_erase_le b.2 x o).trans (h _ hb)
      rwa [← Option.isNone_iff_eq_none.1 e, update_eq_self] at this
    · exact absurd rfl hb

theorem nsq_takeO (x : M.D) (ψ : Vec (Bas R M)) : ∑ o, nsq (takeO x o ψ) = nsq ψ := by
  have := nsq_readKraus x (swap x ψ)
  rw [nsq_swap] at this
  rw [← this]
  exact Finset.sum_congr rfl fun o _ => by cases o <;> simp [readKraus, takeO, swap_swap]

theorem Raw.ctrl {k} {ψ : Vec (Bas R M)} (h : Raw k ψ) (L q) : Raw k (ctrl L q ψ) :=
  fun b hb => h (src L q b, b.2) hb

theorem Raw.onW {k} {ψ : Vec (Bas R M)} (h : Raw k ψ) (A) : Raw k (onW A ψ) := fun b hb => by
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact h (w, b.2) (right_ne_zero_of_mul hw)

theorem raw_start : Raw 0 (start R M) := fun b hb => by
  have : b.2 = fun _ => none := by_contra fun e => hb (by simp [start, e])
  simp [raw, this]

end Sylvanite.Quantum
