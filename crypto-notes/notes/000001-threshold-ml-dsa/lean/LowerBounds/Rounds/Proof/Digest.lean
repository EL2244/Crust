import LowerBounds.Rounds.Statement.Digest
import LowerBounds.Rounds.Proof.FreshRows
import Fips204.Proof.Forms
/-! Digests of fresh messages. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

theorem abs_avg_le {α : Type} [Fintype α] (f : α → ℝ) : |avg f| ≤ avg fun x => |f x| := by
  unfold avg
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem fresh_digests_proof : FreshDigests := by
  intro A B Y _ _ _ _ _ x n E hx
  have inj : ∀ ν : Fin n → A, Injective ν →
      avg (fun D : B → Y => ind (E (D ∘ x ∘ ν))) = avg fun μ : Fin n → Y => ind (E μ) := by
    intro ν hν
    have he : Injective (x ∘ ν) := hx.comp hν
    rw [avg_extend he]
    have e : ∀ (D : B → Y) (T : Fin n → Y), extend (x ∘ ν) T D ∘ x ∘ ν = T :=
      fun D T => funext fun i => he.extend_apply T D i
    simp only [e]
    exact avg_const _
  have key : ∀ ν : Fin n → A, |avg (fun D : B → Y => ind (E (D ∘ x ∘ ν))) - avg (fun μ : Fin n → Y => ind (E μ))| ≤
      ind (¬Injective ν) := by
    intro ν
    by_cases h : Injective ν
    · rw [inj ν h, sub_self, abs_zero, ind_neg (not_not.2 h)]
    · rw [ind_pos h, abs_le]
      have a1 : avg (fun D : B → Y => ind (E (D ∘ x ∘ ν))) ≤ 1 := avg_le fun _ => ind_le_one
      have a2 : 0 ≤ avg (fun D : B → Y => ind (E (D ∘ x ∘ ν))) := avg_nonneg fun _ => ind_nonneg
      have b1 : avg (fun μ : Fin n → Y => ind (E μ)) ≤ 1 := avg_le fun _ => ind_le_one
      have b2 : 0 ≤ avg (fun μ : Fin n → Y => ind (E μ)) := avg_nonneg fun _ => ind_nonneg
      constructor <;> linarith
  have hc := collide_le (M := A) (ι := Fin n)
  simp only [Fintype.card_fin] at hc
  rw [pr_eq, pr_eq, avg_prod, avg_comm]
  calc |avg (fun ν : Fin n → A => avg fun D : B → Y => ind (E (D ∘ x ∘ ν))) - avg fun μ : Fin n → Y => ind (E μ)|
      = |avg (fun ν : Fin n → A => avg (fun D : B → Y => ind (E (D ∘ x ∘ ν))) -
          avg fun μ : Fin n → Y => ind (E μ))| := by rw [avg_sub, avg_const]
    _ ≤ avg fun ν : Fin n → A => |avg (fun D : B → Y => ind (E (D ∘ x ∘ ν))) - avg fun μ : Fin n → Y => ind (E μ)| :=
        abs_avg_le _
    _ ≤ avg fun ν : Fin n → A => ind (¬Injective ν) := avg_mono key
    _ ≤ _ := by simpa [sq] using hc

theorem digestInput_val (X : Xof) (pk : Bytes) (M : Str 64) :
    (digestInput X pk M).1 = X.h pk 64 ++ (integerToBytes 0 1 ++ integerToBytes ([] : Bytes).length 1 ++ [] ++ M.1) := by
  simp [digestInput, integerToBytes]

theorem digest_of_proof : DigestOf := by
  intro X D pk hpk
  refine ⟨fun M => ?_, fun M M' h => ?_⟩
  · have e1 : (withDigest X D).h pk 64 = X.h pk 64 := by
      simp only [Xof.h, withDigest, dif_neg hpk]
    unfold digestOf
    rw [e1, ← digestInput_val]
    have hl : (digestInput X pk M).1.length = 130 := (digestInput X pk M).2
    refine List.ext_getElem (by simp [Xof.h, (D _).2]) fun i h1 h2 => ?_
    simp only [Xof.h, withDigest, List.getElem_ofFn, dif_pos hl]
    exact List.getD_eq_getElem _ _ h2
  · have h2 := congrArg (fun s : Str 130 => s.1.drop 66) h
    simp only [digestInput, Xof.h] at h2
    exact Subtype.ext (by simpa using h2)

end LowerBounds.Rounds
