import Stateless.Proof.Sessions.Respond.Core
/-! # The answers of the honest parties under two agreeing records of values

On a session that passed step 5, `respond` gives the same answer and the same book under two families of values that
agree on it (`Reads.Agree`), if the first takes only true claims of the corrupt party and meets the session's facts. The
cookies that it adds are true facts of the first. -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common Common.Regularity
open Nunatak (G NoncePiece View cOf ctOf dither signature)
open scoped BigOperators ENNReal

namespace Reads
/-- The session of a request. -/
def Ask.sess : Ask → Session
  | .nonces S | .attempts S | .step6 S | .step7 S _ | .step8 S _ | .step9 S _ _ | .check S _ _ => S

section Respond
variable {H : Bytes → Out} {A : Mat} {pk : PK} {t : Vec 6 Fq} {J : Party} {V V' : Bytes → Values}
  {held held' : Bytes → Party → Item → Poly → Tag} {b : Book}

/-- What a session that passed step 5 has: the two values agree on it, and the first meets its facts and takes only true
claims. -/
def Fine (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (J : Party) (V V' : Bytes → Values) (S : Session) : Prop :=
  Agree H pk t J S (V (muOf H pk S.msg)) (V' (muOf H pk S.msg)) ∧ FactsP H pk t S (V (muOf H pk S.msg)) ∧
    OkTrue (V (muOf H pk S.msg)) J

theorem respond_step6 {S : Session} (hf : S ∈ b.passed → Fine H pk t J V V' S) :
    respond H A pk t J V' held' (.step6 S) b = respond H A pk t J V held (.step6 S) b := by
  simp only [respond]
  by_cases h : S ∈ b.passed ∧ S.E₂ ≠ J
  · rw [if_pos h, if_pos h, send6_agree (hf h.1).1 h.2]
  · rw [if_neg h, if_neg h]

theorem respond_step7 {S : Session} {m6 : Claims} (hf : S ∈ b.passed → Fine H pk t J V V' S) :
    respond H A pk t J V' held' (.step7 S m6) b = respond H A pk t J V held (.step7 S m6) b ∧
    ∀ y ∈ (respond H A pk t J V held (.step7 S m6) b).2.cookies,
      y ∈ b.cookies ∨ (y.2.1 = S.label H pk ∧ TrueFactP H pk t S (V (muOf H pk S.msg)) y.2.2) := by
  simp only [respond]
  by_cases hp : S ∈ b.passed
  swap
  · rw [if_neg fun h => hp h.1, if_neg fun h => hp h.1]; exact ⟨rfl, fun y hy => Or.inl hy⟩
  obtain ⟨hA, hF, hok⟩ := hf hp
  by_cases hE1 : S.E₁ ≠ J
  swap
  · rw [if_neg fun h => hE1 h.2.1, if_neg fun h => hE1 h.2.1]; exact ⟨rfl, fun y hy => Or.inl hy⟩
  have hm : (if S.E₂ = J then m6 else send6 (V' (muOf H pk S.msg)) S) =
      (if S.E₂ = J then m6 else send6 (V (muOf H pk S.msg)) S) := by
    split_ifs with h
    · rfl
    · exact send6_agree hA h
  rw [hm]
  generalize hM : (if S.E₂ = J then m6 else send6 (V (muOf H pk S.msg)) S) = M
  have hT : Takes6 (V (muOf H pk S.msg)) S M → TrueLow (V (muOf H pk S.msg)) S M := by
    intro ht
    by_cases h : S.E₂ = J
    · rw [← hM, if_pos h] at ht ⊢; exact trueLow_of_takes6 hok h ht
    · rw [← hM, if_neg h]; exact trueLow_send6
  rw [propext (takes6_agree hA hE1 M)]
  by_cases ht : Takes6 (V (muOf H pk S.msg)) S M
  · have hc : S ∈ b.passed ∧ S.E₁ ≠ J ∧ Takes6 (V (muOf H pk S.msg)) S M := ⟨hp, hE1, ht⟩
    rw [if_pos hc, if_pos hc, send7_agree hA hF hE1 (hT ht), facts7_agree hA]
    refine ⟨rfl, fun y hy => ?_⟩
    rcases hy with hy | ⟨-, hl, hy⟩
    · exact Or.inl hy
    · exact Or.inr ⟨hl, facts7_true hF (hT ht) _ hy⟩
  · rw [if_neg fun h => ht h.2.2, if_neg fun h => ht h.2.2]; exact ⟨rfl, fun y hy => Or.inl hy⟩

theorem respond_step8 {S : Session} {m7 : Claims} (hf : S ∈ b.passed → Fine H pk t J V V' S) :
    respond H A pk t J V' held' (.step8 S m7) b = respond H A pk t J V held (.step8 S m7) b ∧
    ∀ y ∈ (respond H A pk t J V held (.step8 S m7) b).2.cookies,
      y ∈ b.cookies ∨ (y.2.1 = S.label H pk ∧ TrueFactP H pk t S (V (muOf H pk S.msg)) y.2.2) := by
  simp only [respond]
  by_cases hp : S ∈ b.passed
  swap
  · rw [if_neg fun h => hp h.1, if_neg fun h => hp h.1]; exact ⟨rfl, fun y hy => Or.inl hy⟩
  obtain ⟨hA, hF, hok⟩ := hf hp
  by_cases hE2 : S.E₂ ≠ J
  swap
  · rw [if_neg fun h => hE2 h.2.1, if_neg fun h => hE2 h.2.1]; exact ⟨rfl, fun y hy => Or.inl hy⟩
  have hm : (if S.E₁ = J then m7 else send7 H pk t (V' (muOf H pk S.msg)) S (send6 (V' (muOf H pk S.msg)) S)) =
      (if S.E₁ = J then m7 else send7 H pk t (V (muOf H pk S.msg)) S (send6 (V (muOf H pk S.msg)) S)) := by
    split_ifs with h
    · rfl
    · rw [send6_agree hA hE2, send7_agree hA hF h trueLow_send6]
  rw [hm]
  generalize hM : (if S.E₁ = J then m7 else send7 H pk t (V (muOf H pk S.msg)) S (send6 (V (muOf H pk S.msg)) S)) = M
  have hG : Takes7 H pk t (V (muOf H pk S.msg)) S M → Good8 H pk t (V (muOf H pk S.msg)) S M := by
    intro ht
    by_cases h : S.E₁ = J
    · rw [← hM, if_pos h] at ht ⊢; exact good8_of_takes7 hok h ht
    · rw [← hM, if_neg h]; exact good8_send7 trueLow_send6
  rw [propext (takes7_agree hA hE2 M)]
  by_cases ht : Takes7 H pk t (V (muOf H pk S.msg)) S M
  · have hc : S ∈ b.passed ∧ S.E₂ ≠ J ∧ Takes7 H pk t (V (muOf H pk S.msg)) S M := ⟨hp, hE2, ht⟩
    rw [if_pos hc, if_pos hc, send8_agree hA hF hE2 (hG ht), facts8_agree hA hF hE2 (hG ht)]
    refine ⟨rfl, fun y hy => ?_⟩
    rcases hy with hy | ⟨-, hl, hy⟩
    · exact Or.inl hy
    · exact Or.inr ⟨hl, facts8_true hF (hG ht) _ hy⟩
  · rw [if_neg fun h => ht h.2.2, if_neg fun h => ht h.2.2]; exact ⟨rfl, fun y hy => Or.inl hy⟩

theorem respond_step9 {S : Session} {m6 : Claims} {m8 : Finals} (hf : S ∈ b.passed → Fine H pk t J V V' S) :
    respond H A pk t J V' held' (.step9 S m6 m8) b = respond H A pk t J V held (.step9 S m6 m8) b ∧
    ∀ y ∈ (respond H A pk t J V held (.step9 S m6 m8) b).2.cookies,
      y ∈ b.cookies ∨ (y.2.1 = S.label H pk ∧ TrueFactP H pk t S (V (muOf H pk S.msg)) y.2.2) := by
  simp only [respond]
  by_cases hp : S ∈ b.passed
  swap
  · rw [if_neg fun h => hp h.1, if_neg fun h => hp h.1]; exact ⟨rfl, fun y hy => Or.inl hy⟩
  obtain ⟨hA, hF, hok⟩ := hf hp
  by_cases hE1 : S.E₁ ≠ J
  swap
  · rw [if_neg fun h => hE1 h.2.1, if_neg fun h => hE1 h.2.1]; exact ⟨rfl, fun y hy => Or.inl hy⟩
  have hm6 : (if S.E₂ = J then m6 else send6 (V' (muOf H pk S.msg)) S) =
      (if S.E₂ = J then m6 else send6 (V (muOf H pk S.msg)) S) := by
    split_ifs with h
    · rfl
    · exact send6_agree hA h
  rw [hm6]
  -- the message of step 6 that the honest evaluator uses
  generalize hM : (if S.E₂ = J then m6 else send6 (V (muOf H pk S.msg)) S) = M
  have hM' : S.E₂ ≠ J → M = send6 (V (muOf H pk S.msg)) S := fun h => by rw [← hM, if_neg h]
  have hM6 : S.E₂ = J → M = m6 := fun h => by rw [← hM, if_pos h]
  have hm8 : (if S.E₂ = J then m8 else send8 (V' (muOf H pk S.msg)) S (send7 H pk t (V' (muOf H pk S.msg)) S M)) =
      (if S.E₂ = J then m8 else send8 (V (muOf H pk S.msg)) S (send7 H pk t (V (muOf H pk S.msg)) S M)) := by
    split_ifs with h
    · rfl
    · have hT : TrueLow (V (muOf H pk S.msg)) S M := by rw [hM' h]; exact trueLow_send6
      rw [send7_agree hA hF hE1 hT, send8_agree hA hF h (good8_send7 hT)]
  rw [hm8]
  generalize hN : (if S.E₂ = J then m8 else send8 (V (muOf H pk S.msg)) S (send7 H pk t (V (muOf H pk S.msg)) S M)) = N
  have hG : Takes6 (V (muOf H pk S.msg)) S M → Takes8 H pk t (V (muOf H pk S.msg)) S M N →
      Good9 H pk t (V (muOf H pk S.msg)) S M N := by
    intro h6 h8
    by_cases h : S.E₂ = J
    · rw [hM6 h] at h6 h8 ⊢
      rw [← hN, if_pos h] at h8 ⊢
      exact good9_of_takes hok h h6 h8
    · rw [← hN, if_neg h]
      have hT : TrueLow (V (muOf H pk S.msg)) S M := by rw [hM' h]; exact trueLow_send6
      exact good9_send8 hT _
  have hT6 : Takes6 (V (muOf H pk S.msg)) S M → TrueLow (V (muOf H pk S.msg)) S M := by
    intro h6
    by_cases h : S.E₂ = J
    · rw [hM6 h] at h6 ⊢; exact trueLow_of_takes6 hok h h6
    · rw [hM' h]; exact trueLow_send6
  by_cases ht : Takes6 (V (muOf H pk S.msg)) S M ∧ Takes8 H pk t (V (muOf H pk S.msg)) S M N
  · have hG' := hG ht.1 ht.2
    have h9 := sound9_agree (A := A) hA hF hE1 hG'
    by_cases h9v : Sound9 H A pk t (V (muOf H pk S.msg)) S M N
    · have hc' : S ∈ b.passed ∧ S.E₁ ≠ J ∧ Takes6 (V' (muOf H pk S.msg)) S M ∧
          Takes8 H pk t (V' (muOf H pk S.msg)) S M N ∧ Sound9 H A pk t (V' (muOf H pk S.msg)) S M N :=
        ⟨hp, hE1, (takes6_agree hA hE1 M).2 ht.1, (takes8_agree hA hF hE1 (hT6 ht.1) N).2 ht.2, h9.2 h9v⟩
      have hc : S ∈ b.passed ∧ S.E₁ ≠ J ∧ Takes6 (V (muOf H pk S.msg)) S M ∧
          Takes8 H pk t (V (muOf H pk S.msg)) S M N ∧ Sound9 H A pk t (V (muOf H pk S.msg)) S M N :=
        ⟨hp, hE1, ht.1, ht.2, h9v⟩
      rw [if_pos hc', if_pos hc, send9_agree hA hF hE1 hG', facts9_agree hA hF hE1 hG'.1]
      refine ⟨rfl, fun y hy => ?_⟩
      rcases hy with hy | ⟨-, hl, hy⟩
      · exact Or.inl hy
      · exact Or.inr ⟨hl, facts9_true hF hG' _ hy⟩
    · rw [if_neg fun h => h9v (h9.1 h.2.2.2.2), if_neg fun h => h9v h.2.2.2.2]
      exact ⟨rfl, fun y hy => Or.inl hy⟩
  · have hc' : ¬ (S ∈ b.passed ∧ S.E₁ ≠ J ∧ Takes6 (V' (muOf H pk S.msg)) S M ∧
        Takes8 H pk t (V' (muOf H pk S.msg)) S M N ∧ Sound9 H A pk t (V' (muOf H pk S.msg)) S M N) := by
      rintro ⟨-, -, h6, h8, -⟩
      have h6' := (takes6_agree hA hE1 M).1 h6
      exact ht ⟨h6', (takes8_agree hA hF hE1 (hT6 h6') N).1 h8⟩
    rw [if_neg hc', if_neg fun h => ht ⟨h.2.2.1, h.2.2.2.1⟩]; exact ⟨rfl, fun y hy => Or.inl hy⟩

/-- A check of tags answers alike: it reads the other evaluator's claims on listed attempts alone, where the two values
agree on the check of an honest verifier, and it changes no book. -/
theorem respond_check {S : Session} {W : Party} {l : List (Item × Claim)}
    (hf : S ∈ b.passed → Fine H pk t J V V' S) :
    respond H A pk t J V' held' (.check S W l) b = respond H A pk t J V held (.check S W l) b := by
  simp only [respond]
  by_cases h : S ∈ b.passed ∧ (W = S.E₁ ∨ W = S.E₂) ∧ W ≠ J
  · rw [if_pos h, if_pos h]
    have e : (fun x : Item × Claim => decide (S.Lists x.1 ∧ (V' (muOf H pk S.msg)).ok (S.other W) W x.1 x.2)) =
        fun x => decide (S.Lists x.1 ∧ (V (muOf H pk S.msg)).ok (S.other W) W x.1 x.2) := by
      funext x
      exact decide_eq_decide.2 (and_congr_right fun hl => (hf h.1).1.ok x.1 hl _ _ x.2 h.2.2)
    simp only [okCount, e]
  · rw [if_neg h, if_neg h]
end Respond
end Reads
end Stateless.Sessions
