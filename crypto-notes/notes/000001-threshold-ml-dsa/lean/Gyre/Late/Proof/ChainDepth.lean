import Gyre.Engine.Proof.Guard
import Gyre.Engine.Proof.Run
/-! # Challenges come early in a program -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical
variable {p : Setup} {S α : Type}

/-- Each challenge of the program stands before place `n`. -/
def Early : Plan S → ℕ → Prop
  | .sum _ k, n => ∀ o, Early (k o) (n - 1)
  | .coin k, n => 0 < n ∧ ∀ r, Early (k r) (n - 1)
  | .echo k, n | .tell _ k, n => Early k (n - 1)
  | .show _ _ k, n => ∀ o, Early (k o) (n - 1)
  | .lock k, n => Early k n
  | .ask k, n => ∀ m, Early (k m) (n - 1)
  | _, _ => True
theorem Early.mono {c : Plan S} {n m : ℕ} (h : Early c n) (hm : n ≤ m) : Early c m := by
  induction c generalizing n m with
  | sum _ k ih => exact fun o => ih o (h o) (by omega)
  | coin k ih => exact ⟨h.1.trans_le hm, fun o => ih o (h.2 o) (by omega)⟩
  | echo k ih => exact ih h (by omega)
  | tell _ k ih => exact ih h (by omega)
  | «show» _ _ k ih => exact fun o => ih o (h o) (by omega)
  | lock k ih => exact ih h hm
  | ask k ih => exact fun o => ih o (h o) (by omega)
  | store => trivial
  | stop => trivial
theorem Early.after {c : Plan S} {n : ℕ} (h : Early c n) (e : Event p) : Early (c.after e).1 (n - 1) := by
  have : Early (c.pre e) (n - 1) := by
    cases c <;> cases e <;> first | exact True.intro | exact h.2 _ | exact h _ | exact h
  rw [Plan.after_eq]
  cases hc : c.pre e <;> rw [hc] at this <;> exact this
theorem Early.lt {c : Plan S} {n : ℕ} (h : Early c n) (V : View p) (hV : (c.run V).1.front.1 = 1) : V.length < n := by
  induction V generalizing c n with
  | nil => rw [Plan.run_nil] at hV; cases c <;> first | exact h.1 | cases hV
  | cons e V ih => rw [Plan.run_cons] at hV; have := ih (h.after e) hV; simp only [List.length_cons]; omega
theorem early_post {c : Plan S} {b : Bool} (h : Post c b) : Early c 0 := by
  induction c generalizing b with
  | echo k ih => exact ih h
  | tell _ k ih => exact ih h.2
  | «show» _ _ k ih => exact fun o => ih o (h.2 o)
  | ask k ih => exact fun o => ih o (h o)
  | store => trivial
  | stop => trivial
  | _ => exact h.elim
/-- At most `n` rounds on each branch. -/
def Short : Circ S α → ℕ → Prop | .ret _, _ => True | .ask _ k, n => 0 < n ∧ ∀ o, Short (k o) (n - 1)
variable [CommRing S] [Algebra Fq S]
theorem early_bySums (k : α → List (Engine.Claim S) → Plan S) {m : ℕ} (hk : ∀ a cs, Early (k a cs) m) (c : Circ S α) {n : ℕ}
    (hc : Short c n) (cs) : Early (bySums k c cs) (n + m) := by
  induction c generalizing cs n with
  | ret a => exact (hk a cs).mono (by omega)
  | ask r c ih => exact fun o => (ih o (hc.2 o) _).mono (by have := hc.1; omega)
theorem early_folds (τ : ℕ → S) (k : Plan S) (hk : Post k false) (i m : ℕ) (w X Y Z) : Early (folds τ k i m w X Y Z) (2 * i + 2) := by
  have e (r : Ext Fq) (F G : ℕ → Ext S) (E : Ext S) : Early (ends k r F G E) 0 := by
    unfold ends
    split
    · trivial
    · intro o
      by_cases h : endsMeet o
      · rw [lockIf_pos k h]; exact early_post (c := k) hk
      · rw [lockIf_neg k h]; trivial
  have last (X Y : ℕ → Ext S) (Z : Ext S) : Early (lastFold τ k X Y Z) 2 := by
    refine fun o => ⟨by omega, fun r => e _ _ _ _⟩
  induction i generalizing m w X Y Z with
  | zero => rw [folds_last _ _ _ _ (.inl rfl)]; exact last X Y Z
  | succ i ih =>
    match m with
    | m + 2 => rw [folds_succ]; exact fun o => ⟨by omega, fun r => (ih _ _ _ _ _).mono (by omega)⟩
    | 0 => rw [folds_last _ _ _ _ (.inr (by omega))]; exact (last X Y Z).mono (by omega)
    | 1 => rw [folds_last _ _ _ _ (.inr (by omega))]; exact (last X Y Z).mono (by omega)
theorem early_check (τ : ℕ → S) (cs : List (Engine.Claim S)) (k : Plan S) (hk : Post k false) : Early (check τ cs k) 15 := by
  unfold check
  split
  · trivial
  · exact ⟨by omega, fun γ => early_folds τ k hk 6 _ _ _ _ _⟩
omit [Algebra Fq S] in
theorem short_together (b : Bool) (n : ℕ) (cs : List (Circ S α)) : Short (together b n cs) n := by
  induction n generalizing cs with
  | zero => trivial
  | succ n ih =>
    simp only [together]
    split
    · trivial
    · exact ⟨by omega, fun o => ih _⟩
theorem short_key (κ : KeyTape S) : Short (keyPrepare κ) 2 := by
  refine ⟨by omega, fun o => ?_⟩
  show Short (orVoid _ _) 1
  unfold orVoid
  cases bitsOf 264 256 (nth κ) (o.getD · 0) with
  | none => trivial
  | some b =>
    refine ⟨by omega, fun o' => ?_⟩
    show Short (Option.elim _ _ _) 0
    generalize tritsOf (S := S) _ _ _ _ _ = u
    cases u <;> trivial
theorem early_programIn (Γ : Suite) (H E) (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S) (task : Task p) :
    Early (programIn Γ H E n s1 τ task) (Γ.rounds + 17) := by
  cases task with
  | keygen =>
    simp only [programIn]; split
    · refine (early_bySums _ (fun k cs => early_check _ _ _ ?_) _ (short_key _) _).mono (by omega)
      cases k with
      | none => trivial
      | some k => simp only [Option.elim, Post]; exact post_byShows _ (fun x => by simp [Post]) _ _
    · trivial
  | sign name w B =>
    simp only [programIn]; split
    · exact (early_bySums _ (fun k cs => early_check _ _ _ (post_spend _ _ _ _ _ _ _ none _)) _ (short_together _ _ _) _).mono (by omega)
    · trivial
end Gyre.Late
