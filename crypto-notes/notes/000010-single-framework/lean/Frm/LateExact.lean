import Frm.LateTwice
import Frm.QuoLss
namespace Frm.Late.Twice
open Comp Arith
variable {K : Type} [FinT K] [Nonempty K] (z : K) {δ : Rat}

/-- The first f parties are corrupt, and sets have at least T members. -/
def pol (T f : Nat) : Pol Nat := ⟨fun j => decide (j < f), fun W => W.Nodup ∧ T ≤ W.length⟩
/-- The next e parties are resettable, and a session names a set among the holders. -/
def place (f e : Nat) (quo : List Nat → List Nat → Prop) (named : Bool) : Par Nat :=
  ⟨fun H W => W ⊆ H, quo, fun j => decide (f ≤ j ∧ j < f + e), named⟩

theorem few {n a b : Nat} {p : Nat → Bool} (h : ∀ j, p j = true → a ≤ j ∧ j < a + b) : ((List.range n).filter p).length ≤ b := by
  have := Comp.Late.len_le (m := List.range' a b) ((List.nodup_range (n := n)).filter p) fun j hj =>
    List.mem_range'_1.2 (h j (List.mem_filter.1 hj).2)
  rwa [List.length_range'] at this
omit [FinT K] [Nonempty K] in
theorem meets_place {n T t f e quo named} (hq : ∀ W V, (pol T f).ok W → quo W V → V.Nodup ∧ t ≤ V.length) (h : n + f + e < 2 * t) :
    Meets (prg (List.range n) z) (pol T f) (place f e quo named) :=
  meets_of_count _ _ _ (fun _ _ _ _ x _ => by
    cases x; exact ⟨Nat.le_of_eq List.length_range, few (a := 0) fun j x => by simpa [pol] using x, few fun j x => of_decide_eq_true x⟩)
    (fun _ _ x => x) hq h
/-- The first 2t − n holders together with the last n − t. -/
def other (n t : Nat) : List Nat := List.range (2 * t - n) ++ List.range' t (n - t)
theorem other_ok {n t : Nat} (h : t ≤ n) : (other n t).Nodup ∧ other n t ⊆ List.range n ∧ t ≤ (other n t).length := by
  refine ⟨List.nodup_append.2 ⟨List.nodup_range, List.nodup_range' .., fun a x b y => ?_⟩, fun j x => ?_, ?_⟩
  · have := List.mem_range.1 x; have := List.mem_range'_1.1 y; omega
  · simp only [other, List.mem_append, List.mem_range, List.mem_range'_1] at x ⊢; omega
  · simp only [other, List.length_append, List.length_range, List.length_range']; omega
omit [FinT K] [Nonempty K] in
theorem not_meets {n T t f e quo named} (hf : f < t) (ht : t ≤ n) (h : 2 * t ≤ n + f + e)
    (u : ∀ V : List Nat, V.Nodup → V ⊆ List.range n → t ≤ V.length → ∃ W, (pol T f).ok W ∧ W ⊆ List.range n ∧ quo W V ∧ V ⊆ W) :
    ¬ Meets (prg (List.range n) z) (pol T f) (place f e quo named) := fun m => by
  obtain ⟨W, a⟩ := u (List.range t) List.nodup_range (fun j x => by simp only [List.mem_range] at x ⊢; omega) (Nat.le_of_eq List.length_range.symm)
  obtain ⟨W', a'⟩ := u _ (other_ok ht).1 (other_ok ht).2.1 (other_ok ht).2.2
  obtain ⟨j, x, y, c, r⟩ := m rfl () [] _ (List.range t) (other n t) rfl ⟨W, a.1, a.2.1, a.2.2.1, a.2.2.2, f, List.mem_range.2 hf, by simp [pol]⟩
    ⟨W', a'.1, a'.2.1, a'.2.2.1, a'.2.2.2, if t < n then t else f, by
      simp only [other, List.mem_append, List.mem_range, List.mem_range'_1]; split <;> omega, by simp only [pol]; split <;> simp <;> omega⟩
  simp only [other, pol, place, List.mem_append, List.mem_range, List.mem_range'_1, decide_eq_false_iff_not] at x y c r; omega

/-- **The count is exact for late signer sets.** With n holders, sets of T, f corrupt and e resettable parties, the error is 0
if 2T − n > f + e, and at least 1 − 1/|K| with every simulator if not. -/
theorem late_exact {n T f : Nat} (e : Nat) (hf : f < T) (hT : T ≤ n) :
    let Γ := prg (List.range n) z; let P := pol T f; let Z := place f e whole true
    let I := ideal Γ P (fun _ => z) [] (src Nat K)
    (n + f + e < 2 * T → Realizes 0 (real (List.range n) z P Z) (sim Γ P Z (par z P) _ _) I) ∧
    (2 * T ≤ n + f + e → ∀ δ σ, Realizes δ (real (List.range n) z P Z) σ I → 1 - 1 / (card K : Nat) ≤ δ) :=
  ⟨fun h => quorum_realizes _ (pol T f) (pol T f) (place f e whole true) (par z _) rfl (fun _ _ x => x)
    (meets_place z (fun W V o (q : V = W) => q ▸ o) h) (counts_whole (pol T f) _ _ rfl) _ _,
   fun h _ σ => meets_needed _ z _ _ (not_meets z (quo := whole) hf hT h fun V a b c => ⟨V, ⟨a, c⟩, b, rfl, fun _ x => x⟩) _ σ⟩
/-- **The count is exact for quorums** of t members in sets of T ≥ t. -/
theorem quorum_exact {n T t f : Nat} (e : Nat) (hf : f < t) (ht : t ≤ T) (hT : T ≤ n) :
    let Γ := prg (List.range n) z; let P := pol T f; let Z := place f e (Quo.atLeast t) false
    let I := ideal Γ (quorumPol P Z) (fun _ => z) [] (src Nat K)
    (n + f + e < 2 * t → Realizes 0 (real (List.range n) z P Z) (sim Γ P Z (par z P) _ _) I) ∧
    (2 * t ≤ n + f + e → ∀ δ σ, Realizes δ (real (List.range n) z P Z) σ I → 1 - 1 / (card K : Nat) ≤ δ) :=
  ⟨fun h => quorum_realizes _ _ _ _ (par z _) rfl (fun _ _ x => x) (meets_place z (fun _ _ _ q => ⟨q.1, q.2.2⟩) h)
    (counts_quorum _ _ _ rfl) _ _,
   fun h _ σ => meets_needed _ z _ _ (not_meets z hf (Nat.le_trans ht hT) h fun V a b c =>
    ⟨List.range n, ⟨List.nodup_range, by rwa [List.length_range]⟩, fun _ x => x, ⟨a, b, c⟩, b⟩) _ σ⟩
/-- For an error below 1 − 1/|K|, a simulator exists exactly if 2T − n > f + e. -/
theorem late_iff {n T f : Nat} (e : Nat) (hf : f < T) (hT : T ≤ n) (h0 : 0 ≤ δ) (h1 : δ < 1 - 1 / (card K : Nat)) :
    (∃ σ, Realizes δ (real (List.range n) z (pol T f) (place f e whole true)) σ
      (ideal (prg (List.range n) z) (pol T f) (fun _ => z) [] (src Nat K))) ↔ n + f + e < 2 * T :=
  ⟨fun ⟨σ, h⟩ => Nat.lt_of_not_le fun x => Rat.not_le.2 h1 ((late_exact z e hf hT).2 x δ σ h),
   fun h => ⟨_, ((late_exact z e hf hT).1 h).mono h0⟩⟩
/-- With all signers but one corrupt, a simulator exists exactly for a fixed set and no resets. -/
theorem all_but_one {n f : Nat} (e : Nat) (hT : f + 1 ≤ n) (h0 : 0 ≤ δ) (h1 : δ < 1 - 1 / (card K : Nat)) :
    (∃ σ, Realizes δ (real (List.range n) z (pol (f + 1) f) (place f e whole true)) σ
      (ideal (prg (List.range n) z) (pol (f + 1) f) (fun _ => z) [] (src Nat K))) ↔ n = f + 1 ∧ e = 0 :=
  (late_iff z e (Nat.lt_succ_self f) hT h0 h1).trans (by omega)
/-- For each placement and each policy that counts the approvals, a simulator exists exactly under the premise on quorums. -/
theorem meets_iff {Pt : Type} (H : List Pt) (P P' : Pol Pt) (Z : Par Pt) (hP : Counts true Bool P P' Z) (h0 : 0 ≤ δ)
    (h1 : δ < 1 - 1 / (card K : Nat)) :
    (∃ σ, Realizes δ (real H z P Z) σ (ideal (prg H z) P' (fun _ => z) [] (src Pt K))) ↔ Meets (prg H z) P Z :=
  ⟨fun ⟨σ, h⟩ => Classical.byContradiction fun x => Rat.not_le.2 h1 (meets_needed H z P Z x P' σ h),
   fun h => ⟨_, (quorum_realizes (prg H z) P P' Z (par z P) rfl (fun _ _ x => x) h hP [] (src Pt K)).mono h0⟩⟩

end Frm.Late.Twice
