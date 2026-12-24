import LowerBounds.Timelock.Proof.Kem.Count
/-! Programs over the KEM, seen as programs over key generation. -/

namespace LowerBounds.Timelock.Kem

open Finset LowerBounds.Timelock
open scoped Classical

variable {K Pb Rho Ct Sk Q Y O O' : Type*}

theorem decaps_enc (θ : Encaps Pb Rho Ct Sk) (ek : Pb) (z : Rho) : decaps θ ek (θ.1 ek z) = some (θ.2 ek z) := by
  have h : ∃ z', θ.1 ek z' = θ.1 ek z := ⟨z, rfl⟩
  unfold decaps; rw [dif_pos h, (θ.1 ek).injective h.choose_spec]

theorem run_bind (H : Q → Y) : ∀ (P : Tree Q Y O) (f : O → Tree Q Y O'), Tree.run H (bind P f) = Tree.run H (f (Tree.run H P))
  | .ret _, _ => rfl
  | .ask x k, f => by simp only [bind, Tree.run]; exact run_bind H _ f

theorem calls_bind (H : Q → Y) : ∀ (P : Tree Q Y O) (f : O → Tree Q Y O'),
    Tree.calls H (bind P f) = Tree.calls H P ++ Tree.calls H (f (Tree.run H P))
  | .ret _, _ => rfl
  | .ask x k, f => by simp only [bind, Tree.run, Tree.calls, List.cons_append]; rw [calls_bind H _ f]

theorem AtMost.mono : ∀ {P : Tree Q Y O} {n n' : ℕ}, AtMost P n → n ≤ n' → AtMost P n'
  | .ret _, _, _, _, _ => trivial
  | .ask _ _, _, _, h, hn => ⟨by have := h.1; omega, fun y => AtMost.mono (h.2 y) (by omega)⟩

theorem AtMost.len (H : Q → Y) : ∀ {P : Tree Q Y O} {n : ℕ}, AtMost P n → (Tree.calls H P).length ≤ n
  | .ret _, _, _ => Nat.zero_le _
  | .ask x _, _, h => by have := AtMost.len H (h.2 (H x)); have := h.1; simp only [Tree.calls, List.length_cons]; omega

theorem AtMost.bind : ∀ {P : Tree Q Y O} {f : O → Tree Q Y O'} {a b : ℕ}, AtMost P a → (∀ o, AtMost (f o) b) → AtMost (bind P f) (a + b)
  | .ret o, _, _, _, _, hf => (hf o).mono (Nat.le_add_left _ _)
  | .ask _ _, _, a, b, h, hf => ⟨by have := h.1; omega, fun y =>
      (AtMost.bind (h.2 y) hf).mono (by have := h.1; omega)⟩

theorem take_congr (H H' : Q → Y) : ∀ (P : Tree Q Y O) (t : ℕ), (∀ q ∈ (Tree.calls H P).take t, H q = H' q) →
    (Tree.calls H P).take (t + 1) = (Tree.calls H' P).take (t + 1)
  | .ret _, _, _ => rfl
  | .ask _ _, 0, _ => by simp [Tree.calls]
  | .ask x k, t + 1, h => by
    have hx : H x = H' x := h x (by simp [Tree.calls])
    simp only [Tree.calls, List.take_succ_cons]
    rw [← hx, take_congr H H' (k (H x)) t fun q hq => h q (by simp [Tree.calls, hq])]


def xs (L : List (Query K Pb Rho Ct)) : List K := L.filterMap xOf

noncomputable def toTree (θ : Encaps Pb Rho Ct Sk) : Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) O → Tree K Pb O
  | .ret o => .ret o
  | .ask (.gen x) k => .ask x fun y => toTree θ (k (.pk y))
  | .ask (.dec x c) k => .ask x fun y => toTree θ (k (.key (decaps θ y c)))
  | .ask (.cipher ek z) k => toTree θ (k (.ct (θ.1 ek z)))
  | .ask (.session ek z) k => toTree θ (k (.key (some (θ.2 ek z))))

theorem toTree_spec (Γ : K → Pb) (θ : Encaps Pb Rho Ct Sk) : ∀ P : Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) O,
    Tree.run Γ (toTree θ P) = Tree.run (answer Γ θ) P ∧ Tree.calls Γ (toTree θ P) = xs (Tree.calls (answer Γ θ) P)
  | .ret _ => ⟨rfl, rfl⟩
  | .ask (.gen x) k => by
    have := toTree_spec Γ θ (k (.pk (Γ x)))
    simp only [toTree, Tree.run, Tree.calls, answer, xs, List.filterMap_cons, xOf] at this ⊢
    exact ⟨this.1, by rw [this.2]⟩
  | .ask (.dec x c) k => by
    have := toTree_spec Γ θ (k (.key (decaps θ (Γ x) c)))
    simp only [toTree, Tree.run, Tree.calls, answer, xs, List.filterMap_cons, xOf] at this ⊢
    exact ⟨this.1, by rw [this.2]⟩
  | .ask (.cipher ek z) k => by
    have := toTree_spec Γ θ (k (.ct (θ.1 ek z)))
    simp only [toTree, Tree.run, Tree.calls, answer, xs, List.filterMap_cons, xOf] at this ⊢
    exact this
  | .ask (.session ek z) k => by
    have := toTree_spec Γ θ (k (.key (some (θ.2 ek z))))
    simp only [toTree, Tree.run, Tree.calls, answer, xs, List.filterMap_cons, xOf] at this ⊢
    exact this

end LowerBounds.Timelock.Kem
