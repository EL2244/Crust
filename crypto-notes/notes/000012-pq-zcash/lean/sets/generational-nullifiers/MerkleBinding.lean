import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
/-! Lemma 3, for any node hash h and a set C of its calls with no collision: paths bind, an update with the same siblings gives
the new root, roots bind, and a gap witness through a leaf of four keys excludes a key. -/
namespace Merkle
variable {K : Type} (h : K → K → K)

def up (f : ℕ → K) : ℕ → K := fun i => h (f (2*i)) (f (2*i+1))
def root : ℕ → (ℕ → K) → K
  | 0, f => f 0
  | d+1, f => root d (up h f)
def climb : ℕ → K → List K → K
  | _, v, [] => v
  | i, v, s :: ss => climb (i/2) (if i % 2 = 0 then h v s else h s v) ss

variable (C : K → K → Prop)
/-- C holds the node calls of the tree, or of the path -/
def TreeIn : ℕ → (ℕ → K) → Prop
  | 0, _ => True
  | d+1, f => (∀ i < 2 ^ d, C (f (2*i)) (f (2*i+1))) ∧ TreeIn d (up h f)
def PathIn : ℕ → K → List K → Prop
  | _, _, [] => True
  | i, v, s :: ss => (if i % 2 = 0 then C v s else C s v) ∧ PathIn (i/2) (if i % 2 = 0 then h v s else h s v) ss

variable {C} (inj : ∀ a b c d, C a b → C c d → h a b = h c d → a = c ∧ b = d)
include inj

theorem path_update : ∀ (ss : List K) (f : ℕ → K) (i : ℕ) (v : K), i < 2 ^ ss.length →
    TreeIn h C ss.length f → PathIn h C i v ss → climb h i v ss = root h ss.length f →
    v = f i ∧ ∀ v', climb h i v' ss = root h ss.length (Function.update f i v')
  | [], f, i, v, hi, _, _, e => by
    have : i = 0 := by simpa using hi
    subst this
    exact ⟨e, fun v' => by simp [climb, root]⟩
  | s :: ss, f, i, v, hi, t, p, e => by
    have hi' : i / 2 < 2 ^ ss.length := by
      rw [List.length_cons, Nat.pow_succ] at hi; omega
    obtain ⟨a, b⟩ := path_update ss (up h f) (i/2) _ hi' t.2 p.2 e
    have tc := t.1 _ hi'
    have pc := p.1
    by_cases c : i % 2 = 0
    · have e0 : 2 * (i/2) = i := by omega
      simp only [c, if_true, up, e0] at a tc pc
      obtain ⟨a1, a2⟩ := inj _ _ _ _ pc tc a
      refine ⟨a1, fun v' => ?_⟩
      simp only [climb, c, if_true, List.length_cons, root, b]
      congr 1; funext j
      by_cases cj : j = i / 2
      · subst cj; simp [up, e0, a2]
      · have : 2*j ≠ i := by omega
        have : 2*j+1 ≠ i := by omega
        simp [up, *]
    · have e0 : 2 * (i/2) + 1 = i := by omega
      have e1 : 2 * (i/2) ≠ i := by omega
      simp only [c, if_false, up, e0] at a tc pc
      obtain ⟨a1, a2⟩ := inj _ _ _ _ pc tc a
      refine ⟨a2, fun v' => ?_⟩
      simp only [climb, c, if_false, List.length_cons, root, b]
      congr 1; funext j
      by_cases cj : j = i / 2
      · subst cj; simp [up, e0, e1, a1]
      · have : 2*j ≠ i := by omega
        have : 2*j+1 ≠ i := by omega
        simp [up, *]

theorem root_inj : ∀ (d : ℕ) (f g : ℕ → K), TreeIn h C d f → TreeIn h C d g → root h d f = root h d g → ∀ i < 2 ^ d, f i = g i
  | 0, f, g, _, _, e, i, hi => by
    have : i = 0 := by simpa using hi
    subst this; exact e
  | d+1, f, g, s, t, e, i, hi => by
    have hi' : i / 2 < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
    obtain ⟨a, b⟩ := inj _ _ _ _ (s.1 _ hi') (t.1 _ hi') (root_inj d _ _ s.2 t.2 e (i/2) hi')
    rcases Nat.mod_two_eq_zero_or_one i with c | c
    · have e0 : 2 * (i/2) = i := by omega
      rwa [e0] at a
    · have e0 : 2 * (i/2) + 1 = i := by omega
      rwa [e0] at b

/-- A gap witness against a table with sorted entries u 0 .. u (3*2^d). The opened leaf w does not collide with leaf j. -/
theorem gap_witness [LinearOrder K] (hl : (Fin 4 → K) → K)
    (u : ℕ → K) (ss : List K) (sorted : ∀ a b, a ≤ b → b ≤ 3 * 2 ^ ss.length → u a ≤ u b)
    (j : ℕ) (hj : j < 2 ^ ss.length) (w : Fin 4 → K) (k : Fin 3) (x : K)
    (hinj : hl w = hl (fun c => u (3*j + c)) → w = fun c : Fin 4 => u (3*j + c))
    (t : TreeIn h C ss.length fun j => hl (fun c => u (3*j + c))) (p : PathIn h C j (hl w) ss)
    (path : climb h j (hl w) ss = root h ss.length (fun j => hl (fun c => u (3*j + c))))
    (lo : w k.castSucc < x) (hi : x < w k.succ) : ∀ a ≤ 3 * 2 ^ ss.length, u a ≠ x := by
  have e := hinj (path_update h inj ss _ j _ hj t p path).1
  subst e
  intro a ha ex
  have := k.2
  simp only [Fin.val_castSucc, Fin.val_succ] at lo hi
  by_cases c : a ≤ 3*j + k
  · exact absurd (ex ▸ sorted a _ c (by omega)) (not_le.mpr lo)
  · exact absurd (ex ▸ sorted (3*j + (k+1)) a (by omega) ha) (not_le.mpr hi)

#print axioms path_update
#print axioms root_inj
#print axioms gap_witness
end Merkle
