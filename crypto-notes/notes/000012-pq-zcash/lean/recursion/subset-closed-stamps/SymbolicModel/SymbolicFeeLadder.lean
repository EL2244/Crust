import Mathlib.Order.Monotone.Basic
/-! Fee ladder in a symbolic (Dolev-Yao) model: free term algebra, so the
hash is injective and one-way and signatures are unforgeable by construction. -/
namespace SymbolicFeeLadder.LadderAlgebra

inductive Tm
  | secret (n : Nat) | num (n : Nat) | hash (tweak : Nat) (t : Tm) | pair (a b : Tm)
  | sig (k m : Tm)
  deriving DecidableEq
open Tm

/-- what an adversary can build from the terms in Kn -/
inductive Der (Kn : Tm → Prop) : Tm → Prop
  | known {t} : Kn t → Der Kn t
  | num (n) : Der Kn (num n)
  | hash (j) {t} : Der Kn t → Der Kn (hash j t)
  | pair {a b} : Der Kn a → Der Kn b → Der Kn (pair a b)
  | fst {a b} : Der Kn (pair a b) → Der Kn a
  | snd {a b} : Der Kn (pair a b) → Der Kn b
  | sign {k m} : Der Kn k → Der Kn m → Der Kn (sig k m)
  | msg {k m} : Der Kn (sig k m) → Der Kn m

/-- Shows t u: u can be read off t -/
inductive Shows : Tm → Tm → Prop
  | refl (t) : Shows t t
  | fst {a b u} : Shows a u → Shows (pair a b) u
  | snd {a b u} : Shows b u → Shows (pair a b) u
  | msg {k m u} : Shows m u → Shows (sig k m) u

/-- hash a level-k value down to level 0; the step into level j has tweak j -/
def down : Nat → Tm → Tm
  | 0, w => w
  | k+1, w => down k (hash k w)

/-- value d levels below the top K -/
def rung (K : Nat) (top : Tm) : Nat → Tm
  | 0 => top
  | d+1 => hash (K - (d+1)) (rung K top d)
/-- z_k, with z_K = top -/
def z (K : Nat) (top : Tm) (k : Nat) : Tm := rung K top (K - k)

theorem z_step {K k : Nat} (top : Tm) (h : k < K) : z K top k = hash k (z K top (k+1)) := by
  unfold z
  rw [show K - k = (K - (k+1)) + 1 by omega, rung, show K - (K - (k+1) + 1) = k by omega]

theorem z_top (K : Nat) (top : Tm) : z K top K = top := by simp [z, rung]

/-- Acceptance: level k is at most K and the value is z_k, provided the top is not itself a
ladder hash at tweak K (a secret, or a hash under another tag). -/
theorem accept_iff {K : Nat} {top : Tm} (ht : ∀ w, top ≠ hash K w) :
    ∀ k w, down k w = z K top 0 ↔ k ≤ K ∧ w = z K top k
  | 0, w => by simp [down]
  | k+1, w => by
    rw [down, accept_iff ht]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_eq_of_le h1 with h | rfl
      · rw [z_step top h] at h2; exact ⟨h, by injection h2⟩
      · exact absurd (h2.trans (z_top _ _)).symm (ht w)
    · rintro ⟨h1, rfl⟩; exact ⟨by omega, (z_step top h1).symm⟩

/-- Without that proviso a signer passes level K+1: the verifier must check k ≤ K
itself when the top of the chain is not proved well formed. -/
theorem cap_needed (K : Nat) (w : Tm) : down (K+1) w = z K (hash K w) 0 := by
  have : ∀ k, k ≤ K → down k (z K (hash K w) k) = z K (hash K w) 0 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro h; rw [down, ← z_step _ h]; exact ih (by omega)
  simpa [down, z_top] using this K (Nat.le_refl _)

variable (K m sd sk : Nat) (Signed : Tm → Prop)

/-- terms that must stay out of reach: rungs above m, the signing key, unsigned signatures -/
def Bad (u : Tm) : Prop :=
  (∃ j, m < j ∧ j ≤ K ∧ u = z K (secret sd) j) ∨ u = secret sk ∨
    ∃ x, u = sig (secret sk) x ∧ ¬ Signed x

theorem z_shape (j : Nat) (h : j ≤ K) : z K (secret sd) j = secret sd ∨
    (j < K ∧ z K (secret sd) j = hash j (z K (secret sd) (j+1))) := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact .inr ⟨h, z_step _ h⟩
  · exact .inl (z_top _ _)

theorem safe {Kn : Tm → Prop} (hK : ∀ t u, Kn t → Shows t u → ¬ Bad K m sd sk Signed u) {t}
    (h : Der Kn t) : ∀ u, Shows t u → ¬ Bad K m sd sk Signed u := by
  induction h with
  | known h => exact fun u => hK _ u h
  | num n =>
    rintro u ⟨⟩ (⟨j, -, h2, h3⟩ | h | ⟨x, h, -⟩)
    · rcases z_shape K sd j h2 with e | ⟨-, e⟩ <;> rw [e] at h3 <;> cases h3
    all_goals cases h
  | hash i _ ih =>
    rintro u ⟨⟩ (⟨j, h1, h2, h3⟩ | h | ⟨x, h, -⟩)
    · rcases z_shape K sd j h2 with e | ⟨h4, e⟩ <;> rw [e] at h3
      · cases h3
      · injection h3 with _ h3
        exact ih _ (.refl _) (.inl ⟨j+1, by omega, h4, h3⟩)
    all_goals cases h
  | pair _ _ iha ihb =>
    rintro u (_ | h | h)
    · rintro (⟨j, -, h2, h3⟩ | h | ⟨x, h, -⟩)
      · rcases z_shape K sd j h2 with e | ⟨-, e⟩ <;> rw [e] at h3 <;> cases h3
      all_goals cases h
    · exact iha u h
    · exact ihb u h
  | fst _ ih => exact fun u h => ih u (.fst h)
  | snd _ ih => exact fun u h => ih u (.snd h)
  | sign _ _ ihk ihm =>
    rintro u (_ | _ | _ | h)
    · rintro (⟨j, -, h2, h3⟩ | h | ⟨x, h, -⟩)
      · rcases z_shape K sd j h2 with e | ⟨-, e⟩ <;> rw [e] at h3 <;> cases h3
      · cases h
      · injection h with h _
        exact ihk _ (.refl _) (.inr (.inl h))
    · exact ihm u h
  | msg _ ih => exact fun u h => ih u (.msg h)

/-- The verifier's check on (rest, base, z0, signature, level k, value w). -/
def Accept (rest : Tm) (base : Nat) (z0 σ : Tm) (k : Nat) (w : Tm) : Prop :=
  σ = sig (secret sk) (pair rest (pair (num base) z0)) ∧ down k w = z0

/-- Monotonicity. The owner signed one message and released no rung above m. Whatever the
adversary gets accepted has the signed fields, a level k ≤ min m K, and a fee between the signed
base fee and the highest fee released. Kn may hold anything else (other ladders, other keys). -/
theorem ladder {Kn : Tm → Prop} (rest : Tm) (base : Nat) (fee : Nat → Nat → Nat)
    (hf : Monotone (fee base))
    (hK : ∀ t u, Kn t → Shows t u →
      ¬ Bad K m sd sk (· = pair rest (pair (num base) (z K (secret sd) 0))) u)
    {rest' base' z0 σ k w} (hσ : Der Kn σ) (hw : Der Kn w) (h : Accept sk rest' base' z0 σ k w) :
    rest' = rest ∧ base' = base ∧ k ≤ m ∧ k ≤ K ∧ w = z K (secret sd) k ∧
      fee base 0 ≤ fee base' k ∧ fee base' k ≤ fee base m := by
  have e : pair rest' (pair (num base') z0) = pair rest (pair (num base) (z K (secret sd) 0)) :=
    Classical.byContradiction fun hn =>
      safe K m sd sk _ hK hσ _ (.refl _) (.inr (.inr ⟨_, h.1, hn⟩))
  injection e with e1 e2
  injection e2 with e2 e3
  injection e2 with e2
  obtain ⟨h1, h2⟩ := (accept_iff (K := K) (top := secret sd) (fun _ h => by cases h) k w).1
    (h.2.trans e3)
  have h3 : k ≤ m := Nat.le_of_not_lt fun hlt =>
    safe K m sd sk _ hK hw _ (.refl _) (.inl ⟨k, hlt, h1, h2⟩)
  subst e2
  exact ⟨e1, rfl, h3, h1, h2, hf (Nat.zero_le _), hf h3⟩

/-- Lowering is always possible, so the fee stays malleable downwards; with m = K, a holder of
the chain seed reaches every level. -/
theorem lower {Kn : Tm → Prop} {top : Tm} (hm : m ≤ K) (h : Der Kn (z K top m)) :
    ∀ k, k ≤ m → Der Kn (z K top k) := by
  intro k hk
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  induction d with
  | zero => exact h
  | succ d ih => exact ih (by omega) (by rw [z_step top (by omega)]; exact .hash _ h) (by omega)

theorem z_inj {i j : Nat} (hi : i ≤ K) (hj : j ≤ K)
    (h : z K (secret sd) i = z K (secret sd) j) : i = j := by
  rcases Nat.lt_or_eq_of_le hi with a | rfl <;> rcases Nat.lt_or_eq_of_le hj with b | rfl
  · rw [z_step _ a, z_step _ b] at h; injection h
  · rw [z_step _ a, z_top] at h; cases h
  · rw [z_step _ b, z_top] at h; cases h
  · rfl

/-- The hypothesis of ladder holds for the honest broadcast (signature, z_m). -/
theorem honest_ok (hm : m ≤ K) (hne : sd ≠ sk) (r base : Nat) (t u : Tm)
    (ht : t = sig (secret sk) (pair (num r) (pair (num base) (z K (secret sd) 0)))
      ∨ t = z K (secret sd) m) (hu : Shows t u) :
    ¬ Bad K m sd sk (· = pair (num r) (pair (num base) (z K (secret sd) 0))) u := by
  have low : ∀ i, i ≤ m → ∀ u, Shows (z K (secret sd) i) u →
      ¬ Bad K m sd sk (· = pair (num r) (pair (num base) (z K (secret sd) 0))) u := by
    intro i hi u hu
    have : u = z K (secret sd) i := by
      rcases z_shape K sd i (by omega) with e | ⟨-, e⟩ <;> rw [e] at hu ⊢ <;> cases hu <;> rfl
    subst this
    rintro (⟨j, h1, h2, h3⟩ | h | ⟨x, h, -⟩)
    · have := z_inj K sd (by omega) h2 h3; omega
    · rcases z_shape K sd i (by omega) with e | ⟨-, e⟩ <;> rw [e] at h
      · injection h with h; exact hne h
      · cases h
    · rcases z_shape K sd i (by omega) with e | ⟨-, e⟩ <;> rw [e] at h <;> cases h
  rcases ht with rfl | rfl
  · have body := safe K m sd sk _ (Kn := (· = z K (secret sd) 0))
      (fun t u h => by subst h; exact low 0 (Nat.zero_le _) u)
      (.pair (.num r) (.pair (.num base) (.known rfl)))
    cases hu with
    | refl =>
      rintro (⟨j, -, h2, h3⟩ | h | ⟨x, h, hn⟩)
      · rcases z_shape K sd j h2 with e | ⟨-, e⟩ <;> rw [e] at h3 <;> cases h3
      · cases h
      · injection h with _ h; exact hn h.symm
    | msg h => exact body u h
  · exact low m (Nat.le_refl _) u hu

/-- The honest broadcast is accepted at level m, so the bound k ≤ m is met with equality. -/
theorem honest_accepted (hm : m ≤ K) (rest : Tm) (base : Nat) :
    Accept sk rest base (z K (secret sd) 0) (sig (secret sk) (pair rest (pair (num base) (z K (secret sd) 0))))
      m (z K (secret sd) m) :=
  ⟨rfl, (accept_iff (fun _ h => by cases h) _ _).2 ⟨hm, rfl⟩⟩

/-- With the signing key, any base is accepted at any level, on a chain of the adversary's own. -/
theorem key_leak (r base k : Nat) : ∃ z0 σ w, Der (· = secret sk) σ ∧ Der (· = secret sk) w ∧
    Accept sk (num r) base z0 σ k w := by
  have d : ∀ k w, Der (· = secret sk) w → Der (· = secret sk) (down k w) := by
    intro k; induction k with
    | zero => exact fun _ h => h
    | succ k ih => exact fun w h => ih _ (.hash k h)
  exact ⟨_, _, num 0, .sign (.known rfl) (.pair (.num r) (.pair (.num base) (d k _ (.num 0)))), .num 0, rfl, rfl⟩

/-- A link that can be read off any message, even one signed under another key, is known. -/
theorem link_leak {Kn : Tm → Prop} {t u : Tm} (h : Der Kn t) (s : Shows t u) : Der Kn u := by
  induction s with
  | refl => exact h
  | fst _ ih => exact ih h.fst
  | snd _ ih => exact ih h.snd
  | msg _ ih => exact ih h.msg

#print axioms ladder
#print axioms key_leak
end SymbolicFeeLadder.LadderAlgebra
