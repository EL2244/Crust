import RegisteredClaims.RecordedQueries
/-! Lemma 3 of ledger-registered-claims, for any format of typed points with pointers, and the bounds on the set 𝒫
that follow. -/
namespace HashProofs.CompressedOracleModel
open Finset Function

/-- A format of oracle queries. A point may have a type, and has at most three pointers, none of its own type.
An answer is a digest and a challenge. The bad challenges at a point depend on the records that its pointers reach. -/
structure Format (X Ty Dig Ch : Type*) [Fintype Ch] (ε : ℝ) where
  ty : X → Option Ty
  ptr : X → List (Ty × Dig)
  three : ∀ x, (ptr x).length ≤ 3
  other : ∀ x τ y, ty x = some τ → (τ, y) ∉ ptr x
  Bad : X → Set (X × Dig × Ch) → Finset Ch
  rare : ∀ x R, ((Bad x R).card : ℝ) ≤ ε * Fintype.card Ch

variable {X Ty Dig Ch : Type*} [Fintype Ch] {ε : ℝ} (S : Format X Ty Dig Ch ε)

/-- the records that a walk along pointers from ξ meets in D -/
inductive Format.Walk (D : X → Option (Dig × Ch)) (ξ : X) : X → Dig × Ch → Prop
  | one {x a τ} : (τ, a.1) ∈ S.ptr ξ → S.ty x = some τ → D x = some a → Walk D ξ x a
  | more {x a x' a' τ} : Walk D ξ x a → (τ, a'.1) ∈ S.ptr x → S.ty x' = some τ → D x' = some a' → Walk D ξ x' a'

def Format.Col (D : X → Option (Dig × Ch)) : Prop :=
  ∃ x x' a a' τ, x ≠ x' ∧ S.ty x = some τ ∧ S.ty x' = some τ ∧ D x = some a ∧ D x' = some a' ∧ a.1 = a'.1

/-- the set 𝒫: a collision, or a record whose challenge is bad for what is read from it -/
def Format.Wrong (D : X → Option (Dig × Ch)) : Prop :=
  S.Col D ∨ ∃ ξ a, D ξ = some a ∧ a.2 ∈ S.Bad ξ {r | S.Walk D ξ r.1 r.2}

theorem Format.Walk.mem {D ξ x a} (h : S.Walk D ξ x a) : D x = some a := by cases h <;> assumption

variable [DecidableEq X]

/-- y is neither the digest of a record of the type of ξ nor the value of a pointer of that type -/
def Format.Fresh (D : X → Option (Dig × Ch)) (ξ : X) (y : Dig) : Prop :=
  ∀ τ x b, S.ty ξ = some τ → D x = some b → ¬ (S.ty x = some τ ∧ b.1 = y) ∧ (τ, y) ∉ S.ptr x

theorem Format.walk_iff {D ξ a} (h0 : D ξ = none) (f : S.Fresh D ξ a.1) {η} (hη : η = ξ ∨ ∃ b, D η = some b) (x c) :
    S.Walk (update D ξ (some a)) η x c ↔ S.Walk D η x c := by
  have old : ∀ {x c}, D x = some c → update D ξ (some a) x = some c := fun {x c} h => by
    rw [update_of_ne (by rintro rfl; simp_all)]; exact h
  constructor
  · intro w
    induction w with
    | @one x c τ p t d =>
      by_cases e : x = ξ
      · subst e
        obtain rfl : a = c := by simpa using d
        rcases hη with rfl | ⟨b, hb⟩
        exacts [absurd p (S.other _ _ _ t), absurd p (f τ _ b t hb).2]
      · exact .one p t (by rwa [update_of_ne e] at d)
    | @more x c x' c' τ _ p t d ih =>
      by_cases e : x' = ξ
      · subst e
        obtain rfl : a = c' := by simpa using d
        exact absurd p (f τ _ c t ih.mem).2
      · exact .more ih p t (by rwa [update_of_ne e] at d)
  · intro w
    induction w with
    | one p t d => exact .one p t (old d)
    | more _ p t d ih => exact .more ih p t (old d)

theorem Format.wrong_iff {D ξ a} (h0 : D ξ = none) (f : S.Fresh D ξ a.1)
    (g : a.2 ∉ S.Bad ξ {r | S.Walk D ξ r.1 r.2}) : S.Wrong (update D ξ (some a)) ↔ S.Wrong D := by
  have old : ∀ {x c}, D x = some c → update D ξ (some a) x = some c := fun {x c} h => by
    rw [update_of_ne (by rintro rfl; simp_all)]; exact h
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨x, x', c, c', τ, ne, t, t', d, d', e⟩
    by_cases h : x = ξ
    · subst h
      obtain rfl : a = c := by simpa using d
      rw [update_of_ne ne.symm] at d'
      exact absurd ⟨t', e.symm⟩ (f τ _ _ t d').1
    · rw [update_of_ne h] at d
      by_cases h' : x' = ξ
      · subst h'
        obtain rfl : a = c' := by simpa using d'
        exact absurd ⟨t, e⟩ (f τ _ _ t' d).1
      · exact ⟨x, x', c, c', τ, ne, t, t', d, by rwa [update_of_ne h'] at d', e⟩
  · rintro ⟨x, x', c, c', τ, ne, t, t', d, d', e⟩
    exact ⟨x, x', c, c', τ, ne, t, t', old d, old d', e⟩
  · rintro ⟨η, c, d, b⟩
    by_cases h : η = ξ
    · subst h
      obtain rfl : a = c := by simpa using d
      simp only [S.walk_iff h0 f (.inl rfl)] at b
      exact absurd b g
    · rw [update_of_ne h] at d
      exact ⟨η, c, d, by simpa only [S.walk_iff h0 f (.inr ⟨c, d⟩)] using b⟩
  · rintro ⟨η, c, d, b⟩
    exact ⟨η, c, old d, by simpa only [S.walk_iff h0 f (.inr ⟨c, d⟩)] using b⟩

variable [Fintype X] [Fintype Dig]

omit [DecidableEq X] in
open Classical in
theorem Format.card_stale (D : X → Option (Dig × Ch)) (ξ : X) :
    #{y | ¬ S.Fresh D ξ y} ≤ 3 * size D := by
  let hx : X → Finset Dig := fun x =>
    if S.ty x = S.ty ξ then ((D x).map Prod.fst).toFinset else ((S.ptr x).map Prod.snd).toFinset
  have : ({y | ¬ S.Fresh D ξ y} : Finset Dig) ⊆ (univ.filter fun x => (D x).isSome).biUnion hx := by
    intro y hy
    simp only [Format.Fresh, mem_filter, mem_univ, true_and, not_forall] at hy
    obtain ⟨τ, x, b, t, d, h⟩ := hy
    refine mem_biUnion.2 ⟨x, by simp [d], ?_⟩
    by_cases e : S.ty x = S.ty ξ
    · have := S.other x τ y (e.trans t)
      simp_all [hx]
    · have : (τ, y) ∈ S.ptr x := by by_contra; simp_all
      simp only [hx, e, if_false, List.mem_toFinset, List.mem_map]
      exact ⟨_, this, rfl⟩
  refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ 3 fun x _ => ?_).trans (by rw [mul_comm]; rfl))
  simp only [hx]
  split_ifs
  · cases D x <;> simp
  · exact (List.toFinset_card_le _).trans (by simpa using S.three x)

/-- Lemma 3 -/
theorem Format.flip [Nonempty Dig] [Nonempty Ch] (D : X → Option (Dig × Ch)) (ξ : X) (h0 : D ξ = none) :
    (flips (fun c => S.Wrong (update D ξ c)) : ℝ) / Fintype.card (Dig × Ch) ≤ ε + 3 * size D / Fintype.card Dig := by
  classical
  set B := S.Bad ξ {r | S.Walk D ξ r.1 r.2}
  set H : Finset Dig := {y | ¬ S.Fresh D ξ y}
  have sub : flips (fun c => S.Wrong (update D ξ c)) ≤ #(univ ×ˢ B ∪ H ×ˢ univ : Finset (Dig × Ch)) := by
    refine card_le_card fun a ha => ?_
    by_contra hn
    simp only [mem_union, mem_product, mem_univ, true_and, and_true, not_or, H, mem_filter, not_not] at hn
    refine (mem_filter.1 ha).2 ?_
    show S.Wrong (update D ξ (some a)) ↔ S.Wrong (update D ξ none)
    rw [S.wrong_iff h0 hn.2 hn.1, ← h0, update_eq_self]
  have h1 : (#H : ℝ) ≤ 3 * size D := by
    have : #H ≤ 3 * size D := by simp only [H]; convert S.card_stale D ξ
    exact_mod_cast this
  have h2 : (#B : ℝ) ≤ ε * Fintype.card Ch := S.rare _ _
  have h3 : (flips (fun c => S.Wrong (update D ξ c)) : ℝ) ≤ Fintype.card Dig * #B + #H * Fintype.card Ch := by
    have := sub.trans (card_union_le _ _)
    simp only [card_product, card_univ] at this
    exact_mod_cast this
  have d : (0 : ℝ) < Fintype.card Dig := by exact_mod_cast Fintype.card_pos
  have c : (0 : ℝ) < Fintype.card Ch := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]
  have e : (ε + 3 * size D / Fintype.card Dig) * (Fintype.card Dig * Fintype.card Ch)
      = Fintype.card Dig * (ε * Fintype.card Ch) + 3 * size D * Fintype.card Ch := by field_simp
  rw [e]
  exact h3.trans (by gcongr)

theorem Format.instab [Nonempty Dig] [Nonempty Ch] (Q : ℕ) :
    Instab S.Wrong Q (ε + 3 * Q / Fintype.card Dig) := fun D ξ h0 hQ =>
  (S.flip D ξ h0).trans (by gcongr)

omit [DecidableEq X] [Fintype X] [Fintype Dig] in
theorem Format.not_wrong : ¬ S.Wrong fun _ => none := by simp [Format.Wrong, Format.Col]

open Classical in
/-- the list of a classical run with Q queries is in 𝒫 with probability at most Qε + 1.5Q²/2^σ -/
theorem Format.classical [Nonempty Dig] [Nonempty Ch] (hε : 0 ≤ ε) (t : Tree X (Dig × Ch)) {Q : ℕ} (hQ : t.Le Q) :
    (#{g : X → Dig × Ch | S.Wrong (t.log g fun _ => none)} : ℝ) / Fintype.card (X → Dig × Ch)
      ≤ Q * ε + 1.5 * Q ^ 2 / Fintype.card Dig := by
  refine (Tree.bound S.not_wrong (I := fun j => ε + 3 * j / Fintype.card Dig) (fun j => by positivity)
    S.flip t hQ).trans ?_
  have : ∀ n : ℕ, ∑ j ∈ range n, 3 * (j : ℝ) ≤ 1.5 * n ^ 2 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; push_cast; nlinarith
  rw [sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul]
  gcongr; exact this Q

end HashProofs.CompressedOracleModel
#print axioms HashProofs.CompressedOracleModel.Format.flip
#print axioms HashProofs.CompressedOracleModel.Format.classical
