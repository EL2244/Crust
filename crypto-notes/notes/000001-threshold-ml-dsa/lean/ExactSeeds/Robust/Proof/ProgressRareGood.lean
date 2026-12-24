import ExactSeeds.Robust.Proof.ProgressDefs
import RobustTools.Proof.FormsRounds
/-! Progress: a new answer of the oracle or a new offer keeps a table calm, off four events. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress.Rare
open Classical Finset Function Common Engine Setup
open RobustTools (Checks)
open SeedEngine (Meets)
open Shares (Rg)
variable {X : Setup} {known : X.G.Streams} {D : List (X.G.Dg × Plan X)} {T : X.Tb} {z : X.G.Hash} {y : z.Ans}

/-- The digest from which a call goes on. -/
def names : X.G.Hash → Option X.G.Dg
  | .chain _ g _ | .fold _ g _ => some g
  | .audit x => x.head?.map (·.2)
  | .claim _ x _ => lead x
  | _ => none
/-- A message so far on a valid statement under the plan of its attempt, with its last digest. -/
def Open (D : List (X.G.Dg × Plan X)) (T : X.Tb) (j : X.G.H) (S : X.G.accounts.Statement) (st : X.G.Dg) (h : X.G.Store)
    (t : X.G.accounts.Talk) (g : X.G.Dg) : Prop :=
  ∃ x d p, T (.claim j x S) = some st ∧ lead x = some d ∧ p ∈ D ∧ Roots T p.1 d ∧ Walk T st t g ∧ Checks.Valid S ∧ h = p.2 j
/-- A calm table on which each such message is caught. -/
structure Good (known : X.G.Streams) (D : List (X.G.Dg × Plan X)) (T : X.Tb) : Prop where
  apart : ∀ z z' y y', T z = some y → T z' = some y' → digestOf z y = digestOf z' y' → z = z'
  single : (D.map (·.1)).Nodup
  chains : ∀ r g e y, T (.chain r g e) = some y → ∀ c, ¬ Meets (X.G.node c) (y.2 c).2
  folds : ∀ r g e y, T (.fold r g e) = some y → ∀ c, ¬ Meets (X.G.node c) (y.2 c).2
  caught : ∀ j S st h t g, Open D T j S st h t g → Checks.Caught S t (hand known h j st S)
theorem Good.start : Good known [] (fun _ => none : X.Tb) :=
  ⟨fun _ _ _ _ => nofun, List.nodup_nil, fun _ _ _ _ => nofun, fun _ _ _ _ => nofun, fun _ _ _ _ _ _ ⟨_, _, _, e, _⟩ => nomatch e⟩
theorem Good.calm (h : Good known D T) : Calm known D T :=
  ⟨h.apart, h.single, h.chains, h.folds, fun j x S st t g d p a b c e f k =>
    (RobustTools.Proof.accountRounds _ S t _ (Acc.fine X).1 k.1 (h.caught j S st _ t g ⟨x, d, p, a, b, c, e, f, k.1, rfl⟩)).1 k⟩

/-! ## Roots and walks are unique -/

/-- The call starts or goes on with a path from the root. -/
def Back (T : X.Tb) (g : X.G.Dg) : X.G.Hash → Prop
  | .name x => x.attempts.head?.map (·.1) = some g
  | .chain _ g' _ => Roots T g g'
  | .audit x => ∃ g', Roots T g g' ∧ x.head?.map (·.2) = some g'
  | _ => False
theorem roots_inv {g d} (a : Roots T g d) : ∃ z y, T z = some y ∧ digestOf z y = d ∧ Back T g z := by
  cases a with
  | name e k => exact ⟨_, _, e, rfl, k⟩
  | chain a e => exact ⟨_, _, e, rfl, a⟩
  | audit a e k => exact ⟨_, _, e, rfl, _, a, k⟩
theorem Good.roots (h : Good known D T) {g g' d} (a : Roots T g d) (b : Roots T g' d) : g = g' := by
  induction a with
  | name e k =>
    obtain ⟨z, y, e', q, k'⟩ := roots_inv b
    cases h.apart _ _ _ _ e e' q.symm
    exact Option.some.inj (k.symm.trans k')
  | chain _ e ih =>
    obtain ⟨z, y, e', q, k'⟩ := roots_inv b
    cases h.apart _ _ _ _ e e' q.symm
    exact ih k'
  | audit _ e k ih =>
    obtain ⟨z, y, e', q, k'⟩ := roots_inv b
    cases h.apart _ _ _ _ e e' q.symm
    obtain ⟨_, b', k'⟩ := k'
    cases k.symm.trans k'
    exact ih b'
theorem Good.walks (h : Good known D T) {st st' t t' g} (a : Walk T st t g) (b : Walk T st' t' g) (l : t.length = t'.length) :
    st = st' ∧ t = t' := by
  induction a generalizing t' with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, rfl⟩
    | snoc => simp at l
  | @snoc t g e g' a w k ih =>
    cases b with
    | nil => simp at l
    | @snoc t₂ g₂ e₂ _ a₂ w' k' =>
      have q := h.apart _ _ _ _ k k' rfl
      obtain ⟨l', rfl, rfl⟩ := Hash.fold.inj q
      obtain ⟨rfl, rfl⟩ := ih w' (Nat.succ.inj l')
      cases k.symm.trans k'
      exact ⟨rfl, rfl⟩
theorem Good.unique (h : Good known D T) {j j' S S' st st' s s' t t' g} (a : Open D T j S st s t g) (b : Open D T j' S' st' s' t' g)
    (l : t.length = t'.length) : j = j' ∧ S = S' ∧ st = st' ∧ s = s' ∧ t = t' := by
  obtain ⟨x, d, p, a₁, a₂, a₃, a₄, a₅, -, rfl⟩ := a
  obtain ⟨x', d', p', b₁, b₂, b₃, b₄, b₅, -, rfl⟩ := b
  obtain ⟨rfl, rfl⟩ := h.walks a₅ b₅ l
  obtain ⟨rfl, rfl, rfl⟩ := Hash.claim.inj (h.apart _ _ _ _ a₁ b₁ rfl)
  cases a₂.symm.trans b₂
  obtain rfl := List.inj_on_of_nodup_map h.single a₃ b₃ (h.roots a₄ b₄)
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## A new answer -/

/-- The digests that calls of the table have given, or from which they or the new call go on. -/
def taken (T : X.Tb) (z : X.G.Hash) : Set X.G.Dg :=
  {d | (∃ z' y', T z' = some y' ∧ digestOf z' y' = d) ∨ ∃ z', (T z' ≠ none ∨ z' = z) ∧ names z' = some d}
/-- The coin of the answer meets a node. -/
def Node : (z : X.G.Hash) → z.Ans → Prop
  | .chain .., y => ∃ c, Meets (X.G.node c) (y.2 c).2
  | .fold .., y => ∃ c, Meets (X.G.node c) (y.2 c).2
  | _, _ => False
/-- The answer frees a message that was caught. -/
def Frees (known : X.G.Streams) (D : List (X.G.Dg × Plan X)) (T : X.Tb) : (z : X.G.Hash) → z.Ans → Prop
  | .fold r g e, y => ∃ j S st h t, Open D T j S st h t g ∧ r = t.length + 1 ∧ ¬ Checks.Caught S (t ++ [(e, y.2)]) (hand known h j st S)
  | _, _ => False
theorem put_cases {z' y'} (e : update T z (some y) z' = some y') :
    T z' = some y' ∨ (⟨z', y'⟩ : Σ z : X.G.Hash, z.Ans) = ⟨z, y⟩ := by
  by_cases q : z' = z
  · subst q
    rw [update_self] at e
    cases e
    exact .inr rfl
  · exact .inl (update_of_ne q (some y) T ▸ e)
section New
variable (n : digestOf z y ∉ taken T z)
include n
theorem not_named {z' y'} (e : update T z (some y) z' = some y') (k : names z' = some (digestOf z y)) : False :=
  n (.inr ⟨z', (put_cases e).imp (fun o => by simp [o]) fun o => congrArg Sigma.fst o, k⟩)
theorem roots_back {g d} (a : Roots (update T z (some y)) g d) : Roots T g d ∨ d = digestOf z y := by
  induction a with
  | name e k => exact (put_cases e).imp (.name · k) fun o => by cases o; rfl
  | chain _ e ih =>
    exact (put_cases e).imp (.chain (ih.resolve_right fun q => not_named n e (q ▸ rfl))) fun o => by cases o; rfl
  | audit _ e k ih =>
    exact (put_cases e).imp (.audit (ih.resolve_right fun q => not_named n e (q ▸ k)) · k) fun o => by cases o; rfl
theorem walk_back {st t g} (a : Walk (update T z (some y)) st t g) : Walk T st t g ∨ ∃ t₀ g₀ e c, Walk T st t₀ g₀ ∧ t = t₀ ++ [(e, c)] ∧
    (⟨.fold (t₀.length + 1) g₀ e, (g, c)⟩ : Σ z : X.G.Hash, z.Ans) = ⟨z, y⟩ := by
  induction a with
  | nil => exact .inl .nil
  | snoc _ e ih =>
    have w := ih.resolve_right fun ⟨_, _, _, _, _, _, q⟩ => not_named n e (by cases q; rfl)
    exact (put_cases e).imp w.snoc fun o => ⟨_, _, _, _, w, rfl, o⟩
theorem walk_nil {t g} (a : Walk (update T z (some y)) (digestOf z y) t g) : t = [] ∧ g = digestOf z y := by
  induction a with
  | nil => exact ⟨rfl, rfl⟩
  | snoc _ e ih => exact (not_named n e (ih.2 ▸ rfl)).elim
theorem Good.put (h : Good known D T) (n₁ : ¬ Node z y) (n₂ : ¬ Frees known D T z y) : Good known D (update T z (some y)) := by
  refine ⟨fun z₁ z₂ y₁ y₂ a b e => ?_, h.single, fun r g e y' a c k => ?_, fun r g e y' a c k => ?_, ?_⟩
  · rcases put_cases a with a | a <;> rcases put_cases b with b | b
    · exact h.apart _ _ _ _ a b e
    · cases b; exact (n (.inl ⟨_, _, a, e⟩)).elim
    · cases a; exact (n (.inl ⟨_, _, b, e.symm⟩)).elim
    · cases a; cases b; rfl
  · rcases put_cases a with a | a
    exacts [h.chains _ _ _ _ a c k, by cases a; exact n₁ ⟨c, k⟩]
  · rcases put_cases a with a | a
    exacts [h.folds _ _ _ _ a c k, by cases a; exact n₁ ⟨c, k⟩]
  · rintro j S st s t g ⟨x, d, p, a₁, a₂, a₃, a₄, a₅, a₆, rfl⟩
    have r := (roots_back n a₄).resolve_right fun q => not_named n a₁ (q ▸ a₂)
    rcases put_cases a₁ with b₁ | b₁
    · obtain w | ⟨t₀, g₀, e, c, w, rfl, q⟩ := walk_back n a₅
      · exact h.caught _ _ _ _ _ _ ⟨x, d, p, b₁, a₂, a₃, r, w, a₆, rfl⟩
      · cases q
        exact by_contra fun k => n₂ ⟨j, S, st, _, t₀, ⟨x, d, p, b₁, a₂, a₃, r, w, a₆, rfl⟩, rfl, k⟩
    · cases b₁
      exact .inl (walk_nil n a₅).1
end New

/-! ## A new offer -/

/-- The digests of offers, and those of first attempts in names. -/
def used (D : List (X.G.Dg × Plan X)) (T : X.Tb) : Set X.G.Dg :=
  {g | g ∈ D.map (·.1) ∨ ∃ x : X.G.Named, T (.name x) ≠ none ∧ x.attempts.head?.map (·.1) = some g}
theorem root_named {g d} (a : Roots T g d) : ∃ x : X.G.Named, T (.name x) ≠ none ∧ x.attempts.head?.map (·.1) = some g := by
  induction a with
  | name e k => exact ⟨_, by simp [e], k⟩
  | chain _ _ ih => exact ih
  | audit _ _ _ ih => exact ih
theorem Good.offer (h : Good known D T) {g p} (n : g ∉ used D T) : Good known ((g, p) :: D) T := by
  refine ⟨h.apart, List.nodup_cons.2 ⟨fun k => n (.inl k), h.single⟩, h.chains, h.folds, ?_⟩
  rintro j S st s t g' ⟨x, d, p', a₁, a₂, a₃, a₄, a₅⟩
  rcases List.mem_cons.1 a₃ with rfl | a₃
  · exact (n (.inr (root_named a₄))).elim
  · exact h.caught _ _ _ _ _ _ ⟨x, d, p', a₁, a₂, a₃, a₄, a₅⟩
end ExactSeeds.Robust.Proof.Progress.Rare
