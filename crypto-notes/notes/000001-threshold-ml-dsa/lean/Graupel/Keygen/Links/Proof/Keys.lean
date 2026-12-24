import Graupel.Keygen.Links.Statement.Keys
import Graupel.Keygen.Links.Proof.KeysTables
import Common.Channels.Proof.Running
/-! # The secret streams under keys are a random function of their inputs before the hash

Each game is one table under other names. The last step loses a collision of the hash. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Function Common Common.Channels Tables
variable {Λ : Tools} {O : Type} {RO : O → Type} (X : Reader Λ Λ.Name Λ.Hist RO Prop) (E : Env O RO)
namespace Tables

/-! ## The table of streams and the table of keys change places -/
theorem pair_le : E.Pr (aside (fun _ => unif Lines) (toPair X)) ≤
    E.Pr (Prod.fst <$> (toOwn X).serve (underKeys Λ.own) fun _ => none) := by
  rw [toPair, keyed_eq, keyed_eq, toOwn, aside_aside, aside_aside', via_via, via_via, via_via]
  refine hop E Sum.swap (fun | .inl _ => id | .inr _ => id) ?_ Sum.swap_leftInverse.injective _ ?_
  · rintro (z | z) <;> exact PMF.map_id _
  · rintro (y | y | y)
    · rfl
    · rfl
    · cases y <;> rfl

/-! ## The value at the label of the errors is a uniform key -/
def toOwned : (Λ.Name × Party × Digest) ⊕ Λ.Secret Digest Digest → Owned Λ × CoinInput ⊕ Λ.Paired Digest Digest
  | .inl (s, i, dg) => .inl (.inl (s, i, 1), .errorKey dg)
  | .inr (.inl y) => .inr y
  | .inr (.inr (.masks s i)) => .inl (.inl (s, i, 0), .masks)
  | .inr (.inr (.errors s i dg)) => .inl (.inl (s, i, 0), .errorKey dg)
  | .inr (.inr (.opening s i dg x)) => .inl (.inl (s, i, 2), .opening dg x)
  | .inr (.inr (.coinKey i dg x)) => .inl (.inr i, .coinKey dg x)
theorem toOwned_injective : Injective (toOwned (Λ := Λ)) := by
  rintro (⟨s, i, dg⟩ | y | y) (⟨s', i', dg'⟩ | y' | y') e
  · cases e; rfl
  · cases e
  · cases y' <;> cases e
  · cases e
  · cases e; rfl
  · cases y' <;> cases e
  · cases y <;> cases e
  · cases y <;> cases e
  · cases y <;> cases y' <;> cases e <;> rfl
theorem own_le : E.Pr (aside (fun _ => unif Coins) (toOwn X)) ≤
    E.Pr (Prod.fst <$> (toErrors X).serve (underKeys Λ.own) fun _ => none) := by
  rw [keyed_eq, toOwn, toErrors, aside_aside, aside_aside', via_via, via_via]
  refine hop E toOwned (fun
    | .inl (_, _, _) => (·.2.2.1) | .inr (.inl _) => id | .inr (.inr (.masks ..)) => id | .inr (.inr (.errors ..)) => id
    | .inr (.inr (.opening ..)) => id | .inr (.inr (.coinKey ..)) => id) ?_ toOwned_injective _ ?_
  · rintro (⟨s, i, dg⟩ | y | y)
    · exact unif_third
    · exact PMF.map_id _
    · cases y <;> exact PMF.map_id _
  · rintro (y | y | y)
    · rfl
    · rfl
    · cases y <;> rfl

/-! ## One table on hashed inputs -/
def toNamed : Λ.Secret Digest Digest → (Λ.Name × Party × Digest) × CoinInput ⊕ Λ.Secret Digest Digest
  | .inr (.errors s i dg) => .inl ((s, i, dg), .errors)
  | y => .inr y
theorem toNamed_injective : Injective (toNamed (Λ := Λ)) := by
  rintro (y | y) (y' | y') e
  · cases e; rfl
  · cases y' <;> cases e
  · cases y <;> cases e
  · cases y <;> cases y' <;> cases e <;> rfl
theorem errors_le : E.Pr (aside (fun _ => unif Coins) (toErrors X)) ≤ E.Pr (aside (Tools.Secret.dist Λ) (hashing X)) := by
  rw [toErrors, aside_aside', via_via]
  refine (hop E toNamed (g := call) (fun
    | .inl _ => id | .inr (.masks ..) => id | .inr (.errors ..) => id | .inr (.opening ..) => id
    | .inr (.coinKey ..) => id) ?_ toNamed_injective _ ?_).trans_eq (by rw [via_self])
  · rintro (y | y)
    · exact PMF.map_id _
    · cases y <;> exact PMF.map_id _
  · rintro (y | y | y)
    · rfl
    · rfl
    · cases y <;> rfl

/-! ## Inputs before the hash -/
def hashedAt : Λ.Secret Λ.Name Λ.Hist → Λ.Secret Digest Digest
  | .inl y => .inl (y.1, Λ.hashed y.2) | .inr y => .inr y.hashed
theorem hashedAt_eq {x x' : Λ.Secret Λ.Name Λ.Hist} (e : hashedAt x = hashedAt x')
    (no : ∀ h h', Reads h x → Reads h' x' → Λ.digest h = Λ.digest h' → h = h') : x = x' := by
  rcases x with ⟨k, i, j, u⟩ | y <;> rcases x' with ⟨k', i', j', u'⟩ | y'
  · simp only [hashedAt, Tools.hashed, Sum.inl.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, e⟩ := e
    cases u <;> cases u' <;> simp only [reduceCtorEq, Use.pad.injEq, Use.tag.injEq, Use.point.injEq, Use.encrypt.injEq,
      Use.stored.injEq] at e
    · rw [e.1, no _ _ rfl rfl e.2]
    · rw [e.1, no _ _ rfl rfl e.2]
    · rw [no _ _ (.inl rfl) (.inl rfl) e.2, (Prod.mk.inj (no (_, []) (_, []) (.inr rfl) (.inr rfl) e.1)).1]
    · rw [no _ _ (.inl rfl) (.inl rfl) e.2, (Prod.mk.inj (no (_, []) (_, []) (.inr rfl) (.inr rfl) e.1)).1]
    · rw [(Prod.mk.inj (no (_, []) (_, []) rfl rfl e)).1]
  · cases e
  · cases e
  · cases y <;> cases y' <;> simp only [hashedAt, Tools.Drawn.hashed, Sum.inr.injEq, reduceCtorEq, Tools.Drawn.masks.injEq,
      Tools.Drawn.errors.injEq, Tools.Drawn.opening.injEq, Tools.Drawn.coinKey.injEq] at e
    · rw [e.1, e.2]
    · rw [e.1, e.2.1, no _ _ rfl rfl e.2.2]
    · rw [e.1, e.2.1, no _ _ rfl rfl e.2.2.1, e.2.2.2]
    · rw [e.1, no _ _ rfl rfl e.2.1, e.2.2]
theorem hashing_le : E.Pr (aside (Tools.Secret.dist Λ) (hashing X)) ≤
    E.Pr (aside (Tools.Secret.dist Λ) X) + Common.collision E (fun y => pure (Λ.hash y)) (toHash X) := by
  have e : hashing X = X.via (pass hashedAt fun | .inl _ => id | .inr _ => id) :=
    congrArg X.via (funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
  rw [e, Common.collision, Env.pr_eq_mean, Env.pr_eq_mean, Env.pr_eq_mean]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
  rw [← mean_add]
  refine mean_mono _ fun s _ => (pass_le (ν := Tools.Secret.dist Λ) E _ _ (by rintro (_ | _) <;> exact PMF.map_id _) X s).trans
    ((mean_ind_or_le _ _ _).trans (add_le_add ?_ ?_))
  · rw [aside, mean_lawWith_map]
  · simp only [toHash, pure_bind, mean_lawWith_seq, mean_lawWith_pure]
    refine mean_mono _ fun r _ => ind_mono ?_
    rintro ⟨x, x', hx, hx', ne, c⟩
    have ex : ∃ p : Λ.Hist × Λ.Hist, (∃ x, r.1.2 x ≠ none ∧ Reads p.1 x) ∧ (∃ x, r.1.2 x ≠ none ∧ Reads p.2 x) ∧
        p.1 ≠ p.2 ∧ Λ.digest p.1 = Λ.digest p.2 := by_contra fun no => ne <| hashedAt_eq c fun h h' a b d =>
      by_contra fun n => no ⟨(h, h'), ⟨x, hx, a⟩, ⟨x', hx', b⟩, n, d⟩
    rw [dif_pos ex]
    exact parting_clash Λ.hash _ _ _ _ ex.choose_spec.2.2.1 ex.choose_spec.2.2.2
end Tables

theorem keys : Keys := fun Λ O RO X E => by
  have := pair_le X E; have := own_le X E; have := errors_le X E; have := hashing_le X E
  rw [coinTerms, prfMany, prfMany]
  linarith
end Graupel.Keygen.Links
