import Graupel.Keygen.Links.Statement.Derived
import Graupel.Keygen.Links.Proof.Keys
import Graupel.Keygen.Links.Proof.DerivedTables
/-! # Under the keys hk the coins are a random function of their inputs before the hash

A random function at the fresh string of a run gives a uniform key for that run, unless two runs drew one string. The rest is the
chain for uniform keys. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Function Common Common.Channels Tables
variable {Λ : Tools} {O : Type} {RO : O → Type} (Φ : Rooted Λ) (Y : Drawer Λ RO) (E : Env O RO) {n : ℕ}
namespace Tables

/-! ## One key for each run -/
/-- The keys of runs, and the coin keys. -/
abbrev Held (Λ : Tools) := Λ.Name × Party × Fin 3 ⊕ Party × Digest × Digest
/-- The coins from a table of keys. -/
def held : (x : O ⊕ Λ.Drawn Λ.Hist) → Prog (O ⊕ Held Λ) (Two RO (Two (fun _ => Digest) fun _ => Coins)) (Two RO (fun _ => Coins) x)
  | .inl z => .ask (.inl z) .ret
  | .inr (.masks s i) => .ask (.inr (.inl (s, i, 0))) fun y => .ret (Λ.own y .masks)
  | .inr (.errors s i h) => .ask (.inr (.inl (s, i, 1))) fun y => .ret (Λ.own (Λ.own y (.errorKey (Λ.digest h))).2.2.1 .errors)
  | .inr (.opening s i h x) => .ask (.inr (.inl (s, i, 2))) fun y => .ret (Λ.own y (.opening (Λ.digest h) x))
  | .inr (.coinKey i h x) => .ask (.inr (.inr (i, Λ.digest h, x))) .ret
/-- A key is read as a part of a value. -/
def flat : (x : O ⊕ Held Λ) → Prog (O ⊕ Held Λ) (Two RO fun _ => Coins) (Two RO (Two (fun _ => Digest) fun _ => Coins) x) :=
  pass id fun | .inl _ => (·.2.2.1) | .inr _ => id
theorem shows : Shows (fun a : Λ.Name × Party × Fin 3 => (a.1, a.2.1)) (fun a (s : Digest) => (a.2.1, Sum.inl (s, Λ.sid a.1, a.2.2)))
    fun b : Party × Digest × Digest => (b.1, .inr (CoinInput.coinKey b.2.1 b.2.2)) := by
  refine ⟨?_, ?_, fun _ _ _ c => Sum.inl_ne_inr (Prod.mk.inj c).2⟩
  · rintro ⟨s, i, a⟩ ⟨s', i', a'⟩ t t' e
    simp only [Prod.mk.injEq, Sum.inl.injEq] at e ⊢
    exact ⟨e.2.1, fun c => ⟨c.1, c.2, e.2.2.2⟩⟩
  · rintro ⟨i, d, x⟩ ⟨i', d', x'⟩ e
    cases e; rfl
theorem rooted_le (hn : Law.Calls Sum.isRight Y n) : E.Pr (aside (fun _ => unif Coins) (rooted Y)) ≤
    E.Pr (aside (fun _ => unif Coins) (Y.via fun x => (held x).via flat)) + n ^ 2 / 2 ^ 512 := by
  have e : rooted Y = aside (fun _ => unif Digest) ((Y.via fun x => (held x).via flat).via (salt (fun a => (a.1, a.2.1))
      (fun a s => (a.2.1, .inl (s, Λ.sid a.1, a.2.2))) fun b => (b.1, .inr (.coinKey b.2.1 b.2.2)))) := by
    rw [via_via]
    refine congrArg (fun g => aside _ (Y.via g)) (funext ?_)
    rintro (y | y)
    · rfl
    · cases y <;> rfl
  have c : (Fintype.card Digest : ℝ) = 2 ^ 512 := by simpa using congrArg ENNReal.toReal card_Dig
  rw [e, ← c]
  have hD : Law.Calls Sum.isRight (Y.via fun x => (held x).via flat) n := law_via hn <| by
    rintro (y | y)
    · exact ⟨le_rfl, fun _ => trivial⟩
    · cases y <;> exact ⟨le_rfl, fun _ => trivial⟩
  have := salt_le E shows (unif Coins) _ hD
  exact this
theorem flat_le : E.Pr (aside (fun _ => unif Coins) (Y.via fun x => (held x).via flat)) ≤
    E.Pr (aside (both (fun _ => unif Digest) fun _ => unif Coins) (Y.via held)) := by
  refine hop E id _ ?_ injective_id _ fun _ => rfl
  rintro (z | z)
  exacts [unif_third, PMF.map_id _]
def toKeys : Held Λ → Owned Λ ⊕ Λ.Drawn Digest | .inl a => .inl (.inl a) | .inr b => .inr (.coinKey b.1 b.2.1 b.2.2)
theorem held_le : E.Pr (aside (both (fun _ => unif Digest) fun _ => unif Coins) (Y.via held)) ≤
    E.Pr (Prod.fst <$> (toRuns Y).serve (underKeys Λ.own) fun _ => none) := by
  rw [keyed_eq, toRuns, aside_aside, via_via]
  refine hop_back E toKeys (fun | .inl _ => id | .inr _ => id) ?_ ?_ _ ?_
  · rintro (z | z) <;> exact PMF.map_id _
  · rintro (a | ⟨i, d, x⟩) (a' | ⟨i', d', x'⟩) e <;> cases e <;> rfl
  · rintro (y | y)
    · rfl
    · cases y <;> rfl

/-! ## The coin keys move to the table of coins -/
def drawn : (x : O ⊕ Λ.Drawn Λ.Hist) → Prog (O ⊕ Owned Λ × CoinInput) (Two RO fun _ => Coins) (Two RO (fun _ => Coins) x)
  | .inl z => .ask (.inl z) .ret | .inr y => drawing y.hashed
def toCoins : Owned Λ × CoinInput → Owned Λ × CoinInput ⊕ Λ.Drawn Digest
  | (.inr i, .coinKey d x) => .inr (.coinKey i d x) | y => .inl y
theorem toCoins_injective : Injective (toCoins (Λ := Λ)) := by
  refine LeftInverse.injective (g := fun | .inl y => y | .inr (.coinKey i d x) => (.inr i, .coinKey d x) | _ => (.inr 0, .masks)) ?_
  rintro ⟨a | i, x⟩ <;> cases x <;> rfl
theorem runs_le : E.Pr (aside (fun _ => unif Coins) (toRuns Y)) ≤ E.Pr (aside (fun _ => unif Coins) (Y.via drawn)) := by
  rw [toRuns, aside_aside', via_via]
  refine hop E toCoins (fun
    | (.inl _, _) => id | (.inr _, .coinKey ..) => id | (.inr _, .masks) => id | (.inr _, .errorKey _) => id
    | (.inr _, .errors) => id | (.inr _, .opening ..) => id) ?_ toCoins_injective _ ?_
  · rintro ⟨a | i, x⟩ <;> cases x <;> exact PMF.map_id _
  · rintro (y | y)
    · rfl
    · cases y <;> rfl
theorem drawn_le : E.Pr (aside (fun _ => unif Coins) (Y.via drawn)) ≤ E.Pr (aside (fun _ => unif Coins) (toOwn Y.reader)) := by
  rw [toOwn, aside_aside', hashing, Drawer.reader, via_via, via_via, via_via]
  refine hop_back E (ν := fun _ => unif Coins) (ν' := both (fun _ => unif Coins) fun _ => unif Lines) Sum.inl (fun _ => id) (fun _ => ?_)
    Sum.inl_injective Y ?_
  · rw [both]; exact PMF.map_id _
  · rintro (y | y)
    · rfl
    · cases y <;> rfl
theorem reader_le : E.Pr (aside (Tools.Secret.dist Λ) Y.reader) ≤ E.Pr (aside (fun _ => unif Coins) Y) :=
  (hop E Sum.inr (ν := fun _ => unif Coins) (g := call) (fun _ => id) (fun _ => PMF.map_id _) Sum.inr_injective Y
    (by rintro (y | y) <;> rfl)).trans_eq (by rw [via_self])

/-! ## Counts -/
section
variable {Y} {a b : Bool} (h : Law.Calls (Sum.elim (fun _ => a) fun _ => b) Y n)
include h
theorem calls_rooted : Law.Calls (Sum.elim (fun _ => a) fun _ => b) (rooted Y) n := by
  refine law_aside _ (law_via h ?_)
  rintro (y | y)
  · exact ⟨le_rfl, fun _ => trivial⟩
  · cases y
    case coinKey => exact ⟨le_rfl, fun _ => trivial⟩
    all_goals exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem calls_toRuns : Law.Calls (Sum.elim (fun _ => a) fun _ => b) (toRuns Y) n := by
  refine law_aside _ (law_via h ?_)
  rintro (y | y)
  · exact ⟨le_rfl, fun _ => trivial⟩
  · cases y
    case coinKey => exact ⟨Nat.zero_le _, fun _ => trivial⟩
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem calls_reader : Law.Calls (Sum.elim (fun _ => a) fun _ => b) Y.reader n :=
  law_via h (by rintro (y | y) <;> exact ⟨le_rfl, fun _ => trivial⟩)
theorem calls_toErrors : Law.Calls (Sum.elim (fun _ => a) fun _ => b) (toErrors Y.reader) n := by
  refine law_aside _ (law_via (o := Sum.elim (fun _ => a) fun _ => b) (law_via (calls_reader h) ?_) ?_) <;> rintro (y | y | y)
  any_goals cases y
  all_goals first | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => trivial⟩
end
theorem isLeft_eq {A B : Type} : (Sum.isLeft : A ⊕ B → Bool) = Sum.elim (fun _ => true) fun _ => false :=
  funext fun | .inl _ => rfl | .inr _ => rfl
theorem isRight_eq {A B : Type} : (Sum.isRight : A ⊕ B → Bool) = Sum.elim (fun _ => false) fun _ => true :=
  funext fun | .inl _ => rfl | .inr _ => rfl
end Tables

set_option exponentiation.threshold 600 in
theorem derived_le (hn : Law.Calls Sum.isRight Y n) :
    E.Pr (derived Φ Y) ≤ E.Pr (aside (fun _ => unif Coins) Y) + rootTerms Φ Y E n := by
  have := rooted_le Y E hn; have := flat_le Y E; have := held_le Y E; have := runs_le Y E; have := drawn_le Y E
  have := own_le Y.reader E; have := errors_le Y.reader E; have := hashing_le Y.reader E; have := reader_le Y E
  rw [rootTerms, prfMany, prfMany, prfMany, derived]
  linarith
theorem derives : Derives := fun Λ O RO Φ Y E n hn => by
  refine ⟨derived_le Φ Y E hn, fun k hk => ?_⟩
  simp only [isLeft_eq, isRight_eq] at hk hn ⊢
  exact ⟨⟨calls_rooted hk, calls_rooted hn⟩, ⟨calls_toRuns hk, calls_toRuns hn⟩, ⟨calls_toErrors hk, calls_toErrors hn⟩,
    Hop.calls_add (m := 0) (law_keeps _ (calls_reader hk) _) fun _ => trivial⟩
end Graupel.Keygen.Links
