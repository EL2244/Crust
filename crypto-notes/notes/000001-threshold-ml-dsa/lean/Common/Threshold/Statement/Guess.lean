import Common.Threshold
/-! # Guessing the corrupt parties

A reduction that knows which machines will end up corrupt can corrupt them at the start, run them itself and pass every
other move on. So a claim against static corruption gives one against adaptive corruption, at the factor of the number
of sets that it may guess, and a claim at level 0 gives one at level 1, at the factor of the number of extra parties that
it may corrupt (Bellare, Tessaro and Zhu, Theorem 3.1). Both need a scheme whose machines use no ideal resource, and,
like that theorem, a trusted dealer: no step of the scheme announces a key, so all keys come from the set-up. -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- What the reduction keeps: the states of the machines that it runs, the machines that the adversary has corrupted,
and the runs that these machines have started. -/
structure Kept (S : Scheme τ O RO) where (state : τ.Id → Option S.State) (gone : List τ.Id) (started : List (τ.Id × ℕ))
/-- One step of machine `i`, run by the reduction on the oracles. -/
def Scheme.stepHere [IsEmpty S.Ask] (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (s : S.State) :
    Prog (Move S) Move.Reply ((S.Out × List (Note τ)) × S.State) := do
  let c ← sample S.coins
  (S.step i run x c s).via fun | .inl o => call (R := Move.Reply) (Move.oracle o) | .inr a => isEmptyElim a
/-- How the reduction answers the adversary: it runs the machines of `G` that it holds, on the steps that `ok` allows,
hands over their states when the adversary may corrupt them, and passes every other move on. It refuses a corruption
outside `G`, a second corruption of one machine, and any corruption if `adaptive` is false. -/
def guessHost [IsEmpty S.Ask] (adaptive : Bool) (ok : Command τ ⊕ S.In → Prop) (G : Finset τ.Id) :
    (x : Move S) → Kept S → Prog (Move S) Move.Reply (x.Reply × Kept S)
  | .step i run x, k => if i ∈ G then (if i ∈ k.gone ∨ ¬ ok x then pure (none, k) else match k.state i with
      | none => pure (none, k)
      | some s => if x.isLeft ∧ (i, run) ∈ k.started then pure (none, k) else do
        let (y, s') ← S.stepHere i run x s
        pure (some y, ⟨update k.state i (some s'), k.gone, if x.isLeft then (i, run) :: k.started else k.started⟩))
    else (·, k) <$> call (Move.step i run x)
  | .corrupt i, k => pure (if adaptive ∧ i ∈ G ∧ i ∉ k.gone then (k.state i, ⟨k.state, i :: k.gone, k.started⟩) else (none, k))
  | .oracle x, k => (·, k) <$> call (R := Move.Reply) (Move.oracle x)
  | .ideal _ x, _ => isEmptyElim x
/-- The reduction: it plays against corrupt set `G`, gives the adversary the states of `C`, and runs the rest of `G`. -/
def guess [IsEmpty S.Ask] (adaptive : Bool) (ok : Command τ ⊕ S.In → Prop) (C G : Finset τ.Id) (A : Adversary S α) :
    Adversary S α := fun (pub, st) =>
  Prod.fst <$> (A (pub, fun i => if i ∈ C then st i else none)).serve (guessHost adaptive ok G)
    ⟨fun i => if i ∈ G ∧ i ∉ C then st i else none, [], []⟩
/-- On each path the adversary corrupts at most `n` machines. -/
def Adversary.Corrupts (A : Adversary S α) (n : ℕ) : Prop :=
  ∀ x, (A x).Calls (fun | .corrupt _ => true | _ => false) n
/-- No step of the scheme announces a key, so every key comes from the set-up. -/
def Scheme.Dealt (S : Scheme τ O RO) : Prop :=
  ∀ i run x c s, Leaves (fun r => ∀ k, Note.key k ∉ r.1.2) (S.step i run x c s)

/-- Adaptive from static: for each level and each way of counting, an adversary that corrupts at most `n` machines wins
against adaptive corruption no more often than the reductions for all sets of at most `n` machines win together against
static corruption. A key counts once a party that was honest then announced it, and the reduction does not log the steps
of the machines that it runs, so this form asks a trusted dealer too. -/
def Guessing : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) [Fintype τ.Id] [IsEmpty S.Ask]
  (f : Committee τ → ℕ) (E : Env O RO) (A : Adversary S (Forgery τ)) (n : ℕ) (l : Fin 5), S.Dealt → A.Corrupts n →
  let Ma : Model S := .adaptive f; let Ms : Model S := .static f; let Gs := (univ : Finset (Finset τ.Id)).filter (#· ≤ n)
  Ma.adv E ∅ (Ma.unapproved l) A ≤ ∑ G ∈ Gs, Ms.adv E G (Ms.unapproved l) (guess true (fun _ => True) ∅ G A) ∧
  Ma.adv E ∅ (Ma.unanswered l) A ≤ ∑ G ∈ Gs, Ms.adv E G (Ms.unanswered l) (guess true (fun _ => True) ∅ G A) ∧
  Ma.adv E ∅ (Ma.unreleased l) A ≤ ∑ G ∈ Gs, Ms.adv E G (Ms.unreleased l) (guess true (fun _ => True) ∅ G A)

/-- A step that is no resharing. -/
def Model.noResharing : Command τ ⊕ S.In → Prop
  | .inl (.reshare ..) => False
  | _ => True
/-- The model of one fixed committee `c₀` that bears `T - 1` corrupt parties and never moves its key. -/
def Model.fixed (c₀ : Committee τ) : Model S :=
  { tolerates c B := c = c₀ ∧ #B + 1 ≤ c₀.T, allows _ _ _ x := Model.noResharing x }
/-- Level 1 from level 0: with a trusted dealer and one fixed committee whose parties are all the machines, named by index, and which never
moves its key, the reduction corrupts `C` and a guessed set `D` of honest machines, which makes `T - 1` corrupt parties in
all. Like Theorem 3.1 of Bellare, Tessaro and Zhu, it has one dealt committee and no resharing: a resharing that one
honest party approves counts at level 0 and not at level 1, and no guess of `D` can hide it. -/
def LevelUp : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) [Fintype τ.Id] [IsEmpty S.Ask]
  (c₀ : Committee τ) (E : Env O RO) (C : Finset τ.Id) (A : Adversary S (Forgery τ)), S.Dealt →
  (∀ p, Function.Injective (S.card p)) → (∀ p, univ.image (S.card p) = c₀.parties) → #C + 1 ≤ c₀.T →
  c₀.T ≤ #c₀.parties →
  let M : Model S := .fixed c₀; let Ds := (univ.filter (· ∉ C)).powersetCard (c₀.T - 1 - #C)
  M.adv E C (M.unapproved 1) A ≤ ∑ D ∈ Ds, M.adv E (C ∪ D) (M.unapproved 0) (guess false Model.noResharing C (C ∪ D) A) ∧
  M.adv E C (M.unanswered 1) A ≤ ∑ D ∈ Ds, M.adv E (C ∪ D) (M.unanswered 0) (guess false Model.noResharing C (C ∪ D) A)
end Common.Threshold
