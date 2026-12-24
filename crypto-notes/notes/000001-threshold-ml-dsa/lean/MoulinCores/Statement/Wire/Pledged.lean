import MoulinCores.Statement.Joined

/-! # Serac on messages: weights before the rounding, against a pledge

In `Wire/Game` the weights of an attempt wait for its rounding. Here the adversary may *pledge* the values of a rounding, once the attempt has started, also before all honest signers have entered,
and get the weights from then on. A later rounding must keep the pledge. All else is as in `Wire.gameShown`. -/
noncomputable section
namespace MoulinCores.Wire
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} (ν : Vec 5 Short → PMF Pair) (C C' : Finset p.Party) (N : Counts)
variable (p) in
/-- The values `J`, `υ` and the named bits of a rounding. -/
abbrev Pledge := Vec 6 ℕ × High × p.Named
variable (R) in
/-- The moves of `Wire/Game`, and pledges. -/
abbrev Pledger (α : Type) := Prog ((Bytes ⊕ Move R) ⊕ Name × Pledge p) (Two (Two (fun _ => Out) Move.Reply) fun _ => Unit) α
/-- The attempt has started, and it is not rounded. -/
def Started (B : Book p) (a : Name) : Prop := B.key ≠ none ∧ B.requests[a.1]? ≠ none ∧ a ∈ B.started ∧ a ∉ B.rounded
/-- One call under a key. -/
def pledged (key : Key) : (c : (Bytes ⊕ Move R) ⊕ Name × Pledge p) → State (R := R) × (Name → Option (Pledge p)) →
    With (R := R) Bytes (fun _ => Out) (Two (Two (fun _ => Out) Move.Reply) (fun _ => Unit) c × State (R := R) × (Name → Option (Pledge p))) :=
  let usual (x : Move R) (s : State (R := R) × (Name → Option (Pledge p))) := (fun r => (r.1, r.2, s.2)) <$> moveWith ν C C' N key x s.1
  fun
  | .inl (.inl z), s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inl (.inr (.hash (.weights a v))), s =>
    if s.2 a = none then usual (.hash (.weights a v)) s else (fun y => (some y, s)) <$> look (.hash (.weights a v))
  | .inl (.inr (.call (.act n (.round i J υ v)) named marks)), s =>
    if ∀ y, s.2 (n, i) = some y → y = (J, υ, v) then usual (.call (.act n (.round i J υ v)) named marks) s else pure ((none, none), s)
  | .inl (.inr x), s => usual x s
  | .inr (a, y), s => pure ((), s.1, if Started s.1.1.book a ∧ s.2 a = none then update s.2 a (some y) else s.2)
/-- `gameShown` with pledges. -/
def gamePledged (A : Opened → Pledger R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
  let ((msg, σ), (W, _), _) ← aside Table.law ((A w).serve (pledged ν C C' N key) (({}, {}, 0), fun _ => none))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed)
variable (p) in
/-- What the translator keeps: the pledges, those that were rounded since, and the terms that it has taken ahead and not yet handed on. -/
structure Ahead where
  pledges : Name → Option (Pledge p) := fun _ => none
  rounded : Set Name := ∅
  terms : Name → p.Party → Option (Vec 6 Fq) := fun _ _ => none
/-- One call of the translator. At a pledge it lets all signers that are behind enter with `R = 0`, and rounds, with `J = 0` if the pledged `J` is off the grid. It hands each term on at
the entry of its signer, the last one plus `R`, and refuses a pass while a pledge of the batch is open. -/
def redeem : (c : (Bytes ⊕ Move R) ⊕ Name × Pledge p) → Ahead p → Player R (Two (Two (fun _ => Out) Move.Reply) (fun _ => Unit) c × Ahead p) :=
  let ask := call (R := Two (fun _ => Out) (Move.Reply (R := R)))
  let act (n : ℕ) (x : Act p) : Player R (Option x.Shows) := Prod.fst <$> ask (.inr (.call (.act n x) (fun _ => default) fun _ _ => (0, default, 0)))
  fun
  | .inl (.inr (.call (.act n (.enter i j E δ)) named marks)), s => match s.terms (n, i) j with
    | some d => let t := update (s.terms (n, i)) j none
      pure ((some (if ∀ l, t l = none then d + E else d), none), { s with terms := update s.terms (n, i) t })
    | none => (·, s) <$> ask (.inr (.call (.act n (.enter i j E δ)) named marks))
  | .inl (.inr (.call (.act n (.round i J υ v)) named marks)), s =>
    if s.pledges (n, i) = none then (·, s) <$> ask (.inr (.call (.act n (.round i J υ v)) named marks))
    else if s.pledges (n, i) = some (J, υ, v) ∧ p.OnGrid J ∧ (n, i) ∉ s.rounded ∧ ∀ l, s.terms (n, i) l = none then
      pure ((some (), none), { s with rounded := insert (n, i) s.rounded }) else pure ((none, none), s)
  | .inl (.inr (.call (.act n (.pass j points)) named marks)), s =>
    if ∃ i, s.pledges (n, i) ≠ none ∧ (n, i) ∉ s.rounded then pure ((none, none), s) else (·, s) <$> ask (.inr (.call (.act n (.pass j points)) named marks))
  | .inl x, s => (·, s) <$> ask x
  | .inr (a, y), s => do
    let d ← each p.N fun j => act a.1 (.enter a.2 j 0 0)
    let r ← act a.1 (.round a.2 (if p.OnGrid y.1 then y.1 else 0) y.2.1 y.2.2)
    pure ((), if r.isSome then { s with pledges := update s.pledges a (some y), terms := update s.terms a d } else s)
/-- The adversary of `gameShown`. It runs `A` once. -/
def redeeming {α : Type} (A : Pledger R α) : Player R α := Prod.fst <$> A.serve redeem {}

/-- **A pledge adds no term.** An adversary with pledges gives one with none that wins at least as often. A pledge takes `N + 1` calls of the game, which this claim does not count. -/
def Redeems : Prop := ∀ (p : Profile) (R : Rings p) (ν : Vec 5 Short → PMF Pair) (C C' : Finset p.Party) (N : Counts)
  (A : Opened → Pledger R (Bytes × Sig)), Pr (gamePledged ν C C' N A) ≤ Pr (gameShown ν C C' N fun w => redeeming (A w))

end MoulinCores.Wire
