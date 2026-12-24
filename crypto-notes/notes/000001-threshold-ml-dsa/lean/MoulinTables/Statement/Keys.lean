import MoulinTables.Statement.Two.Claims

/-! # Frazil: many keys, each with a form and a profile of its own

There are `G` runs of key generation. Each has its own form (three rounds or two), profile, sets `C ⊆ C⁺` and cap, and its own book and vault with its own
oracle `H₊`. The keys share the hash alone. In proofs/frazil.md they may also share a set-up and the other oracles, and labels with `kid` keep them apart. The
game builds this in, and has no name for an item of another key. A forgery under any
key is a forgery under one of them, and the chances add.

The number `G`, the forms, profiles, sets and caps are fixed before the run. The adversary against one key draws all other keys and runs their vaults, so
the claims have content only if the maps of all profiles are cheap. All terms add over the keys, also those for oracles, which proofs/frazil.md pays once.
On rows 3 and 2s the floor is `2^-74` at `2^20` keys with `2^65` attempts each. These claims are joined neither with the messages nor with the chains and the
masked values, so an adversary that looks at these values and starts key generation again has no claim. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (bits smoothFactor)

/-- What is fixed for one key. -/
inductive Setup
  | three (p : Profile) (C C' : Finset p.Party) (Q : ℕ)
  | two (p : Two.Profile) (C C' : Finset p.Party) (Q : ℕ)
namespace Setup
@[reducible] def Call : Setup → Type | three p .. => MoulinTables.Call p | two p .. => Two.Call p
@[reducible] def Reply : (s : Setup) → s.Call → Type | three .. => MoulinTables.Call.Reply | two .. => Two.Call.Reply
/-- The book and the vault. -/
@[reducible] def State : Setup → Type | three p .. => Book p × Vault p | two p .. => Two.Book p × Two.Vault p
def start : (s : Setup) → s.State | three .. => ({}, {}) | two .. => ({}, {})
/-- One call under the key. -/
def whole (key : Key) : (s : Setup) → (x : s.Call) → s.State → P (s.Reply x × s.State)
  | three _ C C' Q, x, t => (fun r => (r.1.1, r.1.2, r.2)) <$> (Book.step C C' Q x t.1).serve (keeper key) t.2
  | two _ C C' Q, x, t => (fun r => (r.1.1, r.1.2, r.2)) <$> (Two.Book.step C C' Q x t.1).serve (Two.keeper key) t.2
/-- The key has passed its test, and the message is not signed. -/
def New : (s : Setup) → s.State → Bytes → Prop
  | three .., t, msg => t.1.key ≠ none ∧ msg ∉ t.1.signed
  | two .., t, msg => t.1.key ≠ none ∧ msg ∉ t.1.signed
abbrev Adversary (s : Setup) := Prog (Bytes ⊕ s.Call) (Two (fun _ => Out) s.Reply) (Bytes × Sig)
/-- The game and the key-only forger of the form. -/
def game : (s : Setup) → s.Adversary → P Prop | three _ C C' Q => MoulinTables.game C C' Q | two _ C C' Q => Two.game C C' Q
def forger : (s : Setup) → s.Adversary → Public → P (Bytes × Sig)
  | three _ C C' Q => MoulinTables.forger C C' Q | two _ C C' Q => Two.forger C C' Q
def tries : Setup → ℕ | three _ _ _ Q | two _ _ _ Q => Q
def row : Setup → Row | three .. => .three | two p .. => p.row
/-- The premises of the theorem for one key. -/
def Ok : Setup → Prop
  | three p C C' Q => p.Ok ∧ C ⊆ C' ∧ #C' ≤ p.f ∧ Q ≤ 2 ^ 65
  | two p C C' Q => p.Ok ∧ C ⊆ C' ∧ #C' ≤ p.f ∧ Q ≤ 2 ^ 65
/-- The factor on the end term. -/
def factor (s : Setup) : ℝ := smoothFactor ^ (3 * s.tries) * Real.exp (s.tries * s.row.loss)
/-- A bound on this factor, in bits. -/
def extra : Setup → ℝ | three .. => 0.19 | two .. => 0.21
end Setup

variable {G : ℕ} (s : Fin G → Setup)
/-- The adversary names a key in each call, and the key of its forgery. -/
abbrev Keyed := Prog (Bytes ⊕ (g : Fin G) × (s g).Call) (Two (fun _ => Out) fun x => (s x.1).Reply x.2) (Fin G × Bytes × Sig)
/-- The game with `G` keys. -/
def gameKeyed (A : Keyed s) : P Prop := do
  let key ← sample (each G fun _ => ideal Stock.key)
  let ((g, msg, σ), st) ← A.serve (σ := (g : Fin G) → (s g).State) (fun
    | .inl x, st => (·, st) <$> call x
    | .inr x, st => (fun r => (r.1, update st x.1 r.2)) <$> (s x.1).whole (key x.1) x.2 (st x.1)) fun g => (s g).start
  pure ((← accepts call 55 (key g).pub.pk msg σ) ∧ (s g).New (st g) msg)
/-- The adversary against the key `g`. It passes the calls for this key on, and runs the other keys itself. -/
def atKey (g : Fin G) (A : Keyed s) : (s g).Adversary := do
  let key ← sample (each G fun _ => ideal Stock.key)
  let ask := call (R := Two (fun _ => Out) (s g).Reply)
  (·.1.2) <$> A.serve (σ := (g : Fin G) → (s g).State) (fun
    | .inl x, st => (·, st) <$> ask (.inl x)
    | .inr ⟨j, x⟩, st => if e : j = g then (fun r => (by subst e; exact r, st)) <$> ask (.inr (e ▸ x)) else
      (fun r => (r.1, update st j r.2)) <$> ((s j).whole (key j) x (st j)).via fun y => ask (.inl y)) fun g => (s g).start

/-- **The chances add.** The adversary against one key makes at most 544 more calls of the hash for each other call. -/
def EachKey : Prop := ∀ (G : ℕ) (s : Fin G → Setup) (A : Keyed s), Pr (gameKeyed s A) ≤ ∑ g, Pr ((s g).game (atKey s g A)) ∧
  ∀ h m, Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → ∀ g,
    Law.Calls Sum.isLeft (atKey s g A) (h + 544 * m) ∧ Law.Calls Sum.isRight (atKey s g A) m
/-- **The theorem, for many keys,** and in numbers. -/
def UnforgeableKeyed : Prop := ∀ (G : ℕ) (s : Fin G → Setup) (A : Keyed s) (h m : ℕ), (∀ g, (s g).Ok) →
  Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → let h' := h + 544 * m
  let y (g : Fin G) : ℝ := World.rom.nma65 true ((s g).forger (atKey s g A)) + (h' + 2 ^ 18 * (m + 1)) ^ 2 * bits 512
  Pr (gameKeyed s A) ≤ ∑ g, ((s g).row.floor (s g).tries h' m + (s g).factor * y g ^ (1 - 1 / 256 : ℝ)) ∧
  ∀ a : ℝ, Pr (gameKeyed s A) ≤ ∑ g, ((s g).row.floor (s g).tries h' m + 2 ^ ((s g).extra + a / 256) * max (y g) (bits a))

end MoulinTables
