import MoulinCores.Statement.Claims

/-! # Serac: many keys, each with a profile of its own

There are `G` runs of key generation. Each has its own profile, corrupt set and counts, and its own book and vault. The keys share the hash
alone. A signer of proofs/serac.md refuses an item of another key, so the game has no name for one. A forgery under any key is a forgery under one
of them, and the chances add.

The number `G`, the profiles, the corrupt sets and the counts are fixed before the run. The adversary against one key draws all other keys and runs
their vaults, so the claims have content only if the maps and `coins` of all profiles are cheap. The floor adds over the keys: it is `2^-81` at `2^20`
keys with `2^65` tests each. The term for collisions is paid for each key, and one order serves all keys. The counts here are for classical calls,
and `QuantumKeyed` has quantum ones. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
variable {G : ℕ} (p : Fin G → Profile)

/-- The adversary names a key in each call, and the key of its forgery. -/
abbrev Keyed := Prog (Bytes ⊕ (g : Fin G) × Call (p g)) (Two (fun _ => Out) fun x => x.2.Reply) (Fin G × Bytes × Sig)
/-- The books and vaults of all keys. -/
abbrev Books := (g : Fin G) → Book (p g) × Vault (p g)
variable {p} (C : (g : Fin G) → Finset (p g).Party) (N : Fin G → Counts)
/-- The game with `G` keys. -/
def gameKeyed (A : Keyed p) : P Prop := do
  let key ← sample (each G fun _ => ideal Stock.key)
  let ((g, msg, s), st) ← A.serve (σ := Books p) (fun
    | .inl x, st => (·, st) <$> call x
    | .inr x, st => (fun r => (r.1, update st x.1 r.2)) <$> whole (C x.1) (N x.1) (key x.1) x.2 (st x.1)) fun _ => ({}, {})
  pure ((← accepts call 55 (key g).pub.pk msg s) ∧ (st g).1.key ≠ none ∧ msg ∉ (st g).1.signed)
/-- The adversary against the key `g`. It passes the calls for this key on, and runs the other keys itself. -/
def atKey (g : Fin G) (A : Keyed p) : Adversary (p g) (Bytes × Sig) := do
  let key ← sample (each G fun _ => ideal Stock.key)
  let ask := call (R := Two (fun _ => Out) (Call.Reply (p := p g)))
  (·.1.2) <$> A.serve (σ := Books p) (fun
    | .inl x, st => (·, st) <$> ask (.inl x)
    | .inr ⟨j, x⟩, st => if e : j = g then (fun r => (by subst e; exact r, st)) <$> ask (.inr (e ▸ x)) else
      (fun r => (r.1, update st j r.2)) <$> (whole (C j) (N j) (key j) x (st j)).via fun y => ask (.inl y)) fun _ => ({}, {})

/-- **The chances add.** The adversary against one key makes at most four more calls of the hash for each other call. -/
def EachKey : Prop := ∀ (G : ℕ) (p : Fin G → Profile) (C : (g : Fin G) → Finset (p g).Party) (N : Fin G → Counts) (A : Keyed p),
  Pr (gameKeyed C N A) ≤ ∑ g, Pr (game (C g) (N g) (atKey C N g A)) ∧
  ∀ h m, Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → ∀ g, (atKey C N g A).Calls (h + 4 * m) m
/-- **The theorem, for many keys.** -/
def UnforgeableKeyed : Prop := ∀ (G : ℕ) (p : Fin G → Profile) (C : (g : Fin G) → Finset (p g).Party) (N : Fin G → Counts) (A : Keyed p)
  (h m : ℕ) (α : ℝ), (∀ g, (p g).Ok ∧ #(C g) ≤ (p g).f ∧ (N g).tries ≤ 2 ^ 67) → 2 ≤ α → α ≤ 1024 →
  Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m →
  Pr (gameKeyed C N A) ≤ ∑ g, (bits 217 + 2 * (N g).tests * bits 167 + smoothFactor ^ (3 * (N g).tries) *
    Real.exp ((N g).tests * loss (p g).k α) * endTerm (C g) (N g) (atKey C N g A) (h + 4 * m) m ^ (1 - 1 / α))

end MoulinCores
