import Freshet.Statement.Claims
/-! # Freshet: the views game, paid for the keys that are made

`Views.Reduces` sums over all `U` numbers of keys, and counts a digest for each party and number. Where a number stands for a name
that the adversary can form by one hash, `U` is as large as its count of calls. This file states the reduction with a sum over the keys that
the adversary names in its moves `key`, and with the moves `entry` in place of `N U`. No term reads `U`.

The reduction `toNth n` plays each key itself until `n` keys are made. It gives the next key to the core, and is `toCore` for this key from then on. -/
noncomputable section
namespace Freshet
open Common ShortLived Classical Finset Function

/-- On each path, the calls of the program and the set `S` name at most `m` values in all. -/
def NamesAtMost {Q ι α : Type} {R : Q → Type} [DecidableEq ι] (name : Q → Option ι) (m : ℕ) : Prog Q R α → Finset ι → Prop
  | .ret _, _ => True
  | .draw _ k, S => ∀ b, NamesAtMost name m (k b) S
  | .ask x k, S => #(S ∪ (name x).toFinset) ≤ m ∧ ∀ r, NamesAtMost name m (k r) (S ∪ (name x).toFinset)

namespace Views
variable {St : Setting}
/-- The key that a move `key` names. -/
def Move.keyName : Move St → Option ℕ | .key κ .. => some κ | _ => none
def Move.isEntry : Move St → Bool | .entry .. => true | _ => false
/-- The keys still to pass (`inl`) or the key that went to the core (`inr`), once the move `x` comes in the state `s`. -/
def target (x : Move St) (s : State St) : ℕ ⊕ ℕ → ℕ ⊕ ℕ
  | .inl n => match x.keyName with
    | some κ => if κ < St.U ∧ s.keys κ = none then (if n = 0 then .inr κ else .inl (n - 1)) else .inl n
    | none => .inl n
  | .inr κ => .inr κ
variable (St)
/-- The step of `toCore` for the key that went to the core, and before that for the number `U`, which no key has. -/
def nthStep (a : Rho × Mat) (x : Move St) (u : (ℕ ⊕ ℕ) × State St × Extra St) :
    Prog (Call St) Call.Reply (x.Reply × (ℕ ⊕ ℕ) × State St × Extra St) :=
  let w := target x u.2.1 u.1
  (fun r => (r.1, w, r.2)) <$> redStep St a (w.elim (fun _ => St.U) id) x u.2
variable {St}
/-- **The reduction to the core for the key that is made after `n` others.** -/
def toNth (n : ℕ) (𝒜 : Adversary St) : Core.Adversary St.S := fun a => do
  let r ← ((𝒜 a).serve (nthStep St a) (.inl n, .empty, .empty)).serve (tabHost St) (fun _ => none)
  pure (St.body r.1.1.M, r.1.1.salt, r.1.1.sig)

/-- **The sum over numbers of keys is a sum over the keys that are made.** -/
def Renumbers : Prop := ∀ (St : Setting) (consent : (ℕ → Option Core.Slot) → Bytes → Prop) (𝒜 : Adversary St) (m : ℕ),
  (∀ a, NamesAtMost Move.keyName m (𝒜 a) ∅) →
  ∑ κ ∈ range St.U, Core.chance St.S consent (toCore κ 𝒜) ≤ ∑ n ∈ range m, Core.chance St.S consent (toNth n 𝒜)
/-- **The views reduce to the core, for a forger that names at most `m` keys** and makes `qE` moves `entry`. Each reduction calls `H` as `toCore` does. -/
def ReducesMade : Prop := ∀ (St : Setting) (𝒜 : Adversary St) (m qG qV qE : ℕ), St.Valid → (∀ a, NamesAtMost Move.keyName m (𝒜 a) ∅) →
  (∀ a, (𝒜 a).Calls Move.isG qG) → (∀ a, (𝒜 a).Calls Move.isVote qV) → (∀ a, (𝒜 a).Calls Move.isEntry qE) →
  chance St fewFinal 𝒜 ≤
    ∑ n ∈ range m, Core.chance St.S Core.consentAnswer (toNth n 𝒜) + lockLoss St (qG + (2 * St.N + 8) * qV + qE) ∧
  ∀ qH, (∀ a, (𝒜 a).Calls Move.isH qH) → ∀ n a, (toNth n 𝒜 a).Calls Core.Move.isHash (qH + 4 * qV)
end Views
end Freshet
