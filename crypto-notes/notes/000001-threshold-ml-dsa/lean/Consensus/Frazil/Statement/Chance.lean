import Consensus.Frazil.Statement.Registration
/-! # Registration with the hash as a random oracle

`Registers` holds off the events that `Calls` names. This game bounds the failure of its conclusion,
for one identity and one number, and the terms of the bound are the sizes of the fields of `Calls`. Over many lines and
terms the bounds add. The signature of the owner is ideal (a forged post or a false listing voids the win, and there is
no reduction), the late blocks extend the early ones (finality is free), and keys and signatures are drawn apart from the
oracle. The player holds all other identities, leaders and blocks. It gets the two hashes of the post at once, picks the
state above the turn and the early blocks, then gets both keys and picks the late blocks. It wins if the path meets
`Path` (no forged post among its conditions) and the identity is not served. Calls are classical. -/
noncomputable section
namespace Consensus.Frazil.Registration
open Common
open scoped ENNReal

abbrev Hashing := Prog Input fun _ => Str
structure Player where
  σ : Type
  first : (hashes : Kind → Str) → Hashing (State × List Block × σ)
  second : σ → (keys : Kind → Str) → Hashing (List Block)

/-- The inputs that the tests of a path can hash: the identity of each post with the key of each showing. -/
def reads (setting number : Str) (items : List Item) : List Input :=
  items.flatMap fun
    | .post p => items.filterMap fun | .showing w => some (setting, number, p.id, w.key) | _ => none
    | _ => []
/-- Calls the hash on each input, and returns inputs with values. -/
def readAll : List Input → Hashing (List (Input × Str))
  | [] => pure []
  | x :: xs => do let y ← call x; let r ← readAll xs; pure ((x, y) :: r)

/-- The game for an identity, its owner key and an open number, with keys drawn from κ. The field `hash` of R is not read:
the player wins if it wins under some function that agrees with the oracle at the two inputs of the post and at all
inputs that tests can hash. It counts only with lists of at most N lines each and at most I items. -/
def game (R : Rules) (id owner number : Str) (κ : PMF (Kind → Str)) (N I : ℕ) (A : Player) : Hashing Prop := do
  let key ← sample κ
  let hash₀ ← call (R.setting, number, id, key false)
  let hash₁ ← call (R.setting, number, id, key true)
  let (s, early, σ) ← A.first fun b => if b then hash₁ else hash₀
  let late ← A.second σ key
  let table ← readAll ((R.setting, number, id, key false) :: (R.setting, number, id, key true) ::
    reads R.setting number (early ++ late).flatten)
  pure (s.opens = number ∧ s.voters.length ≤ N ∧ s.next.length ≤ N ∧ (early ++ late).flatten.length ≤ I ∧
    ∃ H : Input → Str, (∀ x ∈ table, H x.1 = x.2) ∧ Path { R with hash := H } s ⟨id, owner, key⟩ early late ∧
      ¬ Served { R with hash := H } s ⟨id, owner, key⟩ (early ++ late))

/-- The terms for early calls and lists that hold a key, and for values of the hash that meet a post. -/
def terms (N I q₁ q₂ : ℕ) (ε γ : ℝ≥0∞) : ℝ≥0∞ := 2 * (q₁ + 4 * N) * ε + (2 * (q₁ + q₂ + I ^ 2) + 4 * I + 5) * γ
/-- **The chance.** Let each value of the hash have mass at most γ, each key of each kind mass at most ε, and let drawn keys
fail the tests of form, or be equal, with chance at most η. A player with q₁ calls before the keys show and q₂ after
wins with chance at most η + 2 (q₁ + 4N) ε + (2 (q₁ + q₂ + I²) + 4I + 5) γ. -/
def Rare : Prop := ∀ (R : Rules) (id owner number : Str) (κ : PMF (Kind → Str)) (ν : PMF Str) (N I q₁ q₂ : ℕ)
  (η ε γ : ℝ≥0∞) (A : Player), (∀ y, ν y ≤ γ) → (∀ b k, κ.map (· b) k ≤ ε) →
  κ.toOuterMeasure {k | ¬ ((∀ b, R.form b (k b)) ∧ k false ≠ k true)} ≤ η →
  (∀ h, (A.first h).Calls (fun _ => true) q₁) → (∀ σ k, (A.second σ k).Calls (fun _ => true) q₂) →
  (Env.random fun _ => ν).law (game R id owner number κ N I A) True ≤ η + terms N I q₁ q₂ ε γ

/-- At 2^128 calls, 128 lines, 2^32 items, ε = 2^-256 and hashes of 32
bytes or more, the terms are at most 2^-125. This ε is the best case for keys from seeds of 32 bytes, and η has no figure. -/
def Figure : Prop := ∀ q₁ q₂ N I : ℕ, q₁ + q₂ ≤ 2 ^ 128 → N ≤ 128 → I ≤ 2 ^ 32 →
  terms N I q₁ q₂ (2⁻¹ ^ 256) (2⁻¹ ^ 256) ≤ 2⁻¹ ^ 125

end Consensus.Frazil.Registration
