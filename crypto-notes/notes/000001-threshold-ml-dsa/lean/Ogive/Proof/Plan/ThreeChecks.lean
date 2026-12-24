import Ogive.Proof.Plan.ThreeCells
/-! # Three signers: notes that only the proof keeps, and the checks on calls of the vault -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front
variable {Γ : Setting}

/-- The values o and the pieces in a Claim. -/
abbrev Told (Γ : Setting) := (Fin 3 → Counts Γ) × (Fin 3 → Word)
/-- What the digest d of a stage holds. -/
structure Dig (Γ : Setting) where (coin : Fin 3 → Key) (told : Option (Told Γ)) (n kit : ℕ) (places : List (ℕ × Attempt × Pick)) (d : Hash)
/-- lost: a call broke the order of steps. odd: two inputs met in a digest, or a test passed on a hidden value. Then the counters of Commit and of kits, blocks that
were taken, marks, coins that passed, showings, the number of Releases, the sums that complete contents fix, the digests of stages, Claim, n and lb of a Release, and the
attempts that had a live place. -/
structure Extra (Γ : Setting) where
  (lost odd : Prop) (next kits : Γ.Party × Hash → ℕ) (taken : List (Γ.Party × Hash × ℕ)) (mark : Γ.Party → Hash × ℕ → Option Attempt)
  (coined : Γ.Party × Hash → Option (Fin 3 → Key)) (shown : List (Γ.Party × Hash)) (gives : ℕ) (plan : Hash × ℕ → Option (ℕ × (Fin 64 → Vec 6 Fq)))
  (digs : Γ.Party × Hash → List (Dig Γ)) (lbs : Γ.Party × Hash → Option (Told Γ × ℕ × Hash)) (placed : List (Hash × ℕ))
def Extra.start : Extra Γ := ⟨False, False, 0, 0, [], fun _ _ => none, fun _ => none, [], 0, fun _ => none, fun _ => [], fun _ => none, []⟩
/-- Marks the attempts of l as free at the party i. -/
def Extra.free (e : Extra Γ) (i : Γ.Party) (l : List Attempt) : Extra Γ :=
  { e with mark := update e.mark i fun x => (l.find? fun a => (a.pid, a.j) = x) <|> e.mark i x }
variable (β : Books Γ) (e : Extra Γ)
/-- The party is honest and has a place in the pool. -/
def Sits (i : Γ.Party) (P : Pool Γ) : Prop := i ≠ Γ.u ∧ ∃ p, P.S p = i
/-- The places that the stages of a list have covered. -/
def covered' (i : Γ.Party) (d₁ : Hash) : ℕ := (β.stages (i, d₁)).getLast?.elim 0 (·.done)
/-- **The order of steps,** which the clerk keeps. -/
def Pre : Op Γ → Prop
  | .ora _ | .name .. => True
  | .deal _ => β.key = none
  | .toss pid S J _ => β.key.isSome ∧ β.pools pid = none ∧ Seated .three S ∧ J ≤ 4096 ∧ β.tosses + J ≤ Γ.Qa
  | .commit i pid a K => ∃ P ∈ β.pools pid, Sits i P ∧ 1 ≤ K ∧ K ≤ 64 ∧ e.next (i, pid) ≤ a ∧ a + K ≤ P.J
  | .open i pid a K _ sum => (∃ x, β.sent (i, pid, a) = some (K, x)) ∧ β.opens (i, pid, a) = none ∧ sum = below K sum
  | .take i pid a K _ => (∃ o ∈ β.opens (i, pid, a), o.K = K) ∧ (i, pid, a) ∉ e.taken
  | .list i r places => ∃ P ∈ β.pools r.pid, Sits i P ∧ r.S = P.S ∧ 1 ≤ places.length ∧ places.length ≤ 64 ∧ places.map (fun x => (x.pid, x.j)) = r.places ∧
      r.places.Nodup ∧ ∀ x ∈ places, e.mark i (x.pid, x.j) = some x ∧ ∃ P' ∈ β.pools x.pid, P'.S = P.S
  | .coin i d₁ _ => (β.lists (i, d₁)).isSome ∧ e.coined (i, d₁) = none
  | .score i d₁ rq => ∃ l ∈ β.lists (i, d₁), β.gave (i, d₁) = none ∧ 1 ≤ rq.sizes.1 ∧ covered' β i d₁ + rq.sizes.1 ≤ l.places.length ∧
      e.kits (i, l.pid) ≤ rq.sizes.2 ∧ match rq with
        | .first _ _ coin => β.stages (i, d₁) = [] ∧ e.coined (i, d₁) = some coin
        | .later _ _ told => ∃ y ∈ (β.stages (i, d₁)).getLast?, told = below y.st.places.length told
        | .release .. => False
  | .release i d₁ n told => (β.lists (i, d₁)).isSome ∧ β.gave (i, d₁) = none ∧
      ∃ y ∈ (β.stages (i, d₁)).getLast?, 1 ≤ n ∧ n ≤ y.st.places.length ∧ told = below y.st.places.length told
  | .shows i d₁ _ => (β.gave (i, d₁)).isSome ∧ (i, d₁) ∉ e.shown
/-- At most 3 Q_a Releases. -/
def Few : Op Γ → Prop | .release .. => e.gives < 3 * Γ.Qa | _ => True
/-- The attempt lies in a complete content, with the sum that this fixed. -/
def Planned (x : Attempt) : Prop := ∃ a K w, ∃ t : Fin 64, e.plan (x.pid, a) = some (K, w) ∧ t.val < K ∧ x.j = a + t ∧ x.w = w t ∧ ∃ P ∈ β.pools x.pid, P.toss = x.toss
/-- A List names attempts of complete contents that had no live place. -/
def Unplaced : Op Γ → Prop | .list _ _ places => ∀ x ∈ places, (x.pid, x.j) ∉ e.placed ∧ Planned β e x | _ => True
/-- The checks up to a level. -/
def Allowed (level : ℕ) (x : Op Γ) : Prop := (1 ≤ level → Pre β e x) ∧ (2 ≤ level → Few e x) ∧ (3 ≤ level → Unplaced β e x)

/-! ## Equal digests have equal inputs -/
variable (i : Γ.Party) (d₁ : Hash)
def SameList (l : Listed (Ask .three Γ)) : Prop := β.lists (i, d₁) = none ∧ ∀ i' l', β.lists (i', d₁) = some l' → l' = l
/-- A stage with the digest of y belongs to another party on the same list, with the same stages up to it. -/
def SameStage (y : Dig Γ) : Prop := ∀ (i' : Γ.Party) (d' : Hash) (t : ℕ), (e.digs (i', d'))[t]?.map (·.d) = some y.d →
  d' = d₁ ∧ i' ≠ i ∧ (e.digs (i', d')).take (t + 1) = e.digs (i, d₁) ++ [y]
def SameCall (pb : Hash) (y : Told Γ × ℕ × Hash) : Prop :=
  (∀ i' d' y', e.lbs (i', d') = some y' → y'.2.2 = y.2.2 → d' = d₁ ∧ i' ≠ i ∧ e.digs (i', d') = e.digs (i, d₁) ∧ y' = y) ∧
  ∀ d' z, β.gave (i, d') = some z → z.pb ≠ pb

/-! ## The win -/
def Unopened' (msg : Bytes) : Prop := ¬ ∃ i d₁ l, β.lists (i, d₁) = some l ∧ l.more.msg = msg ∧
  ∀ q, l.more.S q ≠ Γ.u → ∃ l' ∈ β.lists (l.more.S q, d₁), l'.more = l.more
/-- μ is that of an opened list. -/
def Signed (mu : Bytes) : Prop := ∃ i d₁ l, β.lists (i, d₁) = some l ∧ (β.live d₁).isSome ∧ l.mu = mu
/-- Some reply, for calls after the end. -/
def junk : (x : Op Γ) → x.Reply
  | .ora (.inl _) => fun _ => 0 | .ora (.inr (.inl x)) => x.law.support_nonempty.choose | .ora (.inr (.inr _)) => none
  | .deal _ | .commit .. | .open .. | .take .. => none | .toss .. | .list .. | .release .. => 0 | .name .. => ([], 0) | .coin .. | .shows .. => false
  | .score .. => ([], 0)
/-- The index of the first bit 1 among the first s. -/
def firstBit (s : ℕ) (b : Fin 64 → ZMod 2) : Option ℕ := (List.finRange 64).findIdx? fun k => k.val < s ∧ b k = 1
end Ogive.Three.Proof
