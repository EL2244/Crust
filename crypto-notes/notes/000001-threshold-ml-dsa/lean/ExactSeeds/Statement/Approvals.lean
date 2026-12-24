import ExactSeeds.Statement.Keys
/-! # Approvals, and the hash calls of the reductions

The games of `Statement.Protocol` and `Statement.Keys` count a message as signed once an attempt has settled on it. The games here
read approvals alone: a forger wins on a message that too few honest holders have approved. Such a win is a win of the ordinary
game, so each bound on that game holds here too. The last claims count the oracle calls that the reductions add above the online game.
Under a fixed function in place of the hash, where the bounds are stated, a program makes no oracle call. So these counts have
content only in a world with an oracle, where the same programs run. -/
noncomputable section
namespace ExactSeeds.Approvals
open Classical Finset Common Protocol Keys
open scoped BigOperators

section Games
variable (W : World) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ)
/-- The number of honest holders whose applications have approved `m`. -/
def votes (st : State Γ.N (Held ρ)) (m : Bytes) : ℕ := #{j | j ∉ C ∧ m ∈ (st.party j).approves}
/-- The forger wins with a signature that the stock verifier accepts, on a message that fewer than `k` honest holders approved. -/
def oneKey (k : ℕ) (B : Protocol.Forger W Γ ρ) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let pk : Online.Key := (a, image a.2 s)
  let ((m, σ), st) ← (B pk).serve (host Γ ρ C cap (fun y => call y) W.hash pk (trueValues Γ.N ρ Γ.σ a.2 s))
    (State.start (Held.empty ρ))
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ votes Γ ρ C st m < k)
/-- The same under a stored key among many, with the approvals given under this key. -/
def manyKeys (k : ℕ) (B : Keys.Forger W Γ ρ) : W.Prog Prop := do
  let ((j, m, σ), ks) ← B.serve (own W Γ ρ C cap) []
  match ks[j]? with
  | some ⟨a, s, some true, st⟩ => pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ votes Γ ρ C st m < k)
  | _ => pure False
end Games

/-- **One key.** A forgery on a message that fewer than `k` honest holders approved wins the ordinary game, if `k` and the corrupt
holders together do not pass the number of approvers. A valid profile allows `k = 1`, where no honest holder approved, and
`k = approvers - f`. -/
def OneKey : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap k : ℕ)
    (B : Protocol.Forger (.plain H expandA) Γ ρ), Γ.Valid → k + #C ≤ Γ.approvers →
  let W : World := .plain H expandA
  W.Pr (oneKey W Γ ρ C cap k B) ≤ W.Pr (Protocol.game W Γ ρ C cap false B)
/-- **Many keys.** The same for many runs of key generation. -/
def ManyKeys : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap k : ℕ)
    (B : Keys.Forger (.plain H expandA) Γ ρ), Γ.Valid → k + #C ≤ Γ.approvers →
  let W : World := .plain H expandA
  W.Pr (manyKeys W Γ ρ C cap k B) ≤ W.Pr (Keys.game W Γ ρ C cap false B)
/-- Under each key, a signed message was approved under this key by all honest members of a set of approvers, so by at least one
honest holder. -/
def Approved : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (α : Type) (B : Prog (Empty ⊕ KeyAsk Γ ρ) (Two (fun _ => Unit) fun _ => KeyAnswer ρ) α), Γ.Valid → #C ≤ Γ.f →
  Leaves (fun r : α × List (KeyRec Γ ρ) => ∀ y ∈ r.2, ∀ m ∈ y.st.signed, ∃ S : Finset (Fin Γ.N), #S = Γ.approvers ∧
      (∀ j ∈ S, j ∉ C → m ∈ (y.st.party j).approves) ∧ ∃ j ∈ S, j ∉ C)
    (B.serve (own (.plain H expandA) Γ ρ C cap) [])
/-- **Unforgeability on approvals.** Over the ideal engine and an ideal key generation, a forger with at most `f` corrupt holders and the
coordinator, who forges under a stored key on a message that fewer than `approvers - f` honest holders approved, gives a forger of the
stock signer. The bound is that of `Keys.Unforgeable`. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N))
    (Q n L : ℕ) (B : Keys.Forger (.plain H expandA) Γ ρ), Γ.Valid → #C ≤ Γ.f → Γ.σ.delta < 1 → Generates _ Γ ρ B (n + 1) →
  let W : World := .plain H expandA
  let S := Γ.setting
  W.Pr (manyKeys W Γ ρ C Q (Γ.approvers - Γ.f) B) ≤ (n + 1) * (S.theta ^ Q *
    (W.euf65 true (L + 1) (Online.toStock W S L (toOnline W Γ ρ C Q (guess W Γ ρ C Q n B))) +
      (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299))

/-! ## Calls -/

/-- The ask names a request with more than `k` attempts. -/
def long {N : ℕ} {ρ : Rule} (k : ℕ) : Ask N ρ → Bool
  | .start _ r | .look r .. => k < r.attempts.length
  | _ => false
/-- The same for an ask under a key. -/
def longUnder {Γ : Profile} {ρ : Rule} (k : ℕ) : KeyAsk Γ ρ → Bool
  | .under _ x => long k x
  | _ => false
/-- The program makes at most `h` oracle calls and `n` asks, and no ask that `barred` marks. -/
structure Budget {Q X α : Type} {R : Q ⊕ X → Type} (barred : X → Bool) (p : Prog (Q ⊕ X) R α) (h n : ℕ) : Prop where
  oracles : p.Calls Sum.isLeft h
  asks : p.Calls Sum.isRight n
  none : p.Calls (Sum.elim (fun _ => false) barred) 0
/-- Where one hash value costs one call, the reduction to the online game adds at most `2 + 2k` oracle calls for each ask, if
requests name at most `k` attempts. -/
def HashesOnline : Prop := ∀ (W : World) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap h n k : ℕ)
    (B : Protocol.Forger W Γ ρ) pk, (∀ x, (W.hash x).Calls (fun _ => true) 1) → Budget (long k) (B pk) h n →
  (toOnline W Γ ρ C cap B pk).Calls Sum.isLeft (h + n * (2 + 2 * k))
/-- Where a hash value and a matrix cost one call each, the reduction to one key adds as many, and passes at most `n` asks on. -/
def HashesGuess : Prop := ∀ (W : World) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap runs h n k : ℕ)
    (B : Keys.Forger W Γ ρ) pk, (∀ x, (W.hash x).Calls (fun _ => true) 1) → W.matrix.Calls (fun _ => true) 1 →
  Budget (longUnder k) B h n → Budget (long k) (guess W Γ ρ C cap runs B pk) (h + n * (2 + 2 * k)) n
/-- The oracle calls of the whole reduction, from many keys to the stock signer. -/
def Hashes : Prop := ∀ (W : World) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (Q runs L h n k : ℕ)
    (B : Keys.Forger W Γ ρ) pk, (∀ x, (W.hash x).Calls (fun _ => true) 1) → W.matrix.Calls (fun _ => true) 1 →
  Budget (longUnder k) B h n →
  (Online.toStock W Γ.setting L (toOnline W Γ ρ C Q (guess W Γ ρ C Q runs B)) pk).Calls Sum.isLeft
    ((600 * L + 1442) * Q + (h + 2 * n * (2 + 2 * k)))
end ExactSeeds.Approvals
