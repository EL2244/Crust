import Ogive.Statement.Three.Game
/-! # Three signers: the public part of the parties' code

The front has two parts. The *clerk* runs what the keepers do in the open: pools, blocks, marks, counters and the order of the steps. It calls the *vault* for
each value that needs a hash or a secret. -/
noncomputable section
namespace Ogive.Three
open Classical Finset Function Common
variable {Γ : Setting}

/-- The calls of the clerk. ora passes a call of the adversary on. name gives μ and d₁, coin is the test (L4), and shows the test (S3). -/
inductive Op (Γ : Setting)
  | ora (z : Ora .three Γ) | deal (rest : Γ.Party → Pair) | toss (pid : Hash) (S : Seats Γ) (J : ℕ) (named : Named Γ)
  | commit (i : Γ.Party) (pid : Hash) (a K : ℕ)
  | «open» (i : Γ.Party) (pid : Hash) (a K : ℕ) (cm : Fin 3 → Hash) (sum : Fin 64 → Γ.ρ.Wrap)
  | take (i : Γ.Party) (pid : Hash) (a K : ℕ) (sd : Fin 3 → Salt)
  | name (r : Ask .three Γ) (places : List Attempt) | list (i : Γ.Party) (r : Ask .three Γ) (places : List Attempt)
  | coin (i : Γ.Party) (d₁ : Hash) (coin : Fin 3 → Key) | score (i : Γ.Party) (d₁ : Hash) (r : Request Γ)
  | release (i : Γ.Party) (d₁ : Hash) (n : ℕ) (told : Counts Γ) | shows (i : Γ.Party) (d₁ : Hash) (value : Key)
/-- commit gives none if the pads run out, and some none if a draw fails. open gives ct first, take the opened sums, and score first the numbers in the list of the
places with a pick. -/
abbrev Op.Reply : Op Γ → Type
  | ora z => z.Reply | deal _ => Option (Vec 6 Fq) | toss .. => Hash | commit .. => Option (Option (Hash × (Fin 64 → Γ.ρ.Half)))
  | «open» .. => Option (Hash × Salt × (Fin 3 → Salt)) | take .. => Option (Fin 64 → Vec 6 Fq) | name .. => Bytes × Hash | list .. => Fin 3 → Key
  | coin .. | shows .. => Bool | score .. => List ℕ × Counts Γ × Counts Γ × Tables Γ | release .. => Resp × (Fin 3 → Key)
abbrev Caller (Γ : Setting) := Rho × Mat → Prog (Op Γ) Op.Reply Forgery
/-- The numbers n and kit of a request for Score. -/
def _root_.Ogive.Request.sizes : Request Γ → ℕ × ℕ | .first n kit _ | .later n kit _ => (n, kit) | .release .. => (0, 0)

namespace Clerk
/-- The last step of a list, with the places that stages have covered and the numbers of the places of the last stage. -/
inductive Turn | listed | scored (done : ℕ) (numbers : List ℕ) | released (called : ℕ)
abbrev Desk (Γ : Setting) := Ogive.Keeper .three Γ (Kits Γ) Turn
structure State (Γ : Setting) where
  (dealt keyed : Bool) (making : Hash → Option (Making Γ)) (attempts : ℕ) (keepers : Γ.Party → Desk Γ)
abbrev Code (Γ : Setting) := Prog (Op Γ) Op.Reply
def ask (x : Op Γ) : Code Γ x.Reply := call x
def State.at {α : Type} (σ : State Γ) (i : Γ.Party) (step : Desk Γ → Code Γ (α × Desk Γ)) : Code Γ (α × State Γ) :=
  (fun r => (r.1, { σ with keepers := update σ.keepers i r.2 })) <$> step (σ.keepers i)
variable (i : Γ.Party) (k : Desk Γ) (pid d₁ : Hash)
def commit (a K : ℕ) : Code Γ (Option (Hash × (Fin 64 → Γ.ρ.Half)) × Desk Γ) :=
  ((k.pools pid).filter fun P => 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ a ∧ a + K ≤ P.J).elim (pure (none, k)) fun P =>
    let k := k.setPool pid { P with next := a + K }
    (fun | none => (none, k) | some none => (none, k.drop pid) | some (some x) => (some x, k.setBlock (pid, a) (some (.committed K)))) <$>
      ask (.commit i pid a K)
def «open» (a K : ℕ) (cm : Fin 3 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) : Code Γ (Option (Salt × (Fin 3 → Salt)) × Desk Γ) :=
  orElse (k.setBlock (pid, a) none) do
    test ((k.pools pid).isSome ∧ k.blocks (pid, a) = some (.committed K) ∧ sum = below K sum)
    let r ← OptionT.mk (ask (.open i pid a K cm sum))
    pure (r.2, k.setBlock (pid, a) (some (.opened K cm sum r.1)))
def take (a K : ℕ) (sd : Fin 3 → Salt) : Code Γ (Option Unit × Desk Γ) := orElse (k.setBlock (pid, a) none) do
  let P ← need (k.pools pid)
  match k.blocks (pid, a) with
  | some (.opened K' _ _ ct) => do
    test (K' = K); let w ← OptionT.mk (ask (.take i pid a K sd))
    pure ((), (k.setBlock (pid, a) none).release (((List.finRange 64).filter (·.val < K)).map fun t : Fin 64 => ⟨pid, a + t, P.toss, w t, ct⟩))
  | _ => failure
def list (r : Ask .three Γ) : Code Γ (Option (Fin 3 → Key) × Desk Γ) := orElse k do
  let P ← need (k.pools r.pid)
  test (1 ≤ r.places.length ∧ r.places.length ≤ 64 ∧ r.S = P.S ∧ r.approvers ⊆ univ.image P.S ∧ #r.approvers = Γ.T ∧ r.w = 0)
  let l ← need (r.places.mapM k.free)
  test (r.places.Nodup ∧ ∀ x ∈ r.places, ∃ P' ∈ k.pools x.1, P'.S = P.S)
  let (mu, d₁) ← OptionT.lift (ask (.name r l))
  test (k.lists d₁ = none)
  pure (← OptionT.lift (ask (.list i r l)),
    { k.setList d₁ (some ⟨r.pid, mu, l, .listed⟩) with free := fun x => if x ∈ r.places then none else k.free x })
def score (r : Request Γ) : Code Γ (Option (Counts Γ × Counts Γ × Tables Γ) × Desk Γ) := orElse (k.setList d₁ none) do
  let l ← need (k.lists d₁); let P ← need (k.pools l.pid)
  let done ← (match r, l.more with
    | .first _ _ coin, .listed => do test (← OptionT.lift (ask (.coin i d₁ coin))); pure 0
    | .later _ _ told, .scored done numbers => do test (told = below numbers.length told); pure done
    | _, _ => failure : OptionT (Code Γ) ℕ)
  test (1 ≤ r.sizes.1 ∧ done + r.sizes.1 ≤ l.places.length ∧ P.more.next ≤ r.sizes.2 ∧ r.sizes.2 + r.sizes.1 ≤ P.more.count)
  let y ← OptionT.lift (ask (.score i d₁ r))
  pure (y.2, (k.setPool l.pid { P with more.next := r.sizes.2 + y.1.length }).setList d₁ (some { l with more := .scored (done + r.sizes.1) y.1 }))
def release (n : ℕ) (told : Counts Γ) : Code Γ (Option (Resp × (Fin 3 → Key)) × Desk Γ) := orElse (k.setList d₁ none) do
  let l ← need (k.lists d₁); test (k.pools l.pid).isSome
  match l.more with
  | .scored _ numbers => do
    test (1 ≤ n ∧ told = below numbers.length told); let called ← need numbers[n - 1]?
    pure (← OptionT.lift (ask (.release i d₁ n told)), k.setList d₁ (some { l with more := .released called }))
  | _ => failure
def reclaim (value : Key) : Code Γ (Option Unit × Desk Γ) := match k.lists d₁ with
  | some ⟨_, _, places, .released called⟩ => (fun b : Bool =>
      if b then (some (), (k.setList d₁ none).release (places.drop (called + 1))) else (none, k.setList d₁ none)) <$> ask (.shows i d₁ value)
  | _ => pure (none, k.setList d₁ none)
def answer : (m : Move Γ) → State Γ → Code Γ (m.Reply × State Γ)
  | .deal rest, σ => if σ.dealt then pure (none, σ) else
      (fun star : Option (Vec 6 Fq) => (star, { σ with dealt := true, keyed := star.isSome })) <$> ask (.deal rest)
  | .pool S J J', σ => if σ.keyed ∧ Sized S J J' then
      (fun pid => (some pid, { σ with making := update σ.making pid (σ.making pid <|> some ⟨S, J, J', none⟩) })) <$> sample (unif Hash)
    else pure (none, σ)
  | .toss pid named, σ => ((σ.making pid).filter fun P => P.tossed.isNone ∧ σ.attempts + P.J ≤ Γ.Qa).elim (pure (none, σ)) fun P =>
    (fun toss : Hash => (some toss, { σ with
      making := update σ.making pid (some { P with tossed := some (toss, named) }), attempts := σ.attempts + P.J })) <$> ask (.toss pid P.S P.J named)
  | .keep i pid, σ => pure <| match σ.making pid with
    | some ⟨S, J, J', some (toss, named)⟩ => ((), if h : i ≠ Γ.u ∧ ∃ p, S p = i then
        { σ with keepers := update σ.keepers i ((σ.keepers i).keep pid ⟨S, h.2.choose, toss, J, 0, J', 0, named⟩) } else σ)
    | _ => ((), σ)
  | .commit i pid a K, σ => σ.at i fun k => commit i k pid a K
  | .open i pid a K cm sum, σ => σ.at i fun k => «open» i k pid a K cm sum
  | .take i pid a K sd, σ => σ.at i fun k => take i k pid a K sd
  | .list i r, σ => σ.at i fun k => list i k r
  | .score i d₁ r, σ => σ.at i fun k => score i k d₁ r
  | .release i d₁ n told, σ => σ.at i fun k => release i k d₁ n told
  | .reclaim i d₁ value, σ => σ.at i fun k => reclaim i k d₁ value
def host : (x : Ora .three Γ ⊕ Move Γ) → State Γ → Code Γ (Reply Γ x × State Γ)
  | .inl z, σ => (·, σ) <$> ask (.ora z)
  | .inr m, σ => answer m σ
def start : State Γ := ⟨false, false, fun _ => none, 0, fun _ => .empty⟩
end Clerk
/-- The adversary with the clerk, as a caller of the vault. -/
def clerk (𝒜 : Adversary Γ) : Caller Γ := fun a => Prod.fst <$> (𝒜 a).serve Clerk.host Clerk.start
end Ogive.Three
