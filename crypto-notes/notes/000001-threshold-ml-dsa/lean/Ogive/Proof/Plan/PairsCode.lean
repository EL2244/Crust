import Ogive.Proof.Plan.PairsCalls
/-! # Two pairs: blocks and lists on names

The code follows the front. It reads hidden values of B by names, marks events and makes checks. -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Finset Function Common
open Ogive.Front (Shadow Inner AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α : Type}

/-- What a list adds. node names the chain value once it is shut, sym names the chain value under the showing of a place, and gone keeps dead places. -/
structure After (slots : Bool) (Γ : Setting) where
  (w : ℕ) (chain : Option Chain) (pid : Hash) (S : Seats slots Γ) (node : Option Node) (sym : ℕ → Option (Hash ⊕ Node)) (gone : ℕ → Option Kept)
abbrev Keeper (slots : Bool) (Γ : Setting) := Ogive.Keeper (.pairs slots) Γ Links (After slots Γ)
abbrev Code (slots : Bool) (Γ : Setting) := StateT (Shadow (.pairs slots) Γ) (Below slots Γ)
def op (x : Op slots Γ) : Code slots Γ x.Reply := (Common.call x : Below slots Γ _)
def mark (e : Event slots Γ) : Code slots Γ Unit := op (.mark e)
def check (p : Prop) : Code slots Γ Unit := op (.check p)
/-- A public call. The table keeps the answer. -/
def look : (z : Ora slots Γ) → Code slots Γ z.Ans
  | .inl y => op (.pub (.inl y))
  | .inr z => do let v ← op (.pub (.inr z)); modify fun s => { s with table := update s.table z (some v) }; pure v
def run (p : Pairs.Code slots Γ α) : Code slots Γ α := p.serve look
section Steps
variable (A : Mat) (t : Vec 6 Fq) (rest : Pair) (i : Γ.Party) (pid : Hash) (S : Seats slots Γ) (k : Keeper slots Γ)
/-- The party sits at the place p, in the group of its team. -/
def seated (p : Fin 4) : Code slots Γ Unit := do check (S p = i ∧ (InB i ↔ groupOf p = hidden Γ)); mark (.seat pid S)
/-- A value under the link key that the place p took from the string x. -/
def via (p : Fin 4) (x : Key) (u : Under) : Code slots Γ Key :=
  if groupOf p = hidden Γ then run do u.read (← taken pid S p x) else do
    let δ := x + (← op (.look (.string pid S (mateOf p))))
    if δ ≠ 0 then mark (.took (S p) pid δ)
    op (.get (.under pid S p δ u))
/-- The values under the link keys of both places of A. -/
def pairOf (u : Under) : Code slots Γ (Key × Key) := do pure (← op (.get (.under pid S (inA Γ 0) 0 u)), ← op (.get (.under pid S (inA Γ 1) 0 u)))
/-- The piece of B. -/
def pieceOf (d₁ : Hash) : Code slots Γ Key := do
  let x ← op (.get (.str pid S (.half d₁ (S (inB Γ 0))))); let y ← op (.get (.str pid S (.half d₁ (S (inB Γ 1)))))
  let z ← pairOf pid S (.across d₁); pure ((x : Key) + y + z.1 + z.2)

/-! ## Blocks -/
def commitA (a K : ℕ) : Pairs.Code slots Γ (Option (Hash × (Fin 64 → Γ.ρ.Half) × Key) × Keeper slots Γ) := do
  let (r, k) ← Ogive.commit A i k pid a K
  match r, k.pools pid with
  | some r, some P => do pure (some (r.1, r.2, (← link pid P.S (mateOf P.p)) + (← F (.link i (P.S (mateOf P.p)) pid))), k)
  | _, _ => pure (none, k)
def commitB (a K : ℕ) : Code slots Γ (Option (Hash × (Fin 64 → Γ.ρ.Half) × Key) × Keeper slots Γ) :=
  ((k.pools pid).filter fun P => 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ a ∧ a + K ≤ P.J).elim (pure (none, k)) fun P => do
    let k := k.setPool pid { P with next := a + K }
    seated i pid P.S P.p
    mark (.token i (← run (H (.token pid a K i))) pid a K); op (.make (.com pid P.S P.p a K))
    let x ← op (.look (.sent pid P.S P.p a K))
    x.2.elim (pure (none, k)) fun parts => do
      let bad ← each 64 fun t => if t.val < K then op (.look (.fails pid P.S (a + t))) else pure false
      if ∃ t, bad t then pure (none, k.drop pid) else do
        modify fun s => { s with sent := update s.sent (i, pid, a) (some (x.1, parts)) }
        pure (some (x.1, parts, ← op (.look (.string pid P.S P.p))), k.setBlock (pid, a) (some (.committed K)))
/-- The test on the link string, and taking it. -/
def linked {M : Type → Type 1} [Monad M] (a : ℕ) (x : Key) (step : M (Option α × Keeper slots Γ)) : M (Option α × Keeper slots Γ) :=
  ((k.pools pid).filter fun P => P.more.string.getD x = x).elim (pure (none, k.setBlock (pid, a) none)) fun P =>
    (fun r => (r.1, if r.1.isSome then r.2.setPool pid { P with more.string := some x } else r.2)) <$> step
/-- The pads at a preimage of the digest cm in the table. -/
def Found (s : Shadow (.pairs slots) Γ) (a K : ℕ) (cm : Hash) (pad : Fin 64 → Γ.ρ.Half) : Prop :=
  ∃ sd x, s.table (.inl (.commit pid a K i sd)) = some (cm, x) ∧ padsOf K x = some pad
/-- What is taken off the sum for the place l: the padded parts that B sent, and the pads of A. -/
def strings (s : Shadow (.pairs slots) Γ) (a K : ℕ) (cm : Fin 4 → Hash) (l : Fin 4) : Fin 64 → Γ.ρ.Half :=
  if Inner (f := .pairs slots) Hid S l then (s.sent (S l, pid, a)).elim 0 (·.2) else
    if h : ∃ pad, Found (S l) pid s a K (cm l) pad then h.choose else 0
def complete (a K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) : Code slots Γ Unit := do
  let s ← get
  check (s.tosses + K ≤ Γ.Qa)
  discard <| each 2 fun b => do check ((← op (.look (.sent pid S (inB Γ b) a K))) = (cm (inB Γ b), some (strings pid S s a K cm (inB Γ b))))
  discard <| each 64 fun t => if t.val < K then do
      check ((← op (.look (.fails pid S (a + t)))) = false)
      modify fun s => { s with tosses := s.tosses + 1, number := update s.number (pid, a + t) (some s.tosses) }
      let v ← op (.look (.value pid S (a + t)))
      mark (.summed pid (a + t) ((model slots Γ).sum A () () (sum t - (Form.pairs slots).add fun l => strings pid S s a K cm l t) (update 0 0 v)))
    else pure ()
  op (.unlock [.com pid S (inB Γ 0) a K, .com pid S (inB Γ 1) a K])
  discard <| each 2 fun b => do
    op (.note (cm (inA Γ b)))
    if ¬ InB (S (inA Γ b)) ∧ ∀ sd x, s.table (.inl (.commit pid a K (S (inA Γ b)) sd)) ≠ some (cm (inA Γ b), x) then mark (.void pid a K (S (inA Γ b)) (cm (inA Γ b)))
  if ∀ l, ¬ Inner (f := .pairs slots) Hid S l → ∃ pad, Found (S l) pid s a K (cm l) pad then
    modify fun s => { s with ready := (List.range K).map (pid, a + ·) ++ s.ready }
def openB (a K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) : Code slots Γ (Option (Salt × (Fin 4 → Salt)) × Keeper slots Γ) :=
  orElse (k.setBlock (pid, a) none) do
    let P ← need (k.pools pid)
    test (k.blocks (pid, a) = some (.committed K) ∧ sum = below K sum ∧ some (cm P.p) = ((← get).sent (i, pid, a)).map (·.1))
    OptionT.lift do
      seated i pid P.S P.p
      let ct ← run (H (.content pid P.S a K cm sum)); let l := P.S (partner P.p)
      modify fun s => { s with opens := (i, ct) :: s.opens }
      if ∀ l, Inner (f := .pairs slots) Hid P.S l → (P.S l, ct) ∈ (← get).opens then complete A pid P.S a K cm sum
      mark (.opens i l pid a K ct)
      let own ← op (.get (.gate i l ct))
      pure ((← op (.look (.salted pid a K i l ct)), fun p => if p = partner P.p then own else 0), k.setBlock (pid, a) (some (.opened K cm sum ct)))

/-! ## Lists -/
/-- The live places of a list that opens, where κ is the piece of A. -/
def place (d₁ : Hash) (mu : Bytes) (κ : Key) : List Attempt → ℕ → Code slots Γ (List Bool)
  | [], _ => pure []
  | x :: l, n => do
    check ((x.pid, x.j) ∈ (← get).ready); mark (.seat x.pid S)
    op (.make (.shf pid S d₁ κ n))
    let p ← Option.elim (← op (.get (.shf pid S d₁ κ n))) (pure none) fun y => run (Γ.ρ.steer (.pairs slots) fips A t mu x.w y)
    let b ← p.elim (pure false) fun p => op (.look (.flag x.pid S x.j p.c))
    mark (.placed x.pid x.j x.w mu (p.map (·.c)) b)
    let other ← p.elim (pure false) fun p => (·.1) <$> run (tested S A (fun _ => rest) (hidden Γ + 1) x p.c)
    if b ∧ other then pure [b] else (b :: ·) <$> place d₁ mu κ l (n + 1)
def opening (d₁ : Hash) (l : Listed (After slots Γ)) : Code slots Γ (List Bool) := do
  let κ ← run (coinOf pid S d₁ (hidden Γ + 1))
  mark (.known d₁ κ)
  let live ← place A t rest pid S d₁ l.mu κ l.places 0
  op (.unlock ((List.range live.length).map (.shf pid S d₁ κ))); mark (.opened d₁)
  pure live
end Steps
end Ogive.Pairs.Sym
