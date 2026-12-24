import OutsideTables.Proof.Wire.Plan

/-! # The signers and helpers as a caller of the board -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Row Fp Split)
variable {p : Profile} {R : Rings p}

variable (R) in
/-- The desk, the vault, the noises of each attempt, and the commitments that a helper has sent. -/
structure State where
  desk : Desk R := {}
  vault : Vault p := {}
  noise : Name → p.Helper → Pair := 0
  given : Name → p.Helper → Option (Sealed p) := fun _ _ => none
variable (R) in
/-- Code that calls `H` and the board. -/
abbrev Outer := Prog (Bytes ⊕ Post R) (Two (fun _ => Out) Post.Reply)
def post (x : Bytes ⊕ Post R) : Outer R (Two (fun _ => Out) Post.Reply x) := call (R := Two (fun _ => Out) Post.Reply) x
/-- The job of a batch, which reads the items of this batch alone. -/
def jobOf (key : Key) (s : State R) (b : Name) (x : Order p) (ν : Named R) : Job R :=
  let v : Mine R := truth key s.vault 0 0
  { order := x, ν, noise n := if x.Has b (.attempt n) then s.noise n else 0
    values := { x₁ n := if x.Has b (.attempt n) then v.x₁ n else 0, x₂ n := if x.Has b (.attempt n) then v.x₂ n else 0
                second n := if x.Has b (.attempt n) then v.second n else 0
                wiresP n := if x.Has b (.kit n) then v.wiresP n else 0, bit n := if x.Has b (.kit n) then v.bit n else 0 } }
variable (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key)
/-- The vault as the book sees it on messages, beside any code for the hash. -/
def early {X : Type} {A : X → Type} (hash : Bytes → Prog X A Out) : (z : Bytes ⊕ Ask p) → Vault p → Prog X A (Two (fun _ => Out) Ask.Reply z × Vault p)
  | .inl z, V => (·, V) <$> hash z
  | .inr z, V => if Stays z then sample (Vault.answer key z V) else pure (blank z, V)
def booked (gate : Prop) (x : Call p) (s : State R) : Outer R (x.Reply × State R) :=
  (fun r => (r.1.1, { s with desk := { s.desk with book := r.1.2 }, vault := r.2 })) <$>
    (Book.step C Cs cap gate x s.desk.book).serve (early key fun z => post (.inl z)) s.vault
def sending (x : Call p) (e : R.L × R.K) (s : State R) : Outer R ((x.Reply × Option (Message R)) × State R) := do
  let (r, s) ← booked C Cs cap key True x s
  (sends s.desk.book e x r).elim (pure ((r, none), s)) fun y => (fun u => ((r, some ⟨y.2, u⟩), s)) <$> post (.inr (.send y.1 y.2))
/-- All noises of an attempt, as the ideal Commit draws them. -/
def noises (s : Split p.helpers) (n : Name) (x : Pair) : PMF (p.Helper → Pair) := each p.M fun a => if a ∈ C then pure 0 else s.noise n x a
/-- Commit on one attempt. The noises are drawn when it first counts. -/
def committing (ν : Named R) (n : Name) (s : State R) : Outer R (State R) := do
  let (r, s) ← booked C Cs cap key True (.commit n (ν.split C' n)) s
  if r = none then pure s else (fun y => { s with noise := update s.noise n y }) <$> sample (noises C (ν.split C' n) n (s.vault.items.nonces n).x)
/-- `move`, with its messages and tests left to the board. Take also asks that the told commitments of honest helpers were sent. -/
def outerMove : (x : Move R) → State R → Outer R (x.Reply × State R)
  | .oracle z, s => (·, s) <$> post (.inr (.oracle z))
  | .key named, s => do
    let (k, t) ← booked C Cs cap key True .key s
    match s.desk.book.key, k with
    | none, some k => do
      post (.inr (.key ⟨(truth key s.vault 0 0).toKeyPart, named k, k.1.2⟩)); pure (some k, { t with desk := { t.desk with key := named k } })
    | _, k => pure (k, t)
  | .enrol a S, s => if a ∉ C ∧ s.desk.book.key ≠ none ∧ #S = p.T then (fun u => (some u, s)) <$> post (.inr (.enrol a S)) else pure (none, s)
  | .hand a b ν, s => (s.desk.book.orders b).elim (pure (none, s)) fun x => if s.desk.Ready C a b x then do
      let ν := s.desk.naming b ν
      let s ← (List.range x.attempts).foldlM (fun s i => committing C C' Cs cap key ν (nameOf b i) s) s
      let s := { s with desk := { s.desk with named := update s.desk.named b (some ν) } }
      if ∀ i < x.attempts, nameOf b i ∈ s.desk.book.committed then
        (fun u : Option (Handed R) => (u, { s with
          desk := { s.desk with handed := insert (a, b) s.desk.handed }
          given := update s.given b (update (s.given b) a (u.map (·.sealed))) })) <$> post (.inr (.hand a b (jobOf key s b x ν)))
      else pure (none, s)
    else pure (none, s)
  | .take j b w c mac, s => do
    let ok ← (s.desk.book.orders b).elim (pure False) fun x => (fun g => mac = ∑ a, g a ∧ ∀ a ∉ C, s.given b a = some (own c b x a)) <$>
      each p.M fun a => if a ∈ C then pure 0 else post (.inr (.mac b a j (own c b x a)))
    booked C Cs cap key ok (.take j b w c) s
  | .seeds j n e, s => do
    booked C Cs cap key (← (s.desk.book.lists j n).elim (pure False) fun o => post (.inr (.seeds j o.list e))) (.seeds j n e) s
  | .answer j n i e, s => (fun r => (r.1.2, r.2)) <$> sending C Cs cap key (.answer j n i) e s
  | .show j n i b κ, s => do
    let ok ← match s.desk.book.lists j n, s.desk.shown j n i b with
      | some o, some c => if i ∈ o.answered then post (.inr (.show j o.list i b κ c.2)) else pure False
      | _, _ => pure False
    booked C Cs cap key ok (.show j n i b) s
  | .call x, s => if Plain x then sending C Cs cap key x 0 s else pure ((x.refuse, none), s)
def outerHost : (x : Bytes ⊕ Move R) → State R → Outer R (Two (fun _ => Out) Move.Reply x × State R)
  | .inl z, s => (·, s) <$> post (.inl z)
  | .inr x, s => outerMove C C' Cs cap key x s
/-- The whole run with its event, with `H` and the board outside. -/
def outer {α : Type} (E : Event p α) (P' : Player R α) : Outer R Prop := do
  let key ← sample (ideal Stock.key)
  let r ← P'.serve (outerHost C C' Cs cap key) {}
  (E key r.1 r.2.vault.items r.2.desk.book.key r.2.desk.book.called r.2.desk.book.signed).via fun z => post (.inl z)
/-- The caller with `H` as its own draws. -/
def absorb (E : Outer R Prop) : Caller R Prop := Prod.fst <$> E.serve (σ := Bytes → Option Out)
  (fun | .inl z, T => sample (ro (fun _ => unif Out) z T) | .inr x, T => (·, T) <$> call x) fun _ => none

/-! ## The parts -/
def PartReal : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (ε ε' : ℝ) (α : Type) (E : Event p α)
  (P' : Player R α) (h g m u : ℕ), Fine C C' Cs R ε ε' → P'.Calls h g m u →
  Pr (onWire C C' Cs cap E P') ≤ odds (board C Cs cap (realForm C C' Cs)) (absorb (outer C C' Cs cap E P')) + u * ε
def PartRelay : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (ε ε' : ℝ) (α : Type) (E : Event p α)
  (P' : Player R α), Fine C C' Cs R ε ε' →
  odds (board C Cs cap (lockForm C Cs True)) (absorb (outer C C' Cs cap E P')) ≤ Pr (onSteps C Cs cap E (translate C C' Cs cap P'))
def PartCounts : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (α : Type) (E : Event p α)
  (P' : Player R α) h g m u, P'.Calls h g m u → (absorb (outer C C' Cs cap E P')).Calls g u
theorem ends_of (a : PartReal) (b : PartRelay) (c : PartCounts) : StepEnds := fun p R C C' Cs cap ε ε' α E P' h g m u fine calls =>
  ⟨_, c p R C C' Cs cap α E P' h g m u calls, a p R C C' Cs cap ε ε' α E P' h g m u fine calls, b p R C C' Cs cap ε ε' α E P' fine⟩

end OutsideTables.Wire.Ends
