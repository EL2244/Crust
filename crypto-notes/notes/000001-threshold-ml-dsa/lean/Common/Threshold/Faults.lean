import Common.Threshold
/-! # Faults of machines, as transformations of a scheme

The game hands over a machine's present state at a corruption, gives each step fresh coins and never puts a state back.
Each definition below turns a scheme into one whose machines fail in one more way, and a claim on the transformed scheme
is a claim under that fault. What the environment keeps for a fault (backups, a record of coins) lies in the shared
state, so a corruption shows only what the machine holds now, a backup that was restored into it included; only
`keeping` puts all history in the machine. The store answers honest machines alone, which departs from the rule on ideal
resources in `Threshold`: a machine that is corrupt from the start does not get coins that it shares with an honest
clone (`Witness.StoreStaysHidden`). -/
noncomputable section
namespace Common.Threshold
open Classical Function
variable {τ : Types} {O : Type} {RO : O → Type} (S : Scheme τ O RO)

/-- Steps and ideal resources draw from the steps' coins alone. The faults on coins say what they should only for such a
scheme: a draw elsewhere hides from them. The list over ML-DSA-65 does not meet this, since its signer draws its nonce
itself (`Witness.ListOverMldsaNotTossed`). -/
def Scheme.Tossed : Prop := (∀ i run x c s, NoDraw (S.step i run x c s)) ∧ ∀ bad c x z, NoDraw (S.ideal bad c x z)

/-- A step of the scheme inside a transformation that adds calls `Z` of its own to the ideal resources. -/
def Scheme.lift {Z : Type} {V : Z → Type} {α : Type} (p : Prog (O ⊕ S.Ask) (Two RO S.Ans) α) :
    Prog (O ⊕ (S.Ask ⊕ Z)) (Two RO (Two S.Ans V)) α :=
  p.via fun | .inl o => call (R := Two RO (Two S.Ans V)) (.inl o) | .inr a => call (R := Two RO (Two S.Ans V)) (.inr (.inl a))
/-- The store that the environment keeps for each honest machine. Only the machine itself writes its part, and other honest machines read it only if `own` is false. -/
inductive Store (X : Type) | put (x : X) | get (j : τ.Id) (n : ℕ)
abbrev Store.Ans {X : Type} : Store (τ := τ) X → Type | .put _ => Unit | .get .. => Option X
def Store.serve {X : Type} (own : Bool) (bad : τ.Id → Prop) (caller : Option τ.Id) :
    (x : Store (τ := τ) X) → (τ.Id → List X) → Store.Ans x × (τ.Id → List X)
  | .put x, h => match caller with
    | some i => if bad i then ((), h) else ((), update h i (x :: h i))
    | none => ((), h)
  | .get j n, h => match caller with
    | some i => if bad i ∨ (own ∧ j ≠ i) then (none, h) else ((h j)[n]?, h)
    | none => (none, h)
/-- The ideal resources of the scheme, beside a store of `X`. -/
def Scheme.withStore {X : Type} (own : Bool) : (τ.Id → Prop) → Option τ.Id → (x : S.Ask ⊕ Store (τ := τ) X) →
    S.Shared × (τ.Id → List X) → Prog O RO (Two S.Ans Store.Ans x × S.Shared × (τ.Id → List X))
  | bad, c, .inl y, (z, h) => (fun r => (r.1, r.2, h)) <$> S.ideal bad c y z
  | bad, c, .inr y, (z, h) => pure ((Store.serve own bad c y h).1, z, (Store.serve own bad c y h).2)

/-- No erasure: the state also holds each earlier state, with the coins of the step that left it and the answers of the
ideal resources, so a corruption shows the whole history. The history begins after the set-up: the coins of the set-up,
where long-term keys are made, are not in it. -/
def Scheme.keeping (_ : S.Tossed) : Scheme τ O RO := { S with
  State := S.State × List (S.State × S.Coins × List (Σ x, S.Ans x))
  setup := (fun r => (r.1, fun i => (r.2.1 i, []), r.2.2)) <$> S.setup
  step := fun i run x c s => (fun r => (r.1.1, r.1.2, (s.1, c, r.2) :: s.2)) <$> (S.step i run x c s.1).serve
    (R' := Two RO S.Ans) (fun
      | .inl y, l => (·, l) <$> call (R := Two RO S.Ans) (.inl y)
      | .inr y, l => (fun a => (a, ⟨y, a⟩ :: l)) <$> call (R := Two RO S.Ans) (.inr y)) [] }

/-- Restores. Before each step the environment keeps the machine's state, and the network may put back the state of `n`
steps ago through `f`, where `n = 0` names the present state: a restart (`n = 0`) or the restore of a backup if `f`
clears volatile memory, the resume of a snapshot if `f` is the identity and `keeps` holds for the runs that were open. The network also names the inner run: the run
`r` stands for `r.unpair.1`. The machine keeps, beside its state, the run under which each inner run last began. A
restore keeps that record only for the inner runs that `keeps` says the restored state remembers, which is the claim's
argument; by default it keeps none, which closes each open run until a command starts its inner run again, and can hide a second answer in one run (`Statement/Resume`). The machine starts an inner run only if it has no record of it, and takes the messages of an inner run under
that run alone, so that each run's start and notes stay together in the log. -/
def Scheme.restoring (f : S.State → S.State) (keeps : S.State → ℕ → Bool := fun _ _ => false) : Scheme τ O RO := { S with
  In := S.In ⊕ ℕ
  Out := Option S.Out
  State := S.State × (ℕ → Option ℕ)
  Shared := S.Shared × (τ.Id → List (S.State × (ℕ → Option ℕ)))
  Ask := S.Ask ⊕ Store (τ := τ) (S.State × (ℕ → Option ℕ))
  Ans := Two S.Ans Store.Ans
  setup := (fun r => (r.1, fun i => (r.2.1 i, fun _ => none), r.2.2, fun _ => [])) <$> S.setup
  step := fun i run x c s =>
    let go (x : Command τ ⊕ S.In) (m : ℕ → Option ℕ) :
        Prog (O ⊕ (S.Ask ⊕ Store (S.State × (ℕ → Option ℕ)))) (Two RO (Two S.Ans Store.Ans)) _ := do
      let _ ← call (R := Two RO (Two S.Ans Store.Ans)) (.inr (.inr (.put s)))
      let r ← S.lift (S.step i run.unpair.1 x c s.1)
      pure ((some r.1.1, r.1.2), r.2, m)
    match x with
    | .inl t => if (s.2 run.unpair.1).isSome then pure ((none, []), s) else go (.inl t) (update s.2 run.unpair.1 (some run))
    | .inr (.inl y) => if s.2 run.unpair.1 = some run then go (.inr y) s.2 else pure ((none, []), s)
    | .inr (.inr 0) => pure ((none, []), f s.1, fun k => if keeps (f s.1) k then s.2 k else none)
    | .inr (.inr (n + 1)) => do
      let o ← call (R := Two RO (Two S.Ans Store.Ans)) (.inr (.inr (.get i n)))
      pure ((none, []), (o.map fun p => (f p.1, fun k => if keeps (f p.1) k then p.2 k else none)).getD s)
  ideal := S.withStore true }

/-- Coins that repeat: the environment keeps each machine's coins, and the network may tell a machine to take, at its
next step, the coins of the `n`-th last step of machine `j`, itself or a clone. The machine holds only the pointer, and
fetches the coins at that step. -/
def Scheme.repeating (_ : S.Tossed) : Scheme τ O RO := { S with
  In := S.In ⊕ τ.Id × ℕ
  Out := Option S.Out
  State := S.State × Option (τ.Id × ℕ)
  Shared := S.Shared × (τ.Id → List S.Coins)
  Ask := S.Ask ⊕ Store (τ := τ) S.Coins
  Ans := Two S.Ans Store.Ans
  setup := (fun r => (r.1, fun i => (r.2.1 i, none), r.2.2, fun _ => [])) <$> S.setup
  step := fun i run x c s =>
    let go (x : Command τ ⊕ S.In) : Prog (O ⊕ (S.Ask ⊕ Store S.Coins)) (Two RO (Two S.Ans Store.Ans)) _ := do
      let c ← match s.2 with
        | some (j, n) => (fun o => o.getD c) <$> call (R := Two RO (Two S.Ans Store.Ans)) (.inr (.inr (.get j n)))
        | none => pure c
      let r ← S.lift (S.step i run x c s.1)
      let _ ← call (R := Two RO (Two S.Ans Store.Ans)) (.inr (.inr (.put c)))
      pure ((some r.1.1, r.1.2), r.2, none)
    match x with
    | .inl t => go (.inl t)
    | .inr (.inl y) => go (.inr y)
    | .inr (.inr p) => pure ((none, []), s.1, some p)
  ideal := S.withStore false }

/-- Coins from the network: a known, biased or constant source. The network may set the coins of a machine's next step. -/
def Scheme.supplied (_ : S.Tossed) : Scheme τ O RO := { S with
  In := S.In ⊕ S.Coins
  Out := Option S.Out
  State := S.State × Option S.Coins
  setup := (fun r => (r.1, fun i => (r.2.1 i, none), r.2.2)) <$> S.setup
  step := fun i run x c s =>
    let go (x : Command τ ⊕ S.In) := (fun r => ((some r.1.1, r.1.2), r.2, none)) <$> S.step i run x (s.2.getD c) s.1
    match x with
    | .inl t => go (.inl t)
    | .inr (.inl y) => go (.inr y)
    | .inr (.inr c') => pure ((none, []), s.1, some c') }

/-- A leak: the network may ask an honest machine for `view` of its state (the disk, say), at any time and as often as the
model's `allows` lets it. The machine stays honest and goes on by its code, and each leak is a step in the log. A claim
under this fault bounds the leaks through `allows`, and leaks stand beside corruption of other machines. -/
def Scheme.leaking {V : Type} (view : S.State → V) : Scheme τ O RO := { S with
  In := S.In ⊕ Unit
  Out := S.Out ⊕ V
  step := fun i run x c s => match x with
    | .inl t => (fun r => ((.inl r.1.1, r.1.2), r.2)) <$> S.step i run (.inl t) c s
    | .inr (.inl y) => (fun r => ((.inl r.1.1, r.1.2), r.2)) <$> S.step i run (.inr y) c s
    | .inr (.inr ()) => pure ((.inr (view s), []), s) }
end Common.Threshold
