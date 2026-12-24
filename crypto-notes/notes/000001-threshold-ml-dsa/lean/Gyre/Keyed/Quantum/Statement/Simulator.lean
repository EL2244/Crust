import Gyre.Keyed.Statement.Typed
import Gyre.Late.Statement.Claims
/-! # From the typed party to the late game, with no list of queries

The simulator plays an adversary of the typed party inside the late game. It runs the ideal service and the parties' own code on
shadows of the processes. It answers each call of the oracle by a few values of tables, as a function of its state, so the call may
come in superposition. A key of an honest dealer is a value of a private table at the batch and the dealer. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators
variable {p : Setup} {π : Primitives}

/-- The types of the typed party. The place of a pad is a block and a place in its stream. -/
abbrev kinds (p : Setup) (π : Primitives) : Late.Kinds p where
  Key := Key; Digest := Digest; Node := Node p π; Context := Digest; Spare := π.kem.EK; Aux := Option (List Fq)
  Parcel := Parcel π; Digests := List Digest; Long := Long; Slot := Fin (p.N + 1) × Fin (2 ^ 25)
  kappa := (·.kappa); item r w := embed r w.item; spread := spread
  pick M j d := d[(roll M).idxOf j]?
  coeff M i := if h : Function.Bijective (values M i) then (Equiv.ofBijective _ h).symm else .refl _
def job' (c : Digest) : Typed.Job → Late.Job (kinds p π) | .keygen => .keygen c | .sign a w B => .sign c a w B
def head' (h : Typed.Head p) : Late.Head (kinds p π) := ⟨h.digests, h.sums⟩
def block (n m v : ℕ) : ℕ := ((List.range m).find? fun b => v < start n m (b + 1)).getD 0
/-- How the typed party hashes each datum. -/
def format (mat : Rho → Vec 6 Fq → List Fq) : Late.Format (kinds p π) where
  code := let hash (x : Node p π) : Prog (Node p π) (fun _ => Digest) Digest := call x
    fun
    | .list job M o key => do
      let d ← key.elim (pure none) fun k => some <$> hash (.key k.1 k.2)
      let (j, c) : Typed.Job × Digest := match job with | .keygen c => (.keygen, c) | .sign c a w B => (.sign a w B, c)
      hash (.list (← hash (.task j c d)) M o)
    | .parcel w => hash (.parcel (some w)) | .dealt sid i d => hash (.gamma sid i d)
    | .first sid D h u => do
      hash (.first sid D (fun i => (h i).map fun k => ⟨k.digests, k.sums⟩) (← u.elim (pure none) fun v => some <$> hash (.matrix v)))
    | .next V e => hash (.next V e) | .group V G => hash (.group V G) | .body v => hash (.body v)
    | .name sid V rho t => do hash (.name sid V (← hash (.key rho t)))
  slot n m v := (Fin.ofNat _ (block n m v), Fin.ofNat _ (v - start n m (block n m v)))
  aux k := k.map fun k => mat k.1 k.2

/-! ## Tables -/
/-- A batch and a dealer. -/
abbrev Address (p : Setup) := Digest × Party p
/-- The private oracles: a table for the values that anyone may read and the late game does not give, one for inputs under the keys of honest dealers and the
uniform keys of links, and the keys and coins of each address. -/
abbrev Side (p : Setup) (π : Primitives) := In p π ⊕ In p π ⊕ Address p
abbrev Side.Out : Side p π → Type := Two In.Out (Two In.Out fun _ => (Party p → Key) × (Party p → Key))
def Side.law : (x : Side p π) → PMF x.Out | .inl x | .inr (.inl x) => x.law | .inr (.inr _) => unif _
abbrev Tabs (p : Setup) (π : Primitives) := Prog (Late.In (kinds p π) ⊕ Side p π) (Two Late.In.Out Side.Out)
def late (x : Late.In (kinds p π)) : Tabs p π x.Out := call (R := Two Late.In.Out Side.Out) (.inl x)
def side (x : Side p π) : Tabs p π x.Out := call (R := Two Late.In.Out Side.Out) (.inr x)
def priv (x : In p π) : Tabs p π x.Out := side (.inr (.inl x))
def drawn (a : Address p) : Tabs p π ((Party p → Key) × (Party p → Key)) := side (.inr (.inr a))
def column (k : Option Key) (sid d : Digest) (b : Fin (p.N + 1)) (i l : Party p) : Tabs p π Long :=
  each _ fun c => late (.pad k sid d (b, c) i l)
/-- The values that anyone may read. -/
def pub : (x : In p π) → Tabs p π x.Out
  | .hash x => late (.hash x) | .kappa k sid i l => late (.kappa k sid i l) | .coin d => late (.challenge d)
  | .stream k sid i l => late (.stream k sid i l)
  | .pad k sid i l d b => if h : b < p.N + 1 ∧ (i ∈ p.C ∨ l ∈ p.C) then column (some k) sid d ⟨b, h.1⟩ i l else side (.inl (.pad k sid i l d b))
  | x => side (.inl x)
/-- `opened` lists the addresses that have disclosed. `streams` holds the part of each stream that gives points, with its rows. -/
structure Mem (p : Setup) (π : Primitives) where
  (state : State p π) (book : Book p.N π) (opened : List (Address p)) (streams : Address p → ℕ × (Party p → Rows p Fq))
  (items : Address p → Party p → Rows p Fq)
def Mem.Shown (m : Mem p π) (sid : Digest) (i l : Party p) : Prop :=
  (∃ x ∈ m.state.procs, x.party = i ∧ x.batch.map (·.sid) = some sid) ∧ (l ∈ p.C ∨ (sid, i) ∈ m.opened)
def inlay (r : ℕ) (v : Rows p Fq) (w : Long) : Long := fun c =>
  if c.val < r then nth v c else if c.val < r + 16 then nth v (p.rows + (c.val - r)) else w c
variable (z : Seeds p.N π) (ν : ℕ → Digest)
/-- A read of the oracle. `all` says that the reader sees the private table at every key, as honest code does. -/
def look (all inlaid : Prop) (m : Mem p π) : (x : In p π) → Tabs p π x.Out :=
  let keyed (x : In p π) (k : Key) sid i l (mend : x.Out → x.Out) : Tabs p π x.Out :=
    if i ∉ p.C ∧ (all ∨ m.Shown sid i l) then do if (← drawn (sid, i)).1 l = k then mend <$> priv x else pub x else pub x
  fun
  | .mask b K ct sid i l κ => if all ∧ b = false ∧ l ∉ p.C ∧ uniformKey p.C True z l ct = some K then priv (.mask b K ct sid i l κ)
      else pub (.mask b K ct sid i l κ)
  | .kappa k sid i l => keyed (.kappa k sid i l) k sid i l id
  | .half k sid i l => keyed (.half k sid i l) k sid i l id
  | .tagKey k sid i l => keyed (.tagKey k sid i l) k sid i l id
  | .stream k sid i l => keyed (.stream k sid i l) k sid i l
      (if inlaid then inlay (m.streams (sid, i)).1 ((m.streams (sid, i)).2 l) else id)
  | .tag k sid i l y => if i ∉ p.C ∧ (all ∨ m.Shown sid i l) then do
        if k = (← priv (.tagKey ((← drawn (sid, i)).1 l) sid i l)) then priv (.tag 0 sid i l y) else pub (.tag k sid i l y)
      else pub (.tag k sid i l y)
  | .pad k sid i l d b => if h : b < p.N + 1 ∧ i ≠ l ∧ i ∉ p.C ∧ l ∉ p.C ∧ (all ∨ m.Shown sid i l ∧ m.Shown sid l i) then do
        let k' : Key := (← priv (.half ((← drawn (sid, i)).1 l) sid i l)) + (← priv (.half ((← drawn (sid, l)).1 i) sid l i))
        if k = k' then column none sid d ⟨b, h.1⟩ i l else pub (.pad k sid i l d b)
      else pub (.pad k sid i l d b)
  | .nonce n .. => pure (ν n)
  | x => pub x
/-- Honest code in memory `m`. It changes the book alone. -/
def inside {α : Type} (inlaid : Prop) (m : Mem p π) (c : Code p π α) : Tabs p π (α × Book p.N π) := c.serve (fun
  | .inl x, b => service p.C True True z x b
  | .inr x, b => (·, b) <$> look z ν True inlaid m x) m.book
/-- The proofs with each tag in the name of an honest party removed, unless a process of that party in the batch made the statement and holds a key from the party of `x`. -/
def valid' (s : State p π) (x : Proc p π) (b : Batch p π) (y : Party p → Digest) (τ : Proofs p π) : Proofs p π := fun i =>
  match τ i with
  | some (.inl a) => if i ∈ p.C ∨ ∃ w ∈ s.procs, w.party = i ∧ w.batch.map (·.sid) = some b.sid ∧ y i ∈ w.said ∧ (w.keys x.party).isSome
      then some (.inl a) else none
  | t => t
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The view of a process that has not halted. -/
def live (x : Proc p π) : Option (Seen p) := if x.halted then none else x.seen
/-- The move with false tags dropped, until the process has disclosed. It hashes only what the move itself hashes. -/
def sieve (m : Mem p π) (mv : Move p π) : Code p π (Move p π) := match m.state.procs[mv.proc]? with
  | some x => match x.batch, live x, mv with
    | some b, V, mv => if (b.sid, x.party) ∈ m.opened then pure mv else match V, mv with
      | some V, .pass n τ => (fun y => .pass n (valid' m.state x b (fun _ => y) τ)) <$> vouching (place Γ H E x).2 b.sid V.V
      | some V, .take n P τ => (fun y => .take n P (valid' m.state x b y τ)) <$>
          each p.N fun i => sharing (place Γ H E x).2 (opens (x.plan Γ H E b V) V.rest) b.sid V.V (P.map (·.at i))
      | _, .disclose n τ => (fun y => .disclose n (valid' m.state x b (fun _ => y) τ)) <$> hash (.statement 7 b.sid 0 0)
      | _, mv => pure mv
    | _, _, mv => pure mv
  | none => pure mv
/-- The checks of a dealing, with the name of the batch. -/
def checkList (c : Record p π) (x : Proc p π) (M : Hellos p π) (hellos : Sigs p π) (objections : Party p → Sigs p π) : Code p π (Option Digest) := do
  if ¬ (x.batch = none ∧ M x.party = some (x.nonce, x.spare.1) ∧ (← vetted enc c x.task M hellos objections)) then return none
  let sid ← hash (.list x.task M {y | (objections y.1 y.2).isSome})
  let links ← each p.N fun l => use (.link x.party l)
  pure (if p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
    ∀ l, (M l).isSome → (objections l x.party).isSome ∨ (links l).isSome then some sid else none)
/-- The parcels of a dealing with the keys `k` and the items `u`, and their digests. -/
def parcels (x : Proc p π) (sid : Digest) (M : Hellos p π) (objections : Party p → Sigs p π) (k : (Party p → Key) × (Party p → Key))
    (u : Party p → Rows p Fq) : Code p π ((Party p → Option (Parcel π)) × List Digest) := do
  let j := x.party
  let w ← each p.N fun l => ((M l).filter fun _ => l ≠ j).elim (pure none) fun m => do
    let some e ← (if (objections l j).isSome then pure (some (π.wrap m.2 (k.2 l))) else use (.link j l)) | pure none
    let κ : Digest ← ask (.kappa (k.1 l) sid j l)
    let c ← masked (objections l j).isSome e sid j l κ (k.1 l)
    pure (some (⟨e.1, c, κ, if l ∈ seeded (listed M) j then [] else flat (rows x.job M) (u l)⟩ : Parcel π))
  (w, ·) <$> (roll (listed M)).mapM fun l => hash (.parcel (w l))
def gaps (r : ℕ) (M : Members p) (j : Party p) (u : Party p → Rows p Fq) (l : Party p) : Rows p Fq :=
  if l ∈ seeded M j then 0 else trim r (u l)

/-! ## The simulator -/
abbrev Outer (p : Setup) (π : Primitives) :=
  Prog ((Late.In (kinds p π) ⊕ Late.Move (kinds p π)) ⊕ Side p π) (Two (Two Late.In.Out fun _ => Late.Reply (kinds p π)) Side.Out)
def lift {α : Type} (c : Tabs p π α) : Outer p π α := c.via fun
  | .inl x => call (R := Two (Two Late.In.Out fun _ => Late.Reply (kinds p π)) Side.Out) (.inl (.inl x))
  | .inr x => call (R := Two (Two Late.In.Out fun _ => Late.Reply (kinds p π)) Side.Out) (.inr x)
def ideal (mv : Late.Move (kinds p π)) : Outer p π (Late.Reply (kinds p π)) :=
  call (R := Two (Two Late.In.Out fun _ => Late.Reply (kinds p π)) Side.Out) (.inl (.inr mv))
/-- Points that pass the test of `Σ` at `l`. The shadow runs its program on them, and no reply holds a value that the program computes from them. -/
def filler (σ : Fin (p.f + 1) → Ext Fq) (l : Party p) : Rows p Fq := fun t =>
  if p.rows ≤ t.val then nth (∑ e, point l ^ e.val • σ e) (t.val - p.rows) else 0
def run {α : Type} (m : Mem p π) (c : Code p π α) (ν : ℕ → Digest := 0) : Outer p π (α × Book p.N π) := lift (inside z ν True m c)
def mimic (mv : Move p π) (m : Mem p π) : Outer p π (Sent p π × Mem p π) :=
  let shadowed (mv : Move p π) (ν : ℕ → Digest) : Outer p π (Sent p π × Mem p π) := do
    let ((o, s), book) ← run z m (do drive enc mat Γ H E z.public (← sieve Γ H E m mv) m.state) ν
    pure (o, { m with state := s, book })
  let after (mv' : Late.Move (kinds p π)) : Outer p π (Sent p π × Mem p π) := do
    let y ← shadowed mv 0
    if y.2.state.procs ≠ m.state.procs then (fun _ => y) <$> ideal mv' else pure y
  match mv, m.state.record, m.state.procs[mv.proc]? with
  | .start i job, some c, _ => do
    let n := m.state.procs.length
    let (_, m') ← shadowed mv 0
    let some y := m'.state.procs[n]? | pure ({}, m')
    let v := (← ideal (.start i (job' c.name job) y.spare.1)).2.elim 0 (·.1.hello.1)
    let (σ, book) ← run z m (signOn enc i .hello (.hello y.task i v y.spare.1))
    pure ({ hello := some (v, y.spare.1), sigs := fun _ => σ },
      { m' with book, state := { m'.state with procs := m'.state.procs.set n { y with nonce := v } } })
  | .deal n M a o, some c, some x => do
    let (some sid, _) ← run z m (checkList enc c x M a o) | pure ({}, m)
    let k ← lift (drawn (sid, x.party))
    let r := rows x.job M
    let u := gaps r (listed M) x.party (← sample (unif (Party p → Rows p Fq)))
    let ((w, d), _) ← run z m (parcels x sid M o k u)
    let y ← ideal (.deal n M {y | (o y.1 y.2).isSome} d)
    let h : Typed.Head p := ⟨d, (y.2.bind (·.1.own)).elim 0 (·.sums)⟩
    let σ := coefficients (listed M) x.party h.sums
    let (t, book) ← run z m (signOn enc x.party .header (.head sid x.party h))
    let v (l : Party p) : Rows p Fq := if l ∈ p.C then fun t => y.1.getD (p.C.toList.idxOf l * (p.rows + 16) + t.val) 0 else filler σ l
    let x' := { x with batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := k.1, coins := k.2, own := some (h, w), mine := v x.party }
    pure ({ head := some (h, w), sigs := fun _ => t }, { m with
      book, state := { m.state with procs := m.state.procs.set n x' }
      streams := Function.update m.streams (sid, x.party) (r, v - u), items := Function.update m.items (sid, x.party) u })
  | .test n D h w .., _, some x => do
    let y ← shadowed mv 0
    let (some x', some b) := (y.2.state.procs[n]?, x.batch) | pure y
    if x.halted ∨ x.seen.isSome then pure y
    else if x'.halted then (fun _ => y) <$> ideal (.test n ∅ (fun _ => none) (fun _ => none) 0)
    else if x'.seen.isSome then do
      let (k, _) ← run z m (each p.N fun i => do
        pure ((← ask (.half (x.out i) b.sid x.party i)) + (← ask (.half ((x'.keys i).getD 0) b.sid i x.party)) : Key))
      (fun _ => y) <$> ideal (.test n D (fun i => (h i).map head') (fun i => (w i).bind fun a => (x'.keys i).map (a, ·)) k)
    else pure y
  | .parts n g, _, some x => match x.halted, x.seen, (place Γ H E x).1 with
    | false, some V, .sum v _ => if 0 < #V.D ∧ v.length ≤ 2 ^ 24 ∧ ∀ i < #V.D, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * p.f + 1 then
        (fun o => ({ values := o.1 }, m)) <$> ideal (.parts n fun c => if c < v.length then g (block v.length #V.D c) else none)
      else pure ({}, m)
    | _, _, _ => pure ({}, m)
  | .release n, _, some x => match x.halted, x.seen, x.batch, place Γ H E x with
    | false, some V, some b, (c, locked) => if c matches .show .. | .tell .. then do
        let o ← ideal (.release n)
        let ((y, τ), _) ← run z m do
          let y ← sharing locked (opens (x.plan Γ H E b V) V.rest) b.sid V.V o.1
          (y, ·) <$> if c matches .show .. then tagsOn x b.sid y else pure fun _ => none
        let seen := (o.2.bind (·.1.seen)).map fun W => (⟨W.D, W.rest, W.V⟩ : Seen p)
        pure ({ values := o.1, tags := τ }, { m with state := { m.state with procs := m.state.procs.set n { x with said := y :: x.said, seen } } })
      else pure ({}, m)
    | _, _, _, _ => pure ({}, m)
  | .disclose n _, _, some x => do
    let (o, m') ← shadowed mv 0
    let some b := x.batch | pure (o, m')
    if o.keys = [] then return (o, m')
    if (b.sid, x.party) ∈ m.opened then return (o, { m' with opened := (b.sid, x.party) :: m'.opened })
    let v := (← ideal (.disclose n)).1
    let c : Rows p (Poly p) := fun t k => v.getD (t.val * (p.f + 1) + k.val) 0
    let a := (b.sid, x.party); let r := rows x.job b.M
    pure (o, { m' with
      opened := a :: m'.opened
      streams := Function.update m'.streams a (r, fun l t => (trim r c t).at l - m'.items a l t) })
  | .sums n o, _, _ => after (.sums n o) | .coin n, _, _ => after (.coin n) | .vouch n, _, _ => after (.vouch n)
  | .pass n _, _, _ => after (.pass n) | .take n P _, _, _ => after (.take n P) | .message n a _, _, _ => after (.message n a)
  | .vote n, _, _ => after (.vote n)
  | mv, _, _ => shadowed mv 0
def respond : (x : In p π ⊕ Move p π) → Mem p π → Outer p π (Two In.Out (fun _ => Sent p π) x × Mem p π)
  | .inl x, m => (·, m) <$> lift (look z 0 False True m x)
  | .inr mv, m => mimic z enc mat Γ H E mv m
def Mem.empty : Mem p π := ⟨⟨∅, none, [], [], [], [], false⟩, .empty, [], fun _ => (0, 0), 0⟩
/-- The adversary of the late game. -/
def simulator (𝒜 : Adversary p π) : Late.Adversary (kinds p π) := do
  let z ← closed (seeds π)
  Prod.fst <$> aside Side.law ((𝒜 z.public).serve (respond z enc mat Γ H E) .empty)
end Gyre.Keyed.Typed.Lifted
