import Gyre.Records.Statement.Typed
import Gyre.Records.Late.Statement.Claims
import Gyre.Keyed.Quantum.Statement.Simulator
/-! # From the typed party with many records to the late game, with no list of queries

The simulator plays an adversary of the typed party inside the late game. It runs the ideal service and the parties' own code on
shadows of the processes. It answers each call of the oracle by a few values of tables, as a function of its state, so the call may
come in superposition. A key of an honest dealer is a value of a private table at the batch and the dealer's number. A parcel for an honest
newcomer is the stream alone. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open scoped BigOperators
variable {p : Setup} {π : Primitives}

/-- The values of `Σ` at the members whose points are their streams alone, and its coefficients above the committee's degree. -/
def valuesUp (c : Committee p) (M : Members p) (i : Party p) (σ : Fin (p.f + 1) → Ext Fq) (k : Fin (p.f + 1)) : Ext Fq :=
  if k.val ≤ c.f then values c M i (c.cut σ) k else σ k
/-- The types of the typed party. A context holds the record that runs a task, the one that takes shares, and the unread counts. The place of a pad is
a block and a place in its stream. `coeff` is interpolation on public points: it finds the coefficients of `Σ` from its values at the members whose points come only from
streams. Where these values do not fix the coefficients, it leaves its input as it is. -/
abbrev kinds (p : Setup) (π : Primitives) : Late.Kinds p where
  Key := Key; Digest := Digest; Node := Node p π; Context := Record p π × Option (Record p π) × Unread; Spare := π.kem.EK; Aux := Option (List Fq)
  Parcel := Parcel π; Digests := List Digest; Long := Long; Slot := Fin (p.N + 1) × Fin (2 ^ 25)
  kappa := (·.kappa); item r w := embed r w.item; spread := spread
  pick c M j d := d[(roll c M).idxOf j]?
  sized m d := d.length = m
  coeff c M i := if h : Function.Bijective (valuesUp c M i) ∧ ∀ σ, (∀ e, c.f < e.val → valuesUp c M i σ e = 0) ↔ c.cut σ = σ
    then (Equiv.ofBijective _ h.1).symm else .refl _
  cuts c M i v := by
    split
    · rename_i h
      rw [← h.2, Equiv.ofBijective_apply_symm_apply _ h.1]
    · exact ⟨fun h => funext fun e => by by_cases c' : e.val ≤ c.f <;> simp_all [Committee.cut],
        fun h e he => by have := congrFun h e; simp_all [Committee.cut, Nat.not_le.2 he]⟩
  com := (·.1.com); next x := (x.2.1.getD x.1).com
  setting x k := Nat.pair (Nat.pair (Nat.pair (Nat.pair x.1.com.T x.1.com.f) k) (Nat.pair x.2.2.1 x.2.2.2)) 0
/-- The job of the late game for a task. A signing has no unread counts, and its context holds 0 in their place. -/
def job' (d : Duty p π) : Late.Job (kinds p π) := match d.job with
  | .keygen n => .keygen (d.who, none, n) | .sign a w B => .sign (d.who, none, 0) a w B | .reshare a n => .reshare (d.who, some d.next, n) a
/-- The same header in the types of the late game. -/
def head' (h : Typed.Head p) : Late.Head (kinds p π) := ⟨h.digests, h.sums⟩
/-- The record is the one that its keys name. -/
def Seated [Inhabited π.kem.EK] (pub : Public p.N π) (c : Record p π) : Prop := c = c.toSheet.seated pub
/-- How the typed party hashes each datum, among parties with the identity keys `pub`. -/
def format [Inhabited π.kem.EK] (mat : Rho → Vec 6 Fq → List Fq) (pub : Public p.N π) : Late.Format (kinds p π) where
  code := let hash (x : Node p π) : Prog (Node p π) (fun _ => Digest) Digest := call x
    let record (c : Record p π) := do hash (.record (← hash (.purpose c.label c.origin c.parent c.f c.T c.ids)) c.links)
    fun
    | .list job M o key => do
      let d ← key.elim (pure none) fun k => some <$> hash (.key k.1 k.2)
      let (j, c) : Typed.Job × (kinds p π).Context :=
        match job with | .keygen c => (.keygen c.2.2, c) | .sign c a w B => (.sign a w B, c) | .reshare c a => (.reshare a c.2.2, c)
      let next ← c.2.1.elim (pure none) fun x => some <$> record x
      hash (.list (← hash (.task j (← record c.1) d next)) (hellos c.1.com M) (pairs c.1.com o))
    | .parcel w => hash (.parcel (some w)) | .dealt sid i d => hash (.gamma sid i d)
    | .first sid c _ D h u => do
      hash (.first sid (numbers c D) (lines c (fun i => (h i).map fun k => ⟨k.digests, k.sums⟩)
        (← u.elim (pure none) fun v => some <$> hash (.matrix v))))
    | .next V e => hash (.next V e) | .group V G => hash (.group V (G.sort (· ≤ ·))) | .body v => hash (.body v)
    | .name sid V rho t => do hash (.name sid V (← hash (.key rho t)))
  slot n m v := (Fin.ofNat _ (block n m v), Fin.ofNat _ (v - start n m (block n m v)))
  aux k := k.map fun k => mat k.1 k.2
  good
    | .keygen c => Seated pub c.1 ∧ c.2.1 = none
    | .sign c .. => Seated pub c.1 ∧ c.2 = (none, 0)
    | .reshare c _ => Seated pub c.1 ∧ ∃ x ∈ c.2.1, Seated pub x

/-! ## Tables -/
/-- A batch and the number of a dealer. -/
abbrev Address := Digest × ℕ
/-- The private oracles: a table for the values that anyone may read and the late game does not give, one for inputs under the keys of honest dealers and the
uniform keys of links, and the keys of each address by the number of the receiver. -/
abbrev Side (p : Setup) (π : Primitives) := In p π ⊕ In p π ⊕ Address
abbrev Side.Out : Side p π → Type := Two In.Out (Two In.Out fun _ => Fin (p.T + 1) → Key)
def Side.law : (x : Side p π) → PMF x.Out | .inl x | .inr (.inl x) => x.law | .inr (.inr _) => unif _
abbrev Tabs (p : Setup) (π : Primitives) := Prog (Late.In (kinds p π) ⊕ Side p π) (Two Late.In.Out Side.Out)
def late (x : Late.In (kinds p π)) : Tabs p π x.Out := call (R := Two Late.In.Out Side.Out) (.inl x)
def side (x : Side p π) : Tabs p π x.Out := call (R := Two Late.In.Out Side.Out) (.inr x)
def priv (x : In p π) : Tabs p π x.Out := side (.inr (.inl x))
def drawn (a : Address) : Tabs p π (ℕ → Key) := nth <$> side (.inr (.inr a))
def column (k : Option Key) (sid d : Digest) (b : Fin (p.N + 1)) (i l : ℕ) : Tabs p π Long :=
  each _ fun c => late (.pad k sid d (b, c) i l)
/-- The values that anyone may read. -/
def pub : (x : In p π) → Tabs p π x.Out
  | .hash x => late (.hash x) | .kappa k sid i l => late (.kappa k sid i l) | .coin d => late (.challenge d)
  | .stream k sid i l => late (.stream k sid i l)
  | .pad k sid i l d b => if h : b < p.N + 1 then column (some k) sid d ⟨b, h⟩ i l else side (.inl (.pad k sid i l d b))
  | x => side (.inl x)
/-- `dealt` lists the addresses of honest dealers with the numbers of the corrupt members, and `opened` those that have disclosed. `streams` holds the
part of each stream for a listed member that gives points, with its rows, and `gifts` the shares that honest givers send to honest newcomers,
by the ciphertext that carries them. The simulator never sets `gifts` or the flag `all` below, and only the games of the proof use them. -/
structure Mem (p : Setup) (π : Primitives) where
  (state : State p π) (book : Book p.N π) (dealt : List (Address × Finset ℕ)) (opened : List Address)
  (streams : Address → ℕ × (ℕ → Option (Rows p Fq))) (items : Address → Party p → Rows p Fq)
  (gifts : Address → ℕ → π.kem.CT → Vec 5 Fq)
def Mem.Dealt (m : Mem p π) (sid : Digest) (i : ℕ) : Prop := ∃ x ∈ m.dealt, x.1 = (sid, i)
def Mem.Shown (m : Mem p π) (sid : Digest) (i l : ℕ) : Prop := ∃ x ∈ m.dealt, x.1 = (sid, i) ∧ (l ∈ x.2 ∨ (sid, i) ∈ m.opened)
variable (z : Seeds p.N π) (ν : ℕ → Digest)
/-- The uniform key of the first slot that has a link with this ciphertext. -/
def secret (ct : π.kem.CT) : Option Key := (List.finRange π.slots).findSome? (uniformKey True z · ct)
/-- A read of the oracle, by honest code or by the adversary. `all` says that the adversary sees the private table at every key.
`inlaid` says that streams are read with the parts that `streams` and `gifts` hold. The simulator sets it, and so programs the streams. -/
def look (honest all inlaid : Prop) (m : Mem p π) : (x : In p π) → Tabs p π x.Out :=
  let sees sid i l : Prop := l ≤ p.T ∧ if honest then m.Dealt sid i else all ∨ m.Shown sid i l
  let keyed (x : In p π) (k : Key) sid i l (mend : x.Out → x.Out) : Tabs p π x.Out :=
    if sees sid i l then do if (← drawn (sid, i)) l = k then mend <$> priv x else pub x else pub x
  fun
  | .mask b K ct sid i l κ => if (honest ∨ all) ∧ b = false ∧ secret z ct = some K then priv (.mask b K ct sid i l κ)
      else pub (.mask b K ct sid i l κ)
  | .give K ct sid V i j => if (honest ∨ all) ∧ secret z ct = some K then
      (fun (w : Long) c => if inlaid then w c - nth (m.gifts (sid, i) j ct) c else w c) <$> priv (.give K ct sid V i j)
      else pub (.give K ct sid V i j)
  | .kappa k sid i l => keyed (.kappa k sid i l) k sid i l id
  | .half k sid i l => keyed (.half k sid i l) k sid i l id
  | .tagKey k sid i l => keyed (.tagKey k sid i l) k sid i l id
  | .stream k sid i l => keyed (.stream k sid i l) k sid i l
      (if inlaid then ((m.streams (sid, i)).2 l).elim id (inlay (m.streams (sid, i)).1) else id)
  | .tag k sid i l y => if sees sid i l then do
        if k = (← priv (.tagKey ((← drawn (sid, i)) l) sid i l)) then priv (.tag 0 sid i l y) else pub (.tag k sid i l y)
      else pub (.tag k sid i l y)
  | .pad k sid i l d b => if h : b < p.N + 1 ∧ i ≠ l ∧ sees sid i l ∧ sees sid l i then do
        let k' : Key := (← priv (.half ((← drawn (sid, i)) l) sid i l)) + (← priv (.half ((← drawn (sid, l)) i) sid l i))
        if k = k' then column none sid d ⟨b, h.1⟩ i l else pub (.pad k sid i l d b)
      else pub (.pad k sid i l d b)
  | .nonce n .. => pure (ν n)
  | x => pub x
/-- Honest code in memory `m`. It changes the book alone. -/
def inside {α : Type} (inlaid : Prop) (m : Mem p π) (c : Code p π α) : Tabs p π (α × Book p.N π) := c.serve (fun
  | .inl x, b => service p.C True True z x b
  | .inr x, b => (·, b) <$> look z ν True False inlaid m x) m.book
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
    | some b, V, mv => if (b.sid, x.num x.party) ∈ m.opened then pure mv else match V, mv with
      | some V, .pass n τ => (fun y => .pass n (valid' m.state x b (fun _ => y) τ)) <$> vouching (place Γ H E x).2 b.sid V.V
      | some V, .take n P τ => (fun y => .take n P (valid' m.state x b y τ)) <$>
          each p.N fun i => sharing (place Γ H E x).2 (opens (x.plan Γ H E b V) V.rest) b.sid V.V (P.map (x.duty.who.com.at · i))
      | _, .disclose n τ => (fun y => .disclose n (valid' m.state x b (fun _ => y) τ)) <$> hash (.statement 7 b.sid 0 0)
      | _, mv => pure mv
    | _, _, mv => pure mv
  | none => pure mv
/-- The checks of a dealing, with the name of the batch and the links. -/
def checkList (σ : Drawn p π) (x : Proc p π) (M : Hellos p π) (sigs : Sigs p π) (objections : Party p → Sigs p π) :
    Code p π (Option (Digest × (Party p → Option (π.kem.CT × Key)))) := do
  let j := x.party; let c := x.duty.who
  if ¬ (x.batch = none ∧ M j = some (x.nonce, x.spare.1) ∧ (∀ i, (M i).isSome → i ∈ c.com.members) ∧
    (← vetted enc c x.duty.task M sigs objections)) then return none
  let sid ← hash (.list x.duty.task (hellos c.com M) (pairs c.com {y | (objections y.1 y.2).isSome}))
  let links ← each p.N fun l => if (M l).isSome ∧ (objections l j).isNone then linkTo σ x.slot j x.duty.purpose c.com (c.keys l) else pure none
  pure (if c.com.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ c.com.T + c.com.f ∧
    ∀ l, (M l).isSome → (objections l j).isSome ∨ (links l).isSome then some (sid, links) else none)
/-- The keys of a dealing: those for listed members lie at the address, and the others and the coins are drawn. -/
def keysAt (x : Proc p π) (sid : Digest) (M : Hellos p π) : Tabs p π ((Party p → Key) × (Party p → Key)) := do
  let k ← drawn (sid, x.num x.party)
  let (spare, coins) ← sample (unif ((Party p → Key) × (Party p → Key)))
  pure (fun l => if (M l).isSome then k (x.num l) else spare l, coins)
/-- The parcels of a dealing with the keys `k` and the items `u`, and their digests. -/
def parcels (x : Proc p π) (sid : Digest) (M : Hellos p π) (objections : Party p → Sigs p π) (links : Party p → Option (π.kem.CT × Key))
    (k : (Party p → Key) × (Party p → Key)) (u : Party p → Rows p Fq) : Code p π ((Party p → Option (Parcel π)) × List Digest) := do
  let j := x.party; let c := x.duty.who.com
  let w ← each p.N fun l => ((M l).filter fun _ => l ≠ j).elim (pure none) fun m => do
    let some e := if (objections l j).isSome then some (π.wrap m.2 (k.2 l)) else links l | pure none
    let κ : Digest ← ask (.kappa (k.1 l) sid (x.num j) (x.num l))
    let a ← masked (objections l j).isSome e sid (x.num j) (x.num l) κ (k.1 l)
    pure (some (⟨e.1, a, κ, if l ∈ seeded c (listed M) j then [] else flat (x.duty.rows M) (u l)⟩ : Parcel π))
  (w, ·) <$> (roll c (listed M)).mapM fun l => hash (.parcel (w l))
/-- The items of a dealing in the rows in use, with 0 for the members whose points are their streams alone. -/
def gaps (r : ℕ) (c : Committee p) (M : Members p) (j : Party p) (u : Party p → Rows p Fq) (l : Party p) : Rows p Fq :=
  if l ∈ seeded c M j then 0 else trim r (u l)
/-- Values of the members, by their numbers. -/
def byNumber {β : Type} [Zero β] (c : Committee p) (v : Party p → β) (k : ℕ) : β :=
  (((List.finRange p.N).find? fun l => l ∈ c.members ∧ num c l = k).map v).getD 0
/-- Values of the listed members, by their numbers. -/
def byList {β : Type} (c : Committee p) (M : Hellos p π) (v : Party p → β) (k : ℕ) : Option β :=
  ((List.finRange p.N).find? fun l => (M l).isSome ∧ num c l = k).map v
/-- The memory with a new dealer, and the part of each stream that gives points. -/
def Mem.deals (m : Mem p π) (x : Proc p π) (sid : Digest) (M : Hellos p π) (v : Party p → Rows p Fq) : Mem p π :=
  let c := x.duty.who.com; let a := (sid, x.num x.party)
  { m with dealt := (a, (p.C ∩ c.members).image (num c)) :: m.dealt, streams := Function.update m.streams a (x.duty.rows M, byList c M v) }
/-- The parcels of a giver for the shares `share`. -/
def wrapped (x : Proc p π) (sid V : Digest) (links : Party p → Option (π.kem.CT × Key)) (share : Party p → Vec 5 Fq) :
    Code p π (Party p → Option (Gift π)) :=
  each p.N fun l => (links l).elim (pure none) fun e =>
    (fun (w : Long) => some (e.1, fun k => share l k + nth w k)) <$> ask (.give e.2 e.1 sid V (x.num x.party) (num x.duty.next.com l))

/-! ## The simulator -/
abbrev Outer (p : Setup) (π : Primitives) :=
  Prog ((Late.In (kinds p π) ⊕ Late.Move (kinds p π)) ⊕ Side p π) (Two (Two Late.In.Out fun _ => Late.Reply (kinds p π)) Side.Out)
def lift {α : Type} (c : Tabs p π α) : Outer p π α := c.via fun
  | .inl x => call (R := Two (Two Late.In.Out fun _ => Late.Reply (kinds p π)) Side.Out) (.inl (.inl x))
  | .inr x => call (R := Two (Two Late.In.Out fun _ => Late.Reply (kinds p π)) Side.Out) (.inr x)
def ideal (mv : Late.Move (kinds p π)) : Outer p π (Late.Reply (kinds p π)) :=
  call (R := Two (Two Late.In.Out fun _ => Late.Reply (kinds p π)) Side.Out) (.inl (.inr mv))
/-- Points that pass the test of `Σ` at `l`. The shadow runs its program on them, and no reply holds a value that the program computes from them. -/
def filler (c : Committee p) (σ : Fin (p.f + 1) → Ext Fq) (l : Party p) : Rows p Fq := fun t =>
  if p.rows ≤ t.val then nth (∑ e, c.point l ^ e.val • σ e) (t.val - p.rows) else 0
def run {α : Type} (m : Mem p π) (c : Code p π α) (ν : ℕ → Digest := 0) : Outer p π (α × Book p.N π) := lift (inside z ν True m c)
variable [Inhabited π.kem.EK]
/-- One move of the adversary. The simulator runs the parties' code on the shadow and makes the matching move of the late game, which gives
the values that rest on honest secrets. Draws of link keys, answers, attestations, approvals, certificates and status reads have no such move. -/
def mimic (mv : Move p π) (m : Mem p π) : Outer p π (Sent p π × Mem p π) :=
  let shadowed (mv : Move p π) (ν : ℕ → Digest) : Outer p π (Sent p π × Mem p π) := do
    let ((o, s), book) ← run z m (do drive enc mat Γ H E z.public (← sieve Γ H E m mv) m.state) ν
    pure (o, { m with state := s, book })
  let after (mv' : Late.Move (kinds p π)) : Outer p π (Sent p π × Mem p π) := do
    let y ← shadowed mv 0
    if y.2.state.procs ≠ m.state.procs then (fun _ => y) <$> ideal mv' else pure y
  match mv, m.state.procs[mv.proc]? with
  | .start i .., _ => do
    let n := m.state.procs.length
    let (_, m') ← shadowed mv 0
    let some y := m'.state.procs[n]? | pure ({}, m')
    let v := (← ideal (.start i (job' y.duty) y.spare.1)).2.elim 0 (·.1.hello.1)
    let (σ, book) ← run z m (signOn enc i .hello (.hello y.duty.task (y.num i) v y.spare.1))
    pure ({ hello := some (v, y.spare.1), sigs := fun _ => σ },
      { m' with book, state := { m'.state with procs := m'.state.procs.set n { y with nonce := v } } })
  | .receive j who key c links sid V gifts n, _ => do
    let who := who.seated z.public; let c := c.seated z.public
    let (a, book) ← run z m (welcome enc m.state.seeds (m.state.disk.map (·.1)) j who key c links sid V gifts n)
    let some a := a | pure ({}, { m with book })
    let (got, _) ← run z m (each p.N fun i => (a.gifts i).elim (pure none) fun g => do
      let y : Long ← ask (.give (← use (.decaps a.slot g.2.1)) g.2.1 sid V (num who.com i) (num c.com j))
      pure (some (List.ofFn fun k => g.2.2 k - nth y k)))
    if (← ideal (.receive j (.reshare (who, some c, n) c.origin) sid V {i | (got i).isSome} fun i => (got i).getD [])).1 = [] then
      return ({}, { m with book })
    let (o, book) ← run z { m with book } (receipt enc a.held)
    pure (o, { m with book, state := { m.state with disk := m.state.disk ++ [(a.held, 0)] } })
  | .deal n M a o, some x => do
    let (y, book) ← run z m (checkList enc m.state.seeds x M a o)
    let some (sid, links) := y | pure ({}, { m with book })
    let k ← lift (keysAt x sid M)
    let r := x.duty.rows M; let c := x.duty.who.com; let seen := p.C ∩ c.members
    let u := gaps r c (listed M) x.party (← sample (unif (Party p → Rows p Fq)))
    let ((w, d), _) ← run z (m.deals x sid M 0) (parcels x sid M o links k u)
    let y ← ideal (.deal n M {y | (o y.1 y.2).isSome} d)
    let h : Typed.Head p := ⟨d, (y.2.bind (·.1.own)).elim 0 (·.sums)⟩
    let σ := coefficients c (listed M) x.party h.sums
    let (t, book) ← run z { m with book } (signOn enc x.party .header (.head sid (x.num x.party) (h.lines c)))
    let v (l : Party p) : Rows p Fq := if l ∈ seen then fun t => y.1.getD (seen.toList.idxOf l * (p.rows + 16) + t.val) 0 else filler c σ l
    let x' := { x with batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := k.1, coins := k.2, own := some (h, w), mine := v x.party }
    pure ({ head := some (h, w), sigs := fun _ => t }, { m.deals x sid M (v - u) with
      book, state := { m.state with procs := m.state.procs.set n x' }
      items := Function.update m.items (sid, x.num x.party) u })
  | .test n D h w .., some x => do
    let y ← shadowed mv 0
    let (some x', some b) := (y.2.state.procs[n]?, x.batch) | pure y
    if x.halted ∨ x.seen.isSome then pure y
    else if x'.halted then (fun _ => y) <$> ideal (.test n ∅ (fun _ => none) (fun _ => none) 0)
    else if x'.seen.isSome then do
      let (k, _) ← run z m (each p.N fun i => if i ∉ D then pure 0 else do
        pure ((← ask (.half (x.out i) b.sid (x.num x.party) (x.num i))) + (← ask (.half ((x'.keys i).getD 0) b.sid (x.num i) (x.num x.party))) : Key))
      (fun _ => y) <$> ideal (.test n D (fun i => (h i).map head') (fun i => (w i).bind fun a => (x'.keys i).map (a, ·)) k)
    else pure y
  | .parts n g, some x => match x.halted, x.seen, (place Γ H E x).1 with
    | false, some V, .sum v _ => if 0 < #V.D ∧ v.length ≤ 2 ^ 24 ∧ ∀ i < #V.D, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * x.duty.who.com.f + 1 then
        (fun o => ({ values := o.1 }, m)) <$> ideal (.parts n fun c => if c < v.length then g (block v.length #V.D c) else none)
      else pure ({}, m)
    | _, _, _ => pure ({}, m)
  | .release n, some x => match x.halted, x.seen, x.batch, place Γ H E x with
    | false, some V, some b, (c, locked) => if (c matches .tell ..) ∧ x.duty.job matches .reshare .. then do
        let (links, book) ← run z m (reach m.state.seeds x)
        let some links := links | pure ({}, { m with book })
        let o ← ideal (.release n)
        let seen := p.C ∩ x.duty.next.com.members
        let ((y, s), book) ← run z { m with book } do
          let y ← sharing locked (opens (x.plan Γ H E b V) V.rest) b.sid V.V []
          let w ← wrapped x b.sid V.V links fun l k => if l ∈ seen then o.1.getD (1280 * seen.toList.idxOf l + k.val) 0 else 0
          (y, ·) <$> signGifts enc x.party x.duty b.sid V.V w
        let seen := (o.2.bind (·.1.seen)).map fun W => (⟨W.D, W.rest, W.V⟩ : Seen p)
        pure (s, { m with book, state := { m.state with procs := m.state.procs.set n { x with said := y :: x.said, seen } } })
      else if c matches .show .. | .tell .. then do
        let o ← ideal (.release n)
        let ((y, τ), _) ← run z m do
          let y ← sharing locked (opens (x.plan Γ H E b V) V.rest) b.sid V.V o.1
          (y, ·) <$> if c matches .show .. then tagsOn x b.sid y else pure fun _ => none
        let seen := (o.2.bind (·.1.seen)).map fun W => (⟨W.D, W.rest, W.V⟩ : Seen p)
        pure ({ values := o.1, tags := τ }, { m with state := { m.state with procs := m.state.procs.set n { x with said := y :: x.said, seen } } })
      else pure ({}, m)
    | _, _, _, _ => pure ({}, m)
  | .disclose n _, some x => do
    let (o, m') ← shadowed mv 0
    let some b := x.batch | pure (o, m')
    if o.keys = [] then return (o, m')
    let a := (b.sid, x.num x.party); let r := x.duty.rows b.M; let com := x.duty.who.com
    if a ∈ m.opened then return (o, { m' with opened := a :: m'.opened })
    let v := (← ideal (.disclose n)).1
    let c : Rows p (Poly p) := fun t => com.cut fun k => v.getD (t.val * (p.f + 1) + k.val) 0
    pure (o, { m' with
      opened := a :: m'.opened
      streams := Function.update m'.streams a (r, byList com b.M fun l t => com.at (trim r c t) l - m'.items a l t) })
  | .sums n o, _ => after (.sums n o) | .coin n, _ => after (.coin n) | .vouch n, _ => after (.vouch n)
  | .pass n _, _ => after (.pass n) | .take n P _, _ => after (.take n P) | .message n a _, _ => after (.message n a)
  | .vote n, _ => after (.vote n)
  | mv, _ => shadowed mv 0
/-- The answer to a call of the oracle or to a move. -/
def respond : (x : In p π ⊕ Move p π) → Mem p π → Outer p π (Two In.Out (fun _ => Sent p π) x × Mem p π)
  | .inl x, m => (·, m) <$> lift (look z 0 False False True m x)
  | .inr mv, m => mimic z enc mat Γ H E mv m
def Mem.empty : Mem p π := ⟨⟨[], [], [], [], []⟩, .empty, [], [], fun _ => (0, fun _ => none), 0, 0⟩
/-- The adversary of the late game, on given seeds. -/
def simulator (𝒜 : Adversary p π) : Late.Adversary (kinds p π) :=
  Prod.fst <$> aside Side.law ((𝒜 z.public).serve (respond z enc mat Γ H E) .empty)
end Gyre.Records.Typed.Lifted
